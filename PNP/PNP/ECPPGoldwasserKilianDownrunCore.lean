/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Schoof85DivisionPolyFrobeniusCore
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Elliptic Curve Primality Proving: Goldwasser–Kilian Soundness and Certificate Downruns

This module formalizes the soundness core of elliptic-curve primality certificates:

- S. Goldwasser and J. Kilian, *"Almost All Primes Can Be Quickly Certified"*, *STOC 1986*,
  pp. 316–329, `doi:10.1145/12130.12162`; journal version *"Primality Testing Using Elliptic
  Curves"*, *Journal of the ACM* 46(4):450–472 (1999), `doi:10.1145/320211.320213`.
- A. O. L. Atkin and F. Morain, *"Elliptic Curves and Primality Proving"*, *Mathematics of
  Computation* 61(203):29–68 (1993), `doi:10.1090/s0025-5718-1993-1199989-x` (ECPP with complex
  multiplication curves, recorded here as context).
- F. Morain, *"Implementing the Asymptotically Fast Version of the Elliptic Curve Primality
  Proving Algorithm"*, *Mathematics of Computation* 76(257):493–505 (2007),
  `doi:10.1090/s0025-5718-06-01890-4` (the heuristic `fastECPP` running time, recorded only as a
  contrast).

## The Goldwasser–Kilian criterion

Let `N > 1` with `gcd(N, 6) = 1`, let `E : y² = x³ + A x + B` with `gcd(4A³ + 27B², N) = 1`, let
`q` be a prime, and let `P ∈ E(ℤ/N)` be such that `k · P` is a genuine affine point (all
denominators invertible modulo `N`; projectively: `gcd(Z(k · P), N) = 1`) and `q · (k · P) = O`.
For a prime `r ∣ N` with `r² ≤ N`, the reduction of `k · P` modulo `r` is a point of exact order `q`
in `E(𝔽_r)`, so `q ≤ #E(𝔽_r)`. If `q` exceeds every possible value of `#E(𝔽_r)`, `N` is prime.

## Contents

1. **Checked residue arithmetic** (`subMod`, `invMod`) with cast lemmas into `ZMod r` for every
   divisor `r ∣ N`.
2. **Checked affine group law over `ℤ/N`** (`ecAdd`, `ecSmul`): every inversion is certified;
   a non-invertible denominator aborts. The reduction theorem `ecSmul_rel` shows that each
   successful computation modulo `N` reduces, modulo every prime `r ∣ N`, to Mathlib's group law
   on `E(𝔽_r)`.
3. **Goldwasser–Kilian soundness, unconditional form (`ecpp_step_sound`)**: with the elementary
   bound `#E(𝔽_r) ≤ 2r + 1` (proved), any step with `(q - 1)² > 4N` certifies `N` prime.
4. **Goldwasser–Kilian soundness, Hasse form (`ecpp_step_sound_of_hasse`)**: assuming the Hasse
   bound `#E(𝔽_r) ≤ (√r + 1)²` as an explicit hypothesis, the classical threshold
   `q > (N^{1/4} + 1)²` suffices.
5. **Certificate downruns (`verifyChain_sound`)** and the kernel-checked chain
   `2003 → 251 → 47 → 17` (`chain2003_verified`), plus rejection of every certificate for the
   Carmichael number `561`.
6. **Mandatory `N = 85` sharpness witness (`projective_guard_sharpness_85`)**: for the composite
   `N = 85 = 5 · 17`, `E : y² = x³ + x + 3`, `P = (6 : 15 : 1)`, `k = 4`, `q = 17`, the naive
   projective test passes (`Z(k · P) ≢ 0` and `Z(q · (k · P)) ≡ 0 (mod 85)`) although `85` is
   composite, because `5 ∣ Z(k · P)`; the checked affine verifier rejects the same data.

## Honest Scope Notes

- **Hasse bound not reproved.** The Hasse bound is mechanized in
  `https://github.com/cslib-community/cslib-frontier` (`EllipticCurve/Hasse.lean`) and in
  `https://github.com/facebookresearch/atlas-lean` (`EllipticCurve/HasseBound.lean`); here it is an
  explicit hypothesis (`HasseBoundHyp`) of the Hasse-form theorem only. The unconditional theorem
  and the concrete chain use only the elementary bound `#E(𝔽_r) ≤ 2r + 1`.
- **Projective vs. affine.** Soundness is proved for the checked affine verifier, whose successful
  termination at a finite point is the affine form of the guard `gcd(Z(k · P), N) = 1`. The
  projective formulas (`projAdd`, `projDbl`) are used only for the `N = 85` sharpness witness.
- **Out of scope.** The deterministic `PRIMES ∈ P` theorem of Agrawal–Kayal–Saxena is mechanized
  in `cslib-frontier` (`AKS/*`) and is not duplicated. Curve construction by complex
  multiplication (Atkin–Morain) and the running-time analyses of ECPP are documented, not proved.
- **Foundations.** All theorems use only `propext`, `Classical.choice`, and `Quot.sound`; the
  concrete witnesses are checked by `decide`.
-/

namespace PNP.ECPP

open PNP.Schoof85

/-! ## Section 1: Checked Residue Arithmetic -/

/-- Subtraction of residues modulo `N`: `(a - b) mod N`, computed without truncation. -/
def subMod (N a b : ℕ) : ℕ :=
  (a + (N - b % N)) % N

/-- One step of the extended Euclidean algorithm on `(r₀, r₁)` tracking the Bézout coefficient of
the first input modulo `N`; `fuel` bounds the number of steps. -/
def egcdCoeff (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s₀, _ => s₀
  | fuel + 1, r₀, r₁, s₀, s₁ =>
    if r₁ = 0 then s₀ else egcdCoeff N fuel r₁ (r₀ % r₁) s₁ (subMod N s₀ (r₀ / r₁ * s₁))

/-- Certified modular inverse: the extended Euclidean candidate is returned only if it is checked
to satisfy `a · b ≡ 1 (mod N)`; otherwise `none` (e.g. when `gcd(a, N) ≠ 1`). -/
def invMod (N a : ℕ) : Option ℕ :=
  let b := egcdCoeff N (N + 1) (a % N) N 1 0
  if a * b % N = 1 then some b else none

/-- Specification of `invMod`: a returned value is a genuine inverse modulo `N`. -/
theorem invMod_spec {N a b : ℕ} (h : invMod N a = some b) : a * b % N = 1 := by
  unfold invMod at h
  dsimp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  exact hc

section Casts

variable {r N : ℕ}

/-- Reduction modulo `N` is invisible in `ZMod r` when `r ∣ N`. -/
theorem cast_mod (hrN : r ∣ N) (a : ℕ) : ((a % N : ℕ) : ZMod r) = a := by
  conv_rhs => rw [← Nat.mod_add_div a N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N r).mpr hrN]
  ring

/-- `subMod` casts to genuine subtraction in `ZMod r` when `r ∣ N` and `N > 0`. -/
theorem cast_subMod (hrN : r ∣ N) (hN : 0 < N) (a b : ℕ) :
    ((subMod N a b : ℕ) : ZMod r) = a - b := by
  unfold subMod
  rw [cast_mod hrN]
  have hle : b % N ≤ N := (Nat.mod_lt b hN).le
  push_cast [hle]
  rw [cast_mod hrN, (ZMod.natCast_eq_zero_iff N r).mpr hrN]
  ring

/-- A certified inverse modulo `N` is an inverse in `ZMod r` for every `r ∣ N`. -/
theorem cast_invMod (hrN : r ∣ N) {a b : ℕ} (h : invMod N a = some b) :
    (a : ZMod r) * b = 1 := by
  have h1 := invMod_spec h
  have h2 := cast_mod (r := r) hrN (a * b)
  rw [h1] at h2
  push_cast at h2
  exact h2.symm

/-- Equal residues modulo `N` are equal in `ZMod r` for every `r ∣ N`. -/
theorem cast_eq_of_mod_eq (hrN : r ∣ N) {a b : ℕ} (h : a % N = b % N) :
    (a : ZMod r) = b := by
  rw [← cast_mod hrN a, ← cast_mod hrN b, h]

end Casts

/-! ## Section 2: Checked Affine Group Law over `ℤ/N` -/

/-- A point of `E(ℤ/N)` in the checked affine model: `none` is the point at infinity `O`. -/
abbrev ECPt : Type :=
  Option (ℕ × ℕ)

/-- Checked affine addition on `y² = x³ + A x + B` over `ℤ/N`. Returns `none` (abort) whenever a
required denominator is not certified invertible modulo `N`, or when the two inputs agree in `x`
but are neither equal nor opposite modulo `N`. -/
def ecAdd (N A : ℕ) : ECPt → ECPt → Option ECPt
  | none, Q => some Q
  | some P, none => some (some P)
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ % N = x₂ % N then
      if (y₁ + y₂) % N = 0 then some none
      else if y₁ % N = y₂ % N then
        match invMod N (2 * y₁) with
        | none => none
        | some i =>
          let l := (3 * x₁ * x₁ + A) * i % N
          let x₃ := subMod N (l * l) (2 * x₁)
          some (some (x₃, subMod N (l * subMod N x₁ x₃) y₁))
      else none
    else
      match invMod N (subMod N x₁ x₂) with
      | none => none
      | some i =>
        let l := subMod N y₁ y₂ * i % N
        let x₃ := subMod N (subMod N (l * l) x₁) x₂
        some (some (x₃, subMod N (l * subMod N x₁ x₃) y₁))

/-- Checked scalar multiplication `k · P` by repeated checked addition. -/
def ecSmul (N A : ℕ) : ℕ → ECPt → Option ECPt
  | 0, _ => some none
  | k + 1, P => (ecSmul N A k P).bind (fun Q => ecAdd N A Q P)

section Reduction

variable {r : ℕ} [Fact r.Prime]

/-- Reduction relation between a checked point over `ℤ/N` and a Mathlib point of
`E(𝔽_r) = (shortW A B)(ZMod r)`: infinity reduces to `0`, and `(x, y)` reduces to the nonsingular
point `(x mod r, y mod r)`. -/
def PtRel (r A B : ℕ) [Fact r.Prime] :
    ECPt → (shortW (A : ZMod r) (B : ZMod r)).toAffine.Point → Prop
  | none, R => R = 0
  | some (x, y), R => ∃ h, R = .some (x : ZMod r) (y : ZMod r) h

/-- Mathlib points with equal coordinates are equal. -/
theorem point_some_congr {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} (hx : x = x') (hy : y = y') :
    ∃ h' : W.Nonsingular x' y', WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

/-- **Reduction of checked addition (`ecAdd_rel`).** If checked addition modulo `N` succeeds, then
modulo every prime `r ∣ N` its result reduces to the Mathlib sum of the reductions. -/
theorem ecAdd_rel {N A B : ℕ} (hrN : r ∣ N) (hN : 0 < N) {P Q S : ECPt}
    {R₁ R₂ : (shortW (A : ZMod r) (B : ZMod r)).toAffine.Point}
    (hadd : ecAdd N A P Q = some S) (h₁ : PtRel r A B P R₁) (h₂ : PtRel r A B Q R₂) :
    PtRel r A B S (R₁ + R₂) := by
  match P, Q, hadd, h₁, h₂ with
  | none, Q, hadd, h₁, h₂ =>
    simp only [ecAdd, Option.some.injEq] at hadd
    subst hadd
    simp only [PtRel] at h₁
    rw [h₁, zero_add]
    exact h₂
  | some (x, y), none, hadd, h₁, h₂ =>
    simp only [ecAdd, Option.some.injEq] at hadd
    subst hadd
    simp only [PtRel] at h₂
    rw [h₂, add_zero]
    exact h₁
  | some (x₁, y₁), some (x₂, y₂), hadd, h₁, h₂ =>
    obtain ⟨hn₁, rfl⟩ := h₁
    obtain ⟨hn₂, rfl⟩ := h₂
    simp only [ecAdd] at hadd
    split_ifs at hadd with hx hy hyy
    · -- `P = -Q`: the sum is `O`.
      simp only [Option.some.injEq] at hadd
      subst hadd
      simp only [PtRel]
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq (cast_eq_of_mod_eq hrN hx)
      have hsum : ((y₁ + y₂ : ℕ) : ZMod r) = 0 := by
        rw [← cast_mod hrN, hy]
        simp
      push_cast at hsum
      simp only [WeierstrassCurve.Affine.negY, shortW]
      linear_combination hsum
    · -- Doubling.
      have hxr : (x₁ : ZMod r) = x₂ := cast_eq_of_mod_eq hrN hx
      have hyr : (y₁ : ZMod r) = y₂ := cast_eq_of_mod_eq hrN hyy
      cases hi : invMod N (2 * y₁) with
      | none => simp [hi] at hadd
      | some i =>
        simp only [hi, Option.some.injEq] at hadd
        subst hadd
        have hinv := cast_invMod (r := r) hrN hi
        push_cast at hinv
        have h2y : (2 : ZMod r) * y₁ ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hinv
          exact zero_ne_one hinv
        have hne : (y₁ : ZMod r) ≠ (shortW (A : ZMod r) (B : ZMod r)).toAffine.negY x₂ y₂ := by
          simp only [WeierstrassCurve.Affine.negY, shortW, zero_mul, sub_zero]
          intro h0
          apply h2y
          rw [← hyr] at h0
          linear_combination h0
        rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hne]
        simp only [PtRel]
        have hslope : (shortW (A : ZMod r) (B : ZMod r)).toAffine.slope x₁ x₂ y₁ y₂ =
            (3 * (x₁ : ZMod r) * x₁ + A) * i := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne hxr hne]
          simp only [WeierstrassCurve.Affine.negY, shortW, zero_mul, add_zero, sub_zero, mul_zero]
          rw [div_eq_mul_inv, eq_inv_of_mul_eq_one_right (by linear_combination hinv :
            ((y₁ : ZMod r) - -y₁) * i = 1)]
          ring
        apply point_some_congr
        · rw [hslope]
          simp only [WeierstrassCurve.Affine.addX, shortW, cast_subMod hrN hN,
            cast_mod hrN, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ← hxr]
          ring
        · rw [hslope]
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortW,
            cast_subMod hrN hN, cast_mod hrN, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ← hxr]
          ring
    · -- Distinct `x`-coordinates.
      cases hi : invMod N (subMod N x₁ x₂) with
      | none => simp [hi] at hadd
      | some i =>
        simp only [hi, Option.some.injEq] at hadd
        subst hadd
        have hinv := cast_invMod (r := r) hrN hi
        rw [cast_subMod hrN hN] at hinv
        have hxne : (x₁ : ZMod r) ≠ x₂ := by
          intro h0
          rw [h0, sub_self, zero_mul] at hinv
          exact zero_ne_one hinv
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
        simp only [PtRel]
        have hslope : (shortW (A : ZMod r) (B : ZMod r)).toAffine.slope x₁ x₂ y₁ y₂ =
            ((y₁ : ZMod r) - y₂) * i := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hxne, div_eq_mul_inv,
            eq_inv_of_mul_eq_one_right hinv]
        apply point_some_congr
        · rw [hslope]
          simp only [WeierstrassCurve.Affine.addX, shortW, cast_subMod hrN hN,
            cast_mod hrN, Nat.cast_mul]
          ring
        · rw [hslope]
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortW,
            cast_subMod hrN hN, cast_mod hrN, Nat.cast_mul]
          ring

/-- **Reduction of checked scalar multiplication (`ecSmul_rel`).** If `ecSmul N A k P` succeeds,
its result reduces modulo every prime `r ∣ N` to `k • R`, where `R` is the reduction of `P`. -/
theorem ecSmul_rel {N A B : ℕ} (hrN : r ∣ N) (hN : 0 < N) {P : ECPt}
    {R : (shortW (A : ZMod r) (B : ZMod r)).toAffine.Point} (hP : PtRel r A B P R) :
    ∀ (k : ℕ) {S : ECPt}, ecSmul N A k P = some S → PtRel r A B S (k • R)
  | 0, S, h => by
    simp only [ecSmul, Option.some.injEq] at h
    subst h
    simp [PtRel]
  | k + 1, S, h => by
    simp only [ecSmul] at h
    cases hk : ecSmul N A k P with
    | none => simp [hk] at h
    | some Q =>
      simp only [hk, Option.bind_some] at h
      rw [succ_nsmul]
      exact ecAdd_rel hrN hN h (ecSmul_rel hrN hN hP k hk) hP

end Reduction

/-! ## Section 3: Goldwasser–Kilian Soundness -/

/-- One ECPP certificate step: modulus `N`, curve `y² = x³ + A x + B`, base point `(x, y)`,
cofactor `k`, and the claimed prime `q` (the next modulus of the downrun). -/
structure ECPPCert where
  -- The number being certified.
  N : ℕ
  -- Curve coefficient `A`.
  A : ℕ
  -- Curve coefficient `B`.
  B : ℕ
  -- Base point `x`-coordinate.
  x : ℕ
  -- Base point `y`-coordinate.
  y : ℕ
  -- Cofactor `k` with `#E = k · q`.
  k : ℕ
  -- The claimed prime order `q` of `k · P`.
  q : ℕ
  deriving DecidableEq

/-- The curve and base-point guards: `N > 1`, `gcd(N, 6) = 1`, `gcd(4A³ + 27B², N) = 1`, and
`(x, y)` lies on the curve modulo `N`. -/
def curveGuards (c : ECPPCert) : Bool :=
  decide (1 < c.N) && decide (Nat.gcd c.N 6 = 1) &&
    decide (Nat.gcd (4 * c.A ^ 3 + 27 * c.B ^ 2) c.N = 1) &&
    decide (c.y * c.y % c.N = (c.x ^ 3 + c.A * c.x + c.B) % c.N)

/-- The point guards: `k · P` is a certified finite affine point (the affine form of
`gcd(Z(k · P), N) = 1`) and `q · (k · P) = O`. -/
def pointGuards (c : ECPPCert) : Bool :=
  match ecSmul c.N c.A c.k (some (c.x, c.y)) with
  | some (some Q) => decide (ecSmul c.N c.A c.q (some Q) = some none)
  | _ => false

/-- One unconditional ECPP step: all guards, strict decrease `q < N`, and the size condition
`(q - 1)² > 4N` matching the elementary bound `#E(𝔽_r) ≤ 2r + 1`. -/
def verifyECPPStep (c : ECPPCert) : Bool :=
  curveGuards c && decide (c.q < c.N) && decide (4 * c.N < (c.q - 1) ^ 2) && pointGuards c

/-- The base-point reduction: under the curve guards, `(x, y)` reduces modulo every prime
`r ∣ N` to a nonsingular point of `E(𝔽_r)`, and `E(𝔽_r)` is nonsingular with `2 ≠ 0`. -/
theorem curveGuards_reduce {c : ECPPCert} (hc : curveGuards c = true) {r : ℕ} [Fact r.Prime]
    (hrN : r ∣ c.N) :
    shortDisc (c.A : ZMod r) (c.B : ZMod r) ≠ 0 ∧ (2 : ZMod r) ≠ 0 ∧
      ∃ R, PtRel r c.A c.B (some (c.x, c.y)) R := by
  simp only [curveGuards, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨_, h6⟩, hdisc⟩, hcurve⟩ := hc
  have hr := (Fact.out : r.Prime)
  have hr2 : ¬ r ∣ 2 := by
    intro h
    have : r ∣ Nat.gcd c.N 6 := Nat.dvd_gcd hrN (h.trans (by norm_num))
    rw [h6] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro h0
    apply hr2
    have : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h0
    exact (ZMod.natCast_eq_zero_iff 2 r).mp this
  have hd : ((4 * c.A ^ 3 + 27 * c.B ^ 2 : ℕ) : ZMod r) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have : r ∣ Nat.gcd (4 * c.A ^ 3 + 27 * c.B ^ 2) c.N := Nat.dvd_gcd h0 hrN
    rw [hdisc] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  have h16 : (16 : ZMod r) ≠ 0 := by
    have : (16 : ZMod r) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  have hΔ : shortDisc (c.A : ZMod r) (c.B : ZMod r) ≠ 0 := by
    unfold shortDisc
    push_cast at hd
    exact mul_ne_zero (neg_ne_zero.mpr h16) hd
  refine ⟨hΔ, h2, ?_⟩
  have heq : (shortW (c.A : ZMod r) (c.B : ZMod r)).toAffine.Equation c.x c.y := by
    rw [shortW_equation_iff]
    have := cast_eq_of_mod_eq (r := r) hrN hcurve
    push_cast at this
    linear_combination this
  have hΔ' : (shortW (c.A : ZMod r) (c.B : ZMod r)).toAffine.Δ ≠ 0 := by
    change (shortW (c.A : ZMod r) (c.B : ZMod r)).Δ ≠ 0
    rw [shortW_Δ]
    exact hΔ
  exact ⟨_, (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp heq, rfl⟩

/-- **Order core (`ecpp_order_core`).** Under the curve and point guards, for every prime
`r ∣ N`, the group `E(𝔽_r)` contains a point of exact order `q` (for prime `q`), hence
`q ≤ #E(𝔽_r)`. -/
theorem ecpp_order_core {c : ECPPCert} (hc : curveGuards c = true) (hp : pointGuards c = true)
    (hq : c.q.Prime) {r : ℕ} [Fact r.Prime] (hrN : r ∣ c.N) :
    shortDisc (c.A : ZMod r) (c.B : ZMod r) ≠ 0 ∧ (2 : ZMod r) ≠ 0 ∧
      c.q ≤ pointCount (c.A : ZMod r) (c.B : ZMod r) := by
  obtain ⟨hΔ, h2, R, hR⟩ := curveGuards_reduce hc hrN
  refine ⟨hΔ, h2, ?_⟩
  have hN : 0 < c.N := by
    simp only [curveGuards, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  unfold pointGuards at hp
  split at hp
  · rename_i Q hQ
    simp only [decide_eq_true_eq] at hp
    have hkR := ecSmul_rel hrN hN hR c.k hQ
    have hqR := ecSmul_rel hrN hN hkR c.q hp
    simp only [PtRel] at hqR
    obtain ⟨hnQ, hkR'⟩ := hkR
    have hne : c.k • R ≠ 0 := by
      rw [hkR']
      exact WeierstrassCurve.Affine.Point.some_ne_zero _
    have : Fact c.q.Prime := ⟨hq⟩
    have hord : addOrderOf (c.k • R) = c.q := addOrderOf_eq_prime hqR hne
    have hdvd : c.q ∣ Nat.card (shortW (c.A : ZMod r) (c.B : ZMod r)).toAffine.Point := by
      rw [← hord]
      exact addOrderOf_dvd_natCard _
    rw [natCard_point_eq_pointCount _ _ hΔ] at hdvd
    exact Nat.le_of_dvd (by unfold pointCount; omega) hdvd
  · simp at hp

/-- **Goldwasser–Kilian soundness, unconditional form (`ecpp_step_sound`).** If an ECPP step
passes `verifyECPPStep` and `q` is prime, then `N` is prime. The proof reduces `k · P` modulo the
least prime factor `r` of a composite `N` (so `r² ≤ N`), obtains a point of order `q` in `E(𝔽_r)`,
and contradicts `q ≤ #E(𝔽_r) ≤ 2r + 1 < q`. -/
theorem ecpp_step_sound {c : ECPPCert} (hv : verifyECPPStep c = true) (hq : c.q.Prime) :
    c.N.Prime := by
  simp only [verifyECPPStep, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hc, _⟩, hsize⟩, hp⟩ := hv
  have hN1 : 1 < c.N := by
    simp only [curveGuards, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  by_contra hNp
  set r := c.N.minFac with hr
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hrp⟩
  have hrN : r ∣ c.N := Nat.minFac_dvd c.N
  have hr2 : r ^ 2 ≤ c.N := Nat.minFac_sq_le_self (by omega) hNp
  obtain ⟨_, h2, hle⟩ := ecpp_order_core hc hp hq hrN
  have hcount := pointCount_le h2 (c.A : ZMod r) (c.B : ZMod r)
  rw [ZMod.card] at hcount
  have hqle : c.q ≤ 2 * r + 1 := le_trans hle hcount
  have hq2 := hq.two_le
  have : (2 * r) ^ 2 < (c.q - 1) ^ 2 := by nlinarith
  have : 2 * r < c.q - 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
  omega

/-- The Hasse bound for nonsingular short Weierstrass curves over prime fields, as an explicit
hypothesis: `#E(𝔽_r) ≤ (√r + 1)²`. It is proved in the external developments credited in the
module docstring and is not assumed anywhere else in this module. -/
def HasseBoundHyp : Prop :=
  ∀ (r : ℕ) [Fact r.Prime] (A B : ZMod r), shortDisc A B ≠ 0 →
    (pointCount A B : ℝ) ≤ (Real.sqrt r + 1) ^ 2

/-- **Goldwasser–Kilian soundness, Hasse form (`ecpp_step_sound_of_hasse`).** Assuming the Hasse
bound, the curve and point guards with a prime `q > (N^{1/4} + 1)²` certify that `N` is prime. -/
theorem ecpp_step_sound_of_hasse (H : HasseBoundHyp) {c : ECPPCert} (hc : curveGuards c = true)
    (hp : pointGuards c = true) (hq : c.q.Prime)
    (hsize : (Real.sqrt (Real.sqrt c.N) + 1) ^ 2 < c.q) : c.N.Prime := by
  have hN1 : 1 < c.N := by
    simp only [curveGuards, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  by_contra hNp
  set r := c.N.minFac with hr
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hrp⟩
  have hrN : r ∣ c.N := Nat.minFac_dvd c.N
  have hr2 : r ^ 2 ≤ c.N := Nat.minFac_sq_le_self (by omega) hNp
  obtain ⟨hΔ, _, hle⟩ := ecpp_order_core hc hp hq hrN
  have hH := H r (c.A : ZMod r) (c.B : ZMod r) hΔ
  have hsqrt : Real.sqrt r ≤ Real.sqrt (Real.sqrt c.N) := by
    apply Real.sqrt_le_sqrt
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hr2
  have hmono : (Real.sqrt r + 1) ^ 2 ≤ (Real.sqrt (Real.sqrt c.N) + 1) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt r + 1 := by positivity
    nlinarith
  have hle' : (c.q : ℝ) ≤ pointCount (c.A : ZMod r) (c.B : ZMod r) := by exact_mod_cast hle
  linarith

/-! ## Section 4: Certificate Downruns -/

/-- Trial-division primality check used for the final, small link of a downrun. -/
def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || decide (n % d ≠ 0))

/-- Soundness of trial division. -/
theorem trialPrime_sound {n : ℕ} (h : trialPrime n = true) : n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hm hdvd => ?_⟩
  rcases hall m hm with h | h
  · rcases m with _ | _ | m
    · rw [zero_dvd_iff] at hdvd
      omega
    · rfl
    · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h

/-- Verifier for an ECPP downrun `N = N₀ → N₁ → ⋯ → N_k`: each step certifies its modulus from the
next one, and the final modulus is checked by trial division. -/
def verifyChain : List ECPPCert → ℕ → Bool
  | [], n => trialPrime n
  | c :: cs, n => decide (c.N = n) && verifyECPPStep c && verifyChain cs c.q

/-- **Downrun soundness (`verifyChain_sound`).** Every accepted downrun certifies its starting
modulus prime. -/
theorem verifyChain_sound : ∀ (cs : List ECPPCert) (n : ℕ), verifyChain cs n = true → n.Prime
  | [], n, h => trialPrime_sound h
  | c :: cs, n, h => by
    simp only [verifyChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hN, hv⟩, hrest⟩ := h
    subst hN
    exact ecpp_step_sound hv (verifyChain_sound cs c.q hrest)

/-- The concrete downrun `2003 → 251 → 47 → 17`: `y² = x³ + x + 1` with `P = (0, 1)`, `k = 8` over
`ℤ/2003`; `y² = x³ + x + 1` with `P = (0, 1)`, `k = 6` over `ℤ/251`; and `y² = x³ + x + 7` with
`P = (0, 17)`, `k = 3` over `ℤ/47`. -/
def chain2003 : List ECPPCert :=
  [⟨2003, 1, 1, 0, 1, 8, 251⟩, ⟨251, 1, 1, 0, 1, 6, 47⟩, ⟨47, 1, 7, 0, 17, 3, 17⟩]

/-- **Kernel-checked ECPP downrun (`chain2003_verified`).** The chain `2003 → 251 → 47 → 17` is
accepted by `verifyChain`. -/
theorem chain2003_verified : verifyChain chain2003 2003 = true := by
  decide +kernel

/-- `2003` is prime, certified by the elliptic-curve downrun `chain2003`. -/
theorem prime_2003_via_ecpp : Nat.Prime 2003 :=
  verifyChain_sound chain2003 2003 chain2003_verified

/-- **Carmichael rejection (`carmichael_561_no_ecpp_chain`).** No downrun whatsoever is accepted for
the Carmichael number `561 = 3 · 11 · 17`. -/
theorem carmichael_561_no_ecpp_chain (cs : List ECPPCert) : verifyChain cs 561 = false := by
  cases h : verifyChain cs 561 with
  | false => rfl
  | true =>
    exact absurd (verifyChain_sound cs 561 h) (by norm_num)

/-- **Concrete abort at `561` (`carmichael_561_checked_abort`).** On `y² = x³ + x + 1` over `ℤ/561`
with `P = (0, 1)`, the checked computation of `4 · P` aborts: a denominator shares a factor with
`561`. -/
theorem carmichael_561_checked_abort : ecSmul 561 1 4 (some (0, 1)) = none := by
  decide +kernel

/-! ## Section 5: The Mandatory `N = 85` Projective Sharpness Witness -/

/-- Projective doubling on `Y² Z = X³ + A X Z² + B Z³` modulo `N` (homogeneous formulas). -/
def projDbl (N A : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let X := P.1
  let Y := P.2.1
  let Z := P.2.2
  let w := (A * Z * Z + 3 * X * X) % N
  let s := Y * Z % N
  let b := X * Y * s % N
  let h := subMod N (w * w) (8 * b)
  (2 * h * s % N, subMod N (w * subMod N (4 * b) h) (8 * Y * Y * s * s), 8 * s * s * s % N)

/-- Projective addition of distinct, non-opposite points modulo `N` (homogeneous formulas). -/
def projAdd (N : ℕ) (P Q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let X₁ := P.1
  let Y₁ := P.2.1
  let Z₁ := P.2.2
  let X₂ := Q.1
  let Y₂ := Q.2.1
  let Z₂ := Q.2.2
  let u := subMod N (Y₂ * Z₁) (Y₁ * Z₂)
  let v := subMod N (X₂ * Z₁) (X₁ * Z₂)
  let a := subMod N (subMod N (u * u * Z₁ * Z₂) (v * v * v)) (2 * v * v * X₁ * Z₂)
  (v * a % N, subMod N (u * subMod N (v * v * X₁ * Z₂) a) (v * v * v * Y₁ * Z₂),
    v * v * v * Z₁ * Z₂ % N)

/-- Naive projective scalar multiplication by repeated addition (doubling for `2 · P`). -/
def projSmul (N A : ℕ) (P : ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 0)
  | 1 => P
  | 2 => projDbl N A P
  | k + 3 => projAdd N (projSmul N A P (k + 2)) P

/-- `(√√85 + 1)² < 17`: the classical Hasse-form size condition holds for `q = 17`, `N = 85`. -/
theorem hasse_threshold_85 : (Real.sqrt (Real.sqrt 85) + 1) ^ 2 < 17 := by
  have h1 : Real.sqrt 85 < 9.25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : Real.sqrt (Real.sqrt 85) < 3.05 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have h3 : 0 ≤ Real.sqrt (Real.sqrt 85) := Real.sqrt_nonneg _
  nlinarith

/-- **Mandatory `N = 85` sharpness witness (`projective_guard_sharpness_85`).** For the composite
`N = 85 = 5 · 17`, the curve `y² = x³ + x + 3` (with `gcd(85, 6) = 1` and
`gcd(4 + 27 · 9, 85) = 1`), the point `P = (6 : 15 : 1)`, `k = 4`, and the prime `q = 17` (which
satisfies the Hasse-form size condition), the naive projective test passes: `Z(k · P) = 30 ≢ 0`,
and `q · (k · P)` has `Z ≡ 0 (mod 85)`. Nevertheless `85` is composite, because
`gcd(Z(k · P), 85) = 5`. The checked affine verifier rejects the same data. -/
theorem projective_guard_sharpness_85 :
    ¬ Nat.Prime 85 ∧ Nat.gcd 85 6 = 1 ∧ Nat.gcd (4 * 1 ^ 3 + 27 * 3 ^ 2) 85 = 1 ∧
      15 * 15 % 85 = (6 ^ 3 + 1 * 6 + 3) % 85 ∧ Nat.Prime 17 ∧
      (Real.sqrt (Real.sqrt 85) + 1) ^ 2 < 17 ∧
      projSmul 85 1 (6, 15, 1) 4 = (75, 10, 30) ∧
      (projSmul 85 1 (6, 15, 1) 4).2.2 % 85 ≠ 0 ∧
      (projSmul 85 1 (projSmul 85 1 (6, 15, 1) 4) 17).2.2 % 85 = 0 ∧
      Nat.gcd (projSmul 85 1 (6, 15, 1) 4).2.2 85 = 5 ∧
      pointGuards ⟨85, 1, 3, 6, 15, 4, 17⟩ = false := by
  refine ⟨by norm_num, by decide, by decide, by decide, by norm_num, hasse_threshold_85, ?_⟩
  decide

/-- **Choice-free `N = 85` witness (`projective_guard_witness_85_decide`).** The residue-level part
of `projective_guard_sharpness_85`, checked by `decide` without `Classical.choice`: `85 = 5 · 17`,
the curve and point guards, `q = 17` passes trial division, the naive projective test passes
(`Z(k · P) = 30 ≢ 0`, `Z(q · (k · P)) ≡ 0 (mod 85)`), `gcd(Z(k · P), 85) = 5`, and the checked
affine verifier rejects the data. -/
theorem projective_guard_witness_85_decide :
    85 = 5 * 17 ∧ Nat.gcd 85 6 = 1 ∧ Nat.gcd (4 * 1 ^ 3 + 27 * 3 ^ 2) 85 = 1 ∧
      15 * 15 % 85 = (6 ^ 3 + 1 * 6 + 3) % 85 ∧ trialPrime 17 = true ∧
      projSmul 85 1 (6, 15, 1) 4 = (75, 10, 30) ∧
      (projSmul 85 1 (6, 15, 1) 4).2.2 % 85 ≠ 0 ∧
      (projSmul 85 1 (projSmul 85 1 (6, 15, 1) 4) 17).2.2 % 85 = 0 ∧
      Nat.gcd (projSmul 85 1 (6, 15, 1) 4).2.2 85 = 5 ∧
      pointGuards ⟨85, 1, 3, 6, 15, 4, 17⟩ = false := by
  decide +kernel

/-! ## Section 6: Master Theorem -/

/-- **ECPP Core Master Theorem (`ecpp_goldwasser_kilian_master`).** Bundles the unconditional and
Hasse-form Goldwasser–Kilian soundness theorems, downrun soundness, the kernel-checked `2003`
chain, the Carmichael `561` rejection, and the `N = 85` guard-sharpness witness. -/
theorem ecpp_goldwasser_kilian_master :
    (∀ c : ECPPCert, verifyECPPStep c = true → c.q.Prime → c.N.Prime) ∧
    (HasseBoundHyp → ∀ c : ECPPCert, curveGuards c = true → pointGuards c = true →
      c.q.Prime → (Real.sqrt (Real.sqrt c.N) + 1) ^ 2 < c.q → c.N.Prime) ∧
    (∀ (cs : List ECPPCert) (n : ℕ), verifyChain cs n = true → n.Prime) ∧
    verifyChain chain2003 2003 = true ∧
    (∀ cs : List ECPPCert, verifyChain cs 561 = false) ∧
    (¬ Nat.Prime 85 ∧ (projSmul 85 1 (6, 15, 1) 4).2.2 % 85 ≠ 0 ∧
      (projSmul 85 1 (projSmul 85 1 (6, 15, 1) 4) 17).2.2 % 85 = 0 ∧
      Nat.gcd (projSmul 85 1 (6, 15, 1) 4).2.2 85 = 5 ∧
      pointGuards ⟨85, 1, 3, 6, 15, 4, 17⟩ = false) := by
  have h85 := projective_guard_sharpness_85
  exact ⟨fun c hv hq => ecpp_step_sound hv hq,
    fun H c hc hp hq hs => ecpp_step_sound_of_hasse H hc hp hq hs,
    verifyChain_sound, chain2003_verified, carmichael_561_no_ecpp_chain,
    ⟨h85.1, h85.2.2.2.2.2.2.2.1, h85.2.2.2.2.2.2.2.2.1, h85.2.2.2.2.2.2.2.2.2.1,
      h85.2.2.2.2.2.2.2.2.2.2⟩⟩

end PNP.ECPP
