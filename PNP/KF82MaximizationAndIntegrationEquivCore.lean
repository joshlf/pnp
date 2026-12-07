/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KF82DyadicRealAndPolyFnCore

/-!
# Ko–Friedman (1982): Exact Maximization, Integration Equivalences, and Bisection Root-Finding

This module proves the three central theorems of Ker-I Ko and Harvey Friedman,
*"Computational complexity of real functions"*, *Theoretical Computer Science*
**20**(3):323–352, 1982 (`doi:10.1016/s0304-3975(82)80003-0`), purely over the `ℤ`/`ℚ` dyadic
representation and clocked `WordProg` complexity classes of `KF82DyadicRealAndPolyFnCore`:

1. **Flagship Theorem 1 (`kf82_p_eq_np_iff_poly_maximization`):**
   `P = NP` holds if and only if every polynomial-time computable real function
   `f : [0, 1] → [0, 1]` admits a polynomial-time parametric interval maximum function
   `g(a, b) = sup_{x ∈ [a, b]} f(x)` (`PolyTimeIntervalMax f`), with corollary
   `kf82_p_eq_np_implies_poly_global_max` (`P = NP → ∀ f, PolyTimeGlobalMax f`).
2. **Flagship Theorem 2 (`kf82_fp_eq_sharpp_iff_poly_integration`):**
   `FP = #P` holds if and only if every `f : PolyTimeRealFn` admits a polynomial-time indefinite
   Riemann integral `F(t) = ∫_0^t f(x) dx` (`PolyTimeIndefIntegral f`, equivalently
   `PolyTimeIntervalIntegral f`), with corollary `kf82_fp_eq_sharpp_implies_poly_def_integral`
   (`FP = #P → ∀ f, PolyTimeDefIntegral f`).
3. **Bonus Theorem 3 (`kf82_bisection_root_in_p`):**
   Unconditionally (with no `P = NP` assumption), any sign-changing `SignedPolyTimeRealFn` with
   `f(0) ≤ 0 ≤ f(1)` admits polynomial-time approximate root-finding
   (`kf82_bisection_approx_root_in_p`), exact-sign dyadic bisection
   (`kf82_exact_sign_bisection_in_p`), and under a polynomial inverse modulus of continuity
   (`HasPolyInverseModulus f`) an unconditional polynomial-time computable root `r : DyadicReal`
   (`PolyTimeReal r ∧ IsRoot f r`).
-/

set_option autoImplicit false

namespace PNP.KF82MaximizationAndIntegrationEquivCore

open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.CuttingPlanesWordArith hiding core_fst_of core_snd_of core_tailW_of core_isNil_of
  core_consBit_of
open PNP.ImpagliazzoFiveWorldsCore hiding Word InP InNP
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)
open PNP.KF82DyadicRealAndPolyFnCore

/-- Local alias for `KF82DyadicRealAndPolyFnCore.Dyadic` (disambiguating `_root_.Dyadic`). -/
abbrev KFDyadic := PNP.KF82DyadicRealAndPolyFnCore.Dyadic

/-- Zero dyadic rational `0 / 2^0`. -/
abbrev kfZero : KFDyadic := PNP.KF82DyadicRealAndPolyFnCore.Dyadic.zero

/-- Unit dyadic rational `1 / 2^0`. -/
abbrev kfOne : KFDyadic := PNP.KF82DyadicRealAndPolyFnCore.Dyadic.one

/-- Nonnegative dyadic rational `j / 2^m`. -/
abbrev kfOfNatPow2 (j m : Nat) : KFDyadic :=
  PNP.KF82DyadicRealAndPolyFnCore.Dyadic.ofNatPow2 j m

/-! ## Shared Rational and List-Arithmetic Helpers -/

/-- If `x ≤ y + 2^{-n}` for every `n : Nat`, then `x ≤ y` in `ℚ`. -/
theorem rat_le_of_le_add_inv_pow2 {x y : ℚ}
    (h : ∀ n : Nat, x ≤ y + (1 : ℚ) / (2 : ℚ) ^ n) : x ≤ y := by
  by_contra hlt
  have hlt' : y < x := lt_of_not_ge hlt
  set δ := x - y
  have hδ : 0 < δ := sub_pos.mpr hlt'
  have hnum : 0 < δ.num := Rat.num_pos.mpr hδ
  have hden_pos : 0 < δ.den := δ.pos
  have hden_qpos : (0 : ℚ) < (δ.den : ℚ) := by exact_mod_cast hden_pos
  have hδ_ge : (1 : ℚ) / (δ.den : ℚ) ≤ δ := by
    have h1 : (1 : ℚ) ≤ (δ.num : ℚ) := by exact_mod_cast hnum
    have hq : δ = (δ.num : ℚ) / (δ.den : ℚ) := (Rat.num_div_den δ).symm
    conv_rhs => rw [hq]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hden_qpos)
  have hpow : δ.den < 2 ^ δ.den := Nat.lt_two_pow_self
  have hpow_q : (δ.den : ℚ) < (2 : ℚ) ^ δ.den := by exact_mod_cast hpow
  have hinv : (1 : ℚ) / (2 : ℚ) ^ δ.den < (1 : ℚ) / (δ.den : ℚ) :=
    one_div_lt_one_div_of_lt hden_qpos hpow_q
  have hspec := h δ.den
  linarith

/-- Triangle inequality for the absolute value of a rational list sum. -/
theorem list_abs_sum_le {α : Type} (l : List α) (g : α → ℚ) :
    |(l.map g).sum| ≤ (l.map fun a => |g a|).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have htri := abs_add_le (g a) (t.map g).sum
      linarith

/-- Uniform upper bound on a rational list sum when every term satisfies `g a ≤ B`. -/
theorem list_sum_le_length_mul {α : Type} (l : List α) (g : α → ℚ) (B : ℚ)
    (hB : ∀ a ∈ l, g a ≤ B) :
    (l.map g).sum ≤ (l.length : ℚ) * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha := hB a (by simp)
      have ht := ih fun b hb => hB b (by simp [hb])
      linarith

/-- Uniform absolute-value bound on a rational list sum. -/
theorem list_abs_sum_le_length_mul {α : Type} (l : List α) (g : α → ℚ) (B : ℚ)
    (hB : ∀ a ∈ l, |g a| ≤ B) :
    |(l.map g).sum| ≤ (l.length : ℚ) * B :=
  le_trans (list_abs_sum_le l g) (list_sum_le_length_mul l (fun a => |g a|) B hB)

/-- Block-grouping identity for rational sums over `List.range (M * R)`. -/
theorem list_range_mul_sum_rat (M R : Nat) (g : Nat → ℚ) :
    ((List.range (M * R)).map g).sum =
      ((List.range M).map fun j => ((List.range R).map fun i => g (j * R + i)).sum).sum := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, ih,
        List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.map_map]
      rfl

/-- List-sum linearity with respect to subtraction. -/
theorem list_sum_sub_rat {α : Type} (l : List α) (g₁ g₂ : α → ℚ) :
    (l.map g₁).sum - (l.map g₂).sum = (l.map fun a => g₁ a - g₂ a).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- List-sum identity for a constant function. -/
theorem list_sum_const_rat {α : Type} (l : List α) (c : ℚ) :
    (l.map fun _ => c).sum = (l.length : ℚ) * c := by
  induction l with
  | nil => simp
  | cons _ t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]; ring

/-- Helper: `1 / 2^(min a b) ≤ 1 / 2^a + 1 / 2^b`. -/
theorem inv_pow2_min_le_add (a b : Nat) :
    (1 : ℚ) / (2 : ℚ) ^ (min a b) ≤ (1 : ℚ) / (2 : ℚ) ^ a + (1 : ℚ) / (2 : ℚ) ^ b := by
  have ha : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ a := div_pos zero_lt_one (two_pow_rat_pos a)
  have hb : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ b := div_pos zero_lt_one (two_pow_rat_pos b)
  rcases le_total a b with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Helper: `2^a` monotonicity for `1 / 2^b ≤ 1 / 2^a` when `a ≤ b`. -/
theorem inv_pow2_le_of_le {a b : Nat} (h : a ≤ b) :
    (1 : ℚ) / (2 : ℚ) ^ b ≤ (1 : ℚ) / (2 : ℚ) ^ a :=
  one_div_le_one_div_of_le (two_pow_rat_pos a)
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) h)

/-- Helper: `decodeNatB w.tail = decodeNatB w / 2`. -/
theorem decodeNatB_tail (w : Word) : decodeNatB w.tail = decodeNatB w / 2 := by
  cases w with
  | nil => simp [decodeNatB]
  | cons b bs =>
      cases b
      · simp [decodeNatB]
      · simp [decodeNatB]; omega

/-- Helper: `trimZerosW (w.tail) = encodeNatB (decodeNatB w / 2)`. -/
theorem trimZerosW_tail_eq_encodeNatB (w : Word) :
    trimZerosW w.tail = encodeNatB (decodeNatB w / 2) := by
  rw [trimZerosW_eq_encodeNatB, decodeNatB_tail]

/-- Helper: `(encodeNatB n).length ≤ k` whenever `n < 2^k`. -/
theorem encodeNatB_length_le_of_lt_pow2 {n k : Nat} (h : n < 2 ^ k) :
    (encodeNatB n).length ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [encodeNatB]
  · have hbd := encodeNatB_length_bounds hpos
    have hlt : 2 ^ ((encodeNatB n).length - 1) < 2 ^ k := lt_of_le_of_lt hbd.2.1 h
    have hlt' : (encodeNatB n).length - 1 < k :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega

/-- Helper: `0 < floorDyadicScaled d s ↔ (1 : ℚ) / (2 : ℚ) ^ s ≤ d.toRat`. -/
theorem floorDyadicScaled_pos_iff (d : KFDyadic) (s : Nat) :
    0 < floorDyadicScaled d s ↔ (1 : ℚ) / (2 : ℚ) ^ s ≤ d.toRat := by
  constructor
  · intro hpos
    have hd_nonneg : 0 ≤ d.toRat := by
      by_contra hneg
      have hneg' : d.toRat < 0 := lt_of_not_ge hneg
      have hnum : d.num < 0 := by
        simp only [PNP.KF82DyadicRealAndPolyFnCore.Dyadic.toRat] at hneg'
        have hp := two_pow_rat_pos d.prec
        have h1 : (d.num : ℚ) < 0 := by
          by_contra hge
          exact not_lt.mpr (div_nonneg (le_of_not_gt hge) (le_of_lt hp)) hneg'
        exact_mod_cast h1
      have hzero : floorDyadicScaled d s = 0 := by
        have hnot : ¬ (0 < d.num) := by omega
        simp [floorDyadicScaled, hnot]
      omega
    have hlo := (floorDyadicScaled_spec hd_nonneg s).1
    have h1 : (1 : ℚ) / (2 : ℚ) ^ s ≤ (floorDyadicScaled d s : ℚ) / (2 : ℚ) ^ s :=
      div_le_div_of_nonneg_right (by exact_mod_cast hpos) (le_of_lt (two_pow_rat_pos s))
    exact le_trans h1 hlo
  · intro hle
    have hd_nonneg : 0 ≤ d.toRat := le_trans (div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos s))) hle
    have hhi := (floorDyadicScaled_spec hd_nonneg s).2
    have hlt : (1 : ℚ) / (2 : ℚ) ^ s < ((floorDyadicScaled d s + 1 : Nat) : ℚ) / (2 : ℚ) ^ s :=
      lt_of_le_of_lt hle hhi
    rw [div_lt_div_iff_of_pos_right (two_pow_rat_pos s)] at hlt
    have : 1 < floorDyadicScaled d s + 1 := by exact_mod_cast hlt
    omega

/-- Helper: `(encodeNatB n).isEmpty = false ↔ 0 < n`. -/
theorem encodeNatB_isEmpty_eq_false_iff (n : Nat) :
    (encodeNatB n).isEmpty = false ↔ 0 < n := by
  constructor
  · intro h
    by_contra h0
    have hn : n = 0 := by omega
    subst hn; simp [encodeNatB] at h
  · intro hpos
    cases heq : encodeNatB n with
    | nil =>
        have hd := decodeNatB_encodeNatB n
        rw [heq] at hd
        simp [decodeNatB] at hd
        omega
    | cons _ _ => rfl

/-- Helper: `floorDyadicScaled d k ≤ 2 ^ k` whenever `d.toRat ≤ 1`. -/
theorem floorDyadicScaled_le_pow2 {d : KFDyadic} (hd0 : 0 ≤ d.toRat) (hd1 : d.toRat ≤ 1) (k : Nat) :
    floorDyadicScaled d k ≤ 2 ^ k := by
  have hlo := (floorDyadicScaled_spec hd0 k).1
  have hle : (floorDyadicScaled d k : ℚ) / (2 : ℚ) ^ k ≤ 1 := le_trans hlo hd1
  rw [div_le_one (two_pow_rat_pos k)] at hle
  exact_mod_cast hle

/-! ## Section 1: Flagship Theorem 1 — `P = NP ↔` Polynomial-Time Maximization -/

/-- Exact dyadic characterization of `M = sup_{x ∈ [a, b]} f(x)` for `f : PolyTimeRealFn`:
- Upper bound: every dyadic `d ∈ [a, b]` satisfies `f(d, k) ≤ M(n) + 2^{-k} + 2^{-n}`.
- Tightness: at every `(n, k)` there is a dyadic `d ∈ [a, b]` with `M(n) ≤ f(d, k) + 2^{-n} + 2^{-k}`. -/
def IsIntervalMax (f : PolyTimeRealFn) (a b : KFDyadic) (M : DyadicReal) : Prop :=
  (∀ (d : KFDyadic) (k n : Nat), a.toRat ≤ d.toRat → d.toRat ≤ b.toRat →
    (f.approxEval d k).toRat ≤ (M.approx n).toRat + (1 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ n) ∧
  (∀ (n k : Nat), ∃ d : KFDyadic, a.toRat ≤ d.toRat ∧ d.toRat ≤ b.toRat ∧
    (M.approx n).toRat ≤ (f.approxEval d k).toRat + (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ k)

/-- Uniqueness of the interval maximum `IsIntervalMax` up to `DyadicReal.Equiv`. -/
theorem isIntervalMax_unique (f : PolyTimeRealFn) (a b : KFDyadic) {M₁ M₂ : DyadicReal}
    (h₁ : IsIntervalMax f a b M₁) (h₂ : IsIntervalMax f a b M₂) :
    M₁.Equiv M₂ := by
  intro k
  refine ⟨k + 2, fun n hn => ?_⟩
  rw [abs_le]
  have hdir : ∀ (X Y : DyadicReal), IsIntervalMax f a b X → IsIntervalMax f a b Y →
      (X.approx n).toRat - (Y.approx n).toRat ≤ (1 : ℚ) / (2 : ℚ) ^ k := by
    intro X Y hX hY
    obtain ⟨d, hdlo, hdhi, htight⟩ := hX.2 n n
    have hub := hY.1 d n n hdlo hdhi
    have h4 : (4 : ℚ) / (2 : ℚ) ^ n ≤ (1 : ℚ) / (2 : ℚ) ^ k := by
      have hp : (1 : ℚ) / (2 : ℚ) ^ n ≤ (1 : ℚ) / (2 : ℚ) ^ (k + 2) := inv_pow2_le_of_le hn
      have h4k : (4 : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (k + 2)) = (1 : ℚ) / (2 : ℚ) ^ k := by
        rw [pow_add]; norm_num; ring
      have h4n : (4 : ℚ) / (2 : ℚ) ^ n = (4 : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ n) := by ring
      linarith
    have hsum : (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ n +
        (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ n = (4 : ℚ) / (2 : ℚ) ^ n := by ring
    linarith
  have h12 := hdir M₁ M₂ h₁ h₂
  have h21 := hdir M₂ M₁ h₂ h₁
  constructor <;> linarith

/-- Parametric polynomial-time interval maximization: a single `PolyWordFn` computes
`sup_{x ∈ [a, b]} f(x)` to accuracy `2^{-n}` on every dyadic subinterval `0 ≤ a ≤ b ≤ 1`. -/
def PolyTimeIntervalMax (f : PolyTimeRealFn) : Prop :=
  ∃ maxW : Word → Word, PolyWordFn maxW ∧
    ∀ (a b : KFDyadic), 0 ≤ a.toRat → a.toRat ≤ b.toRat → b.toRat ≤ 1 →
      ∃ M : DyadicReal, IsIntervalMax f a b M ∧
        ∀ n : Nat, maxW (pairWord (pairWord (encodeDyadic a) (encodeDyadic b))
          (List.replicate n true)) = encodeDyadic (M.approx n)

/-- Global polynomial-time maximization of `f` on `[0, 1]`. -/
def PolyTimeGlobalMax (f : PolyTimeRealFn) : Prop :=
  ∃ M : DyadicReal, IsIntervalMax f kfZero kfOne M ∧ PolyTimeReal M

/-- Parametric interval maximization immediately implies global maximization on `[0, 1]`. -/
theorem polyTimeIntervalMax_implies_globalMax {f : PolyTimeRealFn}
    (h : PolyTimeIntervalMax f) : PolyTimeGlobalMax f := by
  obtain ⟨maxW, hmaxP, hspec⟩ := h
  have h01 : (0 : ℚ) ≤ kfZero.toRat := by simp [kfZero]
  have hle : kfZero.toRat ≤ kfOne.toRat := by simp [kfZero, kfOne]
  have h11 : kfOne.toRat ≤ 1 := by simp [kfOne]
  obtain ⟨M, hM, hMeq⟩ := hspec kfZero kfOne h01 hle h11
  have hmaxC : CorePolyTimeFn maxW := (polyWordFn_iff_corePolyTimeFn _).mp hmaxP
  let gW : Word → Word := fun u =>
    maxW (pairWord (pairWord (encodeDyadic kfZero) (encodeDyadic kfOne)) u)
  have hgC : CorePolyTimeFn gW :=
    core_comp hmaxC (core_pair (core_const _) core_id)
  exact ⟨M, hM, gW, (polyWordFn_iff_corePolyTimeFn _).mpr hgC, hMeq⟩

/-- Maximum scaled grid value of `f` over the `2^(f.modulus (n + 4))` dyadic grid points on `[a, b]`. -/
def gridMaxVal (f : PolyTimeRealFn) (a b : KFDyadic) (n : Nat) : Nat :=
  ((List.range (2 ^ f.modulus (n + 4))).map fun j =>
    floorDyadicScaled (f.approxEval (dyadicGridPt a b (f.modulus (n + 4)) j) (n + 4)) (n + 4)).foldl
      Nat.max 0

private theorem list_foldl_max_spec (l : List Nat) (init : Nat) :
    (init ≤ l.foldl Nat.max init ∧ ∀ x ∈ l, x ≤ l.foldl Nat.max init) ∧
    (l.foldl Nat.max init = init ∨ ∃ x ∈ l, x = l.foldl Nat.max init) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons]
      have ⟨⟨h1, h2⟩, h3⟩ := ih (Nat.max init a)
      refine ⟨⟨le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxt
        · exact le_trans (Nat.le_max_right _ _) h1
        · exact h2 x hxt
      · rcases h3 with heq | ⟨x, hxt, hxeq⟩
        · by_cases h : init ≤ a
          · right; exact ⟨a, by simp, by rw [heq]; simp [h]⟩
          · left; rw [heq]; simp [Nat.max_def, h]
        · right; exact ⟨x, List.mem_cons_of_mem _ hxt, hxeq⟩

/-- Exact characterization of `gridMaxVal`: every grid point value is `≤ gridMaxVal`, and some
grid index `j < 2^(f.modulus (n + 4))` attains `gridMaxVal` exactly. -/
theorem gridMaxVal_spec (f : PolyTimeRealFn) (a b : KFDyadic) (n : Nat) :
    (∀ j < 2 ^ f.modulus (n + 4),
      floorDyadicScaled (f.approxEval (dyadicGridPt a b (f.modulus (n + 4)) j) (n + 4)) (n + 4) ≤
        gridMaxVal f a b n) ∧
    (∃ j < 2 ^ f.modulus (n + 4),
      floorDyadicScaled (f.approxEval (dyadicGridPt a b (f.modulus (n + 4)) j) (n + 4)) (n + 4) =
        gridMaxVal f a b n) := by
  set m := f.modulus (n + 4)
  set g : Nat → Nat := fun j =>
    floorDyadicScaled (f.approxEval (dyadicGridPt a b m j) (n + 4)) (n + 4)
  have ⟨⟨_, hall⟩, hatt⟩ := list_foldl_max_spec ((List.range (2 ^ m)).map g) 0
  refine ⟨fun j hj => hall _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ?_⟩
  rcases hatt with h0 | ⟨v, hv, hveq⟩
  · have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
    have h0le := hall (g 0) (List.mem_map.mpr ⟨0, List.mem_range.mpr hpos, rfl⟩)
    exact ⟨0, hpos, by
      show g 0 = ((List.range (2 ^ m)).map g).foldl Nat.max 0
      omega⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact ⟨j, List.mem_range.mp hj, hveq⟩

/-- Upper bound `gridMaxVal f a b n ≤ 2^(n + 4)`. -/
theorem gridMaxVal_le_pow2 (f : PolyTimeRealFn) (a b : KFDyadic) (n : Nat) :
    gridMaxVal f a b n ≤ 2 ^ (n + 4) := by
  obtain ⟨j, _, hj⟩ := (gridMaxVal_spec f a b n).2
  rw [← hj]
  have hrg := f.inRange (dyadicGridPt a b (f.modulus (n + 4)) j) (n + 4)
  exact floorDyadicScaled_le_pow2 hrg.1 hrg.2 (n + 4)

/-- Nearest left-grid-point approximation on `[a, b]`: for every `d ∈ [a, b]` with `0 ≤ a ≤ b ≤ 1`,
there exists `j < 2^m` with `|d.toRat - (dyadicGridPt a b m j).toRat| ≤ 1 / 2^m`. -/
theorem exists_dyadicGridPt_close {a b d : KFDyadic} (ha0 : 0 ≤ a.toRat) (hab : a.toRat ≤ b.toRat)
    (hb1 : b.toRat ≤ 1) (hda : a.toRat ≤ d.toRat) (hdb : d.toRat ≤ b.toRat) (m : Nat) :
    ∃ j < 2 ^ m, |d.toRat - (dyadicGridPt a b m j).toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ m := by
  by_cases heq : a.toRat = b.toRat
  · refine ⟨0, Nat.pow_pos (by decide : 0 < 2), ?_⟩
    rw [dyadicGridPt_toRat, heq]
    have hd : d.toRat = b.toRat := le_antisymm hdb (heq ▸ hda)
    rw [hd]; simp
  · have hlt : a.toRat < b.toRat := lt_of_le_of_ne hab heq
    have hba_pos : 0 < b.toRat - a.toRat := sub_pos.mpr hlt
    have hba_le : b.toRat - a.toRat ≤ 1 := by linarith
    set q : ℚ := (d.toRat - a.toRat) * (2 : ℚ) ^ m / (b.toRat - a.toRat)
    have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (sub_nonneg.mpr hda) (le_of_lt (two_pow_rat_pos m)))
      (le_of_lt hba_pos)
    by_cases htop : d.toRat = b.toRat
    · refine ⟨2 ^ m - 1, Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide), ?_⟩
      rw [dyadicGridPt_toRat, htop]
      have h1 : (1 : Nat) ≤ 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
      have hcast : ((2 ^ m - 1 : Nat) : ℚ) = (2 : ℚ) ^ m - 1 := by
        rw [Nat.cast_sub h1]; push_cast; rfl
      rw [hcast]
      have hdiff : b.toRat - (a.toRat + ((2 : ℚ) ^ m - 1) / (2 : ℚ) ^ m * (b.toRat - a.toRat)) =
          (b.toRat - a.toRat) / (2 : ℚ) ^ m := by
        have hnz := two_pow_rat_ne_zero m
        field_simp [hnz]; ring
      rw [hdiff, abs_of_nonneg (div_nonneg (le_of_lt hba_pos) (le_of_lt (two_pow_rat_pos m)))]
      exact div_le_div_of_nonneg_right hba_le (le_of_lt (two_pow_rat_pos m))
    · have hqlt : q < (2 : ℚ) ^ m := by
        rw [div_lt_iff₀ hba_pos]
        have : d.toRat - a.toRat < b.toRat - a.toRat := sub_lt_sub_right (lt_of_le_of_ne hdb htop) a.toRat
        nlinarith [two_pow_rat_pos m]
      set j : Nat := q.num.toNat / q.den
      have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
      have hnum_eq : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg hnum0
      have hq_eq : q = (q.num.toNat : ℚ) / (q.den : ℚ) := by
        have h := (Rat.num_div_den q).symm
        have hc : (q.num : ℚ) = (q.num.toNat : ℚ) := by exact_mod_cast hnum_eq.symm
        rwa [hc] at h
      have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
      have hj_lo : (j : ℚ) ≤ q := by
        rw [hq_eq, le_div_iff₀ hden_pos]
        have : j * q.den ≤ q.num.toNat := Nat.div_mul_le_self _ _
        exact_mod_cast this
      have hj_hi : q < (j : ℚ) + 1 := by
        rw [hq_eq, div_lt_iff₀ hden_pos]
        have : q.num.toNat < (j + 1) * q.den := by
          have := Nat.lt_div_mul_add (a := q.num.toNat) (b := q.den) q.pos
          dsimp only [j]; linarith
        have hq' : (q.num.toNat : ℚ) < ((j + 1 : Nat) : ℚ) * (q.den : ℚ) := by exact_mod_cast this
        push_cast at hq'; exact hq'
      have hj_lt : j < 2 ^ m := by
        have : (j : ℚ) < (2 : ℚ) ^ m := lt_of_le_of_lt hj_lo hqlt
        exact_mod_cast this
      refine ⟨j, hj_lt, ?_⟩
      rw [dyadicGridPt_toRat]
      have hdiff : d.toRat - (a.toRat + (j : ℚ) / (2 : ℚ) ^ m * (b.toRat - a.toRat)) =
          (q - (j : ℚ)) * ((b.toRat - a.toRat) / (2 : ℚ) ^ m) := by
        have hnz := two_pow_rat_ne_zero m
        have hba_nz := ne_of_gt hba_pos
        dsimp only [q]
        field_simp [hnz, hba_nz]
        ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hj_lo)
        (div_nonneg (le_of_lt hba_pos) (le_of_lt (two_pow_rat_pos m))))]
      have h1 : q - (j : ℚ) ≤ 1 := by linarith
      have h2 : (b.toRat - a.toRat) / (2 : ℚ) ^ m ≤ (1 : ℚ) / (2 : ℚ) ^ m :=
        div_le_div_of_nonneg_right hba_le (le_of_lt (two_pow_rat_pos m))
      have h3 : 0 ≤ (b.toRat - a.toRat) / (2 : ℚ) ^ m :=
        div_nonneg (le_of_lt hba_pos) (le_of_lt (two_pow_rat_pos m))
      nlinarith

/-- Helper: key upper bound comparing any `f.approxEval d k` (`d ∈ [a, b]`) to `gridMaxVal f a b n`. -/
theorem gridMaxVal_upper_bound (f : PolyTimeRealFn) {a b : KFDyadic}
    (ha0 : 0 ≤ a.toRat) (hab : a.toRat ≤ b.toRat) (hb1 : b.toRat ≤ 1)
    {d : KFDyadic} (hda : a.toRat ≤ d.toRat) (hdb : d.toRat ≤ b.toRat) (k n : Nat) :
    (f.approxEval d k).toRat ≤
      (kfOfNatPow2 (gridMaxVal f a b n) (n + 4)).toRat +
        (1 : ℚ) / (2 : ℚ) ^ k + (4 : ℚ) / (2 : ℚ) ^ (n + 4) := by
  set m := f.modulus (n + 4)
  obtain ⟨j, hj, hdist⟩ := exists_dyadicGridPt_close ha0 hab hb1 hda hdb m
  set pt := dyadicGridPt a b m j
  have hd0 : 0 ≤ d.toRat := le_trans ha0 hda
  have hd1 : d.toRat ≤ 1 := le_trans hdb hb1
  have hpt_icc := dyadicGridPt_mem_Icc hab (le_of_lt hj)
  have hpt0 : 0 ≤ pt.toRat := le_trans ha0 hpt_icc.1
  have hpt1 : pt.toRat ≤ 1 := le_trans hpt_icc.2 hb1
  have huc := f.uniformCont d pt (n + 4) (n + 4) hd0 hd1 hpt0 hpt1 hdist
  have hsc := f.selfConsistent d k (n + 4) hd0 hd1
  have hmin := inv_pow2_min_le_add k (n + 4)
  have hfl := (floorDyadicScaled_spec (f.inRange pt (n + 4)).1 (n + 4)).2
  have hgle := (gridMaxVal_spec f a b n).1 j hj
  have hgle_q : ((floorDyadicScaled (f.approxEval pt (n + 4)) (n + 4) + 1 : Nat) : ℚ) /
      (2 : ℚ) ^ (n + 4) ≤ ((gridMaxVal f a b n : ℚ) + 1) / (2 : ℚ) ^ (n + 4) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (two_pow_rat_pos _))
    push_cast; exact_mod_cast Nat.add_le_add_right hgle 1
  have huc' := (abs_le.mp huc).2
  have hsc' := (abs_le.mp hsc).2
  simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
  have hsplit : ((gridMaxVal f a b n : ℚ) + 1) / (2 : ℚ) ^ (n + 4) =
      (gridMaxVal f a b n : ℚ) / (2 : ℚ) ^ (n + 4) + (1 : ℚ) / (2 : ℚ) ^ (n + 4) := by ring
  have h4 : (1 : ℚ) / (2 : ℚ) ^ (n + 4) + (1 : ℚ) / (2 : ℚ) ^ (n + 4) +
      (1 : ℚ) / (2 : ℚ) ^ (n + 4) + (1 : ℚ) / (2 : ℚ) ^ (n + 4) =
      (4 : ℚ) / (2 : ℚ) ^ (n + 4) := by ring
  linarith

/-- Exact `DyadicReal` constructed from `gridMaxVal f a b n / 2^(n + 4)`. -/
def gridMaxReal (f : PolyTimeRealFn) (a b : KFDyadic)
    (ha0 : 0 ≤ a.toRat) (hab : a.toRat ≤ b.toRat) (hb1 : b.toRat ≤ 1) : DyadicReal where
  approx n := kfOfNatPow2 (gridMaxVal f a b n) (n + 4)
  cauchy n₁ n₂ := by
    wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
    · rw [abs_sub_comm, min_comm]; exact this n₂ n₁ (Nat.le_of_not_le hle)
    rw [min_eq_left hle, abs_le]
    have hdir : ∀ (p q : Nat),
        (kfOfNatPow2 (gridMaxVal f a b p) (p + 4)).toRat -
        (kfOfNatPow2 (gridMaxVal f a b q) (q + 4)).toRat ≤
          (1 : ℚ) / (2 : ℚ) ^ (p + 4) + (4 : ℚ) / (2 : ℚ) ^ (q + 4) := by
      intro p q
      obtain ⟨j, hj, hj_eq⟩ := (gridMaxVal_spec f a b p).2
      set pt := dyadicGridPt a b (f.modulus (p + 4)) j
      have hpt_icc := dyadicGridPt_mem_Icc hab (le_of_lt hj)
      have hlo : (kfOfNatPow2 (gridMaxVal f a b p) (p + 4)).toRat ≤
          (f.approxEval pt (p + 4)).toRat := by
        simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2, ← hj_eq]
        exact (floorDyadicScaled_spec (f.inRange pt (p + 4)).1 (p + 4)).1
      have hub := gridMaxVal_upper_bound f ha0 hab hb1 hpt_icc.1 hpt_icc.2 (p + 4) q
      linarith
    have h12 := hdir n₁ n₂
    have h21 := hdir n₂ n₁
    have hp : (1 : ℚ) / (2 : ℚ) ^ (n₂ + 4) ≤ (1 : ℚ) / (2 : ℚ) ^ (n₁ + 4) :=
      inv_pow2_le_of_le (by omega)
    have h5 : (5 : ℚ) / (2 : ℚ) ^ (n₁ + 4) ≤ (1 : ℚ) / (2 : ℚ) ^ n₁ := by
      rw [pow_add]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ n₁ := two_pow_rat_pos n₁
      have h16 : (2 : ℚ) ^ 4 = 16 := by norm_num
      rw [h16]
      have : (5 : ℚ) / ((2 : ℚ) ^ n₁ * 16) = (5 / 16) * ((1 : ℚ) / (2 : ℚ) ^ n₁) := by ring
      rw [this]
      have hpos1 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ n₁ := div_pos zero_lt_one hpos
      linarith
    have h5a : (1 : ℚ) / (2 : ℚ) ^ (n₁ + 4) + (4 : ℚ) / (2 : ℚ) ^ (n₂ + 4) ≤
        (5 : ℚ) / (2 : ℚ) ^ (n₁ + 4) := by
      have : (4 : ℚ) / (2 : ℚ) ^ (n₂ + 4) = 4 * ((1 : ℚ) / (2 : ℚ) ^ (n₂ + 4)) := by ring
      have : (4 : ℚ) / (2 : ℚ) ^ (n₁ + 4) = 4 * ((1 : ℚ) / (2 : ℚ) ^ (n₁ + 4)) := by ring
      have : (5 : ℚ) / (2 : ℚ) ^ (n₁ + 4) =
          (1 : ℚ) / (2 : ℚ) ^ (n₁ + 4) + (4 : ℚ) / (2 : ℚ) ^ (n₁ + 4) := by ring
      linarith
    have h5b : (1 : ℚ) / (2 : ℚ) ^ (n₂ + 4) + (4 : ℚ) / (2 : ℚ) ^ (n₁ + 4) ≤
        (5 : ℚ) / (2 : ℚ) ^ (n₁ + 4) := by
      have : (5 : ℚ) / (2 : ℚ) ^ (n₁ + 4) =
          (1 : ℚ) / (2 : ℚ) ^ (n₁ + 4) + (4 : ℚ) / (2 : ℚ) ^ (n₁ + 4) := by ring
      linarith
    constructor <;> linarith

/-- `gridMaxReal f a b` satisfies `IsIntervalMax f a b`. -/
theorem gridMaxReal_isIntervalMax (f : PolyTimeRealFn) {a b : KFDyadic}
    (ha0 : 0 ≤ a.toRat) (hab : a.toRat ≤ b.toRat) (hb1 : b.toRat ≤ 1) :
    IsIntervalMax f a b (gridMaxReal f a b ha0 hab hb1) := by
  refine ⟨fun d k n hda hdb => ?_, fun n k => ?_⟩
  · have hub := gridMaxVal_upper_bound f ha0 hab hb1 hda hdb k n
    have h4 : (4 : ℚ) / (2 : ℚ) ^ (n + 4) ≤ (1 : ℚ) / (2 : ℚ) ^ n := by
      rw [pow_add]
      have h16 : (2 : ℚ) ^ 4 = 16 := by norm_num
      rw [h16]
      have : (4 : ℚ) / ((2 : ℚ) ^ n * 16) = (1 / 4) * ((1 : ℚ) / (2 : ℚ) ^ n) := by ring
      rw [this]
      have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ n := div_pos zero_lt_one (two_pow_rat_pos n)
      linarith
    show (f.approxEval d k).toRat ≤ (kfOfNatPow2 (gridMaxVal f a b n) (n + 4)).toRat +
      (1 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ n
    linarith
  · obtain ⟨j, hj, hj_eq⟩ := (gridMaxVal_spec f a b n).2
    set pt := dyadicGridPt a b (f.modulus (n + 4)) j
    have hpt_icc := dyadicGridPt_mem_Icc hab (le_of_lt hj)
    refine ⟨pt, hpt_icc.1, hpt_icc.2, ?_⟩
    have hlo : (kfOfNatPow2 (gridMaxVal f a b n) (n + 4)).toRat ≤
        (f.approxEval pt (n + 4)).toRat := by
      simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2, ← hj_eq]
      exact (floorDyadicScaled_spec (f.inRange pt (n + 4)).1 (n + 4)).1
    have hsc := f.selfConsistent pt (n + 4) k (le_trans ha0 hpt_icc.1) (le_trans hpt_icc.2 hb1)
    have hmin := inv_pow2_min_le_add (n + 4) k
    have h4 : (1 : ℚ) / (2 : ℚ) ^ (n + 4) ≤ (1 : ℚ) / (2 : ℚ) ^ n :=
      inv_pow2_le_of_le (by omega)
    have hsc' := (abs_le.mp hsc).2
    simpa [gridMaxReal] using (by linarith :
      (kfOfNatPow2 (gridMaxVal f a b n) (n + 4)).toRat ≤
        (f.approxEval pt k).toRat + (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ k)

/-- NP threshold language for maximization: given `((aW, bW), nW)` and threshold `tW`, decides
whether some `m`-bit grid index `jW` (`m = f.modulus (|nW| + 4)`) achieves scaled evaluation
`≥ decodeNatB tW`. -/
def maxThreshLangOf (f : PolyTimeRealFn) (evalW : Word → Word) : Lang := fun x =>
  let p1 := fstWord x
  let tW := sndWord x
  let ab := fstWord p1
  let nW := sndWord p1
  let aW := fstWord ab
  let bW := sndWord ab
  let kW := true :: true :: true :: true :: nW
  let mW := List.replicate (f.modC * (kW.length + 1) ^ f.modK) true
  (wordsOfLen mW.length).any fun jW =>
    !(ltNatB (floorDyadicScaledW (evalW (pairWord (dyadicGridPtW aW bW mW jW) kW)) kW) tW)

private def maxThreshVerOf (f : PolyTimeRealFn) (evalW : Word → Word) (x w : Word) : Bool :=
  let p1 := fstWord x
  let tW := sndWord x
  let ab := fstWord p1
  let nW := sndWord p1
  let aW := fstWord ab
  let bW := sndWord ab
  let kW := true :: true :: true :: true :: nW
  let mW := List.replicate (f.modC * (kW.length + 1) ^ f.modK) true
  let jW := takeUnary mW w
  !(ltNatB (floorDyadicScaledW (evalW (pairWord (dyadicGridPtW aW bW mW jW) kW)) kW) tW)

private theorem maxThreshVerOf_core (f : PolyTimeRealFn) {evalW : Word → Word}
    (hevalC : CorePolyTimeFn evalW) :
    CorePolyTimeFn (fun p => [maxThreshVerOf f evalW (fstWord p) (sndWord p)]) := by
  have hp1 : CorePolyTimeFn (fun p => fstWord (fstWord p)) := core_fst_of core_fst
  have htW : CorePolyTimeFn (fun p => sndWord (fstWord p)) := core_snd_of core_fst
  have hab : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord p))) := core_fst_of hp1
  have hnW : CorePolyTimeFn (fun p => sndWord (fstWord (fstWord p))) := core_snd_of hp1
  have haW : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord (fstWord p)))) := core_fst_of hab
  have hbW : CorePolyTimeFn (fun p => sndWord (fstWord (fstWord (fstWord p)))) := core_snd_of hab
  have hkW : CorePolyTimeFn (fun p =>
      true :: true :: true :: true :: sndWord (fstWord (fstWord p))) :=
    core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of hnW true) true) true) true
  have hmW : CorePolyTimeFn (fun p =>
      List.replicate (f.modC *
        ((true :: true :: true :: true :: sndWord (fstWord (fstWord p))).length + 1) ^ f.modK)
        true) :=
    core_unaryPolyPlusOne f.modC f.modK hkW
  have hjW : CorePolyTimeFn (fun p =>
      takeUnary (List.replicate (f.modC *
        ((true :: true :: true :: true :: sndWord (fstWord (fstWord p))).length + 1) ^ f.modK)
        true) (sndWord p)) :=
    core_takeUnary hmW core_snd
  have hpt := core_dyadicGridPtW_of haW hbW hmW hjW
  have hev := core_comp hevalC (core_pair hpt hkW)
  have hfl := core_floorDyadicScaledW_of hev hkW
  exact core_notW (core_ltNatB_of hfl htW)

/-- `maxThreshLangOf f evalW` lies in `InNP` whenever `evalW` is a `PolyWordFn`. -/
theorem maxThreshLangOf_in_np (f : PolyTimeRealFn) {evalW : Word → Word}
    (hevalP : PolyWordFn evalW) : InNP (maxThreshLangOf f evalW) := by
  have hevalC : CorePolyTimeFn evalW := (polyWordFn_iff_corePolyTimeFn _).mp hevalP
  let Cw := f.modC * 5 ^ f.modK + 1
  let Kw := f.modK
  rw [inNP_iff_poly_verifier]
  refine ⟨maxThreshVerOf f evalW, Cw, Kw,
    (polyWordFn_iff_corePolyTimeFn _).mpr (maxThreshVerOf_core f hevalC), fun x => ?_⟩
  have hmlen : f.modC * (((true :: true :: true :: true :: sndWord (fstWord x)).length) + 1) ^ f.modK ≤
      Cw * (x.length + 1) ^ Kw := by
    have hnle : (sndWord (fstWord x)).length ≤ x.length :=
      le_trans (sndWord_length_le _) (fstWord_length_le _)
    have hstep : (true :: true :: true :: true :: sndWord (fstWord x)).length + 1 ≤
        5 * (x.length + 1) := by simp; omega
    have hpow : ((true :: true :: true :: true :: sndWord (fstWord x)).length + 1) ^ f.modK ≤
        (5 * (x.length + 1)) ^ f.modK := Nat.pow_le_pow_left hstep _
    rw [Nat.mul_pow] at hpow
    have hmul := Nat.mul_le_mul_left f.modC hpow
    rw [← Nat.mul_assoc] at hmul
    exact le_trans hmul (Nat.mul_le_mul_right _ (Nat.le_succ _))
  simp only [maxThreshLangOf, List.any_eq_true, mem_wordsOfLen_iff, List.length_replicate]
  constructor
  · rintro ⟨jW, hjlen, hok⟩
    let pad := List.replicate (Cw * (x.length + 1) ^ Kw - jW.length) false
    refine ⟨jW ++ pad, by simp [pad]; omega, ?_⟩
    dsimp only [maxThreshVerOf]
    have htake : takeUnary (List.replicate
        (f.modC * ((true :: true :: true :: true :: sndWord (fstWord x)).length + 1) ^ f.modK) true)
        (jW ++ pad) = jW := by
      rw [takeUnary_eq, List.length_replicate, ← hjlen, List.take_left]
    rw [htake]
    exact hok
  · rintro ⟨w, hwlen, hok⟩
    set m := f.modC * ((true :: true :: true :: true :: sndWord (fstWord x)).length + 1) ^ f.modK
    refine ⟨takeUnary (List.replicate m true) w, ?_, hok⟩
    rw [takeUnary_eq, List.length_replicate, List.length_take]
    omega

/-- Exact specification of `maxThreshLangOf` on well-formed inputs `(a, b, 1^n, t)`. -/
theorem maxThreshLangOf_spec (f : PolyTimeRealFn) {evalW : Word → Word}
    (hevalSpec : ∀ (d : KFDyadic) (n : Nat),
      evalW (pairWord (encodeDyadic d) (List.replicate n true)) = encodeDyadic (f.approxEval d n))
    (a b : KFDyadic) (n t : Nat) :
    maxThreshLangOf f evalW
      (pairWord (pairWord (pairWord (encodeDyadic a) (encodeDyadic b)) (List.replicate n true))
        (encodeNatB t)) = true ↔
      t ≤ gridMaxVal f a b n := by
  set k := n + 4
  set m := f.modulus k
  have hkrep : true :: true :: true :: true :: List.replicate n true = List.replicate k true := by
    simp [k, List.replicate_succ]
  have hm_eq : f.modC * (k + 1) ^ f.modK = m := rfl
  simp only [maxThreshLangOf, fstWord_pairWord, sndWord_pairWord, hkrep,
    List.any_eq_true, mem_wordsOfLen_iff, List.length_replicate]
  rw [hm_eq]
  constructor
  · rintro ⟨jW, hjlen, hok⟩
    rw [dyadicGridPtW_spec, hevalSpec, floorDyadicScaledW_spec] at hok
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ltNatB_iff, decodeNatB_encodeNatB] at hok
    have hj_lt : decodeNatB jW < 2 ^ m := hjlen ▸ decodeNatB_lt_two_pow jW
    have hle := (gridMaxVal_spec f a b n).1 (decodeNatB jW) hj_lt
    change floorDyadicScaled (f.approxEval (dyadicGridPt a b m (decodeNatB jW)) k) k ≤ _ at hle
    omega
  · intro ht
    obtain ⟨j, hj, hj_eq⟩ := (gridMaxVal_spec f a b n).2
    refine ⟨bitsOfNat m j, bitsOfNat_length m j, ?_⟩
    rw [dyadicGridPtW_spec, decodeNatB_bitsOfNat hj, hevalSpec, floorDyadicScaledW_spec]
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ltNatB_iff, decodeNatB_encodeNatB]
    change floorDyadicScaled (f.approxEval (dyadicGridPt a b m j) k) k = _ at hj_eq
    omega

/-- One step of binary search over `lo, hi : Word` (canonical binary naturals) querying oracle `dec`. -/
def binSearchStep (dec : Word → Bool) (p : Word) (st : Word) : Word :=
  let lo := fstWord st
  let hi := sndWord st
  let mid := trimZerosW (addNatB lo hi).tail
  if dec (pairWord p mid) then pairWord mid hi else pairWord lo mid

/-- Helper: invariant step for `n + 5`-step binary search recovering `G ≤ 2^(n + 4)`. -/
private theorem binSearchStep_inv (dec : Word → Bool) (p : Word) (G : Nat)
    (hdec : ∀ t : Nat, dec (pairWord p (encodeNatB t)) = true ↔ t ≤ G)
    {L H d : Nat} (hd : 1 ≤ d) (hL : L ≤ G) (hH : G < H) (hgap : H - L = 2 ^ d) :
    let mid := L + 2 ^ (d - 1)
    (binSearchStep dec p (pairWord (encodeNatB L) (encodeNatB H)) =
      if mid ≤ G then pairWord (encodeNatB mid) (encodeNatB H)
      else pairWord (encodeNatB L) (encodeNatB mid)) := by
  intro mid
  dsimp only [binSearchStep]
  rw [fstWord_pairWord, sndWord_pairWord]
  have hadd := (addNatB_spec (encodeNatB L) (encodeNatB H)).2.1
  rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB] at hadd
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ', show (d - 1).succ = d by omega]
  have hdiv : (L + H) / 2 = mid := by
    dsimp only [mid]; omega
  have hmid : trimZerosW (addNatB (encodeNatB L) (encodeNatB H)).tail = encodeNatB mid := by
    rw [trimZerosW_tail_eq_encodeNatB, hadd, hdiv]
  rw [hmid]
  by_cases hle : mid ≤ G
  · have hdt : dec (pairWord p (encodeNatB mid)) = true := (hdec mid).mpr hle
    simp [hle, hdt]
  · have hdf : dec (pairWord p (encodeNatB mid)) = false := by
      cases hc : dec (pairWord p (encodeNatB mid))
      · rfl
      · exact absurd ((hdec mid).mp hc) hle
    simp [hle, hdf]

/-- Helper: running `t` steps of `binSearchStep` narrows `[0, 2^D]` to an interval of width `2^(D - t)`
still containing `G` (`G < 2^D`). -/
private theorem binSearch_iter (dec : Word → Bool) (p : Word) (G D : Nat)
    (hdec : ∀ t : Nat, dec (pairWord p (encodeNatB t)) = true ↔ t ≤ G)
    (hG : G < 2 ^ D) :
    ∀ t ≤ D, ∃ L H,
      (List.replicate t true).foldl (fun acc _ => binSearchStep dec p acc)
        (pairWord (encodeNatB 0) (encodeNatB (2 ^ D))) =
          pairWord (encodeNatB L) (encodeNatB H) ∧
      L ≤ G ∧ G < H ∧ H - L = 2 ^ (D - t) := by
  intro t ht
  induction t with
  | zero =>
      exact ⟨0, 2 ^ D, rfl, Nat.zero_le G, hG, by simp⟩
  | succ t ih =>
      obtain ⟨L, H, heq, hL, hH, hgap⟩ := ih (by omega)
      rw [List.replicate_succ', List.foldl_append, heq, List.foldl_cons, List.foldl_nil]
      have hd : 1 ≤ D - t := by omega
      have hstep := binSearchStep_inv dec p G hdec hd hL hH hgap
      rw [hstep]
      have hpow : 2 ^ (D - t) = 2 * 2 ^ (D - t - 1) := by
        rw [← Nat.pow_succ', show (D - t - 1).succ = D - t by omega]
      by_cases hmid : L + 2 ^ (D - t - 1) ≤ G
      · refine ⟨L + 2 ^ (D - t - 1), H, by simp [hmid], hmid, hH, ?_⟩
        have : D - (t + 1) = D - t - 1 := by omega
        rw [this]; omega
      · refine ⟨L, L + 2 ^ (D - t - 1), by simp [hmid], hL, by omega, ?_⟩
        have : D - (t + 1) = D - t - 1 := by omega
        rw [this]; omega

/-- Forward direction of Ko–Friedman Theorem 1: `P = NP` implies every `f : PolyTimeRealFn` has
polynomial-time parametric interval maximization (`PolyTimeIntervalMax f`). -/
theorem p_eq_np_implies_poly_maximization
    (hPNP : ∀ L : Lang, InNP L → InP L) (f : PolyTimeRealFn) :
    PolyTimeIntervalMax f := by
  obtain ⟨evalW, hevalP, hevalSpec⟩ := f.polyComputable
  have hNP : InNP (maxThreshLangOf f evalW) := maxThreshLangOf_in_np f hevalP
  have hP : InP (maxThreshLangOf f evalW) := hPNP _ hNP
  have hdecC : CorePolyTimeFn (fun x => [maxThreshLangOf f evalW x]) :=
    (polyWordFn_iff_corePolyTimeFn _).mp hP
  let dec : Word → Bool := maxThreshLangOf f evalW
  let kWFn : Word → Word := fun p => true :: true :: true :: true :: sndWord p
  let stepsFn : Word → Word := fun p => true :: kWFn p
  let initFn : Word → Word := fun p => pairWord [] (pow2NatB (stepsFn p).length)
  let stepFn : Bool → Word → Word → Word := fun _ acc u => binSearchStep dec u acc
  let loopFn : Word → Word := fun p =>
    (stepsFn p).foldl (fun acc b => stepFn b acc p) (initFn p)
  let maxW : Word → Word := fun p =>
    pairWord (mkIntB false (fstWord (loopFn p))) (kWFn p)
  have hkWC : CorePolyTimeFn kWFn :=
    core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of core_snd true) true) true) true
  have hstepsC : CorePolyTimeFn stepsFn := core_consBit_of hkWC true
  have hinitC : CorePolyTimeFn initFn := core_pair (core_const []) (core_pow2NatB_of hstepsC)
  have hstepC : CorePolyTimeFn (fun q =>
      stepFn ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have hacc : CorePolyTimeFn (fun q => fstWord (sndWord q)) := core_fst_of core_snd
    have hu : CorePolyTimeFn (fun q => sndWord (sndWord q)) := core_snd_of core_snd
    have hlo := core_fst_of hacc
    have hhi := core_snd_of hacc
    have hmid := core_trimZerosW_of (core_tailW_of (core_addNatB_of hlo hhi))
    have hcond : CorePolyTimeFn (fun q =>
        [dec (pairWord (sndWord (sndWord q))
          (trimZerosW (addNatB (fstWord (fstWord (sndWord q))) (sndWord (fstWord (sndWord q)))).tail))]) :=
      core_comp hdecC (core_pair hu hmid)
    exact (core_iteBool hcond (core_pair hmid hhi) (core_pair hlo hmid)).of_eq fun q => rfl
  let Inv : Word → Word → Prop := fun p acc =>
    ∃ lo hi, acc = pairWord lo hi ∧
      decodeNatB lo ≤ 2 ^ (p.length + 5) ∧ decodeNatB hi ≤ 2 ^ (p.length + 5) ∧
      lo.length ≤ p.length + 6 ∧ hi.length ≤ p.length + 6
  have hloopC : CorePolyTimeFn loopFn := by
    refine core_loopBits_bounded (stepFn := stepFn) hstepsC hinitC hstepC Inv 20 1 ?_ ?_
    · intro p
      have hnle : (sndWord p).length ≤ p.length := sndWord_length_le p
      refine ⟨[], pow2NatB (stepsFn p).length, rfl, by simp [decodeNatB], ?_, by simp, ?_⟩
      · rw [pow2NatB_eq_encodeNatB, decodeNatB_encodeNatB]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (by simp only [stepsFn, kWFn, List.length_cons]; omega)
      · simp only [pow2NatB, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil, stepsFn, kWFn]
        omega
    · intro p _ acc ⟨lo, hi, hacc, hlo_v, hhi_v, hlo_l, hhi_l⟩
      subst hacc
      have hacc_len : (pairWord lo hi).length ≤ 20 * (p.length + 1) ^ 1 := by
        rw [pairWord_length, Nat.pow_one]; omega
      refine ⟨hacc_len, ?_⟩
      dsimp only [stepFn, binSearchStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      set mid := trimZerosW (addNatB lo hi).tail
      have hmid_eq : mid = encodeNatB ((decodeNatB lo + decodeNatB hi) / 2) := by
        dsimp only [mid]
        rw [trimZerosW_tail_eq_encodeNatB, (addNatB_spec lo hi).2.1]
      have hmid_val : decodeNatB mid ≤ 2 ^ (p.length + 5) := by
        rw [hmid_eq, decodeNatB_encodeNatB]; omega
      have hmid_lt : (decodeNatB lo + decodeNatB hi) / 2 < 2 ^ (p.length + 6) := by
        have h2 : 2 ^ (p.length + 6) = 2 * 2 ^ (p.length + 5) := by
          rw [Nat.pow_succ]; omega
        have hpos : 0 < 2 ^ (p.length + 5) := Nat.pow_pos (by decide : 0 < 2)
        omega
      have hmid_len : mid.length ≤ p.length + 6 := by
        rw [hmid_eq]; exact encodeNatB_length_le_of_lt_pow2 hmid_lt
      by_cases hcond : dec (pairWord p mid) = true
      · simp only [hcond, ↓reduceIte]
        exact ⟨mid, hi, rfl, hmid_val, hhi_v, hmid_len, hhi_l⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨lo, mid, rfl, hlo_v, hmid_val, hlo_l, hmid_len⟩
  have hmaxC : CorePolyTimeFn maxW :=
    core_pair (core_mkIntB_of (core_const [false]) (core_fst_of hloopC)) hkWC
  refine ⟨maxW, (polyWordFn_iff_corePolyTimeFn _).mpr hmaxC, fun a b ha0 hab hb1 => ?_⟩
  refine ⟨gridMaxReal f a b ha0 hab hb1, gridMaxReal_isIntervalMax f ha0 hab hb1, fun n => ?_⟩
  set p := pairWord (pairWord (encodeDyadic a) (encodeDyadic b)) (List.replicate n true)
  set G := gridMaxVal f a b n
  have hG_lt : G < 2 ^ (n + 5) := by
    have hle := gridMaxVal_le_pow2 f a b n
    have h2 : 2 ^ (n + 5) = 2 * 2 ^ (n + 4) := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ (n + 4) := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hdec_p : ∀ t : Nat, dec (pairWord p (encodeNatB t)) = true ↔ t ≤ G :=
    fun t => maxThreshLangOf_spec f hevalSpec a b n t
  have hiter := binSearch_iter dec p G (n + 5) hdec_p hG_lt (n + 5) le_rfl
  obtain ⟨L, H, hloop_eq, hL, hH, hgap⟩ := hiter
  have hL_eq : L = G := by
    have : 2 ^ (n + 5 - (n + 5)) = 1 := by simp
    omega
  have hk_p : kWFn p = List.replicate (n + 4) true := by
    simp [kWFn, p, List.replicate_succ]
  have hsteps_p : stepsFn p = List.replicate (n + 5) true := by
    simp [stepsFn, hk_p, List.replicate_succ]
  have hinit_p : initFn p = pairWord (encodeNatB 0) (encodeNatB (2 ^ (n + 5))) := by
    simp [initFn, hsteps_p, pow2NatB_eq_encodeNatB, encodeNatB]
  have hloop_p : loopFn p = pairWord (encodeNatB G) (encodeNatB H) := by
    dsimp only [loopFn, stepFn]
    rw [hsteps_p, hinit_p, hloop_eq, hL_eq]
  dsimp only [maxW]
  rw [hloop_p, fstWord_pairWord, hk_p]
  have hmk : mkIntB false (encodeNatB G) = encodeIntB (G : Int) := by
    have hspec := mkIntB_spec false (encodeNatB G)
    rw [decodeNatB_encodeNatB] at hspec
    simpa using hspec
  rw [hmk]
  rfl

/-- Reverse direction of Ko–Friedman Theorem 1: if every `f : PolyTimeRealFn` has polynomial-time
parametric interval maximization, then `P = NP`. -/
theorem poly_maximization_implies_p_eq_np
    (hMax : ∀ f : PolyTimeRealFn, PolyTimeIntervalMax f) :
    ∀ L : Lang, InNP L → InP L := by
  intro L hL
  obtain ⟨ver, cw, kw, hver, hspec⟩ := (inNP_iff_poly_verifier L).mp hL
  let f := tentRealFn ver cw kw hver
  obtain ⟨maxW, hmaxP, hmaxSpec⟩ := hMax f
  have hmaxC : CorePolyTimeFn maxW := (polyWordFn_iff_corePolyTimeFn _).mp hmaxP
  let u2nFn : Word → Word := fun u =>
    List.replicate u.length true ++ List.replicate u.length true
  have hu2n : CorePolyTimeFn u2nFn := core_append (core_unaryId core_id) (core_unaryId core_id)
  let precFn : Word → Word := fun u => true :: true :: true :: true :: true :: u2nFn u
  have hprec : CorePolyTimeFn precFn :=
    core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of
      (core_consBit_of hu2n true) true) true) true) true
  let threshFn : Word → Word := fun u => true :: true :: true :: u2nFn u
  have hthresh : CorePolyTimeFn threshFn :=
    core_consBit_of (core_consBit_of (core_consBit_of hu2n true) true) true
  let queryFn : Word → Word := fun u =>
    maxW (pairWord (pairWord (encodeDyadic (wordIntervalLeft u))
      (encodeDyadic (wordIntervalRight u))) (precFn u))
  have hquery : CorePolyTimeFn queryFn :=
    core_comp hmaxC (core_pair (core_pair core_wordIntervalLeft core_wordIntervalRight) hprec)
  let decFn : Word → Bool := fun u =>
    !(floorDyadicScaledW (queryFn u) (threshFn u)).isEmpty
  have hdecC : CorePolyTimeFn (fun u => [decFn u]) :=
    core_notW (core_isNil_of (core_floorDyadicScaledW_of hquery hthresh))
  have hdec_eq : ∀ u : Word, decFn u = L u := by
    intro u
    set n := u.length
    have ⟨hbl, hlr, _, _, hb1⟩ := wordInterval_bounds u
    have ha0 : 0 ≤ (wordIntervalLeft u).toRat :=
      le_trans (div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))) hbl
    obtain ⟨M, hM, hMeq⟩ := hmaxSpec (wordIntervalLeft u) (wordIntervalRight u) ha0 (le_of_lt hlr) hb1
    have hprec_eq : precFn u = List.replicate (2 * n + 5) true := by
      dsimp only [precFn, u2nFn]
      rw [← List.replicate_add]
      have h2n : n + n = 2 * n := by omega
      rw [h2n]
      simp [List.replicate_succ]
    have hthresh_eq : threshFn u = List.replicate (2 * n + 3) true := by
      dsimp only [threshFn, u2nFn]
      rw [← List.replicate_add]
      have h2n : n + n = 2 * n := by omega
      rw [h2n]
      simp [List.replicate_succ]
    have hq_eq : queryFn u = encodeDyadic (M.approx (2 * n + 5)) := by
      dsimp only [queryFn]; rw [hprec_eq, hMeq]
    set d := M.approx (2 * n + 5)
    have hfl_eq : floorDyadicScaledW (queryFn u) (threshFn u) =
        encodeNatB (floorDyadicScaled d (2 * n + 3)) := by
      rw [hq_eq, hthresh_eq, floorDyadicScaledW_spec]
    have hiff : decFn u = true ↔ (1 : ℚ) / (2 : ℚ) ^ (2 * n + 3) ≤ d.toRat := by
      dsimp only [decFn]
      rw [hfl_eq, Bool.not_eq_true', encodeNatB_isEmpty_eq_false_iff, floorDyadicScaled_pos_iff]
    cases hLu : L u
    · -- `L u = false`: `tentFnVal = 0` on `[a_u, b_u]`, so `d.toRat < 1 / 2^(2n + 3)`.
      have hnone : ∀ w : Word, w.length = cw * (n + 1) ^ kw → ver u w = false := by
        intro w hw
        cases hv : ver u w
        · rfl
        · have htrue : L u = true := (hspec u).mpr ⟨w, hw, hv⟩
          rw [hLu] at htrue; cases htrue
      have hzero := (tentFnVal_max_on_wordInterval ver cw kw u).2.2 hnone
      obtain ⟨dstar, hda, hdb, htight⟩ := hM.2 (2 * n + 5) (2 * n + 5)
      have hspec_d := (tentApproxEval_spec ver cw kw dstar (2 * n + 5)).2.2
      rw [hzero dstar.toRat hda hdb, sub_zero] at hspec_d
      have htail : (f.approxEval dstar (2 * n + 5)).toRat ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) := by
        have h1 := (abs_le.mp hspec_d).2
        have h2 : (1 : ℚ) / (2 : ℚ) ^ (2 * (2 * n + 5) + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) :=
          inv_pow2_le_of_le (by omega)
        exact le_trans h1 h2
      have hd_lt : d.toRat < (1 : ℚ) / (2 : ℚ) ^ (2 * n + 3) := by
        have htight' : d.toRat ≤ (f.approxEval dstar (2 * n + 5)).toRat +
            (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) + (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) := htight
        have h3 : (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) + (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) +
            (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) = (3 : ℚ) / (2 : ℚ) ^ (2 * n + 5) := by ring
        have h4 : (1 : ℚ) / (2 : ℚ) ^ (2 * n + 3) = (4 : ℚ) / (2 : ℚ) ^ (2 * n + 5) := by
          have : 2 * n + 5 = (2 * n + 3) + 2 := by omega
          rw [this, pow_add]; norm_num; ring
        have hlt34 : (3 : ℚ) / (2 : ℚ) ^ (2 * n + 5) < (4 : ℚ) / (2 : ℚ) ^ (2 * n + 5) :=
          div_lt_div_of_pos_right (by norm_num) (two_pow_rat_pos _)
        linarith
      cases hd_b : decFn u
      · rfl
      · exact absurd (hiff.mp hd_b) (not_le.mpr hd_lt)
    · -- `L u = true`: peak `1 / 2^(2n + 2)` attained, so `d.toRat ≥ 1 / 2^(2n + 3)`.
      have hex := (hspec u).mp hLu
      obtain ⟨dstar, hda, hdb, hpeak⟩ := (tentFnVal_max_on_wordInterval ver cw kw u).2.1 hex
      have hspec_d := (tentApproxEval_spec ver cw kw dstar (2 * n + 5)).2.2
      rw [hpeak] at hspec_d
      have hlo_f : (1 : ℚ) / (2 : ℚ) ^ (2 * n + 2) - (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) ≤
          (f.approxEval dstar (2 * n + 5)).toRat := by
        have h1 : -((1 : ℚ) / (2 : ℚ) ^ (2 * (2 * n + 5) + 2)) ≤
            (f.approxEval dstar (2 * n + 5)).toRat - (1 : ℚ) / (2 : ℚ) ^ (2 * n + 2) :=
          (abs_le.mp hspec_d).1
        have h2 : (1 : ℚ) / (2 : ℚ) ^ (2 * (2 * n + 5) + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) :=
          inv_pow2_le_of_le (by omega)
        linarith
      have hub : (f.approxEval dstar (2 * n + 5)).toRat ≤ d.toRat +
          (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) + (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) :=
        hM.1 dstar (2 * n + 5) (2 * n + 5) hda hdb
      have hd_ge : (1 : ℚ) / (2 : ℚ) ^ (2 * n + 3) ≤ d.toRat := by
        have h8 : (1 : ℚ) / (2 : ℚ) ^ (2 * n + 2) = (8 : ℚ) / (2 : ℚ) ^ (2 * n + 5) := by
          have : 2 * n + 5 = (2 * n + 2) + 3 := by omega
          rw [this, pow_add]; norm_num; ring
        have h4 : (1 : ℚ) / (2 : ℚ) ^ (2 * n + 3) = (4 : ℚ) / (2 : ℚ) ^ (2 * n + 5) := by
          have : 2 * n + 5 = (2 * n + 3) + 2 := by omega
          rw [this, pow_add]; norm_num; ring
        have h3 : (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) + (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) +
            (1 : ℚ) / (2 : ℚ) ^ (2 * n + 5) = (3 : ℚ) / (2 : ℚ) ^ (2 * n + 5) := by ring
        have h5 : (8 : ℚ) / (2 : ℚ) ^ (2 * n + 5) - (3 : ℚ) / (2 : ℚ) ^ (2 * n + 5) =
            (5 : ℚ) / (2 : ℚ) ^ (2 * n + 5) := by ring
        have hle45 : (4 : ℚ) / (2 : ℚ) ^ (2 * n + 5) ≤ (5 : ℚ) / (2 : ℚ) ^ (2 * n + 5) :=
          div_le_div_of_nonneg_right (by norm_num) (le_of_lt (two_pow_rat_pos _))
        linarith
      exact hiff.mpr hd_ge
  exact (polyWordFn_iff_corePolyTimeFn _).mpr (hdecC.of_eq fun u => by rw [hdec_eq u])

/-- **Flagship Theorem 1 (Ko & Friedman 1982, Theorem 3.3):**
`P = NP` holds if and only if every polynomial-time computable real function `f : [0, 1] → [0, 1]`
admits polynomial-time parametric interval maximization `g(a, b) = sup_{x ∈ [a, b]} f(x)`. -/
theorem kf82_p_eq_np_iff_poly_maximization :
    (∀ L : Lang, InNP L → InP L) ↔ (∀ f : PolyTimeRealFn, PolyTimeIntervalMax f) :=
  ⟨p_eq_np_implies_poly_maximization, poly_maximization_implies_p_eq_np⟩

/-- Corollary of Ko–Friedman Theorem 1: `P = NP` implies every `f : PolyTimeRealFn` has a
polynomial-time computable global maximum `sup_{x ∈ [0, 1]} f(x)`. -/
theorem kf82_p_eq_np_implies_poly_global_max
    (hPNP : ∀ L : Lang, InNP L → InP L) (f : PolyTimeRealFn) :
    PolyTimeGlobalMax f :=
  polyTimeIntervalMax_implies_globalMax (p_eq_np_implies_poly_maximization hPNP f)

/-! ## Section 2: Flagship Theorem 2 — `FP = #P ↔` Polynomial-Time Riemann Integration -/

/-- Cauchy bound for dyadic Riemann sums of a `PolyTimeRealFn` on `[a, b] ⊆ [0, 1]`:
if `m₁, m₂ ≥ f.modulus p` and `k₁, k₂ ≥ q`, then
`|riemannSumRat f a b m₁ k₁ - riemannSumRat f a b m₂ k₂| ≤ 1 / 2^p + 2 / 2^q`. -/
theorem riemannSumRat_cauchy (f : PolyTimeRealFn) {a b : KFDyadic}
    (ha0 : 0 ≤ a.toRat) (hab : a.toRat ≤ b.toRat) (hb1 : b.toRat ≤ 1)
    {m₁ m₂ k₁ k₂ p q : Nat}
    (hm₁ : f.modulus p ≤ m₁) (hm₂ : f.modulus p ≤ m₂)
    (hk₁ : q ≤ k₁) (hk₂ : q ≤ k₂) :
    |riemannSumRat f a b m₁ k₁ - riemannSumRat f a b m₂ k₂| ≤
      (1 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ q := by
  wlog hle : m₁ ≤ m₂ generalizing m₁ m₂ k₁ k₂
  · rw [abs_sub_comm]
    exact this hm₂ hm₁ hk₂ hk₁ (Nat.le_of_not_le hle)
  set r := m₂ - m₁
  have hm2_eq : m₂ = m₁ + r := by omega
  have hpow2 : 2 ^ m₂ = 2 ^ m₁ * 2 ^ r := by rw [hm2_eq, Nat.pow_add]
  have hpow2_q : (2 : ℚ) ^ m₂ = (2 : ℚ) ^ m₁ * (2 : ℚ) ^ r := by rw [hm2_eq, pow_add]
  have hba0 : 0 ≤ b.toRat - a.toRat := sub_nonneg.mpr hab
  have hba1 : b.toRat - a.toRat ≤ 1 := by linarith
  unfold riemannSumRat
  have hcoarse : ((b.toRat - a.toRat) / (2 : ℚ) ^ m₁) *
      ((List.range (2 ^ m₁)).map fun j => (f.approxEval (dyadicGridPt a b m₁ j) k₁).toRat).sum =
      ((b.toRat - a.toRat) / (2 : ℚ) ^ m₂) *
      ((List.range (2 ^ m₁)).map fun j =>
        ((List.range (2 ^ r)).map fun _ => (f.approxEval (dyadicGridPt a b m₁ j) k₁).toRat).sum).sum := by
    have hinner : ((List.range (2 ^ m₁)).map fun j =>
        ((List.range (2 ^ r)).map fun _ => (f.approxEval (dyadicGridPt a b m₁ j) k₁).toRat).sum).sum =
        (2 : ℚ) ^ r *
        ((List.range (2 ^ m₁)).map fun j => (f.approxEval (dyadicGridPt a b m₁ j) k₁).toRat).sum := by
      have hmap : ((List.range (2 ^ m₁)).map fun j =>
          ((List.range (2 ^ r)).map fun _ => (f.approxEval (dyadicGridPt a b m₁ j) k₁).toRat).sum) =
          ((List.range (2 ^ m₁)).map fun j =>
            (2 : ℚ) ^ r * (f.approxEval (dyadicGridPt a b m₁ j) k₁).toRat) := by
        refine List.map_congr_left fun j _ => ?_
        rw [list_sum_const_rat, List.length_range]; push_cast; rfl
      rw [hmap]
      clear hmap
      generalize List.range (2 ^ m₁) = L
      induction L with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hinner, hpow2_q]
    have h1 := two_pow_rat_ne_zero m₁
    have h2 := two_pow_rat_ne_zero r
    field_simp [h1, h2]
  rw [hcoarse, hpow2, list_range_mul_sum_rat]
  rw [← mul_sub, abs_mul]
  rw [abs_of_nonneg (div_nonneg hba0 (le_of_lt (two_pow_rat_pos m₂)))]
  rw [list_sum_sub_rat]
  have hterm : ∀ j ∈ List.range (2 ^ m₁),
      |((List.range (2 ^ r)).map fun _ => (f.approxEval (dyadicGridPt a b m₁ j) k₁).toRat).sum -
       ((List.range (2 ^ r)).map fun i =>
         (f.approxEval (dyadicGridPt a b m₂ (j * 2 ^ r + i)) k₂).toRat).sum| ≤
        ((2 ^ r : Nat) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ q) := by
    intro j hj
    rw [List.mem_range] at hj
    rw [list_sum_sub_rat]
    have hbd := list_abs_sum_le_length_mul (List.range (2 ^ r))
      (fun i => (f.approxEval (dyadicGridPt a b m₁ j) k₁).toRat -
        (f.approxEval (dyadicGridPt a b m₂ (j * 2 ^ r + i)) k₂).toRat)
      ((1 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ q)
      (fun i hi => by
        rw [List.mem_range] at hi
        set pt₁ := dyadicGridPt a b m₁ j
        set pt₂ := dyadicGridPt a b m₂ (j * 2 ^ r + i)
        have hidx2 : j * 2 ^ r + i < 2 ^ m₂ := by
          rw [hpow2]
          have h1 : (j + 1) * 2 ^ r ≤ 2 ^ m₁ * 2 ^ r := Nat.mul_le_mul_right _ hj
          nlinarith
        have h1_icc := dyadicGridPt_mem_Icc hab (le_of_lt hj)
        have h2_icc := dyadicGridPt_mem_Icc hab (le_of_lt hidx2)
        have hdist : |pt₁.toRat - pt₂.toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ (f.modulus p) := by
          have hsub : pt₂.toRat - pt₁.toRat = (i : ℚ) / (2 : ℚ) ^ m₂ * (b.toRat - a.toRat) := by
            simp only [pt₁, pt₂, dyadicGridPt_toRat, hpow2_q]
            push_cast
            have h1 := two_pow_rat_ne_zero m₁
            have h2 := two_pow_rat_ne_zero r
            field_simp [h1, h2]; ring
          rw [abs_sub_comm, hsub, abs_of_nonneg (mul_nonneg
            (div_nonneg (Nat.cast_nonneg i) (le_of_lt (two_pow_rat_pos m₂))) hba0)]
          have hi_le : (i : ℚ) / (2 : ℚ) ^ m₂ ≤ (1 : ℚ) / (2 : ℚ) ^ m₁ := by
            rw [hpow2_q, div_le_div_iff₀ (mul_pos (two_pow_rat_pos m₁) (two_pow_rat_pos r))
              (two_pow_rat_pos m₁)]
            have hi_q : (i : ℚ) ≤ (2 : ℚ) ^ r := by exact_mod_cast le_of_lt hi
            nlinarith [two_pow_rat_pos m₁]
          have hm_inv : (1 : ℚ) / (2 : ℚ) ^ m₁ ≤ (1 : ℚ) / (2 : ℚ) ^ (f.modulus p) :=
            inv_pow2_le_of_le hm₁
          have hpos_i : 0 ≤ (i : ℚ) / (2 : ℚ) ^ m₂ :=
            div_nonneg (Nat.cast_nonneg i) (le_of_lt (two_pow_rat_pos m₂))
          nlinarith
        have huc := f.uniformCont pt₁ pt₂ p k₁
          (le_trans ha0 h1_icc.1) (le_trans h1_icc.2 hb1)
          (le_trans ha0 h2_icc.1) (le_trans h2_icc.2 hb1) hdist
        have hsc := f.selfConsistent pt₂ k₁ k₂
          (le_trans ha0 h2_icc.1) (le_trans h2_icc.2 hb1)
        have htri : |(f.approxEval pt₁ k₁).toRat - (f.approxEval pt₂ k₂).toRat| ≤
            |(f.approxEval pt₁ k₁).toRat - (f.approxEval pt₂ k₁).toRat| +
            |(f.approxEval pt₂ k₁).toRat - (f.approxEval pt₂ k₂).toRat| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            ((f.approxEval pt₁ k₁).toRat - (f.approxEval pt₂ k₁).toRat)
            ((f.approxEval pt₂ k₁).toRat - (f.approxEval pt₂ k₂).toRat)
        have hq1 : (1 : ℚ) / (2 : ℚ) ^ k₁ ≤ (1 : ℚ) / (2 : ℚ) ^ q := inv_pow2_le_of_le hk₁
        have hq2 : (1 : ℚ) / (2 : ℚ) ^ (min k₁ k₂) ≤ (1 : ℚ) / (2 : ℚ) ^ q :=
          inv_pow2_le_of_le (le_min hk₁ hk₂)
        have h2q : (1 : ℚ) / (2 : ℚ) ^ q + (1 : ℚ) / (2 : ℚ) ^ q = (2 : ℚ) / (2 : ℚ) ^ q := by ring
        linarith)
    rwa [List.length_range] at hbd
  have houter := list_abs_sum_le_length_mul (List.range (2 ^ m₁))
    (fun j => ((List.range (2 ^ r)).map fun _ => (f.approxEval (dyadicGridPt a b m₁ j) k₁).toRat).sum -
       ((List.range (2 ^ r)).map fun i =>
         (f.approxEval (dyadicGridPt a b m₂ (j * 2 ^ r + i)) k₂).toRat).sum)
    (((2 ^ r : Nat) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ q))
    hterm
  rw [List.length_range] at houter
  have hprod : ((2 ^ m₁ : Nat) : ℚ) * (((2 ^ r : Nat) : ℚ) *
      ((1 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ q)) =
      (2 : ℚ) ^ m₂ * ((1 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ q) := by
    rw [hpow2_q]; push_cast; ring
  rw [hprod] at houter
  have hmul := mul_le_mul_of_nonneg_left houter (div_nonneg hba0 (le_of_lt (two_pow_rat_pos m₂)))
  have hcancel : (b.toRat - a.toRat) / (2 : ℚ) ^ m₂ *
      ((2 : ℚ) ^ m₂ * ((1 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ q)) =
      (b.toRat - a.toRat) * ((1 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ q) := by
    have hnz := two_pow_rat_ne_zero m₂; field_simp [hnz]
  rw [hcancel] at hmul
  have hpos_b : 0 ≤ (1 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ q := by
    have h1 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ p := div_pos zero_lt_one (two_pow_rat_pos p)
    have h2 : (0 : ℚ) < (2 : ℚ) / (2 : ℚ) ^ q := div_pos (by norm_num) (two_pow_rat_pos q)
    linarith
  nlinarith

/-- Uniform-mesh dyadic Riemann sum of `f` over `[A / 2^S, B / 2^S]` with mesh `2^{-(S + M)}`. -/
def uniformRiemannSum (f : PolyTimeRealFn) (A B S M k : Nat) : ℚ :=
  ((1 : ℚ) / (2 : ℚ) ^ (S + M)) *
    ((List.range ((B - A) * 2 ^ M)).map fun q =>
      (f.approxEval (kfOfNatPow2 (A * 2 ^ M + q) (S + M)) k).toRat).sum

/-- Exact additivity of `uniformRiemannSum`: `U(0, B) = U(0, A) + U(A, B)` for `A ≤ B`. -/
theorem uniformRiemannSum_add (f : PolyTimeRealFn) {A B : Nat} (hAB : A ≤ B) (S M k : Nat) :
    uniformRiemannSum f 0 B S M k =
      uniformRiemannSum f 0 A S M k + uniformRiemannSum f A B S M k := by
  unfold uniformRiemannSum
  rw [← mul_add]
  congr 1
  simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
  have hlen : B * 2 ^ M = A * 2 ^ M + (B - A) * 2 ^ M := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hAB]
  rw [hlen, List.range_add, List.map_append, List.sum_append, List.map_map]
  rfl

/-- Helper: comparing `riemannSumRat f a b m k` to `uniformRiemannSum f A B S M k` via the exact
dyadic product subdivision of `(B - A) * 2^(m + M)` panels. -/
theorem riemannSumRat_sub_uniformRiemannSum (f : PolyTimeRealFn) {a b : KFDyadic}
    {A B S M m k p : Nat}
    (ha : a.toRat = (A : ℚ) / (2 : ℚ) ^ S) (hb : b.toRat = (B : ℚ) / (2 : ℚ) ^ S)
    (hAB : A ≤ B) (hB : B ≤ 2 ^ S)
    (hm : f.modulus p ≤ m) (hSM : f.modulus p ≤ S + M) :
    |riemannSumRat f a b m k - uniformRiemannSum f A B S M k| ≤
      (2 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ k := by
  by_cases heq : A = B
  · subst heq
    have hab : a.toRat = b.toRat := by rw [ha, hb]
    simp only [riemannSumRat, uniformRiemannSum, hab, sub_self, zero_div, zero_mul,
      Nat.sub_self, List.range_zero, List.map_nil, List.sum_nil, mul_zero,
      abs_zero]
    have h1 : (0 : ℚ) < (2 : ℚ) / (2 : ℚ) ^ p := div_pos (by norm_num) (two_pow_rat_pos p)
    have h2 : (0 : ℚ) < (2 : ℚ) / (2 : ℚ) ^ k := div_pos (by norm_num) (two_pow_rat_pos k)
    linarith
  · have hAltB : A < B := lt_of_le_of_ne hAB heq
    have ha0 : 0 ≤ a.toRat := by rw [ha]; exact div_nonneg (Nat.cast_nonneg A) (le_of_lt (two_pow_rat_pos S))
    have hb1 : b.toRat ≤ 1 := by
      rw [hb, div_le_one (two_pow_rat_pos S)]; exact_mod_cast hB
    have hab : a.toRat ≤ b.toRat := by
      rw [ha, hb]; exact div_le_div_of_nonneg_right (by exact_mod_cast hAB) (le_of_lt (two_pow_rat_pos S))
    have hba_eq : b.toRat - a.toRat = ((B - A : Nat) : ℚ) / (2 : ℚ) ^ S := by
      rw [ha, hb, Nat.cast_sub hAB]; ring
    have hba1 : ((B - A : Nat) : ℚ) / (2 : ℚ) ^ S ≤ 1 := by linarith
    set K := 2 ^ m
    set L := (B - A) * 2 ^ M
    let finePt : Nat → KFDyadic := fun r => kfOfNatPow2 (A * 2 ^ (m + M) + r) (S + m + M)
    let fineSum : ℚ := ((1 : ℚ) / (2 : ℚ) ^ (S + m + M)) *
      ((List.range (K * L)).map fun r => (f.approxEval (finePt r) k).toRat).sum
    have hKL_comm : K * L = L * K := Nat.mul_comm K L
    have hfinePt_icc : ∀ r < K * L, 0 ≤ (finePt r).toRat ∧ (finePt r).toRat ≤ 1 := by
      intro r hr
      simp only [finePt, kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
      refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt (two_pow_rat_pos _)), ?_⟩
      rw [div_le_one (two_pow_rat_pos _)]
      have hKL_eq : K * L = (B - A) * 2 ^ (m + M) := by
        dsimp only [K, L]; rw [Nat.pow_add]; ring
      have hle_nat : A * 2 ^ (m + M) + r ≤ 2 ^ (S + m + M) := by
        have h1 : A * 2 ^ (m + M) + (B - A) * 2 ^ (m + M) = B * 2 ^ (m + M) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hAB]
        have h2 : B * 2 ^ (m + M) ≤ 2 ^ S * 2 ^ (m + M) := Nat.mul_le_mul_right _ hB
        have h3 : 2 ^ S * 2 ^ (m + M) = 2 ^ (S + m + M) := by
          rw [← Nat.pow_add]; congr 1; omega
        omega
      exact_mod_cast hle_nat
    -- Bound 1: `|riemannSumRat f a b m k - fineSum| ≤ 1 / 2^p + 1 / 2^k`.
    have hB1 : |riemannSumRat f a b m k - fineSum| ≤
        (1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k := by
      have hcoarse : riemannSumRat f a b m k = ((1 : ℚ) / (2 : ℚ) ^ (S + m + M)) *
          ((List.range K).map fun j =>
            ((List.range L).map fun _ => (f.approxEval (dyadicGridPt a b m j) k).toRat).sum).sum := by
        unfold riemannSumRat
        have hinner : ((List.range K).map fun j =>
            ((List.range L).map fun _ => (f.approxEval (dyadicGridPt a b m j) k).toRat).sum).sum =
            (L : ℚ) * ((List.range K).map fun j => (f.approxEval (dyadicGridPt a b m j) k).toRat).sum := by
          have hm1 : ((List.range K).map fun j =>
              ((List.range L).map fun _ => (f.approxEval (dyadicGridPt a b m j) k).toRat).sum) =
              ((List.range K).map fun j => (L : ℚ) * (f.approxEval (dyadicGridPt a b m j) k).toRat) := by
            refine List.map_congr_left fun j _ => ?_
            rw [list_sum_const_rat, List.length_range]
          rw [hm1]; clear hm1
          generalize List.range K = xs
          induction xs with
          | nil => simp
          | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hinner, hba_eq]
        have hpow : (2 : ℚ) ^ (S + m + M) = (2 : ℚ) ^ S * (2 : ℚ) ^ m * (2 : ℚ) ^ M := by
          rw [pow_add, pow_add]
        dsimp only [K, L]
        rw [hpow]; push_cast
        have h1 := two_pow_rat_ne_zero S
        have h2 := two_pow_rat_ne_zero m
        have h3 := two_pow_rat_ne_zero M
        field_simp [h1, h2, h3]
      rw [hcoarse]
      dsimp only [fineSum]
      rw [list_range_mul_sum_rat K L, ← mul_sub, abs_mul,
        abs_of_nonneg (div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))), list_sum_sub_rat]
      have hterm : ∀ j ∈ List.range K,
          |((List.range L).map fun _ => (f.approxEval (dyadicGridPt a b m j) k).toRat).sum -
           ((List.range L).map fun i => (f.approxEval (finePt (j * L + i)) k).toRat).sum| ≤
            (L : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k) := by
        intro j hj
        rw [List.mem_range] at hj
        rw [list_sum_sub_rat]
        have hbd := list_abs_sum_le_length_mul (List.range L)
          (fun i => (f.approxEval (dyadicGridPt a b m j) k).toRat -
            (f.approxEval (finePt (j * L + i)) k).toRat)
          ((1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k)
          (fun i hi => by
            rw [List.mem_range] at hi
            have hr_lt : j * L + i < K * L := by
              have h1 : (j + 1) * L ≤ K * L := Nat.mul_le_mul_right L hj
              nlinarith
            have hpt1 := dyadicGridPt_mem_Icc hab (le_of_lt hj)
            have hpt2 := hfinePt_icc (j * L + i) hr_lt
            have hdist : |(dyadicGridPt a b m j).toRat - (finePt (j * L + i)).toRat| ≤
                (1 : ℚ) / (2 : ℚ) ^ (f.modulus p) := by
              have hdiff : (finePt (j * L + i)).toRat - (dyadicGridPt a b m j).toRat =
                  (i : ℚ) / (2 : ℚ) ^ (S + m + M) := by
                simp only [finePt, kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2,
                  dyadicGridPt_toRat]
                rw [hba_eq, ha]
                have hpow1 : (2 : ℚ) ^ (S + m + M) = (2 : ℚ) ^ S * (2 : ℚ) ^ m * (2 : ℚ) ^ M := by
                  rw [pow_add, pow_add]
                have hpow2 : (2 : ℚ) ^ (m + M) = (2 : ℚ) ^ m * (2 : ℚ) ^ M := pow_add _ _ _
                dsimp only [L]
                rw [hpow1]; push_cast
                have h1 := two_pow_rat_ne_zero S
                have h2 := two_pow_rat_ne_zero m
                have h3 := two_pow_rat_ne_zero M
                rw [hpow2]
                field_simp [h1, h2, h3]; ring
              rw [abs_sub_comm, hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg i)
                (le_of_lt (two_pow_rat_pos _)))]
              have hi_le : (i : ℚ) / (2 : ℚ) ^ (S + m + M) ≤ (1 : ℚ) / (2 : ℚ) ^ m := by
                have hpow1 : (2 : ℚ) ^ (S + m + M) = (2 : ℚ) ^ m * ((2 : ℚ) ^ S * (2 : ℚ) ^ M) := by
                  rw [pow_add, pow_add]; ring
                rw [hpow1, div_le_div_iff₀ (mul_pos (two_pow_rat_pos m)
                  (mul_pos (two_pow_rat_pos S) (two_pow_rat_pos M))) (two_pow_rat_pos m)]
                have hi_nat : i ≤ 2 ^ S * 2 ^ M := by
                  have h1 : B - A ≤ 2 ^ S := by omega
                  have h2 : L ≤ 2 ^ S * 2 ^ M := Nat.mul_le_mul_right _ h1
                  omega
                have hi_q : (i : ℚ) ≤ (2 : ℚ) ^ S * (2 : ℚ) ^ M := by exact_mod_cast hi_nat
                nlinarith [two_pow_rat_pos m]
              exact le_trans hi_le (inv_pow2_le_of_le hm)
            exact f.uniformCont _ _ p k (le_trans ha0 hpt1.1) (le_trans hpt1.2 hb1)
              hpt2.1 hpt2.2 hdist)
        rwa [List.length_range] at hbd
      have houter := list_abs_sum_le_length_mul (List.range K) _ _ hterm
      rw [List.length_range] at houter
      have hmul := mul_le_mul_of_nonneg_left houter
        (div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos (S + m + M))))
      have hkl_rat : (1 : ℚ) / (2 : ℚ) ^ (S + m + M) * ((K : ℚ) * ((L : ℚ) *
          ((1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k))) =
          (((B - A : Nat) : ℚ) / (2 : ℚ) ^ S) * ((1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k) := by
        have hpow : (2 : ℚ) ^ (S + m + M) = (2 : ℚ) ^ S * (2 : ℚ) ^ m * (2 : ℚ) ^ M := by
          rw [pow_add, pow_add]
        dsimp only [K, L]
        rw [hpow]; push_cast
        have h1 := two_pow_rat_ne_zero S
        have h2 := two_pow_rat_ne_zero m
        have h3 := two_pow_rat_ne_zero M
        field_simp [h1, h2, h3]
      rw [hkl_rat] at hmul
      have hpos_rhs : 0 ≤ (1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k := by
        have h1 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ p := div_pos zero_lt_one (two_pow_rat_pos p)
        have h2 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ k := div_pos zero_lt_one (two_pow_rat_pos k)
        linarith
      nlinarith
    -- Bound 2: `|uniformRiemannSum f A B S M k - fineSum| ≤ 1 / 2^p + 1 / 2^k`.
    have hB2 : |uniformRiemannSum f A B S M k - fineSum| ≤
        (1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k := by
      have hunif : uniformRiemannSum f A B S M k = ((1 : ℚ) / (2 : ℚ) ^ (S + m + M)) *
          ((List.range L).map fun q =>
            ((List.range K).map fun _ =>
              (f.approxEval (kfOfNatPow2 (A * 2 ^ M + q) (S + M)) k).toRat).sum).sum := by
        unfold uniformRiemannSum
        have hinner : ((List.range L).map fun q =>
            ((List.range K).map fun _ =>
              (f.approxEval (kfOfNatPow2 (A * 2 ^ M + q) (S + M)) k).toRat).sum).sum =
            (K : ℚ) * ((List.range L).map fun q =>
              (f.approxEval (kfOfNatPow2 (A * 2 ^ M + q) (S + M)) k).toRat).sum := by
          have hm1 : ((List.range L).map fun q =>
              ((List.range K).map fun _ =>
                (f.approxEval (kfOfNatPow2 (A * 2 ^ M + q) (S + M)) k).toRat).sum) =
              ((List.range L).map fun q =>
                (K : ℚ) * (f.approxEval (kfOfNatPow2 (A * 2 ^ M + q) (S + M)) k).toRat) := by
            refine List.map_congr_left fun q _ => ?_
            rw [list_sum_const_rat, List.length_range]
          rw [hm1]; clear hm1
          generalize List.range L = xs
          induction xs with
          | nil => simp
          | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hinner]
        have hpow : (2 : ℚ) ^ (S + m + M) = (2 : ℚ) ^ (S + M) * (2 : ℚ) ^ m := by
          rw [← pow_add]; congr 1; omega
        dsimp only [K, L]
        rw [hpow]; push_cast
        have h1 := two_pow_rat_ne_zero (S + M)
        have h2 := two_pow_rat_ne_zero m
        field_simp [h1, h2]
      rw [hunif]
      dsimp only [fineSum]
      rw [hKL_comm, list_range_mul_sum_rat L K, ← mul_sub, abs_mul,
        abs_of_nonneg (div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))), list_sum_sub_rat]
      have hterm : ∀ q ∈ List.range L,
          |((List.range K).map fun _ =>
              (f.approxEval (kfOfNatPow2 (A * 2 ^ M + q) (S + M)) k).toRat).sum -
           ((List.range K).map fun i => (f.approxEval (finePt (q * K + i)) k).toRat).sum| ≤
            (K : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k) := by
        intro q hq
        rw [List.mem_range] at hq
        rw [list_sum_sub_rat]
        have hbd := list_abs_sum_le_length_mul (List.range K)
          (fun i => (f.approxEval (kfOfNatPow2 (A * 2 ^ M + q) (S + M)) k).toRat -
            (f.approxEval (finePt (q * K + i)) k).toRat)
          ((1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k)
          (fun i hi => by
            rw [List.mem_range] at hi
            have hr_lt : q * K + i < K * L := by
              rw [hKL_comm]
              have h1 : (q + 1) * K ≤ L * K := Nat.mul_le_mul_right K hq
              nlinarith
            have hpt1_icc : 0 ≤ (kfOfNatPow2 (A * 2 ^ M + q) (S + M)).toRat ∧
                (kfOfNatPow2 (A * 2 ^ M + q) (S + M)).toRat ≤ 1 := by
              simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
              refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt (two_pow_rat_pos _)), ?_⟩
              rw [div_le_one (two_pow_rat_pos _)]
              have hle_nat : A * 2 ^ M + q ≤ 2 ^ (S + M) := by
                have h1 : A * 2 ^ M + (B - A) * 2 ^ M = B * 2 ^ M := by
                  rw [← Nat.add_mul, Nat.add_sub_of_le hAB]
                have h2 : B * 2 ^ M ≤ 2 ^ S * 2 ^ M := Nat.mul_le_mul_right _ hB
                rw [Nat.pow_add]; dsimp only [L] at hq; omega
              exact_mod_cast hle_nat
            have hpt2 := hfinePt_icc (q * K + i) hr_lt
            have hdist : |(kfOfNatPow2 (A * 2 ^ M + q) (S + M)).toRat - (finePt (q * K + i)).toRat| ≤
                (1 : ℚ) / (2 : ℚ) ^ (f.modulus p) := by
              have hdiff : (finePt (q * K + i)).toRat - (kfOfNatPow2 (A * 2 ^ M + q) (S + M)).toRat =
                  (i : ℚ) / (2 : ℚ) ^ (S + m + M) := by
                simp only [finePt, kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
                have hpow1 : (2 : ℚ) ^ (S + m + M) = (2 : ℚ) ^ (S + M) * (2 : ℚ) ^ m := by
                  rw [← pow_add]; congr 1; omega
                have hpow2 : (2 : ℚ) ^ (m + M) = (2 : ℚ) ^ m * (2 : ℚ) ^ M := pow_add _ _ _
                have hpow3 : (2 : ℚ) ^ (S + M) = (2 : ℚ) ^ S * (2 : ℚ) ^ M := pow_add _ _ _
                dsimp only [K]
                rw [hpow1]; push_cast
                have h1 := two_pow_rat_ne_zero (S + M)
                have h2 := two_pow_rat_ne_zero m
                rw [hpow2]
                field_simp [h1, h2]; ring
              rw [abs_sub_comm, hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg i)
                (le_of_lt (two_pow_rat_pos _)))]
              have hi_le : (i : ℚ) / (2 : ℚ) ^ (S + m + M) ≤ (1 : ℚ) / (2 : ℚ) ^ (S + M) := by
                have hpow1 : (2 : ℚ) ^ (S + m + M) = (2 : ℚ) ^ (S + M) * (2 : ℚ) ^ m := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow1, div_le_div_iff₀ (mul_pos (two_pow_rat_pos (S + M))
                  (two_pow_rat_pos m)) (two_pow_rat_pos (S + M))]
                have hi_q : (i : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast le_of_lt hi
                nlinarith [two_pow_rat_pos (S + M)]
              exact le_trans hi_le (inv_pow2_le_of_le hSM)
            exact f.uniformCont _ _ p k hpt1_icc.1 hpt1_icc.2 hpt2.1 hpt2.2 hdist)
        rwa [List.length_range] at hbd
      have houter := list_abs_sum_le_length_mul (List.range L) _ _ hterm
      rw [List.length_range] at houter
      have hmul := mul_le_mul_of_nonneg_left houter
        (div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos (S + m + M))))
      have hkl_rat : (1 : ℚ) / (2 : ℚ) ^ (S + m + M) * ((L : ℚ) * ((K : ℚ) *
          ((1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k))) =
          (((B - A : Nat) : ℚ) / (2 : ℚ) ^ S) * ((1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k) := by
        have hpow : (2 : ℚ) ^ (S + m + M) = (2 : ℚ) ^ S * (2 : ℚ) ^ m * (2 : ℚ) ^ M := by
          rw [pow_add, pow_add]
        dsimp only [K, L]
        rw [hpow]; push_cast
        have h1 := two_pow_rat_ne_zero S
        have h2 := two_pow_rat_ne_zero m
        have h3 := two_pow_rat_ne_zero M
        field_simp [h1, h2, h3]
      rw [hkl_rat] at hmul
      have hpos_rhs : 0 ≤ (1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k := by
        have h1 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ p := div_pos zero_lt_one (two_pow_rat_pos p)
        have h2 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ k := div_pos zero_lt_one (two_pow_rat_pos k)
        linarith
      nlinarith
    have htri : |riemannSumRat f a b m k - uniformRiemannSum f A B S M k| ≤
        |riemannSumRat f a b m k - fineSum| + |uniformRiemannSum f A B S M k - fineSum| := by
      have heq' : riemannSumRat f a b m k - uniformRiemannSum f A B S M k =
          (riemannSumRat f a b m k - fineSum) + (fineSum - uniformRiemannSum f A B S M k) := by ring
      rw [heq']
      have t := abs_add_le (riemannSumRat f a b m k - fineSum)
        (fineSum - uniformRiemannSum f A B S M k)
      rw [abs_sub_comm fineSum] at t
      exact t
    have hsum : (1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k +
        ((1 : ℚ) / (2 : ℚ) ^ p + (1 : ℚ) / (2 : ℚ) ^ k) =
        (2 : ℚ) / (2 : ℚ) ^ p + (2 : ℚ) / (2 : ℚ) ^ k := by ring
    linarith

/-- Exact dyadic characterization of the definite Riemann integral `I = ∫_a^b f(x) dx`:
at every precision `n`, `I.approx n` agrees with every sufficiently fine dyadic Riemann sum
(`m ≥ f.modulus (n + 3)`, `k ≥ n + 3`) to within `1 / 2^n`. -/
def IsIntervalIntegral (f : PolyTimeRealFn) (a b : KFDyadic) (I : DyadicReal) : Prop :=
  ∀ (n m k : Nat), f.modulus (n + 3) ≤ m → n + 3 ≤ k →
    |(I.approx n).toRat - riemannSumRat f a b m k| ≤ (1 : ℚ) / (2 : ℚ) ^ n

/-- Uniqueness of `IsIntervalIntegral` up to `DyadicReal.Equiv`. -/
theorem isIntervalIntegral_unique (f : PolyTimeRealFn) (a b : KFDyadic) {I₁ I₂ : DyadicReal}
    (h₁ : IsIntervalIntegral f a b I₁) (h₂ : IsIntervalIntegral f a b I₂) :
    I₁.Equiv I₂ := by
  intro k
  refine ⟨k + 1, fun n hn => ?_⟩
  set m := f.modulus (n + 3)
  have e1 := h₁ n m (n + 3) le_rfl le_rfl
  have e2 := h₂ n m (n + 3) le_rfl le_rfl
  have htri : |(I₁.approx n).toRat - (I₂.approx n).toRat| ≤
      |(I₁.approx n).toRat - riemannSumRat f a b m (n + 3)| +
      |(I₂.approx n).toRat - riemannSumRat f a b m (n + 3)| := by
    have heq : (I₁.approx n).toRat - (I₂.approx n).toRat =
        ((I₁.approx n).toRat - riemannSumRat f a b m (n + 3)) +
        (riemannSumRat f a b m (n + 3) - (I₂.approx n).toRat) := by ring
    rw [heq]
    have t := abs_add_le ((I₁.approx n).toRat - riemannSumRat f a b m (n + 3))
      (riemannSumRat f a b m (n + 3) - (I₂.approx n).toRat)
    rw [abs_sub_comm (riemannSumRat f a b m (n + 3))] at t
    exact t
  have h2 : (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ n ≤ (1 : ℚ) / (2 : ℚ) ^ k := by
    have hp : (1 : ℚ) / (2 : ℚ) ^ n ≤ (1 : ℚ) / (2 : ℚ) ^ (k + 1) := inv_pow2_le_of_le hn
    have hsum : (1 : ℚ) / (2 : ℚ) ^ (k + 1) + (1 : ℚ) / (2 : ℚ) ^ (k + 1) =
        (1 : ℚ) / (2 : ℚ) ^ k := by rw [pow_succ]; ring
    linarith
  linarith

/-- Difference `DyadicReal` `Ib - Ia` sampled at precision `n + 3` for interval-integral additivity. -/
def diffDyadicReal (Ib Ia : DyadicReal) : DyadicReal where
  approx n := (Ib.approx (n + 3)).sub (Ia.approx (n + 3))
  cauchy n₁ n₂ := by
    simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub]
    have hb := Ib.cauchy (n₁ + 3) (n₂ + 3)
    have ha := Ia.cauchy (n₁ + 3) (n₂ + 3)
    have htri : |((Ib.approx (n₁ + 3)).toRat - (Ia.approx (n₁ + 3)).toRat) -
        ((Ib.approx (n₂ + 3)).toRat - (Ia.approx (n₂ + 3)).toRat)| ≤
        |(Ib.approx (n₁ + 3)).toRat - (Ib.approx (n₂ + 3)).toRat| +
        |(Ia.approx (n₁ + 3)).toRat - (Ia.approx (n₂ + 3)).toRat| := by
      have heq : ((Ib.approx (n₁ + 3)).toRat - (Ia.approx (n₁ + 3)).toRat) -
          ((Ib.approx (n₂ + 3)).toRat - (Ia.approx (n₂ + 3)).toRat) =
          ((Ib.approx (n₁ + 3)).toRat - (Ib.approx (n₂ + 3)).toRat) +
          ((Ia.approx (n₂ + 3)).toRat - (Ia.approx (n₁ + 3)).toRat) := by ring
      rw [heq]
      have t := abs_add_le ((Ib.approx (n₁ + 3)).toRat - (Ib.approx (n₂ + 3)).toRat)
        ((Ia.approx (n₂ + 3)).toRat - (Ia.approx (n₁ + 3)).toRat)
      rw [abs_sub_comm (Ia.approx (n₂ + 3)).toRat] at t
      exact t
    have hmin : min (n₁ + 3) (n₂ + 3) = min n₁ n₂ + 3 := by omega
    rw [hmin] at hb ha
    have hle : (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 3) + (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 3) ≤
        (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂) := by
      have hp : (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 3) ≤ (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 1) :=
        inv_pow2_le_of_le (by omega)
      have hsum : (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 1) + (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 1) =
          (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂) := by rw [pow_succ]; ring
      linarith
    linarith

/-- Riemann-integral additivity (`∫_0^b f - ∫_0^a f = ∫_a^b f`) for all dyadic `0 ≤ a ≤ b ≤ 1`. -/
theorem isIntervalIntegral_add (f : PolyTimeRealFn) {a b : KFDyadic}
    (ha0 : 0 ≤ a.toRat) (hab : a.toRat ≤ b.toRat) (hb1 : b.toRat ≤ 1)
    {Ia Ib : DyadicReal}
    (hIa : IsIntervalIntegral f kfZero a Ia) (hIb : IsIntervalIntegral f kfZero b Ib) :
    IsIntervalIntegral f a b (diffDyadicReal Ib Ia) := by
  intro n m k hm hk
  set S := max a.prec b.prec
  have ha_num : 0 ≤ a.num := by
    have hp := two_pow_rat_pos a.prec
    have hq : (0 : ℚ) ≤ (a.num : ℚ) := by
      have := mul_nonneg ha0 (le_of_lt hp)
      simpa [KF82DyadicRealAndPolyFnCore.Dyadic.toRat, div_mul_cancel₀ _ (ne_of_gt hp)] using this
    exact_mod_cast hq
  have hb_num : 0 ≤ b.num := by
    have hb0 : 0 ≤ b.toRat := le_trans ha0 hab
    have hp := two_pow_rat_pos b.prec
    have hq : (0 : ℚ) ≤ (b.num : ℚ) := by
      have := mul_nonneg hb0 (le_of_lt hp)
      simpa [KF82DyadicRealAndPolyFnCore.Dyadic.toRat, div_mul_cancel₀ _ (ne_of_gt hp)] using this
    exact_mod_cast hq
  set A := a.num.toNat * 2 ^ (S - a.prec)
  set B := b.num.toNat * 2 ^ (S - b.prec)
  have ha_eq : a.toRat = (A : ℚ) / (2 : ℚ) ^ S := by
    simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat, A]
    have hnum_e : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg ha_num
    have hnum_q : (a.num.toNat : ℚ) = (a.num : ℚ) := by rw [← Int.cast_natCast, hnum_e]
    have hpow : (2 : ℚ) ^ S = (2 : ℚ) ^ a.prec * (2 : ℚ) ^ (S - a.prec) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
    rw [Nat.cast_mul, hnum_q, hpow]; push_cast
    have h1 := two_pow_rat_ne_zero a.prec
    have h2 := two_pow_rat_ne_zero (S - a.prec)
    field_simp [h1, h2]
  have hb_eq : b.toRat = (B : ℚ) / (2 : ℚ) ^ S := by
    simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat, B]
    have hnum_e : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg hb_num
    have hnum_q : (b.num.toNat : ℚ) = (b.num : ℚ) := by rw [← Int.cast_natCast, hnum_e]
    have hpow : (2 : ℚ) ^ S = (2 : ℚ) ^ b.prec * (2 : ℚ) ^ (S - b.prec) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
    rw [Nat.cast_mul, hnum_q, hpow]; push_cast
    have h1 := two_pow_rat_ne_zero b.prec
    have h2 := two_pow_rat_ne_zero (S - b.prec)
    field_simp [h1, h2]
  have h0_eq : kfZero.toRat = ((0 : Nat) : ℚ) / (2 : ℚ) ^ S := by simp [kfZero]
  have hAB : A ≤ B := by
    rw [ha_eq, hb_eq, div_le_div_iff_of_pos_right (two_pow_rat_pos S)] at hab
    exact_mod_cast hab
  have hB : B ≤ 2 ^ S := by
    rw [hb_eq, div_le_one (two_pow_rat_pos S)] at hb1
    exact_mod_cast hb1
  have hA : A ≤ 2 ^ S := le_trans hAB hB
  set m' := max m (f.modulus (n + 6))
  set k' := max k (n + 6)
  set M := f.modulus (n + 6)
  have hm'_ge_m : f.modulus (n + 3) ≤ m' := le_trans hm (le_max_left _ _)
  have hm'_ge_6 : f.modulus (n + 6) ≤ m' := le_max_right _ _
  have hk'_ge_3 : n + 3 ≤ k' := le_trans hk (le_max_left _ _)
  have hk'_ge_6 : n + 6 ≤ k' := le_max_right _ _
  have hcauchy := riemannSumRat_cauchy f ha0 hab hb1 hm hm'_ge_m hk hk'_ge_3
  have eIb := hIb (n + 3) m' k' hm'_ge_6 hk'_ge_6
  have eIa := hIa (n + 3) m' k' hm'_ge_6 hk'_ge_6
  have hSM : f.modulus (n + 6) ≤ S + M := Nat.le_add_left M S
  have eUb := riemannSumRat_sub_uniformRiemannSum f (M := M) (k := k')
    h0_eq hb_eq (Nat.zero_le B) hB hm'_ge_6 hSM
  have eUa := riemannSumRat_sub_uniformRiemannSum f (M := M) (k := k')
    h0_eq ha_eq (Nat.zero_le A) hA hm'_ge_6 hSM
  have eUab := riemannSumRat_sub_uniformRiemannSum f (M := M) (k := k')
    ha_eq hb_eq hAB hB hm'_ge_6 hSM
  have hUadd := uniformRiemannSum_add f hAB S M k'
  have hk6 : (2 : ℚ) / (2 : ℚ) ^ k' ≤ (2 : ℚ) / (2 : ℚ) ^ (n + 6) :=
    div_le_div_of_nonneg_left (by norm_num) (two_pow_rat_pos (n + 6))
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk'_ge_6)
  simp only [diffDyadicReal, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub]
  have hsplit : ((Ib.approx (n + 3)).toRat - (Ia.approx (n + 3)).toRat) - riemannSumRat f a b m k =
      ((Ib.approx (n + 3)).toRat - riemannSumRat f kfZero b m' k') -
      ((Ia.approx (n + 3)).toRat - riemannSumRat f kfZero a m' k') +
      (riemannSumRat f kfZero b m' k' - uniformRiemannSum f 0 B S M k') -
      (riemannSumRat f kfZero a m' k' - uniformRiemannSum f 0 A S M k') -
      (riemannSumRat f a b m' k' - uniformRiemannSum f A B S M k') +
      (riemannSumRat f a b m' k' - riemannSumRat f a b m k) := by linarith
  have htri : |((Ib.approx (n + 3)).toRat - (Ia.approx (n + 3)).toRat) - riemannSumRat f a b m k| ≤
      |(Ib.approx (n + 3)).toRat - riemannSumRat f kfZero b m' k'| +
      |(Ia.approx (n + 3)).toRat - riemannSumRat f kfZero a m' k'| +
      |riemannSumRat f kfZero b m' k' - uniformRiemannSum f 0 B S M k'| +
      |riemannSumRat f kfZero a m' k' - uniformRiemannSum f 0 A S M k'| +
      |riemannSumRat f a b m' k' - uniformRiemannSum f A B S M k'| +
      |riemannSumRat f a b m k - riemannSumRat f a b m' k'| := by
    rw [hsplit]
    have h_abs_sub : ∀ x y : ℚ, |x - y| ≤ |x| + |y| := fun x y => by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
    have t1 := abs_add_le
      (((Ib.approx (n + 3)).toRat - riemannSumRat f kfZero b m' k') -
       ((Ia.approx (n + 3)).toRat - riemannSumRat f kfZero a m' k') +
       (riemannSumRat f kfZero b m' k' - uniformRiemannSum f 0 B S M k') -
       (riemannSumRat f kfZero a m' k' - uniformRiemannSum f 0 A S M k') -
       (riemannSumRat f a b m' k' - uniformRiemannSum f A B S M k'))
      (riemannSumRat f a b m' k' - riemannSumRat f a b m k)
    have t2 := h_abs_sub
      (((Ib.approx (n + 3)).toRat - riemannSumRat f kfZero b m' k') -
       ((Ia.approx (n + 3)).toRat - riemannSumRat f kfZero a m' k') +
       (riemannSumRat f kfZero b m' k' - uniformRiemannSum f 0 B S M k') -
       (riemannSumRat f kfZero a m' k' - uniformRiemannSum f 0 A S M k'))
      (riemannSumRat f a b m' k' - uniformRiemannSum f A B S M k')
    have t3 := h_abs_sub
      (((Ib.approx (n + 3)).toRat - riemannSumRat f kfZero b m' k') -
       ((Ia.approx (n + 3)).toRat - riemannSumRat f kfZero a m' k') +
       (riemannSumRat f kfZero b m' k' - uniformRiemannSum f 0 B S M k'))
      (riemannSumRat f kfZero a m' k' - uniformRiemannSum f 0 A S M k')
    have t4 := abs_add_le
      (((Ib.approx (n + 3)).toRat - riemannSumRat f kfZero b m' k') -
       ((Ia.approx (n + 3)).toRat - riemannSumRat f kfZero a m' k'))
      (riemannSumRat f kfZero b m' k' - uniformRiemannSum f 0 B S M k')
    have t5 := h_abs_sub
      ((Ib.approx (n + 3)).toRat - riemannSumRat f kfZero b m' k')
      ((Ia.approx (n + 3)).toRat - riemannSumRat f kfZero a m' k')
    rw [abs_sub_comm (riemannSumRat f a b m' k')] at t1
    linarith
  have h52 : (5 : ℚ) / (2 : ℚ) ^ (n + 3) + (12 : ℚ) / (2 : ℚ) ^ (n + 6) ≤ (1 : ℚ) / (2 : ℚ) ^ n := by
    have h8 : (5 : ℚ) / (2 : ℚ) ^ (n + 3) = (40 : ℚ) / (2 : ℚ) ^ (n + 6) := by
      have : n + 6 = (n + 3) + 3 := by omega
      rw [this, pow_add]; norm_num; ring
    have h64 : (1 : ℚ) / (2 : ℚ) ^ n = (64 : ℚ) / (2 : ℚ) ^ (n + 6) := by
      rw [pow_add]; norm_num; ring
    have hsum : (40 : ℚ) / (2 : ℚ) ^ (n + 6) + (12 : ℚ) / (2 : ℚ) ^ (n + 6) =
        (52 : ℚ) / (2 : ℚ) ^ (n + 6) := by ring
    have hle52 : (52 : ℚ) / (2 : ℚ) ^ (n + 6) ≤ (64 : ℚ) / (2 : ℚ) ^ (n + 6) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt (two_pow_rat_pos _))
    linarith
  have hcomb : (1 : ℚ) / (2 : ℚ) ^ (n + 3) + (1 : ℚ) / (2 : ℚ) ^ (n + 3) +
      ((1 : ℚ) / (2 : ℚ) ^ (n + 3) + (2 : ℚ) / (2 : ℚ) ^ (n + 3)) =
      (5 : ℚ) / (2 : ℚ) ^ (n + 3) := by ring
  have hcomb2 : (2 : ℚ) / (2 : ℚ) ^ (n + 6) + (2 : ℚ) / (2 : ℚ) ^ (n + 6) +
      ((2 : ℚ) / (2 : ℚ) ^ (n + 6) + (2 : ℚ) / (2 : ℚ) ^ (n + 6)) +
      ((2 : ℚ) / (2 : ℚ) ^ (n + 6) + (2 : ℚ) / (2 : ℚ) ^ (n + 6)) =
      (12 : ℚ) / (2 : ℚ) ^ (n + 6) := by ring
  linarith

/-- Polynomial-time indefinite Riemann integration `F(t) = ∫_0^t f(x) dx` for `t ∈ [0, 1]`. -/
def PolyTimeIndefIntegral (f : PolyTimeRealFn) : Prop :=
  ∃ intW : Word → Word, PolyWordFn intW ∧
    ∀ (t : KFDyadic), 0 ≤ t.toRat → t.toRat ≤ 1 →
      ∃ I : DyadicReal, IsIntervalIntegral f kfZero t I ∧
        ∀ n : Nat, intW (pairWord (encodeDyadic t) (List.replicate n true)) =
          encodeDyadic (I.approx n)

/-- Polynomial-time parametric interval integration `G(a, b) = ∫_a^b f(x) dx` for `0 ≤ a ≤ b ≤ 1`. -/
def PolyTimeIntervalIntegral (f : PolyTimeRealFn) : Prop :=
  ∃ intW : Word → Word, PolyWordFn intW ∧
    ∀ (a b : KFDyadic), 0 ≤ a.toRat → a.toRat ≤ b.toRat → b.toRat ≤ 1 →
      ∃ I : DyadicReal, IsIntervalIntegral f a b I ∧
        ∀ n : Nat, intW (pairWord (pairWord (encodeDyadic a) (encodeDyadic b))
          (List.replicate n true)) = encodeDyadic (I.approx n)

/-- Polynomial-time definite Riemann integration `∫_0^1 f(x) dx` as a `PolyTimeReal`. -/
def PolyTimeDefIntegral (f : PolyTimeRealFn) : Prop :=
  ∃ I : DyadicReal, IsIntervalIntegral f kfZero kfOne I ∧ PolyTimeReal I

/-- Indefinite integration `F(t) = ∫_0^t f` is equivalent to parametric interval integration
`∫_a^b f` via `∫_a^b f = F(b) - F(a)`. -/
theorem polyTimeIndefIntegral_iff_intervalIntegral (f : PolyTimeRealFn) :
    PolyTimeIndefIntegral f ↔ PolyTimeIntervalIntegral f := by
  constructor
  · rintro ⟨intW, hintP, hspec⟩
    have hintC : CorePolyTimeFn intW := (polyWordFn_iff_corePolyTimeFn _).mp hintP
    let n3Fn : Word → Word := fun p => true :: true :: true :: sndWord p
    have hn3 : CorePolyTimeFn n3Fn :=
      core_consBit_of (core_consBit_of (core_consBit_of core_snd true) true) true
    let aFn : Word → Word := fun p => fstWord (fstWord p)
    let bFn : Word → Word := fun p => sndWord (fstWord p)
    have haC : CorePolyTimeFn aFn := core_fst_of core_fst
    have hbC : CorePolyTimeFn bFn := core_snd_of core_fst
    let ivW : Word → Word := fun p =>
      subDyadicW (intW (pairWord (bFn p) (n3Fn p))) (intW (pairWord (aFn p) (n3Fn p)))
    have hivC : CorePolyTimeFn ivW :=
      core_subDyadicW_of (core_comp hintC (core_pair hbC hn3))
        (core_comp hintC (core_pair haC hn3))
    refine ⟨ivW, (polyWordFn_iff_corePolyTimeFn _).mpr hivC, fun a b ha0 hab hb1 => ?_⟩
    obtain ⟨Ia, hIa, hIaeq⟩ := hspec a ha0 (le_trans hab hb1)
    obtain ⟨Ib, hIb, hIbeq⟩ := hspec b (le_trans ha0 hab) hb1
    refine ⟨diffDyadicReal Ib Ia, isIntervalIntegral_add f ha0 hab hb1 hIa hIb, fun n => ?_⟩
    have hn3_eq : n3Fn (pairWord (pairWord (encodeDyadic a) (encodeDyadic b))
        (List.replicate n true)) = List.replicate (n + 3) true := by
      simp [n3Fn, List.replicate_succ]
    dsimp only [ivW, aFn, bFn]
    rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, hn3_eq, hIbeq, hIaeq, subDyadicW_spec]
    rfl
  · rintro ⟨ivW, hivP, hspec⟩
    have hivC : CorePolyTimeFn ivW := (polyWordFn_iff_corePolyTimeFn _).mp hivP
    let intW : Word → Word := fun p =>
      ivW (pairWord (pairWord (encodeDyadic kfZero) (fstWord p)) (sndWord p))
    have hintC : CorePolyTimeFn intW :=
      core_comp hivC (core_pair (core_pair (core_const _) core_fst) core_snd)
    refine ⟨intW, (polyWordFn_iff_corePolyTimeFn _).mpr hintC, fun t ht0 ht1 => ?_⟩
    have h00 : (0 : ℚ) ≤ kfZero.toRat := by simp [kfZero]
    have h0t : kfZero.toRat ≤ t.toRat := by simpa [kfZero] using ht0
    obtain ⟨I, hI, hIeq⟩ := hspec kfZero t h00 h0t ht1
    refine ⟨I, hI, fun n => ?_⟩
    dsimp only [intW]
    rw [fstWord_pairWord, sndWord_pairWord, hIeq]

/-- Indefinite integration immediately implies polynomial-time definite integration on `[0, 1]`. -/
theorem polyTimeIndefIntegral_implies_defIntegral {f : PolyTimeRealFn}
    (h : PolyTimeIndefIntegral f) : PolyTimeDefIntegral f := by
  obtain ⟨intW, hintP, hspec⟩ := h
  have h10 : (0 : ℚ) ≤ kfOne.toRat := by simp [kfOne]
  have h11 : kfOne.toRat ≤ 1 := by simp [kfOne]
  obtain ⟨I, hI, hIeq⟩ := hspec kfOne h10 h11
  have hintC : CorePolyTimeFn intW := (polyWordFn_iff_corePolyTimeFn _).mp hintP
  let gW : Word → Word := fun u => intW (pairWord (encodeDyadic kfOne) u)
  have hgC : CorePolyTimeFn gW := core_comp hintC (core_pair (core_const _) core_id)
  exact ⟨I, hI, gW, (polyWordFn_iff_corePolyTimeFn _).mpr hgC, hIeq⟩

/-- Discrete `#P`-sum approximation `S(t, n) = ∑_{j < 2^m} ⌊2^k · f(j·t / 2^m, k)⌋`
(`k = n + 5`, `m = f.modulus k`). -/
def integralGridSum (f : PolyTimeRealFn) (t : KFDyadic) (n : Nat) : Nat :=
  let k := n + 5
  let m := f.modulus k
  ((List.range (2 ^ m)).map fun j =>
    floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m j) k) k).sum

/-- `DyadicReal` constructed from `integralGridSum f t n * t.num.natAbs / 2^(m + k + t.prec)`. -/
def integralGridReal (f : PolyTimeRealFn) (t : KFDyadic) (ht0 : 0 ≤ t.toRat) (ht1 : t.toRat ≤ 1) :
    DyadicReal where
  approx n :=
    kfOfNatPow2 (integralGridSum f t n * t.num.natAbs) (f.modulus (n + 5) + (n + 5) + t.prec)
  cauchy n₁ n₂ := by
    have ht_num : 0 ≤ t.num := by
      have hp := two_pow_rat_pos t.prec
      have hq : (0 : ℚ) ≤ (t.num : ℚ) := by
        have := mul_nonneg ht0 (le_of_lt hp)
        simpa [KF82DyadicRealAndPolyFnCore.Dyadic.toRat, div_mul_cancel₀ _ (ne_of_gt hp)] using this
      exact_mod_cast hq
    have happrox_err : ∀ p : Nat,
        |(kfOfNatPow2 (integralGridSum f t p * t.num.natAbs)
            (f.modulus (p + 5) + (p + 5) + t.prec)).toRat -
          riemannSumRat f kfZero t (f.modulus (p + 5)) (p + 5)| ≤
          (1 : ℚ) / (2 : ℚ) ^ (p + 5) := by
      intro p
      set k := p + 5
      set m := f.modulus k
      simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2,
        riemannSumRat, kfZero, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_zero, sub_zero]
      have ht_rat : t.toRat = (t.num.natAbs : ℚ) / (2 : ℚ) ^ t.prec := by
        simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat]
        have he : (t.num.natAbs : Int) = t.num := Int.natAbs_of_nonneg ht_num
        have hq : (t.num.natAbs : ℚ) = (t.num : ℚ) := by rw [← Int.cast_natCast, he]
        rw [hq]
      have hcast_sum : ((integralGridSum f t p : Nat) : ℚ) =
          ((List.range (2 ^ m)).map fun j =>
            ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m j) k) k : Nat) : ℚ)).sum := by
        unfold integralGridSum
        dsimp only [m, k]
        generalize List.range (2 ^ f.modulus (p + 5)) = xs
        induction xs with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      have hlhs : ((integralGridSum f t p * t.num.natAbs : Nat) : ℚ) /
          (2 : ℚ) ^ (m + k + t.prec) =
          (t.toRat / (2 : ℚ) ^ m) *
          ((List.range (2 ^ m)).map fun j =>
            ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m j) k) k : Nat) : ℚ) /
              (2 : ℚ) ^ k).sum := by
        rw [Nat.cast_mul, hcast_sum, ht_rat]
        have hpull : ∀ (l : List Nat) (g : Nat → ℚ),
            (l.map fun j => g j / (2 : ℚ) ^ k).sum = (l.map g).sum / (2 : ℚ) ^ k := by
          intro l g
          induction l with
          | nil => simp
          | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hpull, pow_add, pow_add]
        have h1 := two_pow_rat_ne_zero m
        have h2 := two_pow_rat_ne_zero k
        have h3 := two_pow_rat_ne_zero t.prec
        field_simp [h1, h2, h3]
      rw [hlhs, ← mul_sub, abs_mul,
        abs_of_nonneg (div_nonneg ht0 (le_of_lt (two_pow_rat_pos m))), list_sum_sub_rat]
      have hbd := list_abs_sum_le_length_mul (List.range (2 ^ m))
        (fun j => ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m j) k) k : Nat) : ℚ) /
          (2 : ℚ) ^ k - (f.approxEval (dyadicGridPt kfZero t m j) k).toRat)
        ((1 : ℚ) / (2 : ℚ) ^ k)
        (fun j _ => by
          have hsp := floorDyadicScaled_spec
            (f.inRange (dyadicGridPt kfZero t m j) k).1 k
          rw [abs_le]
          have hadd : ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m j) k) k + 1 : Nat) : ℚ) /
              (2 : ℚ) ^ k =
              ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m j) k) k : Nat) : ℚ) /
                (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k := by push_cast; ring
          constructor <;> linarith)
      rw [List.length_range] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd (div_nonneg ht0 (le_of_lt (two_pow_rat_pos m)))
      have hcancel : t.toRat / (2 : ℚ) ^ m * (((2 ^ m : Nat) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k)) =
          t.toRat * ((1 : ℚ) / (2 : ℚ) ^ k) := by
        push_cast; have hnz := two_pow_rat_ne_zero m; field_simp [hnz]
      rw [hcancel] at hmul
      have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ k := div_pos zero_lt_one (two_pow_rat_pos k)
      nlinarith
    wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
    · rw [abs_sub_comm, min_comm]; exact this n₂ n₁ (Nat.le_of_not_le hle)
    rw [min_eq_left hle]
    have e1 := happrox_err n₁
    have e2 := happrox_err n₂
    have h00 : (0 : ℚ) ≤ kfZero.toRat := by simp [kfZero]
    have h0t : kfZero.toRat ≤ t.toRat := by simpa [kfZero] using ht0
    have hc := riemannSumRat_cauchy f h00 h0t ht1
      (f.modulus_mono (by omega : n₁ + 3 ≤ n₁ + 5))
      (f.modulus_mono (by omega : n₁ + 3 ≤ n₂ + 5))
      (by omega : n₁ + 3 ≤ n₁ + 5) (by omega : n₁ + 3 ≤ n₂ + 5)
    have htri : |(kfOfNatPow2 (integralGridSum f t n₁ * t.num.natAbs)
          (f.modulus (n₁ + 5) + (n₁ + 5) + t.prec)).toRat -
        (kfOfNatPow2 (integralGridSum f t n₂ * t.num.natAbs)
          (f.modulus (n₂ + 5) + (n₂ + 5) + t.prec)).toRat| ≤
        |(kfOfNatPow2 (integralGridSum f t n₁ * t.num.natAbs)
          (f.modulus (n₁ + 5) + (n₁ + 5) + t.prec)).toRat -
          riemannSumRat f kfZero t (f.modulus (n₁ + 5)) (n₁ + 5)| +
        |riemannSumRat f kfZero t (f.modulus (n₁ + 5)) (n₁ + 5) -
          riemannSumRat f kfZero t (f.modulus (n₂ + 5)) (n₂ + 5)| +
        |(kfOfNatPow2 (integralGridSum f t n₂ * t.num.natAbs)
          (f.modulus (n₂ + 5) + (n₂ + 5) + t.prec)).toRat -
          riemannSumRat f kfZero t (f.modulus (n₂ + 5)) (n₂ + 5)| := by
      set A := (kfOfNatPow2 (integralGridSum f t n₁ * t.num.natAbs)
          (f.modulus (n₁ + 5) + (n₁ + 5) + t.prec)).toRat
      set B := (kfOfNatPow2 (integralGridSum f t n₂ * t.num.natAbs)
          (f.modulus (n₂ + 5) + (n₂ + 5) + t.prec)).toRat
      set R1 := riemannSumRat f kfZero t (f.modulus (n₁ + 5)) (n₁ + 5)
      set R2 := riemannSumRat f kfZero t (f.modulus (n₂ + 5)) (n₂ + 5)
      have heq : A - B = (A - R1) + ((R1 - R2) + (R2 - B)) := by ring
      rw [heq]
      have t1 := abs_add_le (A - R1) ((R1 - R2) + (R2 - B))
      have t2 := abs_add_le (R1 - R2) (R2 - B)
      rw [abs_sub_comm R2 B] at t2
      linarith
    have he2' : (1 : ℚ) / (2 : ℚ) ^ (n₂ + 5) ≤ (1 : ℚ) / (2 : ℚ) ^ (n₁ + 5) :=
      inv_pow2_le_of_le (by omega)
    have h14 : (1 : ℚ) / (2 : ℚ) ^ (n₁ + 5) + ((1 : ℚ) / (2 : ℚ) ^ (n₁ + 3) +
        (2 : ℚ) / (2 : ℚ) ^ (n₁ + 3)) + (1 : ℚ) / (2 : ℚ) ^ (n₁ + 5) ≤
        (1 : ℚ) / (2 : ℚ) ^ n₁ := by
      have h32 : (1 : ℚ) / (2 : ℚ) ^ n₁ = (32 : ℚ) / (2 : ℚ) ^ (n₁ + 5) := by
        rw [pow_add]; norm_num; ring
      have h12 : (1 : ℚ) / (2 : ℚ) ^ (n₁ + 3) + (2 : ℚ) / (2 : ℚ) ^ (n₁ + 3) =
          (12 : ℚ) / (2 : ℚ) ^ (n₁ + 5) := by
        have : n₁ + 5 = (n₁ + 3) + 2 := by omega
        rw [this, pow_add]; norm_num; ring
      have h14' : (1 : ℚ) / (2 : ℚ) ^ (n₁ + 5) + (12 : ℚ) / (2 : ℚ) ^ (n₁ + 5) +
          (1 : ℚ) / (2 : ℚ) ^ (n₁ + 5) = (14 : ℚ) / (2 : ℚ) ^ (n₁ + 5) := by ring
      have hle14 : (14 : ℚ) / (2 : ℚ) ^ (n₁ + 5) ≤ (32 : ℚ) / (2 : ℚ) ^ (n₁ + 5) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt (two_pow_rat_pos _))
      linarith
    linarith

/-- `integralGridReal f t` satisfies `IsIntervalIntegral f kfZero t`. -/
theorem integralGridReal_isIntervalIntegral (f : PolyTimeRealFn) {t : KFDyadic}
    (ht0 : 0 ≤ t.toRat) (ht1 : t.toRat ≤ 1) :
    IsIntervalIntegral f kfZero t (integralGridReal f t ht0 ht1) := by
  intro n m k hm hk
  have ht_num : 0 ≤ t.num := by
    have hp := two_pow_rat_pos t.prec
    have hq : (0 : ℚ) ≤ (t.num : ℚ) := by
      have := mul_nonneg ht0 (le_of_lt hp)
      simpa [KF82DyadicRealAndPolyFnCore.Dyadic.toRat, div_mul_cancel₀ _ (ne_of_gt hp)] using this
    exact_mod_cast hq
  set k₀ := n + 5
  set m₀ := f.modulus k₀
  have herr0 : |((integralGridReal f t ht0 ht1).approx n).toRat -
      riemannSumRat f kfZero t m₀ k₀| ≤ (1 : ℚ) / (2 : ℚ) ^ k₀ := by
    simp only [integralGridReal, kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2,
      riemannSumRat, kfZero, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_zero, sub_zero]
    have ht_rat : t.toRat = (t.num.natAbs : ℚ) / (2 : ℚ) ^ t.prec := by
      simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat]
      have he : (t.num.natAbs : Int) = t.num := Int.natAbs_of_nonneg ht_num
      have hq : (t.num.natAbs : ℚ) = (t.num : ℚ) := by rw [← Int.cast_natCast, he]
      rw [hq]
    have hcast_sum : ((integralGridSum f t n : Nat) : ℚ) =
        ((List.range (2 ^ m₀)).map fun j =>
          ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m₀ j) k₀) k₀ : Nat) : ℚ)).sum := by
      unfold integralGridSum
      dsimp only [m₀, k₀]
      generalize List.range (2 ^ f.modulus (n + 5)) = xs
      induction xs with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    have hlhs : ((integralGridSum f t n * t.num.natAbs : Nat) : ℚ) /
        (2 : ℚ) ^ (m₀ + k₀ + t.prec) =
        (t.toRat / (2 : ℚ) ^ m₀) *
        ((List.range (2 ^ m₀)).map fun j =>
          ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m₀ j) k₀) k₀ : Nat) : ℚ) /
            (2 : ℚ) ^ k₀).sum := by
      rw [Nat.cast_mul, hcast_sum, ht_rat]
      have hpull : ∀ (l : List Nat) (g : Nat → ℚ),
          (l.map fun j => g j / (2 : ℚ) ^ k₀).sum = (l.map g).sum / (2 : ℚ) ^ k₀ := by
        intro l g
        induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hpull, pow_add, pow_add]
      have h1 := two_pow_rat_ne_zero m₀
      have h2 := two_pow_rat_ne_zero k₀
      have h3 := two_pow_rat_ne_zero t.prec
      field_simp [h1, h2, h3]
    rw [hlhs, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg ht0 (le_of_lt (two_pow_rat_pos m₀))), list_sum_sub_rat]
    have hbd := list_abs_sum_le_length_mul (List.range (2 ^ m₀))
      (fun j => ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m₀ j) k₀) k₀ : Nat) : ℚ) /
        (2 : ℚ) ^ k₀ - (f.approxEval (dyadicGridPt kfZero t m₀ j) k₀).toRat)
      ((1 : ℚ) / (2 : ℚ) ^ k₀)
      (fun j _ => by
        have hsp := floorDyadicScaled_spec
          (f.inRange (dyadicGridPt kfZero t m₀ j) k₀).1 k₀
        rw [abs_le]
        have hadd : ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m₀ j) k₀) k₀ + 1 : Nat) : ℚ) /
            (2 : ℚ) ^ k₀ =
            ((floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m₀ j) k₀) k₀ : Nat) : ℚ) /
              (2 : ℚ) ^ k₀ + (1 : ℚ) / (2 : ℚ) ^ k₀ := by push_cast; ring
        constructor <;> linarith)
    rw [List.length_range] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (div_nonneg ht0 (le_of_lt (two_pow_rat_pos m₀)))
    have hcancel : t.toRat / (2 : ℚ) ^ m₀ * (((2 ^ m₀ : Nat) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k₀)) =
        t.toRat * ((1 : ℚ) / (2 : ℚ) ^ k₀) := by
      push_cast; have hnz := two_pow_rat_ne_zero m₀; field_simp [hnz]
    rw [hcancel] at hmul
    have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ k₀ := div_pos zero_lt_one (two_pow_rat_pos k₀)
    nlinarith
  have h00 : (0 : ℚ) ≤ kfZero.toRat := by simp [kfZero]
  have h0t : kfZero.toRat ≤ t.toRat := by simpa [kfZero] using ht0
  have hc := riemannSumRat_cauchy f h00 h0t ht1
    (f.modulus_mono (by omega : n + 3 ≤ k₀)) hm (by omega : n + 3 ≤ k₀) hk
  have htri : |((integralGridReal f t ht0 ht1).approx n).toRat - riemannSumRat f kfZero t m k| ≤
      |((integralGridReal f t ht0 ht1).approx n).toRat - riemannSumRat f kfZero t m₀ k₀| +
      |riemannSumRat f kfZero t m₀ k₀ - riemannSumRat f kfZero t m k| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (((integralGridReal f t ht0 ht1).approx n).toRat - riemannSumRat f kfZero t m₀ k₀)
      (riemannSumRat f kfZero t m₀ k₀ - riemannSumRat f kfZero t m k)
  have h13 : (1 : ℚ) / (2 : ℚ) ^ k₀ + ((1 : ℚ) / (2 : ℚ) ^ (n + 3) +
      (2 : ℚ) / (2 : ℚ) ^ (n + 3)) ≤ (1 : ℚ) / (2 : ℚ) ^ n := by
    have h32 : (1 : ℚ) / (2 : ℚ) ^ n = (32 : ℚ) / (2 : ℚ) ^ (n + 5) := by
      rw [pow_add]; norm_num; ring
    have h12 : (1 : ℚ) / (2 : ℚ) ^ (n + 3) + (2 : ℚ) / (2 : ℚ) ^ (n + 3) =
        (12 : ℚ) / (2 : ℚ) ^ (n + 5) := by
      have : n + 5 = (n + 3) + 2 := by omega
      rw [this, pow_add]; norm_num; ring
    have h13' : (1 : ℚ) / (2 : ℚ) ^ (n + 5) + (12 : ℚ) / (2 : ℚ) ^ (n + 5) =
        (13 : ℚ) / (2 : ℚ) ^ (n + 5) := by ring
    have hle13 : (13 : ℚ) / (2 : ℚ) ^ (n + 5) ≤ (32 : ℚ) / (2 : ℚ) ^ (n + 5) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt (two_pow_rat_pos _))
    dsimp only [k₀]; linarith
  linarith

private def intKWF (x : Word) : Word :=
  true :: true :: true :: true :: true :: sndWord x

private def intMWF (f : PolyTimeRealFn) (x : Word) : Word :=
  List.replicate (f.modC * ((intKWF x).length + 1) ^ f.modK) true

private def intValW (f : PolyTimeRealFn) (evalW : Word → Word) (x w : Word) : Word :=
  let kW := intKWF x
  let mW := intMWF f x
  let raw := floorDyadicScaledW (evalW (pairWord
    (dyadicGridPtW (encodeDyadic kfZero) (fstWord x) mW w) kW)) kW
  if ltNatB raw (pow2NatB (kW.length + 1)) then raw else []

private def intVal (f : PolyTimeRealFn) (evalW : Word → Word) (x w : Word) : Nat :=
  decodeNatB (intValW f evalW x w)

private theorem intVal_core (f : PolyTimeRealFn) {evalW : Word → Word}
    (hevalC : CorePolyTimeFn evalW) :
    CorePolyTimeFn (fun p => encodeNatB (intVal f evalW (fstWord p) (sndWord p))) := by
  have hkWC : CorePolyTimeFn intKWF :=
    core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of
      (core_consBit_of core_snd true) true) true) true) true
  have hmWC : CorePolyTimeFn (intMWF f) := core_unaryPolyPlusOne f.modC f.modK hkWC
  have hkP : CorePolyTimeFn (fun p => intKWF (fstWord p)) := core_comp hkWC core_fst
  have hmP : CorePolyTimeFn (fun p => intMWF f (fstWord p)) := core_comp hmWC core_fst
  have htP : CorePolyTimeFn (fun p => fstWord (fstWord p)) := core_fst_of core_fst
  have hpt := core_dyadicGridPtW_of (core_const (encodeDyadic kfZero)) htP hmP core_snd
  have hev := core_comp hevalC (core_pair hpt hkP)
  have hrawC := core_floorDyadicScaledW_of hev hkP
  have hqP : CorePolyTimeFn (fun p => pow2NatB ((true :: intKWF (fstWord p)).length)) :=
    core_pow2NatB_of (core_consBit_of hkP true)
  have hlt := core_ltNatB_of hrawC hqP
  have hclamped : CorePolyTimeFn (fun p => intValW f evalW (fstWord p) (sndWord p)) :=
    (core_iteBool hlt hrawC (core_const [])).of_eq fun _ => rfl
  exact (core_trimZerosW_of hclamped).of_eq fun p => by
    dsimp only [intVal]; exact trimZerosW_eq_encodeNatB _

/-- Forward direction of Ko–Friedman Theorem 2: `FP = #P` implies every `f : PolyTimeRealFn` has
a polynomial-time computable indefinite Riemann integral (`PolyTimeIndefIntegral f`). -/
theorem fp_eq_sharpP_implies_poly_integration
    (hFP : ∀ g : Word → Nat, InSharpP g → InFP g) (f : PolyTimeRealFn) :
    PolyTimeIndefIntegral f := by
  obtain ⟨evalW, hevalP, hevalSpec⟩ := f.polyComputable
  have hevalC : CorePolyTimeFn evalW := (polyWordFn_iff_corePolyTimeFn _).mp hevalP
  let mFn : Word → Nat := fun x => f.modC * ((intKWF x).length + 1) ^ f.modK
  let qFn : Word → Nat := fun x => (intKWF x).length + 1
  let Cw := f.modC * 6 ^ f.modK + 6
  let Kw := max f.modK 1
  have hkWC : CorePolyTimeFn intKWF :=
    core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of
      (core_consBit_of core_snd true) true) true) true) true
  have hmWC : CorePolyTimeFn (intMWF f) := core_unaryPolyPlusOne f.modC f.modK hkWC
  have hqRep : CorePolyTimeFn (fun x => List.replicate (qFn x) true) :=
    (core_unaryId (core_consBit_of hkWC true)).of_eq fun _ => rfl
  have hbound : ∀ x w, w.length = mFn x → intVal f evalW x w ≤ 2 ^ (qFn x) := by
    intro x w _
    dsimp only [intVal, intValW, qFn]
    set raw := floorDyadicScaledW (evalW (pairWord
      (dyadicGridPtW (encodeDyadic kfZero) (fstWord x) (intMWF f x) w) (intKWF x))) (intKWF x)
    by_cases hlt : ltNatB raw (pow2NatB ((intKWF x).length + 1)) = true
    · simp only [hlt, ↓reduceIte]
      have h1 := (ltNatB_iff _ _).mp hlt
      rw [pow2NatB_eq_encodeNatB, decodeNatB_encodeNatB] at h1
      exact le_of_lt h1
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, decodeNatB_nil]
      exact Nat.zero_le _
  have hsum_len : ∀ x, mFn x + qFn x ≤ Cw * (x.length + 1) ^ Kw := by
    intro x
    have hnle : (sndWord x).length ≤ x.length := sndWord_length_le x
    have hstep : (intKWF x).length + 1 ≤ 6 * (x.length + 1) := by simp [intKWF]; omega
    have hpow1 : ((intKWF x).length + 1) ^ f.modK ≤ (6 * (x.length + 1)) ^ f.modK :=
      Nat.pow_le_pow_left hstep _
    rw [Nat.mul_pow] at hpow1
    have hpow2 : (x.length + 1) ^ f.modK ≤ (x.length + 1) ^ Kw :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm_bd : mFn x ≤ (f.modC * 6 ^ f.modK) * (x.length + 1) ^ Kw := by
      dsimp only [mFn]
      have h1 := Nat.mul_le_mul_left f.modC hpow1
      rw [← Nat.mul_assoc] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ hpow2)
    have hq_bd : qFn x ≤ 6 * (x.length + 1) ^ Kw := by
      have hlin : x.length + 1 ≤ (x.length + 1) ^ Kw :=
        Nat.le_self_pow (by omega : Kw ≠ 0) (x.length + 1)
      have hq1 : qFn x ≤ 6 * (x.length + 1) := by simp [qFn, intKWF]; omega
      exact le_trans hq1 (Nat.mul_le_mul_left 6 hlin)
    dsimp only [Cw]
    rw [Nat.add_mul]
    omega
  let sumFn : Word → Nat := fun x => ((wordsOfLen (mFn x)).map (fun w => intVal f evalW x w)).sum
  have hsum_sharp : InSharpP sumFn :=
    inSharpP_weighted_sum (intVal f evalW) mFn qFn Cw Kw
      ((polyWordFn_iff_corePolyTimeFn _).mpr (intVal_core f hevalC)) hmWC hqRep hbound hsum_len
  have hsum_fp : InFP sumFn := hFP sumFn hsum_sharp
  have hsWC : CorePolyTimeFn (fun x => encodeNatB (sumFn x)) :=
    (polyWordFn_iff_corePolyTimeFn _).mp hsum_fp
  let intW : Word → Word := fun x =>
    let magT := sndWord (fstWord (fstWord x))
    let precT := sndWord (fstWord x)
    let numW := mkIntB false (mulNatB (encodeNatB (sumFn x)) magT)
    let precW := intMWF f x ++ intKWF x ++ precT
    pairWord numW precW
  have hintC : CorePolyTimeFn intW :=
    core_pair
      (core_mkIntB_of (core_const [false])
        (core_mulNatB_of hsWC (core_snd_of (core_fst_of core_fst))))
      (core_append (core_append hmWC hkWC) (core_snd_of core_fst))
  refine ⟨intW, (polyWordFn_iff_corePolyTimeFn _).mpr hintC, fun t ht0 ht1 => ?_⟩
  refine ⟨integralGridReal f t ht0 ht1, integralGridReal_isIntervalIntegral f ht0 ht1, fun n => ?_⟩
  set x := pairWord (encodeDyadic t) (List.replicate n true)
  set k := n + 5
  set m := f.modulus k
  have hk_x : intKWF x = List.replicate k true := by simp [intKWF, x, k, List.replicate_succ]
  have hkl_x : (intKWF x).length = k := by rw [hk_x, List.length_replicate]
  have hm_x : intMWF f x = List.replicate m true := by
    simp [intMWF, hkl_x, m, PolyTimeRealFn.modulus]
  have hmFn_x : mFn x = m := by simp [mFn, hkl_x, m, PolyTimeRealFn.modulus]
  have hsum_eq : sumFn x = integralGridSum f t n := by
    dsimp only [sumFn]
    rw [hmFn_x]
    have hval_pt : ∀ w ∈ wordsOfLen m,
        intVal f evalW x w =
          floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m (decodeNatB w)) k) k := by
      intro w _
      dsimp only [intVal, intValW]
      rw [fstWord_pairWord, hm_x, hk_x, List.length_replicate, dyadicGridPtW_spec, hevalSpec,
        floorDyadicScaledW_spec]
      have hrg := f.inRange (dyadicGridPt kfZero t m (decodeNatB w)) k
      have hle := floorDyadicScaled_le_pow2 hrg.1 hrg.2 k
      have hlt_pow : floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m (decodeNatB w)) k) k <
          2 ^ (k + 1) := by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
        omega
      have hlt_b : ltNatB (encodeNatB (floorDyadicScaled
            (f.approxEval (dyadicGridPt kfZero t m (decodeNatB w)) k) k)) (pow2NatB (k + 1)) = true := by
        rw [ltNatB_iff, pow2NatB_eq_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
        exact hlt_pow
      rw [hlt_b]; simp [decodeNatB_encodeNatB]
    have hcongr : (wordsOfLen m).map (fun w => intVal f evalW x w) =
        (wordsOfLen m).map (fun w =>
          floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m (decodeNatB w)) k) k) :=
      List.map_congr_left hval_pt
    rw [hcongr]
    exact sum_wordsOfLen_eq_sum_range m fun j =>
      floorDyadicScaled (f.approxEval (dyadicGridPt kfZero t m j) k) k
  have hmagT : sndWord (fstWord (fstWord x)) = encodeNatB t.num.natAbs := by
    simp [x, encodeDyadic, encodeIntB]
  have hprecT : sndWord (fstWord x) = List.replicate t.prec true := by
    simp [x, encodeDyadic]
  dsimp only [intW]
  rw [hsum_eq, hmagT, hprecT, hm_x, hk_x]
  have hmul_eq : mulNatB (encodeNatB (integralGridSum f t n)) (encodeNatB t.num.natAbs) =
      encodeNatB (integralGridSum f t n * t.num.natAbs) := by
    have ⟨hc, hd, _⟩ := mulNatB_spec (encodeNatB (integralGridSum f t n)) (encodeNatB t.num.natAbs)
    rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB] at hd
    rw [← hd, encodeNatB_decodeNatB hc]
  rw [hmul_eq]
  have hmk : mkIntB false (encodeNatB (integralGridSum f t n * t.num.natAbs)) =
      encodeIntB ((integralGridSum f t n * t.num.natAbs : Nat) : Int) := by
    have hsp := mkIntB_spec false (encodeNatB (integralGridSum f t n * t.num.natAbs))
    rw [decodeNatB_encodeNatB] at hsp
    simpa using hsp
  rw [hmk, ← List.replicate_add, ← List.replicate_add]
  rfl

/-- Reverse direction of Ko–Friedman Theorem 2: if every `f : PolyTimeRealFn` has a polynomial-time
computable indefinite Riemann integral, then `FP = #P`. -/
theorem poly_integration_implies_fp_eq_sharpP
    (hInt : ∀ f : PolyTimeRealFn, PolyTimeIndefIntegral f) :
    ∀ g : Word → Nat, InSharpP g → InFP g := by
  intro g hg
  obtain ⟨ver, cw, kw, hver, hspec⟩ := hg
  let f := tentRealFn ver cw kw hver
  obtain ⟨ivW, hivP, hivSpec⟩ := (polyTimeIndefIntegral_iff_intervalIntegral f).mp (hInt f)
  have hivC : CorePolyTimeFn ivW := (polyWordFn_iff_corePolyTimeFn _).mp hivP
  let pnWFn : Word → Word := fun u => List.replicate (cw * (u.length + 1) ^ kw) true
  have hpnC : CorePolyTimeFn pnWFn := core_unaryPolyPlusOne cw kw core_id
  let u4nFn : Word → Word := fun u =>
    let un := List.replicate u.length true
    un ++ un ++ un ++ un
  have hu4nC : CorePolyTimeFn u4nFn :=
    let hun := core_unaryId core_id
    core_append (core_append (core_append hun hun) hun) hun
  let sWFn : Word → Word := fun u => true :: true :: true :: true :: (u4nFn u ++ pnWFn u)
  have hsWC : CorePolyTimeFn sWFn :=
    core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of
      (core_append hu4nC hpnC) true) true) true) true
  let s1WFn : Word → Word := fun u => true :: sWFn u
  have hs1WC : CorePolyTimeFn s1WFn := core_consBit_of hsWC true
  let pWFn : Word → Word := fun u => true :: true :: sWFn u
  have hpWC : CorePolyTimeFn pWFn := core_consBit_of (core_consBit_of hsWC true) true
  let queryFn : Word → Word := fun u =>
    ivW (pairWord (pairWord (encodeDyadic (wordIntervalLeft u))
      (encodeDyadic (wordIntervalRight u))) (pWFn u))
  have hqueryC : CorePolyTimeFn queryFn :=
    core_comp hivC (core_pair (core_pair core_wordIntervalLeft core_wordIntervalRight) hpWC)
  let halfStepFn : Word → Word := fun u => pairWord (encodeIntB 1) (s1WFn u)
  have hhalfC : CorePolyTimeFn halfStepFn := core_pair (core_const (encodeIntB 1)) hs1WC
  let outFn : Word → Word := fun u =>
    floorDyadicScaledW (addDyadicW (queryFn u) (halfStepFn u)) (sWFn u)
  have houtC : CorePolyTimeFn outFn :=
    core_floorDyadicScaledW_of (core_addDyadicW_of hqueryC hhalfC) hsWC
  have hout_eq_g : ∀ u : Word, outFn u = encodeNatB (g u) := by
    intro u
    set n := u.length
    set pn := cw * (n + 1) ^ kw
    set S := 4 * n + 4 + pn
    have hs_eq : sWFn u = List.replicate S true := by
      dsimp only [sWFn, u4nFn, pnWFn]
      rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
      have h4 : n + n + n + n + pn = 4 * n + pn := by omega
      rw [h4]
      have hS : S = 4 * n + pn + 4 := by omega
      rw [hS]
      simp [List.replicate_succ]
    have hs1_eq : s1WFn u = List.replicate (S + 1) true := by
      simp [s1WFn, hs_eq, List.replicate_succ]
    have hp_eq : pWFn u = List.replicate (S + 2) true := by
      simp [pWFn, hs_eq, List.replicate_succ]
    have ⟨hbl, hlr, _, _, hb1⟩ := wordInterval_bounds u
    have ha0 : 0 ≤ (wordIntervalLeft u).toRat :=
      le_trans (div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))) hbl
    obtain ⟨I, hI, hIeq⟩ := hivSpec (wordIntervalLeft u) (wordIntervalRight u) ha0 (le_of_lt hlr) hb1
    have hq_eq : queryFn u = encodeDyadic (I.approx (S + 2)) := by
      dsimp only [queryFn]; rw [hp_eq, hIeq]
    have hhalf_eq : halfStepFn u = encodeDyadic (kfOfNatPow2 1 (S + 1)) := by
      dsimp only [halfStepFn]; rw [hs1_eq]; rfl
    set d := I.approx (S + 2)
    set d' := d.add (kfOfNatPow2 1 (S + 1))
    have hout_eq : outFn u = encodeNatB (floorDyadicScaled d' S) := by
      dsimp only [outFn]
      rw [hq_eq, hhalf_eq, addDyadicW_spec, hs_eq, floorDyadicScaledW_spec]
    rw [hout_eq]
    congr 1
    set m := max (pn + 1) (f.modulus (S + 5))
    set k := max (n + 1) (S + 5)
    have herr := hI (S + 2) m k (le_max_right _ _) (le_max_right _ _)
    have hexact := tentRealFn_riemannSum_exact ver cw kw hver u
      (m := m) (k := k) (le_max_left _ _) (le_max_left _ _)
    rw [← hspec u] at hexact
    rw [hexact] at herr
    have hd'_eq : d'.toRat = d.toRat + (1 : ℚ) / (2 : ℚ) ^ (S + 1) := by
      simp [d', kfOfNatPow2]
    have hd'_lo : ((g u : Nat) : ℚ) / (2 : ℚ) ^ S ≤ d'.toRat := by
      have h1 := (abs_le.mp herr).1
      have h2 : (1 : ℚ) / (2 : ℚ) ^ (S + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ (S + 1) :=
        inv_pow2_le_of_le (by omega)
      linarith
    have hd'_hi : d'.toRat < ((g u + 1 : Nat) : ℚ) / (2 : ℚ) ^ S := by
      have h1 := (abs_le.mp herr).2
      have h3 : (1 : ℚ) / (2 : ℚ) ^ (S + 2) + (1 : ℚ) / (2 : ℚ) ^ (S + 1) =
          (3 : ℚ) / (2 : ℚ) ^ (S + 2) := by
        have : S + 2 = (S + 1) + 1 := by omega
        rw [this, pow_succ]; ring
      have h4 : (1 : ℚ) / (2 : ℚ) ^ S = (4 : ℚ) / (2 : ℚ) ^ (S + 2) := by
        rw [pow_add]; norm_num; ring
      have hlt34 : (3 : ℚ) / (2 : ℚ) ^ (S + 2) < (4 : ℚ) / (2 : ℚ) ^ (S + 2) :=
        div_lt_div_of_pos_right (by norm_num) (two_pow_rat_pos _)
      have hsplit : ((g u + 1 : Nat) : ℚ) / (2 : ℚ) ^ S =
          ((g u : Nat) : ℚ) / (2 : ℚ) ^ S + (1 : ℚ) / (2 : ℚ) ^ S := by push_cast; ring
      linarith
    have hd'_nonneg : 0 ≤ d'.toRat :=
      le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt (two_pow_rat_pos S))) hd'_lo
    have hfl := floorDyadicScaled_spec hd'_nonneg S
    have hle1 : floorDyadicScaled d' S < g u + 1 := by
      have hq : (floorDyadicScaled d' S : ℚ) / (2 : ℚ) ^ S < ((g u + 1 : Nat) : ℚ) / (2 : ℚ) ^ S :=
        lt_of_le_of_lt hfl.1 hd'_hi
      rw [div_lt_div_iff_of_pos_right (two_pow_rat_pos S)] at hq
      exact_mod_cast hq
    have hle2 : g u < floorDyadicScaled d' S + 1 := by
      have hq : ((g u : Nat) : ℚ) / (2 : ℚ) ^ S <
          ((floorDyadicScaled d' S + 1 : Nat) : ℚ) / (2 : ℚ) ^ S :=
        lt_of_le_of_lt hd'_lo hfl.2
      rw [div_lt_div_iff_of_pos_right (two_pow_rat_pos S)] at hq
      exact_mod_cast hq
    omega
  exact (polyWordFn_iff_corePolyTimeFn _).mpr (houtC.of_eq hout_eq_g)

/-- **Flagship Theorem 2 (Ko & Friedman 1982, Theorem 5.3):**
`FP = #P` holds if and only if every polynomial-time computable real function `f : [0, 1] → [0, 1]`
admits a polynomial-time computable indefinite Riemann integral `F(t) = ∫_0^t f(x) dx`. -/
theorem kf82_fp_eq_sharpp_iff_poly_integration :
    (∀ g : Word → Nat, InSharpP g → InFP g) ↔ (∀ f : PolyTimeRealFn, PolyTimeIndefIntegral f) :=
  ⟨fp_eq_sharpP_implies_poly_integration, poly_integration_implies_fp_eq_sharpP⟩

/-- Corollary of Ko–Friedman Theorem 2: `FP = #P` implies every `f : PolyTimeRealFn` has a
polynomial-time computable definite Riemann integral `∫_0^1 f(x) dx`. -/
theorem kf82_fp_eq_sharpp_implies_poly_def_integral
    (hFP : ∀ g : Word → Nat, InSharpP g → InFP g) (f : PolyTimeRealFn) :
    PolyTimeDefIntegral f :=
  polyTimeIndefIntegral_implies_defIntegral (fp_eq_sharpP_implies_poly_integration hFP f)

/-! ## Section 3: Bonus Theorem 3 — Unconditional Polynomial-Time Root-Finding via Bisection -/

/-- Exact dyadic sign-change hypothesis `f(0) ≤ 0 ≤ f(1)` for a `SignedPolyTimeRealFn`. -/
def HasSignChange (f : SignedPolyTimeRealFn) : Prop :=
  ∀ k : Nat, (f.approxEval kfZero k).toRat ≤ (1 : ℚ) / (2 : ℚ) ^ k ∧
    -((1 : ℚ) / (2 : ℚ) ^ k) ≤ (f.approxEval kfOne k).toRat

/-- Exact root predicate `f(r) = 0` for `f : SignedPolyTimeRealFn` and `r : DyadicReal` in `[0, 1]`. -/
def IsRoot (f : SignedPolyTimeRealFn) (r : DyadicReal) : Prop :=
  r.InUnitInterval ∧
  ∀ (n k : Nat), |(f.approxEval (r.approx (f.modulus (n + 2))) k).toRat| ≤
    (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ k

/-- Polynomial inverse modulus of continuity (`|f(x) - f(y)| ≤ 2^{-q(n)} ⇒ |x - y| ≤ 2^{-n}`),
ensuring uniqueness and Cauchy convergence of bisection iterates to an exact `PolyTimeReal` root
(Ko & Friedman 1982, Theorem 4.2). -/
def HasPolyInverseModulus (f : SignedPolyTimeRealFn) : Prop :=
  ∃ cI kI : Nat, ∀ (d₁ d₂ : KFDyadic) (n : Nat),
    0 ≤ d₁.toRat → d₁.toRat ≤ 1 → 0 ≤ d₂.toRat → d₂.toRat ≤ 1 →
    (∀ k : Nat, |(f.approxEval d₁ k).toRat - (f.approxEval d₂ k).toRat| ≤
      (1 : ℚ) / (2 : ℚ) ^ (cI * (n + 1) ^ kI) + (2 : ℚ) / (2 : ℚ) ^ k) →
    |d₁.toRat - d₂.toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ n

/-- Check whether an encoded dyadic `encodeDyadic d` has strictly negative numerator (`d.num < 0`). -/
def isNegDyadicW (dW : Word) : Bool :=
  (fstWord (fstWord dW)).headD false

/-- Exact specification of `isNegDyadicW`: `isNegDyadicW (encodeDyadic d) = true ↔ d.toRat < 0`. -/
theorem isNegDyadicW_spec (d : KFDyadic) :
    isNegDyadicW (encodeDyadic d) = true ↔ d.toRat < 0 := by
  have hlt_iff : d.num < 0 ↔ d.toRat < 0 := by
    simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat]
    constructor
    · intro h; exact div_neg_of_neg_of_pos (by exact_mod_cast h) (two_pow_rat_pos d.prec)
    · intro h
      have hp := two_pow_rat_pos d.prec
      have hq : (d.num : ℚ) < 0 := by
        by_contra hge
        exact not_lt.mpr (div_nonneg (le_of_not_gt hge) (le_of_lt hp)) h
      exact_mod_cast hq
  rw [← hlt_iff]
  unfold isNegDyadicW encodeDyadic encodeIntB
  rw [fstWord_pairWord, fstWord_pairWord]
  simp

/-- One dyadic bisection step updating bracket `(L, H)` at denominator `2^m` via `evalW` at
precision `kW`. -/
def bisectStepW (evalW : Word → Word) (mW kW st : Word) : Word :=
  let lo := fstWord st
  let hi := sndWord st
  let mid := trimZerosW (addNatB lo hi).tail
  let dMid := pairWord (mkIntB false mid) mW
  if isNegDyadicW (evalW (pairWord dMid kW)) then pairWord mid hi else pairWord lo mid

private theorem bisectStepW_inv (f : SignedPolyTimeRealFn) {evalW : Word → Word}
    (hevalSpec : ∀ (d : KFDyadic) (n : Nat),
      evalW (pairWord (encodeDyadic d) (List.replicate n true)) = encodeDyadic (f.approxEval d n))
    (m k : Nat) {L H d : Nat} (hd : 1 ≤ d) (hH : H ≤ 2 ^ m) (hgap : H - L = 2 ^ d)
    (hlo : (f.approxEval (kfOfNatPow2 L m) k).toRat ≤ (3 : ℚ) / (2 : ℚ) ^ k)
    (hhi : -((3 : ℚ) / (2 : ℚ) ^ k) ≤ (f.approxEval (kfOfNatPow2 H m) k).toRat) :
    ∃ L' H',
      bisectStepW evalW (List.replicate m true) (List.replicate k true)
        (pairWord (encodeNatB L) (encodeNatB H)) = pairWord (encodeNatB L') (encodeNatB H') ∧
      H' ≤ 2 ^ m ∧ H' - L' = 2 ^ (d - 1) ∧
      (f.approxEval (kfOfNatPow2 L' m) k).toRat ≤ (3 : ℚ) / (2 : ℚ) ^ k ∧
      -((3 : ℚ) / (2 : ℚ) ^ k) ≤ (f.approxEval (kfOfNatPow2 H' m) k).toRat := by
  dsimp only [bisectStepW]
  rw [fstWord_pairWord, sndWord_pairWord]
  have hadd := (addNatB_spec (encodeNatB L) (encodeNatB H)).2.1
  rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB] at hadd
  set mid := L + 2 ^ (d - 1)
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ', show (d - 1).succ = d by omega]
  have hpos_d : 0 < 2 ^ (d - 1) := Nat.pow_pos (by decide : 0 < 2)
  have hdiv : (L + H) / 2 = mid := by dsimp only [mid]; omega
  have hmid_w : trimZerosW (addNatB (encodeNatB L) (encodeNatB H)).tail = encodeNatB mid := by
    rw [trimZerosW_tail_eq_encodeNatB, hadd, hdiv]
  have hmk : mkIntB false (encodeNatB mid) = encodeIntB (mid : Int) := by
    have hsp := mkIntB_spec false (encodeNatB mid)
    rw [decodeNatB_encodeNatB] at hsp
    simpa using hsp
  have hdMid : pairWord (mkIntB false (encodeNatB mid)) (List.replicate m true) =
      encodeDyadic (kfOfNatPow2 mid m) := by
    rw [hmk]; rfl
  rw [hmid_w, hdMid, hevalSpec]
  have hpos_k : (0 : ℚ) < (3 : ℚ) / (2 : ℚ) ^ k := div_pos (by norm_num) (two_pow_rat_pos k)
  by_cases hneg : isNegDyadicW (encodeDyadic (f.approxEval (kfOfNatPow2 mid m) k)) = true
  · simp only [hneg, ↓reduceIte]
    have hlt : (f.approxEval (kfOfNatPow2 mid m) k).toRat < 0 := (isNegDyadicW_spec _).mp hneg
    refine ⟨mid, H, rfl, hH, by dsimp only [mid]; omega, by linarith, hhi⟩
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    have hge : 0 ≤ (f.approxEval (kfOfNatPow2 mid m) k).toRat := by
      by_contra hlt
      exact hneg ((isNegDyadicW_spec _).mpr (lt_of_not_ge hlt))
    refine ⟨L, mid, rfl, by dsimp only [mid]; omega, by dsimp only [mid]; omega, hlo, by linarith⟩

private theorem bisectLoop_iter (f : SignedPolyTimeRealFn) {evalW : Word → Word}
    (hevalSpec : ∀ (d : KFDyadic) (n : Nat),
      evalW (pairWord (encodeDyadic d) (List.replicate n true)) = encodeDyadic (f.approxEval d n))
    (hSign : HasSignChange f) (m k : Nat) :
    ∀ t ≤ m, ∃ L H,
      (List.replicate t true).foldl
        (fun acc _ => bisectStepW evalW (List.replicate m true) (List.replicate k true) acc)
        (pairWord (encodeNatB 0) (encodeNatB (2 ^ m))) = pairWord (encodeNatB L) (encodeNatB H) ∧
      H ≤ 2 ^ m ∧ H - L = 2 ^ (m - t) ∧
      (f.approxEval (kfOfNatPow2 L m) k).toRat ≤ (3 : ℚ) / (2 : ℚ) ^ k ∧
      -((3 : ℚ) / (2 : ℚ) ^ k) ≤ (f.approxEval (kfOfNatPow2 H m) k).toRat := by
  intro t ht
  induction t with
  | zero =>
      have h0 := (hSign k).1
      have h1 := (hSign k).2
      have h0_eq : (kfOfNatPow2 0 m).toRat = kfZero.toRat := by simp [kfOfNatPow2, kfZero]
      have h1_eq : (kfOfNatPow2 (2 ^ m) m).toRat = kfOne.toRat := by
        simp only [kfOfNatPow2, kfOne, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2,
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_one, Nat.cast_pow, Nat.cast_ofNat]
        exact div_self (two_pow_rat_ne_zero m)
      have hsum3 : (1 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k =
          (3 : ℚ) / (2 : ℚ) ^ k := by ring
      refine ⟨0, 2 ^ m, rfl, le_rfl, by simp, ?_, ?_⟩
      · have hdist : |(kfOfNatPow2 0 m).toRat - kfZero.toRat| ≤
            (1 : ℚ) / (2 : ℚ) ^ (f.modulus k) := by
          rw [h0_eq, sub_self, abs_zero]
          exact div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))
        have huc := f.uniformCont (kfOfNatPow2 0 m) kfZero k k
          (by rw [h0_eq]; simp [kfZero]) (by rw [h0_eq]; simp [kfZero])
          (by simp [kfZero]) (by simp [kfZero]) hdist
        have huc2 := (abs_le.mp huc).2
        linarith
      · have hdist : |(kfOfNatPow2 (2 ^ m) m).toRat - kfOne.toRat| ≤
            (1 : ℚ) / (2 : ℚ) ^ (f.modulus k) := by
          rw [h1_eq, sub_self, abs_zero]
          exact div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))
        have huc := f.uniformCont (kfOfNatPow2 (2 ^ m) m) kfOne k k
          (by rw [h1_eq]; simp [kfOne]) (by rw [h1_eq]; simp [kfOne])
          (by simp [kfOne]) (by simp [kfOne]) hdist
        have huc1 := (abs_le.mp huc).1
        linarith
  | succ t ih =>
      obtain ⟨L, H, heq, hH, hgap, hlo, hhi⟩ := ih (by omega)
      rw [List.replicate_succ', List.foldl_append, heq, List.foldl_cons, List.foldl_nil]
      have hd : 1 ≤ m - t := by omega
      have ⟨L', H', hstep, hH', hgap', hlo', hhi'⟩ :=
        bisectStepW_inv f hevalSpec m k hd hH hgap hlo hhi
      refine ⟨L', H', hstep, hH', ?_, hlo', hhi'⟩
      have : m - (t + 1) = m - t - 1 := by omega
      rw [this]; exact hgap'

private def bisectKW (u : Word) : Word :=
  true :: true :: true :: true :: u

private def bisectMW (f : SignedPolyTimeRealFn) (u : Word) : Word :=
  List.replicate (f.modC * ((bisectKW u).length + 1) ^ f.modK) true

private def bisectLoopW (f : SignedPolyTimeRealFn) (evalW : Word → Word) (u : Word) : Word :=
  (bisectMW f u).foldl (fun acc _ => bisectStepW evalW (bisectMW f u) (bisectKW u) acc)
    (pairWord [] (pow2NatB (bisectMW f u).length))

private def bisectRootWord (f : SignedPolyTimeRealFn) (evalW : Word → Word) (u : Word) : Word :=
  pairWord (mkIntB false (fstWord (bisectLoopW f evalW u))) (bisectMW f u)

private theorem bisectRootWord_core (f : SignedPolyTimeRealFn) {evalW : Word → Word}
    (hevalC : CorePolyTimeFn evalW) : CorePolyTimeFn (bisectRootWord f evalW) := by
  have hkWC : CorePolyTimeFn bisectKW :=
    core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of core_id true) true) true) true
  have hmWC : CorePolyTimeFn (bisectMW f) := core_unaryPolyPlusOne f.modC f.modK hkWC
  have hinitC : CorePolyTimeFn (fun u => pairWord [] (pow2NatB (bisectMW f u).length)) :=
    core_pair (core_const []) (core_pow2NatB_of hmWC)
  let stepFn : Bool → Word → Word → Word :=
    fun _ acc u => bisectStepW evalW (bisectMW f u) (bisectKW u) acc
  have hstepC : CorePolyTimeFn (fun q =>
      stepFn ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have hacc : CorePolyTimeFn (fun q => fstWord (sndWord q)) := core_fst_of core_snd
    have hu : CorePolyTimeFn (fun q => sndWord (sndWord q)) := core_snd_of core_snd
    have hlo := core_fst_of hacc
    have hhi := core_snd_of hacc
    have hmU := core_comp hmWC hu
    have hkU := core_comp hkWC hu
    have hmid := core_trimZerosW_of (core_tailW_of (core_addNatB_of hlo hhi))
    have hdMid := core_pair (core_mkIntB_of (core_const [false]) hmid) hmU
    have hev := core_comp hevalC (core_pair hdMid hkU)
    have hcond : CorePolyTimeFn (fun q =>
        [isNegDyadicW (evalW (pairWord
          (pairWord (mkIntB false
            (trimZerosW (addNatB (fstWord (fstWord (sndWord q))) (sndWord (fstWord (sndWord q)))).tail))
            (bisectMW f (sndWord (sndWord q))))
          (bisectKW (sndWord (sndWord q)))))]) :=
      core_headBool_of (core_fst_of (core_fst_of hev))
    exact (core_iteBool hcond (core_pair hmid hhi) (core_pair hlo hmid)).of_eq fun _ => rfl
  let cB := 4 * (f.modC * 5 ^ f.modK) + 8
  let kB := f.modK
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ lo hi, acc = pairWord lo hi ∧
      decodeNatB lo ≤ 2 ^ (bisectMW f u).length ∧ decodeNatB hi ≤ 2 ^ (bisectMW f u).length ∧
      lo.length ≤ (bisectMW f u).length + 1 ∧ hi.length ≤ (bisectMW f u).length + 1
  have hm_poly : ∀ u : Word, (bisectMW f u).length ≤ f.modC * 5 ^ f.modK * (u.length + 1) ^ f.modK := by
    intro u
    simp only [bisectMW, bisectKW, List.length_replicate, List.length_cons]
    have hstep : u.length + 1 + 1 + 1 + 1 + 1 ≤ 5 * (u.length + 1) := by omega
    have hpow : (u.length + 1 + 1 + 1 + 1 + 1) ^ f.modK ≤ (5 * (u.length + 1)) ^ f.modK :=
      Nat.pow_le_pow_left hstep _
    rw [Nat.mul_pow] at hpow
    have hmul := Nat.mul_le_mul_left f.modC hpow
    rwa [← Nat.mul_assoc] at hmul
  have hloopC : CorePolyTimeFn (bisectLoopW f evalW) := by
    refine (core_loopBits_bounded (stepFn := stepFn) hmWC hinitC hstepC Inv cB kB ?_ ?_).of_eq fun _ => rfl
    · intro u
      refine ⟨[], pow2NatB (bisectMW f u).length, rfl, by simp [decodeNatB], ?_, by simp, ?_⟩
      · rw [pow2NatB_eq_encodeNatB, decodeNatB_encodeNatB]
      · simp [pow2NatB]
    · intro u _ acc ⟨lo, hi, hacc, hlo_v, hhi_v, hlo_l, hhi_l⟩
      subst hacc
      have h1 : 1 ≤ (u.length + 1) ^ f.modK := Nat.one_le_pow f.modK _ (Nat.succ_pos _)
      have hmb := hm_poly u
      have hacc_len : (pairWord lo hi).length ≤ cB * (u.length + 1) ^ kB := by
        rw [pairWord_length]
        dsimp only [cB, kB]
        rw [Nat.add_mul, Nat.mul_assoc]
        omega
      refine ⟨hacc_len, ?_⟩
      dsimp only [stepFn, bisectStepW]
      rw [fstWord_pairWord, sndWord_pairWord]
      set mid := trimZerosW (addNatB lo hi).tail
      have hmid_eq : mid = encodeNatB ((decodeNatB lo + decodeNatB hi) / 2) := by
        dsimp only [mid]
        rw [trimZerosW_tail_eq_encodeNatB, (addNatB_spec lo hi).2.1]
      have hmid_val : decodeNatB mid ≤ 2 ^ (bisectMW f u).length := by
        rw [hmid_eq, decodeNatB_encodeNatB]; omega
      have hmid_lt : (decodeNatB lo + decodeNatB hi) / 2 < 2 ^ ((bisectMW f u).length + 1) := by
        have h2 : 2 ^ ((bisectMW f u).length + 1) = 2 * 2 ^ (bisectMW f u).length := by
          rw [Nat.pow_succ]; omega
        have hpos : 0 < 2 ^ (bisectMW f u).length := Nat.pow_pos (by decide : 0 < 2)
        omega
      have hmid_len : mid.length ≤ (bisectMW f u).length + 1 := by
        rw [hmid_eq]; exact encodeNatB_length_le_of_lt_pow2 hmid_lt
      by_cases hcond : isNegDyadicW (evalW (pairWord
          (pairWord (mkIntB false mid) (bisectMW f u)) (bisectKW u))) = true
      · simp only [hcond, ↓reduceIte]
        exact ⟨mid, hi, rfl, hmid_val, hhi_v, hmid_len, hhi_l⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨lo, mid, rfl, hlo_v, hmid_val, hlo_l, hmid_len⟩
  exact core_pair (core_mkIntB_of (core_const [false]) (core_fst_of hloopC)) hmWC

/-- **Unconditional Polynomial-Time Approximate Root-Finding via Dyadic Bisection (Ko & Friedman
1982, Section 4):** for ANY `SignedPolyTimeRealFn` with `f(0) ≤ 0 ≤ f(1)` (no `P = NP` assumption!),
dyadic bisection computes in `PolyWordFn` a sequence of dyadics `x_n ∈ [0, 1]` satisfying
`|f(x_n, r)| ≤ 2^{-n} + 2^{-r}` for every `n, r : Nat`. -/
theorem kf82_bisection_approx_root_in_p (f : SignedPolyTimeRealFn) (hSign : HasSignChange f) :
    ∃ (rootW : Word → Word) (x : Nat → KFDyadic), PolyWordFn rootW ∧
      (∀ n : Nat, rootW (List.replicate n true) = encodeDyadic (x n)) ∧
      (∀ n : Nat, 0 ≤ (x n).toRat ∧ (x n).toRat ≤ 1) ∧
      (∀ n r : Nat, |(f.approxEval (x n) r).toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ r) := by
  obtain ⟨evalW, hevalP, hevalSpec⟩ := f.polyComputable
  have hevalC : CorePolyTimeFn evalW := (polyWordFn_iff_corePolyTimeFn _).mp hevalP
  let rootW := bisectRootWord f evalW
  let x : Nat → KFDyadic := fun n => decodeDyadic (rootW (List.replicate n true))
  refine ⟨rootW, x, (polyWordFn_iff_corePolyTimeFn _).mpr (bisectRootWord_core f hevalC),
    ?_, ?_, ?_⟩
  · intro n
    set k := n + 4
    set m := f.modulus k
    obtain ⟨L, H, hloop, hH, hgap, _, _⟩ := bisectLoop_iter f hevalSpec hSign m k m le_rfl
    have hkrep : true :: true :: true :: true :: List.replicate n true = List.replicate k true := by
      simp [k, List.replicate_succ]
    have hm_eq : f.modC * ((List.replicate k true).length + 1) ^ f.modK = m := by
      simp [m, k, SignedPolyTimeRealFn.modulus]
    have hfin : rootW (List.replicate n true) = encodeDyadic (kfOfNatPow2 L m) := by
      dsimp only [rootW, bisectRootWord, bisectLoopW, bisectMW, bisectKW]
      rw [hkrep, hm_eq, List.length_replicate, pow2NatB_eq_encodeNatB]
      have h0 : ([] : Word) = encodeNatB 0 := by simp [encodeNatB]
      rw [h0, hloop, fstWord_pairWord]
      have hmk : mkIntB false (encodeNatB L) = encodeIntB (L : Int) := by
        have hsp := mkIntB_spec false (encodeNatB L)
        rw [decodeNatB_encodeNatB] at hsp
        simpa using hsp
      rw [hmk]; rfl
    dsimp only [x]
    rw [hfin, decodeDyadic_encodeDyadic]
  · intro n
    set k := n + 4
    set m := f.modulus k
    obtain ⟨L, H, hloop, hH, hgap, _, _⟩ := bisectLoop_iter f hevalSpec hSign m k m le_rfl
    have hkrep : true :: true :: true :: true :: List.replicate n true = List.replicate k true := by
      simp [k, List.replicate_succ]
    have hm_eq : f.modC * ((List.replicate k true).length + 1) ^ f.modK = m := by
      simp [m, k, SignedPolyTimeRealFn.modulus]
    have hx_eq : x n = kfOfNatPow2 L m := by
      dsimp only [x, rootW, bisectRootWord, bisectLoopW, bisectMW, bisectKW]
      rw [hkrep, hm_eq, List.length_replicate, pow2NatB_eq_encodeNatB]
      have h0 : ([] : Word) = encodeNatB 0 := by simp [encodeNatB]
      rw [h0, hloop, fstWord_pairWord]
      have hmk : mkIntB false (encodeNatB L) = encodeIntB (L : Int) := by
        have hsp := mkIntB_spec false (encodeNatB L)
        rw [decodeNatB_encodeNatB] at hsp
        simpa using hsp
      rw [hmk]
      exact decodeDyadic_encodeDyadic (kfOfNatPow2 L m)
    rw [hx_eq]
    simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
    refine ⟨div_nonneg (Nat.cast_nonneg L) (le_of_lt (two_pow_rat_pos m)), ?_⟩
    rw [div_le_one (two_pow_rat_pos m)]
    have h1 : 2 ^ (m - m) = 1 := by simp
    have hL : L ≤ 2 ^ m := by omega
    exact_mod_cast hL
  · intro n r
    set k := n + 4
    set m := f.modulus k
    obtain ⟨L, H, hloop, hH, hgap, hlo, hhi⟩ := bisectLoop_iter f hevalSpec hSign m k m le_rfl
    have hkrep : true :: true :: true :: true :: List.replicate n true = List.replicate k true := by
      simp [k, List.replicate_succ]
    have hm_eq : f.modC * ((List.replicate k true).length + 1) ^ f.modK = m := by
      simp [m, k, SignedPolyTimeRealFn.modulus]
    have hx_eq : x n = kfOfNatPow2 L m := by
      dsimp only [x, rootW, bisectRootWord, bisectLoopW, bisectMW, bisectKW]
      rw [hkrep, hm_eq, List.length_replicate, pow2NatB_eq_encodeNatB]
      have h0 : ([] : Word) = encodeNatB 0 := by simp [encodeNatB]
      rw [h0, hloop, fstWord_pairWord]
      have hmk : mkIntB false (encodeNatB L) = encodeIntB (L : Int) := by
        have hsp := mkIntB_spec false (encodeNatB L)
        rw [decodeNatB_encodeNatB] at hsp
        simpa using hsp
      rw [hmk]
      exact decodeDyadic_encodeDyadic (kfOfNatPow2 L m)
    rw [hx_eq]
    have hHL : H = L + 1 := by
      have : 2 ^ (m - m) = 1 := by simp
      omega
    have hL_icc : 0 ≤ (kfOfNatPow2 L m).toRat ∧ (kfOfNatPow2 L m).toRat ≤ 1 := by
      simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
      refine ⟨div_nonneg (Nat.cast_nonneg L) (le_of_lt (two_pow_rat_pos m)), ?_⟩
      rw [div_le_one (two_pow_rat_pos m)]; exact_mod_cast (by omega : L ≤ 2 ^ m)
    have hH_icc : 0 ≤ (kfOfNatPow2 H m).toRat ∧ (kfOfNatPow2 H m).toRat ≤ 1 := by
      simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
      refine ⟨div_nonneg (Nat.cast_nonneg H) (le_of_lt (two_pow_rat_pos m)), ?_⟩
      rw [div_le_one (two_pow_rat_pos m)]; exact_mod_cast hH
    have hdist : |(kfOfNatPow2 L m).toRat - (kfOfNatPow2 H m).toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ m := by
      simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2, hHL]
      have hsub : (L : ℚ) / (2 : ℚ) ^ m - ((L + 1 : Nat) : ℚ) / (2 : ℚ) ^ m =
          -((1 : ℚ) / (2 : ℚ) ^ m) := by push_cast; ring
      rw [hsub, abs_neg, abs_of_nonneg (div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos m)))]
    have huc := f.uniformCont (kfOfNatPow2 L m) (kfOfNatPow2 H m) k k
      hL_icc.1 hL_icc.2 hH_icc.1 hH_icc.2 hdist
    have hsc := f.selfConsistent (kfOfNatPow2 L m) r k hL_icc.1 hL_icc.2
    have hmin := inv_pow2_min_le_add r k
    have hfk : |(f.approxEval (kfOfNatPow2 L m) k).toRat| ≤ (5 : ℚ) / (2 : ℚ) ^ k := by
      rw [abs_le]
      have huc1 := (abs_le.mp huc).1
      have h5 : (3 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k =
          (5 : ℚ) / (2 : ℚ) ^ k := by ring
      have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ k := div_pos zero_lt_one (two_pow_rat_pos k)
      constructor <;> linarith
    have htri : |(f.approxEval (kfOfNatPow2 L m) r).toRat| ≤
        |(f.approxEval (kfOfNatPow2 L m) r).toRat - (f.approxEval (kfOfNatPow2 L m) k).toRat| +
        |(f.approxEval (kfOfNatPow2 L m) k).toRat| := by
      simpa [sub_add_cancel] using abs_add_le
        ((f.approxEval (kfOfNatPow2 L m) r).toRat - (f.approxEval (kfOfNatPow2 L m) k).toRat)
        (f.approxEval (kfOfNatPow2 L m) k).toRat
    have h6 : (5 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k ≤ (1 : ℚ) / (2 : ℚ) ^ n := by
      have h16 : (1 : ℚ) / (2 : ℚ) ^ n = (16 : ℚ) / (2 : ℚ) ^ k := by
        dsimp only [k]; rw [pow_add]; norm_num; ring
      have h6' : (5 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k = (6 : ℚ) / (2 : ℚ) ^ k := by ring
      have hle6 : (6 : ℚ) / (2 : ℚ) ^ k ≤ (16 : ℚ) / (2 : ℚ) ^ k :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt (two_pow_rat_pos k))
      linarith
    linarith

/-- **Bonus Theorem 3 (Ko & Friedman 1982, Theorem 4.2 — Unconditional `P`-Time Root-Finding):**
Every sign-changing `SignedPolyTimeRealFn` with a polynomial inverse modulus of continuity
(`HasPolyInverseModulus f`) unconditionally possesses a polynomial-time computable root
`r : DyadicReal` (`PolyTimeReal r ∧ IsRoot f r`) with ZERO `P = NP` hypothesis! -/
theorem kf82_bisection_root_in_p (f : SignedPolyTimeRealFn)
    (hSign : HasSignChange f) (hInv : HasPolyInverseModulus f) :
    ∃ r : DyadicReal, IsRoot f r ∧ PolyTimeReal r := by
  obtain ⟨rootW, x, hrootP, hrootSpec, hxIcc, hxErr⟩ := kf82_bisection_approx_root_in_p f hSign
  obtain ⟨cI, kI, hInvSpec⟩ := hInv
  have hrootC : CorePolyTimeFn rootW := (polyWordFn_iff_corePolyTimeFn _).mp hrootP
  let q : Nat → Nat := fun n => cI * (n + 1) ^ kI + n + 1
  let r : DyadicReal :=
    { approx := fun n => x (q n)
      cauchy := fun n₁ n₂ => by
        wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
        · rw [abs_sub_comm, min_comm]; exact this n₂ n₁ (Nat.le_of_not_le hle)
        rw [min_eq_left hle]
        have hqle : q n₁ ≤ q n₂ := by
          dsimp only [q]
          have hpow := Nat.mul_le_mul_left cI (Nat.pow_le_pow_left (by omega : n₁ + 1 ≤ n₂ + 1) kI)
          omega
        refine hInvSpec (x (q n₁)) (x (q n₂)) n₁
          (hxIcc _).1 (hxIcc _).2 (hxIcc _).1 (hxIcc _).2 fun k => ?_
        have e1 := hxErr (q n₁) k
        have e2 := hxErr (q n₂) k
        have htri : |(f.approxEval (x (q n₁)) k).toRat - (f.approxEval (x (q n₂)) k).toRat| ≤
            |(f.approxEval (x (q n₁)) k).toRat| + |(f.approxEval (x (q n₂)) k).toRat| := by
          simpa [sub_eq_add_neg, abs_neg] using
            abs_add_le (f.approxEval (x (q n₁)) k).toRat (-(f.approxEval (x (q n₂)) k).toRat)
        have hp : (1 : ℚ) / (2 : ℚ) ^ (q n₂) ≤ (1 : ℚ) / (2 : ℚ) ^ (q n₁) :=
          inv_pow2_le_of_le hqle
        have hq1_ge : cI * (n₁ + 1) ^ kI + 1 ≤ q n₁ := by dsimp only [q]; omega
        have hp1 : (1 : ℚ) / (2 : ℚ) ^ (q n₁) ≤ (1 : ℚ) / (2 : ℚ) ^ (cI * (n₁ + 1) ^ kI + 1) :=
          inv_pow2_le_of_le hq1_ge
        have hsum : (1 : ℚ) / (2 : ℚ) ^ (cI * (n₁ + 1) ^ kI + 1) +
            (1 : ℚ) / (2 : ℚ) ^ (cI * (n₁ + 1) ^ kI + 1) =
            (1 : ℚ) / (2 : ℚ) ^ (cI * (n₁ + 1) ^ kI) := by rw [pow_succ]; ring
        have h2k : (1 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ k = (2 : ℚ) / (2 : ℚ) ^ k := by ring
        linarith }
  have hr_root : IsRoot f r := by
    refine ⟨fun n => hxIcc (q n), fun n k => ?_⟩
    set m := f.modulus (n + 2)
    set N := max m (n + 2)
    set k' := max k (n + 3)
    have hdist : |(r.approx m).toRat - (r.approx N).toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ m := by
      have hc := r.cauchy m N
      rwa [min_eq_left (le_max_left m (n + 2))] at hc
    have hsc := f.selfConsistent (r.approx m) k k' (hxIcc _).1 (hxIcc _).2
    rw [min_eq_left (le_max_left k (n + 3))] at hsc
    have huc := f.uniformCont (r.approx m) (r.approx N) (n + 2) k'
      (hxIcc _).1 (hxIcc _).2 (hxIcc _).1 (hxIcc _).2 hdist
    have herr := hxErr (q N) k'
    have hqN : n + 3 ≤ q N := by dsimp only [q, N]; omega
    have htri : |(f.approxEval (r.approx m) k).toRat| ≤
        |(f.approxEval (r.approx m) k).toRat - (f.approxEval (r.approx m) k').toRat| +
        |(f.approxEval (r.approx m) k').toRat - (f.approxEval (r.approx N) k').toRat| +
        |(f.approxEval (r.approx N) k').toRat| := by
      have heq : (f.approxEval (r.approx m) k).toRat =
          ((f.approxEval (r.approx m) k).toRat - (f.approxEval (r.approx m) k').toRat) +
          (((f.approxEval (r.approx m) k').toRat - (f.approxEval (r.approx N) k').toRat) +
           (f.approxEval (r.approx N) k').toRat) := by ring
      conv_lhs => rw [heq]
      have t1 := abs_add_le
        ((f.approxEval (r.approx m) k).toRat - (f.approxEval (r.approx m) k').toRat)
        (((f.approxEval (r.approx m) k').toRat - (f.approxEval (r.approx N) k').toRat) +
         (f.approxEval (r.approx N) k').toRat)
      have t2 := abs_add_le
        ((f.approxEval (r.approx m) k').toRat - (f.approxEval (r.approx N) k').toRat)
        (f.approxEval (r.approx N) k').toRat
      linarith
    have hk'3 : (1 : ℚ) / (2 : ℚ) ^ k' ≤ (1 : ℚ) / (2 : ℚ) ^ (n + 3) :=
      inv_pow2_le_of_le (le_max_right k (n + 3))
    have hqN3 : (1 : ℚ) / (2 : ℚ) ^ (q N) ≤ (1 : ℚ) / (2 : ℚ) ^ (n + 3) :=
      inv_pow2_le_of_le hqN
    have h58 : (1 : ℚ) / (2 : ℚ) ^ (n + 2) + (1 : ℚ) / (2 : ℚ) ^ (n + 3) +
        (1 : ℚ) / (2 : ℚ) ^ (n + 3) + (1 : ℚ) / (2 : ℚ) ^ (n + 3) ≤
        (1 : ℚ) / (2 : ℚ) ^ n := by
      have h8 : (1 : ℚ) / (2 : ℚ) ^ n = (8 : ℚ) / (2 : ℚ) ^ (n + 3) := by
        rw [pow_add]; norm_num; ring
      have h2 : (1 : ℚ) / (2 : ℚ) ^ (n + 2) = (2 : ℚ) / (2 : ℚ) ^ (n + 3) := by
        have : n + 3 = (n + 2) + 1 := by omega
        rw [this, pow_succ]; ring
      have h5 : (2 : ℚ) / (2 : ℚ) ^ (n + 3) + (1 : ℚ) / (2 : ℚ) ^ (n + 3) +
          (1 : ℚ) / (2 : ℚ) ^ (n + 3) + (1 : ℚ) / (2 : ℚ) ^ (n + 3) =
          (5 : ℚ) / (2 : ℚ) ^ (n + 3) := by ring
      have hle5 : (5 : ℚ) / (2 : ℚ) ^ (n + 3) ≤ (8 : ℚ) / (2 : ℚ) ^ (n + 3) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt (two_pow_rat_pos _))
      linarith
    have herr' : |(f.approxEval (r.approx N) k').toRat| ≤
        (1 : ℚ) / (2 : ℚ) ^ (q N) + (1 : ℚ) / (2 : ℚ) ^ k' := herr
    linarith
  let qWFn : Word → Word := fun u =>
    true :: (List.replicate (cI * (u.length + 1) ^ kI) true ++ List.replicate u.length true)
  have hqWC : CorePolyTimeFn qWFn :=
    core_consBit_of (core_append (core_unaryPolyPlusOne cI kI core_id) (core_unaryId core_id)) true
  let compW : Word → Word := fun u => rootW (qWFn u)
  have hcompC : CorePolyTimeFn compW := core_comp hrootC hqWC
  refine ⟨r, hr_root, compW, (polyWordFn_iff_corePolyTimeFn _).mpr hcompC, fun n => ?_⟩
  have hqrep : qWFn (List.replicate n true) = List.replicate (q n) true := by
    dsimp only [qWFn, q]
    rw [List.length_replicate, ← List.replicate_add]
    simp [List.replicate_succ]
  dsimp only [compW, r]
  rw [hqrep, hrootSpec]

/-- Exact-sign `n`-step dyadic bisection step on integer bracket `(L, H)` with exact sign oracle
`signNonneg : Word → Bool` (`signNonneg (encodeDyadic d) = true ↔ 0 ≤ g(d.toRat)`). -/
def exactSignBisectStep (signNonneg : Word → Bool) (mW st : Word) : Word :=
  let lo := fstWord st
  let hi := sndWord st
  let mid := trimZerosW (addNatB lo hi).tail
  let dMid := pairWord (mkIntB false mid) mW
  if signNonneg dMid then pairWord lo mid else pairWord mid hi

/-- **Exact-Sign Dyadic Bisection in `P`:** for any rational function `g : ℚ → ℚ` with
`g(0) ≤ 0 ≤ g(1)` whose sign predicate `d ↦ decide (0 ≤ g(d.toRat))` lies in `InP`, `n`-step
dyadic bisection computes in `PolyWordFn` an exact dyadic bracket `[L / 2^n, (L + 1) / 2^n]` of
width `2^{-n}` straddling a zero (`g(L / 2^n) ≤ 0 ≤ g((L + 1) / 2^n)`). -/
theorem kf82_exact_sign_bisection_in_p (g : ℚ → ℚ) (hg0 : g 0 ≤ 0) (hg1 : 0 ≤ g 1)
    (signNonneg : Word → Bool) (hSignP : InP signNonneg)
    (hSignSpec : ∀ d : KFDyadic, signNonneg (encodeDyadic d) = true ↔ 0 ≤ g d.toRat) :
    ∃ (bracketW : Word → Word) (L : Nat → Nat), PolyWordFn bracketW ∧
      (∀ n : Nat, bracketW (List.replicate n true) =
        pairWord (encodeDyadic (kfOfNatPow2 (L n) n))
          (encodeDyadic (kfOfNatPow2 (L n + 1) n))) ∧
      (∀ n : Nat, L n < 2 ^ n ∧
        g ((kfOfNatPow2 (L n) n).toRat) ≤ 0 ∧
        0 ≤ g ((kfOfNatPow2 (L n + 1) n).toRat)) := by
  have hSignC : CorePolyTimeFn (fun x => [signNonneg x]) :=
    (polyWordFn_iff_corePolyTimeFn _).mp hSignP
  let initFn : Word → Word := fun u => pairWord [] (pow2NatB u.length)
  let stepFn : Bool → Word → Word → Word := fun _ acc u => exactSignBisectStep signNonneg u acc
  let loopFn : Word → Word := fun u => u.foldl (fun a b => stepFn b a u) (initFn u)
  let bracketW : Word → Word := fun u =>
    pairWord (pairWord (mkIntB false (fstWord (loopFn u))) u)
      (pairWord (mkIntB false (sndWord (loopFn u))) u)
  have hinitC : CorePolyTimeFn initFn := core_pair (core_const []) (core_pow2NatB_of core_id)
  have hstepC : CorePolyTimeFn (fun q =>
      stepFn ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have hacc : CorePolyTimeFn (fun q => fstWord (sndWord q)) := core_fst_of core_snd
    have hu : CorePolyTimeFn (fun q => sndWord (sndWord q)) := core_snd_of core_snd
    have hlo := core_fst_of hacc
    have hhi := core_snd_of hacc
    have hmid := core_trimZerosW_of (core_tailW_of (core_addNatB_of hlo hhi))
    have hdMid := core_pair (core_mkIntB_of (core_const [false]) hmid) hu
    have hcond : CorePolyTimeFn (fun q =>
        [signNonneg (pairWord (mkIntB false
          (trimZerosW (addNatB (fstWord (fstWord (sndWord q))) (sndWord (fstWord (sndWord q)))).tail))
          (sndWord (sndWord q)))]) :=
      core_comp hSignC hdMid
    exact (core_iteBool hcond (core_pair hlo hmid) (core_pair hmid hhi)).of_eq fun _ => rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ lo hi, acc = pairWord lo hi ∧
      decodeNatB lo ≤ 2 ^ u.length ∧ decodeNatB hi ≤ 2 ^ u.length ∧
      lo.length ≤ u.length + 1 ∧ hi.length ≤ u.length + 1
  have hloopC : CorePolyTimeFn loopFn := by
    refine core_loopBits_bounded (stepFn := stepFn) core_id hinitC hstepC Inv 8 1 ?_ ?_
    · intro u
      refine ⟨[], pow2NatB u.length, rfl, by simp [decodeNatB], ?_, by simp, by simp [pow2NatB]⟩
      rw [pow2NatB_eq_encodeNatB, decodeNatB_encodeNatB]
    · intro u _ acc ⟨lo, hi, hacc, hlo_v, hhi_v, hlo_l, hhi_l⟩
      subst hacc
      have hacc_len : (pairWord lo hi).length ≤ 8 * (u.length + 1) ^ 1 := by
        rw [pairWord_length, Nat.pow_one]; omega
      refine ⟨hacc_len, ?_⟩
      dsimp only [stepFn, exactSignBisectStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      set mid := trimZerosW (addNatB lo hi).tail
      have hmid_eq : mid = encodeNatB ((decodeNatB lo + decodeNatB hi) / 2) := by
        dsimp only [mid]
        rw [trimZerosW_tail_eq_encodeNatB, (addNatB_spec lo hi).2.1]
      have hmid_val : decodeNatB mid ≤ 2 ^ u.length := by
        rw [hmid_eq, decodeNatB_encodeNatB]; omega
      have hmid_lt : (decodeNatB lo + decodeNatB hi) / 2 < 2 ^ (u.length + 1) := by
        have h2 : 2 ^ (u.length + 1) = 2 * 2 ^ u.length := by rw [Nat.pow_succ]; omega
        have hpos : 0 < 2 ^ u.length := Nat.pow_pos (by decide : 0 < 2)
        omega
      have hmid_len : mid.length ≤ u.length + 1 := by
        rw [hmid_eq]; exact encodeNatB_length_le_of_lt_pow2 hmid_lt
      by_cases hcond : signNonneg (pairWord (mkIntB false mid) u) = true
      · simp only [hcond, ↓reduceIte]
        exact ⟨lo, mid, rfl, hlo_v, hmid_val, hlo_l, hmid_len⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨mid, hi, rfl, hmid_val, hhi_v, hmid_len, hhi_l⟩
  have hbracketC : CorePolyTimeFn bracketW :=
    core_pair
      (core_pair (core_mkIntB_of (core_const [false]) (core_fst_of hloopC)) core_id)
      (core_pair (core_mkIntB_of (core_const [false]) (core_snd_of hloopC)) core_id)
  have hiter : ∀ n t, t ≤ n → ∃ L H,
      (List.replicate t true).foldl
        (fun acc _ => exactSignBisectStep signNonneg (List.replicate n true) acc)
        (pairWord (encodeNatB 0) (encodeNatB (2 ^ n))) = pairWord (encodeNatB L) (encodeNatB H) ∧
      H ≤ 2 ^ n ∧ H - L = 2 ^ (n - t) ∧
      g ((kfOfNatPow2 L n).toRat) ≤ 0 ∧ 0 ≤ g ((kfOfNatPow2 H n).toRat) := by
    intro n t ht
    induction t with
    | zero =>
        have h0_eq : (kfOfNatPow2 0 n).toRat = 0 := by simp [kfOfNatPow2]
        have h1_eq : (kfOfNatPow2 (2 ^ n) n).toRat = 1 := by
          simp only [kfOfNatPow2, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2,
            Nat.cast_pow, Nat.cast_ofNat]
          exact div_self (two_pow_rat_ne_zero n)
        exact ⟨0, 2 ^ n, rfl, le_rfl, by simp, h0_eq ▸ hg0, h1_eq ▸ hg1⟩
    | succ t ih =>
        obtain ⟨L, H, heq, hH, hgap, hlo, hhi⟩ := ih (by omega)
        rw [List.replicate_succ', List.foldl_append, heq, List.foldl_cons, List.foldl_nil]
        dsimp only [exactSignBisectStep]
        rw [fstWord_pairWord, sndWord_pairWord]
        have hadd := (addNatB_spec (encodeNatB L) (encodeNatB H)).2.1
        rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB] at hadd
        set d := n - t
        have hd : 1 ≤ d := by omega
        set mid := L + 2 ^ (d - 1)
        have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
          rw [← Nat.pow_succ', show (d - 1).succ = d by omega]
        have hpos_d : 0 < 2 ^ (d - 1) := Nat.pow_pos (by decide : 0 < 2)
        have hdiv : (L + H) / 2 = mid := by dsimp only [mid]; omega
        have hmid_w : trimZerosW (addNatB (encodeNatB L) (encodeNatB H)).tail = encodeNatB mid := by
          rw [trimZerosW_tail_eq_encodeNatB, hadd, hdiv]
        have hmk : mkIntB false (encodeNatB mid) = encodeIntB (mid : Int) := by
          have hsp := mkIntB_spec false (encodeNatB mid)
          rw [decodeNatB_encodeNatB] at hsp
          simpa using hsp
        have hdMid : pairWord (mkIntB false (encodeNatB mid)) (List.replicate n true) =
            encodeDyadic (kfOfNatPow2 mid n) := by
          rw [hmk]; rfl
        rw [hmid_w, hdMid]
        have hd_sub : n - (t + 1) = d - 1 := by omega
        by_cases hpos : signNonneg (encodeDyadic (kfOfNatPow2 mid n)) = true
        · simp only [hpos, ↓reduceIte]
          refine ⟨L, mid, rfl, by dsimp only [mid]; omega,
            by rw [hd_sub]; dsimp only [mid]; omega, hlo, (hSignSpec _).mp hpos⟩
        · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
          have hle0 : g ((kfOfNatPow2 mid n).toRat) ≤ 0 := by
            by_contra hgt
            exact hpos ((hSignSpec _).mpr (le_of_lt (lt_of_not_ge hgt)))
          refine ⟨mid, H, rfl, hH, by rw [hd_sub]; dsimp only [mid]; omega, hle0, hhi⟩
  let LFn : Nat → Nat := fun n => decodeNatB (fstWord (loopFn (List.replicate n true)))
  refine ⟨bracketW, LFn, (polyWordFn_iff_corePolyTimeFn _).mpr hbracketC, ?_, ?_⟩
  · intro n
    obtain ⟨L, H, hloop, hH, hgap, _, _⟩ := hiter n n le_rfl
    have hHL : H = L + 1 := by
      have : 2 ^ (n - n) = 1 := by simp
      omega
    have hloop_eq : loopFn (List.replicate n true) = pairWord (encodeNatB L) (encodeNatB (L + 1)) := by
      dsimp only [loopFn, stepFn, initFn]
      rw [List.length_replicate, pow2NatB_eq_encodeNatB]
      have h0 : ([] : Word) = encodeNatB 0 := by simp [encodeNatB]
      rw [h0, hloop, hHL]
    have hL_eq : LFn n = L := by
      dsimp only [LFn]; rw [hloop_eq, fstWord_pairWord, decodeNatB_encodeNatB]
    rw [hL_eq]
    dsimp only [bracketW]
    rw [hloop_eq, fstWord_pairWord, sndWord_pairWord]
    have hmkL : mkIntB false (encodeNatB L) = encodeIntB (L : Int) := by
      have hsp := mkIntB_spec false (encodeNatB L)
      rw [decodeNatB_encodeNatB] at hsp
      simpa using hsp
    have hmkH : mkIntB false (encodeNatB (L + 1)) = encodeIntB ((L + 1 : Nat) : Int) := by
      have hsp := mkIntB_spec false (encodeNatB (L + 1))
      rw [decodeNatB_encodeNatB] at hsp
      simpa using hsp
    rw [hmkL, hmkH]; rfl
  · intro n
    obtain ⟨L, H, hloop, hH, hgap, hlo, hhi⟩ := hiter n n le_rfl
    have hHL : H = L + 1 := by
      have : 2 ^ (n - n) = 1 := by simp
      omega
    have hloop_eq : loopFn (List.replicate n true) = pairWord (encodeNatB L) (encodeNatB (L + 1)) := by
      dsimp only [loopFn, stepFn, initFn]
      rw [List.length_replicate, pow2NatB_eq_encodeNatB]
      have h0 : ([] : Word) = encodeNatB 0 := by simp [encodeNatB]
      rw [h0, hloop, hHL]
    have hL_eq : LFn n = L := by
      dsimp only [LFn]; rw [hloop_eq, fstWord_pairWord, decodeNatB_encodeNatB]
    rw [hL_eq]
    refine ⟨by omega, hlo, hHL ▸ hhi⟩

end PNP.KF82MaximizationAndIntegrationEquivCore
