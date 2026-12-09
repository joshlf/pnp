/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Khaniki22V10NonstandardNWCore
import PNP.Khaniki22V10NonstandardNWHardness
import PNP.ParisWilkieAC0FregeCore
import PNP.AC0FregePHPLowerBound

/-!
# Constructive Nonstandard `V¹₀` Cut-Folding Repair (`ℤ[ω]≥0`) for Khaniki (CCC 2022)

This module repairs the model-theoretic nonstandard `V¹₀` bijection-folding section (Section 4) of
`PNP.Khaniki22V10NonstandardNWHardness` (formalizing Erfan Khaniki, *Nisan–Wigderson Generators in
Proof Complexity: New Lower Bounds*, CCC 2022, LIPIcs 234:17:1–15,
`https://doi.org/10.4230/LIPIcs.CCC.2022.17`, building on Krajíček, *Bounded Arithmetic,
Propositional Logic, and Complexity Theory*, 1995, `https://doi.org/10.1017/CBO9780511529948`)
while preserving Sections 5–7's unconditional propositional `AC⁰`-Frege lower bounds verbatim:

1. **Formal Additive Refutations of Section 4 Vacuities (`Section 1`):**
   - `khaniki22_finBijection_succ_isEmpty`: `IsEmpty (FinBijection (Fin (k + 1)) (Fin k))` for
     every `k : Nat` (choice-free `List.Nodup` pigeonhole proof).
   - `khaniki22_krajicekV10FregeBridge_isEmpty`: unconditional `IsEmpty (KrajicekV10FregeBridge k)`
     for every `k : Nat`, because `AC0FregeDerivation.symbolSize` is definitionally `... + 1 > 0`,
     allowing `B.php_extension_exists 0 0 (fun _ => Nat.succ_pos _)` to discharge `False`.
   - `khaniki22_idempotent_natPair_mul_le_mul_refuted`: refutes naive idempotent `Nat × Nat`
     nonstandard models (`(0, 10) ≤ (1, 0)` yet `(0, 10) * (1, 0) = (10, 0) > (1, 0) = (1, 0) * (1, 0)`),
     and refutes `ℕ[ω]` Euclidean division by `ω + 1` (`ω² = (ω - 1)(ω + 1) + 1`).

2. **Constructive Ordered Polynomial Semiring `ZPolyNonneg` (`ℤ[ω]≥0`, `Section 2`):**
   - Constructs canonical little-endian integer polynomials `ZPoly` (`ℤ[ω]`) with zero trailing zeros
     and proves the commutative ring axioms, leading-coefficient total order (`ω > ℕ`), discrete
     step law `p < q ↔ p + 1 ≤ q`, and the nonnegative cone `ZPolyNonneg` (`ℤ[ω]≥0`).
   - Instantiates all `17` fields of `TwoSortedV10Model` (`zPolyNonnegV10Model`), exact truncated
     subtraction, exact unique Euclidean division by both `ω` and `ω + 1` (via Horner synthetic
     division with sign adjustment), and a constructive Hilbert-hotel `InternalCutBijection`
     `{x < ω + 1} ↔ {y < ω}` shifting the degree-`1` ray `ω + c ↦ ω + (c - 1)` (`c ≤ 0`) while
     fixing every standard natural number `n ∈ ℕ`.

3. **Non-Vacuous Internal Lemma 12 Folding, Anti-Collapse, & Polymorphic `RelStructure` Bridge
   (`Section 3`):**
   - Proves unconditional anti-collapse on `stdNatV10Model`:
     `IsEmpty (InternalCutBijection stdNatV10Model (k + 1) k)` for every `k : Nat`.
   - Defines `NonstandardFoldModel`, instantiates it constructively with `zPolyNonnegFoldModel`,
     and proves non-vacuous internal Khaniki Lemma 12 (`internalFoldBlockBijection`,
     `internalFoldSegBijection`, `internalPiecewiseFoldF`,
     `internalPiecewiseFoldF_preserves_onesPrefix`) over ANY `F : NonstandardFoldModel`.
   - Bridges directly into live polymorphic `RelStructure sig {x : F.model.Num // F.lt x L}` and
     `Khaniki22V10NonstandardNWCore.relFormula_bijection_invariance`, proving
     `repaired_khaniki_v10_model_falsifies_tauNW` and instantiating it constructively at
     `L = 3ω², T = ω², γ = ω² + ω`.
   - Defines `RepairedKrajicekV10FregeBridge`, proves it is constructively inhabited
     (`repairedKrajicekV10FregeBridge_inhabited`), and pairs it with Sections 5–7's unconditional
     propositional `AC⁰`-Frege lower bounds.
-/

set_option autoImplicit false

namespace PNP.NonstandardV10CutFoldingRepair

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregePHPLowerBound
open PNP.Khaniki22V10NonstandardNWCore
open PNP.Khaniki22V10NonstandardNWHardness

/-! ## Section 1: Formal Additive Refutations of `FinBijection`, `KrajicekV10FregeBridge`, & Naive Models -/

section AdditiveRefutations

/-- Choice-free `List.Nodup` pigeonhole helper: if `l₁` has no duplicates and every element of `l₁`
belongs to `l₂`, then `l₁.length ≤ l₂.length`. -/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
      have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self)
      have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
      have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
      have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      have ih := nodup_length_le_of_subset as (l₂.erase a) has_nd hsub'
      have herase : (l₂.erase a).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha_mem]
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
        omega
      simp only [List.length_cons]
      omega

/-- **Refutation 1 (`FinBijection (Fin (k + 1)) (Fin k)` Is Unconditionally `IsEmpty`):**
For every `k : Nat`, there is no bijection `Fin (k + 1) ↔ Fin k` in Lean's standard meta-logic. -/
theorem khaniki22_finBijection_succ_isEmpty (k : Nat) :
    IsEmpty (FinBijection (Fin (k + 1)) (Fin k)) := by
  refine ⟨fun σ => ?_⟩
  have hinj : Function.Injective σ.toFun := fun a b h => by
    have h' := congrArg σ.invFun h
    rwa [σ.left_inv, σ.left_inv] at h'
  let img := (List.finRange (k + 1)).map σ.toFun
  have hnd : img.Nodup := (List.nodup_finRange (k + 1)).map hinj
  have hsub : ∀ x ∈ img, x ∈ List.finRange k := fun x _ => List.mem_finRange x
  have hle := nodup_length_le_of_subset img (List.finRange k) hnd hsub
  simp only [img, List.length_map, List.length_finRange] at hle
  omega

/-- **Refutation 2 (`KrajicekV10FregeBridge k` Is Unconditionally `IsEmpty` for ALL `k : Nat`):**
Because `AC0FregeDerivation.symbolSize` is definitionally `... + 1 > 0`, instantiating
`B.php_extension_exists 0 0 (fun _ => Nat.succ_pos _)` with `P := False` and
`khaniki22_finBijection_succ_isEmpty k` derives `False` for every `k : Nat`. -/
theorem khaniki22_krajicekV10FregeBridge_isEmpty (k : Nat) :
    IsEmpty (KrajicekV10FregeBridge k) := by
  refine ⟨fun B => ?_⟩
  have hpos : ∀ π : AC0FregeRefutation (fOntoPhpCNF k) 0, 0 < π.symbolSize :=
    fun π => Nat.succ_pos _
  obtain ⟨_, _, _, hP⟩ := B.php_extension_exists 0 0 hpos
  exact hP False (khaniki22_finBijection_succ_isEmpty k).false

/-- **Refutation 3 (`sound_of_php_bijection` Conclusion Vacuity):**
The conclusion `¬ Nonempty (FinBijection (Fin (k + 1)) (Fin k))` of `KrajicekV10FregeBridge.sound_of_php_bijection`
holds unconditionally for every `k : Nat` without any proof-complexity hypothesis. -/
theorem khaniki22_sound_of_php_bijection_vacuous (k : Nat) :
    ¬ Nonempty (FinBijection (Fin (k + 1)) (Fin k)) :=
  fun ⟨σ⟩ => (khaniki22_finBijection_succ_isEmpty k).false σ

/-- Lexicographic preorder on naive idempotent `Nat × Nat` pairs `(a, b)` modeling `a · ω + b`
with the broken idempotent multiplication law `ω * ω = ω`. -/
def idempNatPairLe (x y : Nat × Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

/-- Naive idempotent `Nat × Nat` multiplication (`(a₁ ω + b₁)(a₂ ω + b₂) = (a₁ a₂ + a₁ b₂ + b₁ a₂) ω + b₁ b₂`). -/
def idempNatPairMul (x y : Nat × Nat) : Nat × Nat :=
  (x.1 * y.1 + x.1 * y.2 + x.2 * y.1, x.2 * y.2)

/-- **Refutation 4 (Idempotent `Nat × Nat` Violates `TwoSortedV10Model.mul_le_mul`):**
`(0, 10) ≤ (1, 0)` and `(1, 0) ≤ (1, 0)`, yet
`(0, 10) * (1, 0) = (10, 0) > (1, 0) = (1, 0) * (1, 0)`! -/
theorem khaniki22_idempotent_natPair_mul_le_mul_refuted :
    idempNatPairLe (0, 10) (1, 0) ∧
    idempNatPairLe (1, 0) (1, 0) ∧
    idempNatPairMul (0, 10) (1, 0) = (10, 0) ∧
    idempNatPairMul (1, 0) (1, 0) = (1, 0) ∧
    ¬ idempNatPairLe (idempNatPairMul (0, 10) (1, 0)) (idempNatPairMul (1, 0) (1, 0)) := by
  refine ⟨Or.inl (by decide), Or.inr ⟨rfl, le_rfl⟩, rfl, rfl, ?_⟩
  intro h
  rcases h with hlt | ⟨heq, _⟩
  · exact absurd hlt (by decide)
  · exact absurd heq (by decide)

/-- **Refutation 5 (Nonnegative `ℕ[ω]` Fails Euclidean Division by `ω + 1`):**
In the semiring `ℕ[ω]` (`a₀ + a₁ ω + a₂ ω² + ...`, `a_i : Nat`), no quotient `q = q₀ + q₁ ω` and
remainder `r = r₀ + r₁ ω` with `r₀, r₁ ∈ ℕ` and `r < ω + 1` (i.e. `r₁ = 0` or `(r₁ = 1 ∧ r₀ = 0)`)
satisfies `(ω + 1) * q + r = ω²`, because equating coefficients forces `q₁ = 1` and `q₀ + 1 = 0`,
impossible in `ℕ`! -/
theorem khaniki22_natPoly_no_div_omega_plus_one :
    ¬ ∃ (q₀ q₁ r₀ r₁ : Nat),
      (r₁ = 0 ∨ (r₁ = 1 ∧ r₀ = 0)) ∧
      q₀ + r₀ = 0 ∧ q₀ + q₁ + r₁ = 0 ∧ q₁ = 1 := by
  rintro ⟨q₀, q₁, r₀, r₁, _, _, h1, h2⟩
  omega

end AdditiveRefutations

/-! ## Section 2: Constructive Ordered Polynomial Ring `ZPoly` (`ℤ[ω]`) & Semiring `ZPolyNonneg` (`ℤ[ω]≥0`) -/

section ZPolyNonnegCore

/-- Strip trailing zero coefficients from a little-endian integer coefficient list. -/
def trim : List Int → List Int
  | [] => []
  | a :: as =>
      match trim as with
      | [] => if a = 0 then [] else [a]
      | ts => a :: ts

/-- Every trimmed coefficient list has no trailing zero (`getLast? ≠ some 0`). -/
theorem trim_noTrailingZero : ∀ l : List Int, (trim l).getLast? ≠ some 0
  | [] => by simp [trim]
  | a :: as => by
      have ih := trim_noTrailingZero as
      dsimp only [trim]
      cases h : trim as with
      | nil =>
          split_ifs with ha
          · simp
          · simp [ha]
      | cons t ts =>
          rw [h] at ih
          simpa only [List.getLast?_cons_cons] using ih

/-- Trimming preserves every coefficient lookup `getD i 0`. -/
theorem trim_getD : ∀ (l : List Int) (i : Nat), (trim l).getD i 0 = l.getD i 0
  | [], i => by simp [trim]
  | a :: as, i => by
      have ih := trim_getD as
      dsimp only [trim]
      cases h : trim as with
      | nil =>
          have has0 : ∀ j : Nat, as.getD j 0 = 0 := fun j => by
            have := ih j
            rw [h] at this
            exact this.symm
          split_ifs with ha
          · cases i with
            | zero => simp [ha]
            | succ j => exact (has0 j).symm
          · cases i with
            | zero => rfl
            | succ j => exact (has0 j).symm
      | cons t ts =>
          cases i with
          | zero => rfl
          | succ j =>
              have := ih j
              rw [h] at this
              exact this

/-- Helper: if `l.getLast? ≠ some 0` and every `l.getD i 0 = 0`, then `l = []`. -/
private theorem list_eq_nil_of_getD_zero :
    ∀ {l : List Int}, l.getLast? ≠ some 0 → (∀ i : Nat, l.getD i 0 = 0) → l = []
  | [], _, _ => rfl
  | a :: as, hnz, h0 => by
      cases as with
      | nil =>
          have ha : a = 0 := h0 0
          simp [ha] at hnz
      | cons b bs =>
          have hnz' : (b :: bs).getLast? ≠ some 0 := by
            simpa only [List.getLast?_cons_cons] using hnz
          have hsub := list_eq_nil_of_getD_zero hnz' (fun i => h0 (i + 1))
          cases hsub

/-- Two canonical lists (with no trailing zeros) having identical `getD i 0` are equal. -/
private theorem list_eq_of_getD_eq :
    ∀ {l₁ l₂ : List Int}, l₁.getLast? ≠ some 0 → l₂.getLast? ≠ some 0 →
      (∀ i : Nat, l₁.getD i 0 = l₂.getD i 0) → l₁ = l₂
  | [], l₂, _, h2, heq =>
      (list_eq_nil_of_getD_zero h2 fun i => (heq i).symm).symm
  | a :: as, [], h1, _, heq =>
      list_eq_nil_of_getD_zero h1 fun i => heq i
  | a :: as, b :: bs, h1, h2, heq => by
      have hab : a = b := heq 0
      subst hab
      congr 1
      have h1' : as.getLast? ≠ some 0 := by
        cases as with
        | nil => simp
        | cons _ _ => simpa only [List.getLast?_cons_cons] using h1
      have h2' : bs.getLast? ≠ some 0 := by
        cases bs with
        | nil => simp
        | cons _ _ => simpa only [List.getLast?_cons_cons] using h2
      exact list_eq_of_getD_eq h1' h2' fun i => heq (i + 1)

/-- Canonical integer polynomial `ℤ[ω]` in little-endian form `[a₀, a₁, ..., a_d]` with no trailing
zeros (`coeffs.getLast? ≠ some 0`). -/
structure ZPoly where
  -- Little-endian coefficient list `[a₀, a₁, ..., a_d]`.
  coeffs : List Int
  -- Canonical invariant forbidding trailing zero coefficients.
  noTrailingZero : coeffs.getLast? ≠ some 0
  deriving DecidableEq

/-- Coefficient of `ω ^ i` in `p : ZPoly`. -/
def ZPoly.coeff (p : ZPoly) (i : Nat) : Int :=
  p.coeffs.getD i 0

/-- Construct a canonical `ZPoly` by trimming trailing zeros. -/
def ZPoly.mkTrim (l : List Int) : ZPoly :=
  ⟨trim l, trim_noTrailingZero l⟩

/-- Coefficient lookup on `ZPoly.mkTrim l` agrees with `l.getD i 0`. -/
@[simp] theorem ZPoly.coeff_mkTrim (l : List Int) (i : Nat) :
    (ZPoly.mkTrim l).coeff i = l.getD i 0 :=
  trim_getD l i

/-- Coefficient extensionality for `ZPoly`. -/
theorem ZPoly.ext {p q : ZPoly} (h : ∀ i : Nat, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q
  congr 1
  exact list_eq_of_getD_eq ‹_› ‹_› h

/-- Zero polynomial `0 ∈ ℤ[ω]`. -/
def ZPoly.zero : ZPoly := ⟨[], by simp⟩

/-- Unit polynomial `1 ∈ ℤ[ω]`. -/
def ZPoly.one : ZPoly := ⟨[1], by decide⟩

/-- Nonstandard indeterminate `ω ∈ ℤ[ω]` (`[0, 1]`). -/
def ZPoly.omega : ZPoly := ⟨[0, 1], by decide⟩

/-- Constant integer polynomial `c ∈ ℤ[ω]`. -/
def ZPoly.const (c : Int) : ZPoly := ZPoly.mkTrim [c]

/-- Raw coefficient-wise addition of two integer lists. -/
def addRaw : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addRaw as bs

/-- Coefficient lookup for `addRaw`. -/
theorem addRaw_getD : ∀ (as bs : List Int) (i : Nat),
    (addRaw as bs).getD i 0 = as.getD i 0 + bs.getD i 0
  | [], bs, i => by simp [addRaw]
  | a :: as, [], i => by simp [addRaw]
  | a :: as, b :: bs, 0 => by simp [addRaw]
  | a :: as, b :: bs, i + 1 => by
      simpa only [addRaw, List.getD_cons_succ] using addRaw_getD as bs i

/-- Addition in `ℤ[ω]`. -/
def ZPoly.add (p q : ZPoly) : ZPoly :=
  ZPoly.mkTrim (addRaw p.coeffs q.coeffs)

/-- Negation in `ℤ[ω]`. -/
def ZPoly.neg (p : ZPoly) : ZPoly :=
  ZPoly.mkTrim (p.coeffs.map (- ·))

/-- Subtraction in `ℤ[ω]`. -/
def ZPoly.sub (p q : ZPoly) : ZPoly :=
  p.add q.neg

/-- Scalar multiplication `a · p` in `ℤ[ω]`. -/
def ZPoly.scale (a : Int) (p : ZPoly) : ZPoly :=
  ZPoly.mkTrim (p.coeffs.map (a * ·))

/-- Multiplication by `ω` (`shiftX p = ω · p`) in `ℤ[ω]`. -/
def ZPoly.shiftX (p : ZPoly) : ZPoly :=
  ZPoly.mkTrim (0 :: p.coeffs)

/-- Raw polynomial multiplication on little-endian coefficient lists. -/
def mulRaw : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => addRaw (bs.map (a * ·)) (0 :: mulRaw as bs)

/-- Multiplication in `ℤ[ω]`. -/
def ZPoly.mul (p q : ZPoly) : ZPoly :=
  ZPoly.mkTrim (mulRaw p.coeffs q.coeffs)

/-- Coefficient of `ZPoly.zero` is `0` at every index. -/
@[simp] theorem ZPoly.coeff_zero (i : Nat) : ZPoly.zero.coeff i = 0 := rfl

/-- Coefficient of `ZPoly.one` is `1` at degree `0` and `0` elsewhere. -/
@[simp] theorem ZPoly.coeff_one (i : Nat) : ZPoly.one.coeff i = if i = 0 then 1 else 0 := by
  cases i <;> rfl

/-- Coefficient of `ZPoly.omega` is `1` at degree `1` and `0` elsewhere. -/
@[simp] theorem ZPoly.coeff_omega (i : Nat) : ZPoly.omega.coeff i = if i = 1 then 1 else 0 := by
  cases i with
  | zero => rfl
  | succ j => cases j <;> rfl

/-- Coefficient of a constant polynomial `ZPoly.const c`. -/
@[simp] theorem ZPoly.coeff_const (c : Int) (i : Nat) :
    (ZPoly.const c).coeff i = if i = 0 then c else 0 := by
  dsimp only [ZPoly.const]
  rw [ZPoly.coeff_mkTrim]
  cases i <;> rfl

/-- Coefficient of a sum `p.add q` in `ℤ[ω]`. -/
@[simp] theorem ZPoly.coeff_add (p q : ZPoly) (i : Nat) :
    (p.add q).coeff i = p.coeff i + q.coeff i := by
  dsimp only [ZPoly.add]
  rw [ZPoly.coeff_mkTrim, addRaw_getD]
  rfl

/-- Coefficient of a negation `p.neg` in `ℤ[ω]`. -/
@[simp] theorem ZPoly.coeff_neg (p : ZPoly) (i : Nat) :
    p.neg.coeff i = -(p.coeff i) := by
  dsimp only [ZPoly.neg]
  rw [ZPoly.coeff_mkTrim]
  have hmap : ∀ (l : List Int) (k : Nat), (l.map (- ·)).getD k 0 = -(l.getD k 0) := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a as ih =>
        intro k
        cases k with
        | zero => simp
        | succ j => simpa using ih j
  exact hmap p.coeffs i

/-- Coefficient of a difference `p.sub q` in `ℤ[ω]`. -/
@[simp] theorem ZPoly.coeff_sub (p q : ZPoly) (i : Nat) :
    (p.sub q).coeff i = p.coeff i - q.coeff i := by
  dsimp only [ZPoly.sub]
  rw [ZPoly.coeff_add, ZPoly.coeff_neg]
  omega

/-- Coefficient of a scalar multiple `p.scale a` in `ℤ[ω]`. -/
@[simp] theorem ZPoly.coeff_scale (a : Int) (p : ZPoly) (i : Nat) :
    (p.scale a).coeff i = a * p.coeff i := by
  dsimp only [ZPoly.scale]
  rw [ZPoly.coeff_mkTrim]
  have hmap : ∀ (l : List Int) (k : Nat), (l.map (a * ·)).getD k 0 = a * l.getD k 0 := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons x xs ih =>
        intro k
        cases k with
        | zero => simp
        | succ j => simpa using ih j
  exact hmap p.coeffs i

/-- Constant coefficient of `p.shiftX` (`ω * p`) is `0`. -/
@[simp] theorem ZPoly.coeff_shiftX_zero (p : ZPoly) : p.shiftX.coeff 0 = 0 := by
  simp [ZPoly.shiftX]

/-- Degree-`(i + 1)` coefficient of `p.shiftX` (`ω * p`) equals `p.coeff i`. -/
@[simp] theorem ZPoly.coeff_shiftX_succ (p : ZPoly) (i : Nat) :
    p.shiftX.coeff (i + 1) = p.coeff i := by
  dsimp only [ZPoly.shiftX]
  rw [ZPoly.coeff_mkTrim]
  rfl

/-- Helper: `getD` of `l.map (a * ·)` is `a * l.getD k 0`. -/
private theorem map_mul_getD (a : Int) : ∀ (l : List Int) (k : Nat),
    (l.map (a * ·)).getD k 0 = a * l.getD k 0
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: as, k + 1 => by simpa using map_mul_getD a as k

/-- Helper: `mulRaw` respects coefficient-wise equality in its right argument. -/
private theorem mulRaw_getD_congr_right {bs₁ bs₂ : List Int}
    (h : ∀ i : Nat, bs₁.getD i 0 = bs₂.getD i 0) :
    ∀ (as : List Int) (i : Nat), (mulRaw as bs₁).getD i 0 = (mulRaw as bs₂).getD i 0
  | [], _ => rfl
  | a :: as, i => by
      dsimp only [mulRaw]
      rw [addRaw_getD, addRaw_getD, map_mul_getD, map_mul_getD, h i]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          rw [mulRaw_getD_congr_right h as j]

/-- Helper: `mulRaw` distributes over `addRaw` on the right (at the `getD` level). -/
private theorem mulRaw_addRaw_right :
    ∀ (as bs cs : List Int) (i : Nat),
      (mulRaw as (addRaw bs cs)).getD i 0 = (mulRaw as bs).getD i 0 + (mulRaw as cs).getD i 0
  | [], _, _, _ => by simp [mulRaw]
  | a :: as, bs, cs, i => by
      dsimp only [mulRaw]
      rw [addRaw_getD, addRaw_getD, addRaw_getD, map_mul_getD, map_mul_getD, map_mul_getD,
        addRaw_getD, Int.mul_add]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          rw [mulRaw_addRaw_right as bs cs j]
          omega

/-- Helper: `mulRaw` distributes over `addRaw` on the left (at the `getD` level). -/
private theorem mulRaw_addRaw_left :
    ∀ (as bs cs : List Int) (i : Nat),
      (mulRaw (addRaw as bs) cs).getD i 0 = (mulRaw as cs).getD i 0 + (mulRaw bs cs).getD i 0
  | [], bs, cs, i => by simp [addRaw, mulRaw]
  | a :: as, [], cs, i => by simp [addRaw, mulRaw]
  | a :: as, b :: bs, cs, i => by
      dsimp only [addRaw, mulRaw]
      rw [addRaw_getD, addRaw_getD, addRaw_getD, map_mul_getD, map_mul_getD, map_mul_getD,
        Int.add_mul]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          rw [mulRaw_addRaw_left as bs cs j]
          omega

/-- Helper: `mulRaw` on a shifted left list shifts the output by `1`. -/
private theorem mulRaw_cons_zero_left (as bs : List Int) (i : Nat) :
    (mulRaw (0 :: as) bs).getD i 0 = (0 :: mulRaw as bs).getD i 0 := by
  dsimp only [mulRaw]
  rw [addRaw_getD, map_mul_getD, Int.zero_mul, Int.zero_add]

/-- Helper: `mulRaw` on a shifted right list shifts the output by `1`. -/
private theorem mulRaw_cons_zero_right :
    ∀ (as bs : List Int) (i : Nat),
      (mulRaw as (0 :: bs)).getD i 0 = (0 :: mulRaw as bs).getD i 0
  | [], _, i => by cases i <;> simp [mulRaw]
  | a :: as, bs, 0 => by
      dsimp only [mulRaw]
      rw [addRaw_getD, map_mul_getD]
      simp
  | a :: as, bs, i + 1 => by
      dsimp only [mulRaw]
      rw [addRaw_getD, map_mul_getD]
      simp only [List.getD_cons_succ]
      rw [mulRaw_cons_zero_right as bs i]
      cases i with
      | zero =>
          rw [addRaw_getD, map_mul_getD]
      | succ j =>
          simp only [List.getD_cons_succ]
          rw [addRaw_getD, map_mul_getD]
          rfl

/-- Helper: `mulRaw` commutes with scalar multiplication on the left. -/
private theorem mulRaw_scale_left (c : Int) :
    ∀ (as bs : List Int) (i : Nat),
      (mulRaw (as.map (c * ·)) bs).getD i 0 = c * (mulRaw as bs).getD i 0
  | [], _, _ => by simp [mulRaw]
  | a :: as, bs, i => by
      change (mulRaw ((c * a) :: as.map (c * ·)) bs).getD i 0 = c * (mulRaw (a :: as) bs).getD i 0
      dsimp only [mulRaw]
      rw [addRaw_getD, addRaw_getD, map_mul_getD, map_mul_getD, Int.mul_add, Int.mul_assoc]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          rw [mulRaw_scale_left c as bs j]

/-- Helper: `mulRaw` commutes with scalar multiplication on the right. -/
private theorem mulRaw_scale_right (c : Int) :
    ∀ (as bs : List Int) (i : Nat),
      (mulRaw as (bs.map (c * ·))).getD i 0 = c * (mulRaw as bs).getD i 0
  | [], _, _ => by simp [mulRaw]
  | a :: as, bs, i => by
      dsimp only [mulRaw]
      rw [addRaw_getD, addRaw_getD, map_mul_getD, map_mul_getD, map_mul_getD, Int.mul_add]
      have hcomm : a * (c * bs.getD i 0) = c * (a * bs.getD i 0) := by
        rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
      rw [hcomm]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          rw [mulRaw_scale_right c as bs j]

/-- Helper: `mulRaw` respects trimming in its left argument. -/
private theorem mulRaw_getD_congr_left :
    ∀ {as₁ as₂ : List Int}, (∀ i : Nat, as₁.getD i 0 = as₂.getD i 0) →
      ∀ (bs : List Int) (i : Nat), (mulRaw as₁ bs).getD i 0 = (mulRaw as₂ bs).getD i 0
  | [], [], _, _, _ => rfl
  | [], b :: bs', h, cs, i => by
      have hb : b = 0 := (h 0).symm
      subst hb
      dsimp only [mulRaw]
      rw [addRaw_getD, map_mul_getD, Int.zero_mul, Int.zero_add]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          exact mulRaw_getD_congr_left (as₁ := []) (as₂ := bs') (fun k => h (k + 1)) cs j
  | a :: as', [], h, cs, i => by
      have ha : a = 0 := h 0
      subst ha
      dsimp only [mulRaw]
      rw [addRaw_getD, map_mul_getD, Int.zero_mul, Int.zero_add]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          exact mulRaw_getD_congr_left (as₁ := as') (as₂ := []) (fun k => h (k + 1)) cs j
  | a :: as', b :: bs', h, cs, i => by
      have hab : a = b := h 0
      subst hab
      dsimp only [mulRaw]
      rw [addRaw_getD, addRaw_getD]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          rw [mulRaw_getD_congr_left (fun k => h (k + 1)) cs j]

/-- Helper: associativity of `mulRaw` at the `getD` level. -/
private theorem mulRaw_assoc :
    ∀ (as bs cs : List Int) (i : Nat),
      (mulRaw (mulRaw as bs) cs).getD i 0 = (mulRaw as (mulRaw bs cs)).getD i 0
  | [], _, _, _ => by simp [mulRaw]
  | a :: as, bs, cs, i => by
      dsimp only [mulRaw]
      rw [mulRaw_addRaw_left, mulRaw_scale_left, mulRaw_cons_zero_left, addRaw_getD, map_mul_getD]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          rw [mulRaw_assoc as bs cs j]

/-- Helper: `mulRaw [1] bs` matches `bs` at every `getD`. -/
private theorem mulRaw_one_left (bs : List Int) (i : Nat) :
    (mulRaw [1] bs).getD i 0 = bs.getD i 0 := by
  dsimp only [mulRaw]
  rw [addRaw_getD, map_mul_getD, Int.one_mul]
  cases i <;> simp

/-- Helper: `mulRaw as [1]` matches `as` at every `getD`. -/
private theorem mulRaw_one_right :
    ∀ (as : List Int) (i : Nat), (mulRaw as [1]).getD i 0 = as.getD i 0
  | [], _ => by simp [mulRaw]
  | a :: as, 0 => by
      dsimp only [mulRaw]
      rw [addRaw_getD, map_mul_getD]
      simp
  | a :: as, i + 1 => by
      dsimp only [mulRaw]
      rw [addRaw_getD, map_mul_getD]
      simp only [List.getD_cons_succ, List.getD_nil, Int.mul_zero, Int.zero_add]
      exact mulRaw_one_right as i

/-- Helper: `mulRaw as []` is all zeros. -/
private theorem mulRaw_nil_right : ∀ (as : List Int) (i : Nat), (mulRaw as []).getD i 0 = 0
  | [], _ => by simp [mulRaw]
  | a :: as, 0 => by
      dsimp only [mulRaw]
      rw [addRaw_getD, map_mul_getD]
      simp
  | a :: as, i + 1 => by
      dsimp only [mulRaw]
      rw [addRaw_getD, map_mul_getD]
      simp only [List.getD_nil, Int.mul_zero, Int.zero_add, List.getD_cons_succ]
      exact mulRaw_nil_right as i

/-- Helper: commutativity of `mulRaw` at the `getD` level. -/
private theorem mulRaw_comm :
    ∀ (as bs : List Int) (i : Nat), (mulRaw as bs).getD i 0 = (mulRaw bs as).getD i 0
  | [], bs, i => by
      dsimp only [mulRaw]
      rw [mulRaw_nil_right]
      rfl
  | a :: as, bs, i => by
      have hdecomp : ∀ k : Nat, (a :: as).getD k 0 = (addRaw [a] (0 :: as)).getD k 0 := by
        intro k; cases k <;> simp [addRaw]
      rw [mulRaw_getD_congr_right hdecomp bs i, mulRaw_addRaw_right, mulRaw_cons_zero_right]
      dsimp only [mulRaw]
      rw [addRaw_getD]
      have hsingle : ∀ (xs : List Int) (k : Nat), (mulRaw xs [a]).getD k 0 = a * xs.getD k 0 := by
        intro xs
        induction xs with
        | nil => intro k; simp [mulRaw]
        | cons x xs ih =>
            intro k
            dsimp only [mulRaw]
            rw [addRaw_getD, map_mul_getD]
            cases k with
            | zero => simp [Int.mul_comm]
            | succ j =>
                simp only [List.getD_cons_succ, List.getD_nil, Int.mul_zero, Int.zero_add]
                exact ih j
      rw [map_mul_getD, hsingle bs i]
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getD_cons_succ]
          rw [mulRaw_comm as bs j]

/-- Additive commutativity in `ZPoly`. -/
theorem ZPoly.add_comm (p q : ZPoly) : p.add q = q.add p :=
  ZPoly.ext fun i => by simp [Int.add_comm]

/-- Additive associativity in `ZPoly`. -/
theorem ZPoly.add_assoc (p q r : ZPoly) : (p.add q).add r = p.add (q.add r) :=
  ZPoly.ext fun i => by simp [Int.add_assoc]

/-- Left additive identity in `ZPoly`. -/
theorem ZPoly.zero_add (p : ZPoly) : ZPoly.zero.add p = p :=
  ZPoly.ext fun i => by simp

/-- Right additive identity in `ZPoly`. -/
theorem ZPoly.add_zero (p : ZPoly) : p.add ZPoly.zero = p :=
  ZPoly.ext fun i => by simp

/-- Right additive inverse `p - p = 0` in `ZPoly`. -/
theorem ZPoly.sub_self (p : ZPoly) : p.sub p = ZPoly.zero :=
  ZPoly.ext fun i => by simp

/-- Cancellation `(p - q) + q = p` in `ZPoly`. -/
theorem ZPoly.sub_add_cancel (p q : ZPoly) : (p.sub q).add q = p :=
  ZPoly.ext fun i => by simp

/-- Cancellation `(p + q) - q = p` in `ZPoly`. -/
theorem ZPoly.add_sub_cancel (p q : ZPoly) : (p.add q).sub q = p :=
  ZPoly.ext fun i => by simp

/-- Left multiplicative identity `1 * p = p` in `ZPoly`. -/
theorem ZPoly.one_mul (p : ZPoly) : ZPoly.one.mul p = p :=
  ZPoly.ext fun i => by
    dsimp only [ZPoly.mul, ZPoly.one]
    rw [ZPoly.coeff_mkTrim, mulRaw_one_left]
    rfl

/-- Right multiplicative identity `p * 1 = p` in `ZPoly`. -/
theorem ZPoly.mul_one (p : ZPoly) : p.mul ZPoly.one = p :=
  ZPoly.ext fun i => by
    dsimp only [ZPoly.mul, ZPoly.one]
    rw [ZPoly.coeff_mkTrim, mulRaw_one_right]
    rfl

/-- Zero multiplication on the left `0 * p = 0`. -/
theorem ZPoly.zero_mul (p : ZPoly) : ZPoly.zero.mul p = ZPoly.zero :=
  ZPoly.ext fun i => by
    dsimp only [ZPoly.mul, ZPoly.zero, mulRaw]
    rw [ZPoly.coeff_mkTrim]
    rfl

/-- Zero multiplication on the right `p * 0 = 0`. -/
theorem ZPoly.mul_zero (p : ZPoly) : p.mul ZPoly.zero = ZPoly.zero :=
  ZPoly.ext fun i => by
    dsimp only [ZPoly.mul, ZPoly.zero]
    rw [ZPoly.coeff_mkTrim, mulRaw_nil_right]
    rfl

/-- Multiplicative commutativity in `ZPoly`. -/
theorem ZPoly.mul_comm (p q : ZPoly) : p.mul q = q.mul p :=
  ZPoly.ext fun i => by
    dsimp only [ZPoly.mul]
    rw [ZPoly.coeff_mkTrim, ZPoly.coeff_mkTrim, mulRaw_comm]

/-- Multiplicative associativity in `ZPoly`. -/
theorem ZPoly.mul_assoc (p q r : ZPoly) : (p.mul q).mul r = p.mul (q.mul r) :=
  ZPoly.ext fun i => by
    dsimp only [ZPoly.mul]
    rw [ZPoly.coeff_mkTrim, ZPoly.coeff_mkTrim]
    dsimp only [ZPoly.mkTrim]
    rw [mulRaw_getD_congr_left (fun k => trim_getD _ k),
      mulRaw_getD_congr_right (fun k => trim_getD _ k), mulRaw_assoc]

/-- Left distributivity `p * (q + r) = p * q + p * r` in `ZPoly`. -/
theorem ZPoly.mul_add (p q r : ZPoly) : p.mul (q.add r) = (p.mul q).add (p.mul r) :=
  ZPoly.ext fun i => by
    rw [ZPoly.coeff_add]
    dsimp only [ZPoly.mul, ZPoly.add]
    rw [ZPoly.coeff_mkTrim, ZPoly.coeff_mkTrim, ZPoly.coeff_mkTrim]
    dsimp only [ZPoly.mkTrim]
    rw [mulRaw_getD_congr_right (fun k => trim_getD _ k), mulRaw_addRaw_right]

/-- Right distributivity `(p + q) * r = p * r + q * r` in `ZPoly`. -/
theorem ZPoly.add_mul (p q r : ZPoly) : (p.add q).mul r = (p.mul r).add (q.mul r) := by
  rw [ZPoly.mul_comm, ZPoly.mul_add, ZPoly.mul_comm r p, ZPoly.mul_comm r q]

/-- Multiplication by `ω` equals `shiftX`. -/
theorem ZPoly.omega_mul (p : ZPoly) : ZPoly.omega.mul p = p.shiftX :=
  ZPoly.ext fun i => by
    dsimp only [ZPoly.mul, ZPoly.omega, ZPoly.shiftX]
    rw [ZPoly.coeff_mkTrim, ZPoly.coeff_mkTrim, mulRaw_cons_zero_left]
    cases i with
    | zero => rfl
    | succ j => simpa only [List.getD_cons_succ] using mulRaw_one_left p.coeffs j

/-- Multiplication by `const c` equals `scale c`. -/
theorem ZPoly.const_mul (c : Int) (p : ZPoly) : (ZPoly.const c).mul p = p.scale c :=
  ZPoly.ext fun i => by
    dsimp only [ZPoly.mul, ZPoly.const, ZPoly.scale]
    rw [ZPoly.coeff_mkTrim, ZPoly.coeff_mkTrim]
    dsimp only [ZPoly.mkTrim]
    rw [mulRaw_getD_congr_left (fun k => trim_getD [c] k)]
    dsimp only [mulRaw]
    rw [addRaw_getD, map_mul_getD]
    cases i <;> simp

/-- Subtraction distributivity `p * (q - r) = p * q - p * r`. -/
theorem ZPoly.mul_sub (p q r : ZPoly) : p.mul (q.sub r) = (p.mul q).sub (p.mul r) := by
  have h : (p.mul (q.sub r)).add (p.mul r) = p.mul q := by
    rw [← ZPoly.mul_add, ZPoly.sub_add_cancel]
  rw [← h, ZPoly.add_sub_cancel]

/-- Subtraction distributivity `(p - q) * r = p * r - q * r`. -/
theorem ZPoly.sub_mul (p q r : ZPoly) : (p.sub q).mul r = (p.mul r).sub (q.mul r) := by
  rw [ZPoly.mul_comm, ZPoly.mul_sub, ZPoly.mul_comm r p, ZPoly.mul_comm r q]

/-- Leading coefficient of `p : ZPoly` (`0` iff `p = 0`). -/
def ZPoly.lead (p : ZPoly) : Int :=
  p.coeffs.getLast?.getD 0

/-- Strict positivity predicate in `ℤ[ω]` (`ω > ℕ`): `p > 0` iff its leading coefficient is `> 0`. -/
def ZPoly.isPos (p : ZPoly) : Bool :=
  decide (0 < p.lead)

/-- Nonnegativity predicate in `ℤ[ω]`: `p ≥ 0` iff `p = 0` or `p > 0`. -/
def ZPoly.isNonneg (p : ZPoly) : Bool :=
  p.coeffs.isEmpty || p.isPos

/-- Helper: `getLast?` of a non-empty list agrees with `getD (l.length - 1) 0`. -/
private theorem getLast?_eq_getD_pred :
    ∀ {l : List Int}, l ≠ [] → l.getLast?.getD 0 = l.getD (l.length - 1) 0
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: b :: bs, _ => by
      have ih := getLast?_eq_getD_pred (l := b :: bs) (by simp)
      simpa only [List.getLast?_cons_cons, List.length_cons, Nat.add_sub_cancel,
        List.getD_cons_succ] using ih

/-- Helper: out-of-bounds `getD i 0` is `0`. -/
private theorem getD_eq_zero_of_ge :
    ∀ (l : List Int) (i : Nat), l.length ≤ i → l.getD i 0 = 0
  | [], _, _ => rfl
  | _ :: as, 0, h => by simp at h
  | _ :: as, i + 1, h => by
      simp only [List.length_cons] at h
      simpa only [List.getD_cons_succ] using getD_eq_zero_of_ge as i (by omega)

/-- Exact degree/top-coefficient characterization of `p.isPos = true`. -/
theorem ZPoly.isPos_iff (p : ZPoly) :
    p.isPos = true ↔ ∃ d : Nat, 0 < p.coeff d ∧ ∀ i : Nat, d < i → p.coeff i = 0 := by
  constructor
  · intro hp
    dsimp only [ZPoly.isPos] at hp
    rw [decide_eq_true_eq] at hp
    dsimp only [ZPoly.lead] at hp
    have hne : p.coeffs ≠ [] := by
      intro hnil; rw [hnil] at hp; simp at hp
    refine ⟨p.coeffs.length - 1, ?_, fun i hi => ?_⟩
    · dsimp only [ZPoly.coeff]
      rwa [← getLast?_eq_getD_pred hne]
    · have hge : p.coeffs.length ≤ i := by
        have hpos : 0 < p.coeffs.length := List.length_pos_of_ne_nil hne
        omega
      exact getD_eq_zero_of_ge p.coeffs i hge
  · rintro ⟨d, hdpos, hgt⟩
    have hne : p.coeffs ≠ [] := by
      intro hnil
      have : p.coeff d = 0 := by simp [ZPoly.coeff, hnil]
      omega
    have hlen_pos : 0 < p.coeffs.length := List.length_pos_of_ne_nil hne
    have hd_lt : d < p.coeffs.length := by
      by_contra hge
      have h0 := getD_eq_zero_of_ge p.coeffs d (by omega)
      change p.coeff d = 0 at h0
      omega
    have htop_nz : p.coeffs.getD (p.coeffs.length - 1) 0 ≠ 0 := by
      rw [← getLast?_eq_getD_pred hne]
      cases hl : p.coeffs.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hne
      | some c =>
          intro hc0
          simp only [Option.getD_some] at hc0
          subst hc0
          exact p.noTrailingZero hl
    have hd_eq : d = p.coeffs.length - 1 := by
      by_contra hne_d
      have hlt : d < p.coeffs.length - 1 := by omega
      exact htop_nz (hgt (p.coeffs.length - 1) hlt)
    dsimp only [ZPoly.isPos]
    rw [decide_eq_true_eq]
    dsimp only [ZPoly.lead]
    rw [getLast?_eq_getD_pred hne, ← hd_eq]
    exact hdpos

/-- `p.isPos = true` implies `p ≠ ZPoly.zero`. -/
theorem ZPoly.ne_zero_of_isPos {p : ZPoly} (hp : p.isPos = true) : p ≠ ZPoly.zero := by
  obtain ⟨d, hd, _⟩ := (ZPoly.isPos_iff p).mp hp
  intro h0
  rw [h0, ZPoly.coeff_zero] at hd
  omega

/-- Trichotomy of `ℤ[ω]`: every `p : ZPoly` satisfies `p = 0 ∨ p.isPos ∨ (-p).isPos`. -/
theorem ZPoly.trichotomy (p : ZPoly) :
    p = ZPoly.zero ∨ p.isPos = true ∨ p.neg.isPos = true := by
  by_cases hnil : p.coeffs = []
  · left; exact ZPoly.ext fun i => by rw [ZPoly.coeff_zero]; simp [ZPoly.coeff, hnil]
  · have hlast := getLast?_eq_getD_pred hnil
    cases hl : p.coeffs.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hnil
    | some c =>
        have hnz : c ≠ 0 := fun hc => p.noTrailingZero (hc ▸ hl)
        have hlen_pos : 0 < p.coeffs.length := List.length_pos_of_ne_nil hnil
        have hcd : p.coeff (p.coeffs.length - 1) = c := by
          dsimp only [ZPoly.coeff]; rw [← hlast, hl]; rfl
        have hgt : ∀ i : Nat, p.coeffs.length - 1 < i → p.coeff i = 0 :=
          fun i hi => getD_eq_zero_of_ge p.coeffs i (by omega)
        by_cases hcpos : 0 < c
        · right; left
          exact (ZPoly.isPos_iff p).mpr ⟨p.coeffs.length - 1, hcd ▸ hcpos, hgt⟩
        · right; right
          exact (ZPoly.isPos_iff p.neg).mpr ⟨p.coeffs.length - 1, by rw [ZPoly.coeff_neg, hcd]; omega,
            fun i hi => by rw [ZPoly.coeff_neg, hgt i hi]; rfl⟩

/-- Positivity is closed under addition. -/
theorem ZPoly.isPos_add {p q : ZPoly} (hp : p.isPos = true) (hq : q.isPos = true) :
    (p.add q).isPos = true := by
  obtain ⟨d₁, h1, hg1⟩ := (ZPoly.isPos_iff p).mp hp
  obtain ⟨d₂, h2, hg2⟩ := (ZPoly.isPos_iff q).mp hq
  apply (ZPoly.isPos_iff _).mpr
  refine ⟨max d₁ d₂, ?_, fun i hi => ?_⟩
  · rw [ZPoly.coeff_add]
    rcases Nat.lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · rw [Nat.max_eq_right (le_of_lt hlt), hg1 d₂ hlt]; omega
    · rw [Nat.max_self]; omega
    · rw [Nat.max_eq_left (le_of_lt hgt), hg2 d₁ hgt]; omega
  · rw [ZPoly.coeff_add, hg1 i (lt_of_le_of_lt (le_max_left _ _) hi),
      hg2 i (lt_of_le_of_lt (le_max_right _ _) hi)]
    rfl

/-- Helper: top-coefficient product lemma for `mulRaw` bounded above by degrees `(d₁, d₂)`. -/
private theorem mulRaw_top_coeff :
    ∀ (as bs : List Int) (d₁ d₂ : Nat),
      (∀ i : Nat, d₁ < i → as.getD i 0 = 0) →
      (∀ j : Nat, d₂ < j → bs.getD j 0 = 0) →
      (mulRaw as bs).getD (d₁ + d₂) 0 = as.getD d₁ 0 * bs.getD d₂ 0 ∧
      (∀ k : Nat, d₁ + d₂ < k → (mulRaw as bs).getD k 0 = 0)
  | [], bs, d₁, d₂, _, _ => by simp [mulRaw]
  | a :: as, bs, 0, d₂, ha, hb => by
      have has0 : ∀ i : Nat, as.getD i 0 = 0 := fun i => ha (i + 1) (Nat.succ_pos i)
      have hmul0 : ∀ k : Nat, (mulRaw as bs).getD k 0 = 0 := fun k => by
        rw [mulRaw_getD_congr_left (as₂ := []) has0 bs k]; rfl
      constructor
      · dsimp only [mulRaw]
        rw [Nat.zero_add, addRaw_getD, map_mul_getD]
        cases d₂ with
        | zero => simp
        | succ j =>
            simp only [List.getD_cons_succ, List.getD_cons_zero]
            rw [hmul0 j, Int.add_zero]
      · intro k hk
        dsimp only [mulRaw]
        rw [Nat.zero_add] at hk
        rw [addRaw_getD, map_mul_getD, hb k hk, Int.mul_zero, Int.zero_add]
        cases k with
        | zero => omega
        | succ j =>
            simp only [List.getD_cons_succ]
            exact hmul0 j
  | a :: as, bs, d₁ + 1, d₂, ha, hb => by
      have ha' : ∀ i : Nat, d₁ < i → as.getD i 0 = 0 := fun i hi => ha (i + 1) (by omega)
      obtain ⟨htop, hgt⟩ := mulRaw_top_coeff as bs d₁ d₂ ha' hb
      constructor
      · dsimp only [mulRaw]
        have hidx : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
        rw [hidx, addRaw_getD, map_mul_getD, hb (d₁ + d₂ + 1) (by omega), Int.mul_zero,
          Int.zero_add, List.getD_cons_succ, htop]
        rfl
      · intro k hk
        dsimp only [mulRaw]
        rw [addRaw_getD, map_mul_getD, hb k (by omega), Int.mul_zero, Int.zero_add]
        cases k with
        | zero => omega
        | succ j =>
            simp only [List.getD_cons_succ]
            exact hgt j (by omega)

/-- Positivity is closed under multiplication (`ℤ[ω]` is an ordered integral domain). -/
theorem ZPoly.isPos_mul {p q : ZPoly} (hp : p.isPos = true) (hq : q.isPos = true) :
    (p.mul q).isPos = true := by
  obtain ⟨d₁, h1, hg1⟩ := (ZPoly.isPos_iff p).mp hp
  obtain ⟨d₂, h2, hg2⟩ := (ZPoly.isPos_iff q).mp hq
  obtain ⟨htop, hgt⟩ := mulRaw_top_coeff p.coeffs q.coeffs d₁ d₂ hg1 hg2
  apply (ZPoly.isPos_iff _).mpr
  refine ⟨d₁ + d₂, ?_, fun k hk => by dsimp only [ZPoly.mul]; rw [ZPoly.coeff_mkTrim]; exact hgt k hk⟩
  dsimp only [ZPoly.mul]
  rw [ZPoly.coeff_mkTrim, htop]
  exact Int.mul_pos h1 h2

/-- `p.isNonneg = true` iff `p = 0 ∨ p.isPos = true`. -/
theorem ZPoly.isNonneg_iff (p : ZPoly) :
    p.isNonneg = true ↔ p = ZPoly.zero ∨ p.isPos = true := by
  dsimp only [ZPoly.isNonneg]
  rw [Bool.or_eq_true]
  constructor
  · rintro (hemp | hpos)
    · left
      have hnil : p.coeffs = [] := by cases hc : p.coeffs <;> simp_all
      exact ZPoly.ext fun i => by rw [ZPoly.coeff_zero]; simp [ZPoly.coeff, hnil]
    · exact Or.inr hpos
  · rintro (rfl | hpos)
    · exact Or.inl rfl
    · exact Or.inr hpos

/-- Nonnegativity is closed under addition. -/
theorem ZPoly.isNonneg_add {p q : ZPoly} (hp : p.isNonneg = true) (hq : q.isNonneg = true) :
    (p.add q).isNonneg = true := by
  rcases (ZPoly.isNonneg_iff p).mp hp with rfl | hp'
  · rwa [ZPoly.zero_add]
  · rcases (ZPoly.isNonneg_iff q).mp hq with rfl | hq'
    · rwa [ZPoly.add_zero]
    · exact (ZPoly.isNonneg_iff _).mpr (Or.inr (ZPoly.isPos_add hp' hq'))

/-- Nonnegativity is closed under multiplication. -/
theorem ZPoly.isNonneg_mul {p q : ZPoly} (hp : p.isNonneg = true) (hq : q.isNonneg = true) :
    (p.mul q).isNonneg = true := by
  rcases (ZPoly.isNonneg_iff p).mp hp with rfl | hp'
  · rw [ZPoly.zero_mul]; exact (ZPoly.isNonneg_iff _).mpr (Or.inl rfl)
  · rcases (ZPoly.isNonneg_iff q).mp hq with rfl | hq'
    · rw [ZPoly.mul_zero]; exact (ZPoly.isNonneg_iff _).mpr (Or.inl rfl)
    · exact (ZPoly.isNonneg_iff _).mpr (Or.inr (ZPoly.isPos_mul hp' hq'))

/-- No polynomial is simultaneously strictly positive and strictly negative. -/
theorem ZPoly.not_isPos_neg_of_isPos {p : ZPoly} (hp : p.isPos = true) :
    p.neg.isPos ≠ true := by
  intro hn
  have h0 := ZPoly.isPos_add hp hn
  have hsum : p.add p.neg = ZPoly.zero := ZPoly.sub_self p
  rw [hsum] at h0
  exact ZPoly.ne_zero_of_isPos h0 rfl

/-- Discrete step property of `ℤ[ω]`: every strictly positive polynomial satisfies `p - 1 ≥ 0`! -/
theorem ZPoly.isNonneg_sub_one_of_isPos {p : ZPoly} (hp : p.isPos = true) :
    (p.sub ZPoly.one).isNonneg = true := by
  obtain ⟨d, hd, hgt⟩ := (ZPoly.isPos_iff p).mp hp
  cases d with
  | zero =>
      by_cases h1 : p.coeff 0 = 1
      · apply (ZPoly.isNonneg_iff _).mpr; left
        apply ZPoly.ext; intro i
        cases i with
        | zero => simp [h1]
        | succ j => simp [hgt (j + 1) (Nat.succ_pos j)]
      · apply (ZPoly.isNonneg_iff _).mpr; right
        apply (ZPoly.isPos_iff _).mpr
        refine ⟨0, by simp; omega, fun i hi => by simp [Nat.ne_of_gt hi, hgt i hi]⟩
  | succ d' =>
      apply (ZPoly.isNonneg_iff _).mpr; right
      apply (ZPoly.isPos_iff _).mpr
      refine ⟨d' + 1, by simp [hd], fun i hi => by simp [show i ≠ 0 by omega, hgt i hi]⟩

/-- The constructive nonnegative cone `ℤ[ω]≥0` (`ZPolyNonneg`): nonstandard ordered polynomial
semiring with `ω > ℕ` and exact Euclidean division by both `ω` and `ω + 1`. -/
structure ZPolyNonneg where
  -- Underlying canonical integer polynomial `p ∈ ℤ[ω]`.
  poly : ZPoly
  -- Positivity invariant `p ≥ 0` (`p.coeffs.getLast? = none ∨ some c` with `0 < c`).
  nonneg : poly.isNonneg = true
  deriving DecidableEq

/-- Extensionality for `ZPolyNonneg`. -/
theorem ZPolyNonneg.ext {a b : ZPolyNonneg} (h : a.poly = b.poly) : a = b := by
  cases a; cases b; cases h; rfl

/-- Zero `0 ∈ ℤ[ω]≥0`. -/
def ZPolyNonneg.zero : ZPolyNonneg := ⟨ZPoly.zero, rfl⟩

/-- One `1 ∈ ℤ[ω]≥0`. -/
def ZPolyNonneg.one : ZPolyNonneg := ⟨ZPoly.one, by decide⟩

/-- Nonstandard element `ω ∈ ℤ[ω]≥0`. -/
def ZPolyNonneg.omega : ZPolyNonneg := ⟨ZPoly.omega, by decide⟩

/-- Embed any standard natural number `n : Nat` into `ℤ[ω]≥0`. -/
def ZPolyNonneg.ofNat (n : Nat) : ZPolyNonneg :=
  ⟨ZPoly.const (Int.ofNat n), by
    cases n with
    | zero => decide
    | succ k =>
        apply (ZPoly.isNonneg_iff _).mpr; right
        apply (ZPoly.isPos_iff _).mpr
        refine ⟨0, by simp, fun i hi => by simp [Nat.ne_of_gt hi]⟩⟩

/-- Addition on `ℤ[ω]≥0`. -/
def ZPolyNonneg.add (a b : ZPolyNonneg) : ZPolyNonneg :=
  ⟨a.poly.add b.poly, ZPoly.isNonneg_add a.nonneg b.nonneg⟩

/-- Multiplication on `ℤ[ω]≥0`. -/
def ZPolyNonneg.mul (a b : ZPolyNonneg) : ZPolyNonneg :=
  ⟨a.poly.mul b.poly, ZPoly.isNonneg_mul a.nonneg b.nonneg⟩

/-- Total order `a ≤ b` on `ℤ[ω]≥0` (`(b - a) ∈ ℤ[ω]≥0`). -/
def ZPolyNonneg.le (a b : ZPolyNonneg) : Prop :=
  (b.poly.sub a.poly).isNonneg = true

/-- Strict order `a < b` on `ℤ[ω]≥0` (`(b - a) > 0`). -/
def ZPolyNonneg.lt (a b : ZPolyNonneg) : Prop :=
  (b.poly.sub a.poly).isPos = true

/-- Decidability of `ZPolyNonneg.le`. -/
instance (a b : ZPolyNonneg) : Decidable (a.le b) :=
  inferInstanceAs (Decidable ((b.poly.sub a.poly).isNonneg = true))

/-- Decidability of `ZPolyNonneg.lt`. -/
instance (a b : ZPolyNonneg) : Decidable (a.lt b) :=
  inferInstanceAs (Decidable ((b.poly.sub a.poly).isPos = true))

/-- Truncated subtraction `a - b` on `ℤ[ω]≥0` (exact when `b ≤ a`, `0` otherwise). -/
def ZPolyNonneg.sub (a b : ZPolyNonneg) : ZPolyNonneg :=
  if h : b.le a then ⟨a.poly.sub b.poly, h⟩ else ZPolyNonneg.zero

/-- `b ≤ a → (a - b) + b = a` in `ZPolyNonneg`. -/
theorem ZPolyNonneg.sub_add_cancel {a b : ZPolyNonneg} (h : b.le a) :
    (a.sub b).add b = a :=
  ZPolyNonneg.ext (by simp [ZPolyNonneg.sub, ZPolyNonneg.add, h, ZPoly.sub_add_cancel])

/-- Reflexivity of `≤` on `ZPolyNonneg`. -/
theorem ZPolyNonneg.le_refl (a : ZPolyNonneg) : a.le a := by
  dsimp only [ZPolyNonneg.le]
  rw [ZPoly.sub_self]
  rfl

/-- Transitivity of `≤` on `ZPolyNonneg`. -/
theorem ZPolyNonneg.le_trans {a b c : ZPolyNonneg} (hab : a.le b) (hbc : b.le c) : a.le c := by
  dsimp only [ZPolyNonneg.le] at hab hbc ⊢
  have heq : c.poly.sub a.poly = (c.poly.sub b.poly).add (b.poly.sub a.poly) :=
    ZPoly.ext fun i => by simp
  rw [heq]
  exact ZPoly.isNonneg_add hbc hab

/-- Antisymmetry of `≤` on `ZPolyNonneg`. -/
theorem ZPolyNonneg.le_antisymm {a b : ZPolyNonneg} (hab : a.le b) (hba : b.le a) : a = b := by
  rcases (ZPoly.isNonneg_iff _).mp hab with h0 | hpos
  · exact ZPolyNonneg.ext (by
      have := ZPoly.sub_add_cancel b.poly a.poly
      rw [h0, ZPoly.zero_add] at this
      exact this)
  · rcases (ZPoly.isNonneg_iff _).mp hba with h0 | hpos'
    · exact ZPolyNonneg.ext (by
        have := ZPoly.sub_add_cancel a.poly b.poly
        rw [h0, ZPoly.zero_add] at this
        exact this.symm)
    · exfalso
      have hneg : a.poly.sub b.poly = (b.poly.sub a.poly).neg :=
        ZPoly.ext fun i => by simp
      rw [hneg] at hpos'
      exact ZPoly.not_isPos_neg_of_isPos hpos hpos'

/-- Totality of `≤` on `ZPolyNonneg`. -/
theorem ZPolyNonneg.le_total (a b : ZPolyNonneg) : a.le b ∨ b.le a := by
  rcases ZPoly.trichotomy (b.poly.sub a.poly) with h0 | hpos | hneg
  · left; exact (ZPoly.isNonneg_iff _).mpr (Or.inl h0)
  · left; exact (ZPoly.isNonneg_iff _).mpr (Or.inr hpos)
  · right
    have heq : a.poly.sub b.poly = (b.poly.sub a.poly).neg :=
      ZPoly.ext fun i => by simp
    exact (ZPoly.isNonneg_iff _).mpr (Or.inr (heq ▸ hneg))

/-- `a < b ↔ a ≤ b ∧ ¬ b ≤ a` in `ZPolyNonneg`. -/
theorem ZPolyNonneg.lt_iff_le_not_le (a b : ZPolyNonneg) :
    a.lt b ↔ a.le b ∧ ¬ b.le a := by
  constructor
  · intro hlt
    refine ⟨(ZPoly.isNonneg_iff _).mpr (Or.inr hlt), fun hba => ?_⟩
    have heq : a = b := ZPolyNonneg.le_antisymm ((ZPoly.isNonneg_iff _).mpr (Or.inr hlt)) hba
    subst heq
    rw [ZPolyNonneg.lt, ZPoly.sub_self] at hlt
    exact ZPoly.ne_zero_of_isPos hlt rfl
  · rintro ⟨hab, hnba⟩
    rcases (ZPoly.isNonneg_iff _).mp hab with h0 | hpos
    · exfalso
      have heq : a = b := ZPolyNonneg.ext (by
        have := ZPoly.sub_add_cancel b.poly a.poly
        rw [h0, ZPoly.zero_add] at this
        exact this)
      subst heq
      exact hnba (ZPolyNonneg.le_refl a)
    · exact hpos

/-- Discrete step property `a < b ↔ a + 1 ≤ b` in `ZPolyNonneg`. -/
theorem ZPolyNonneg.lt_iff_add_one_le (a b : ZPolyNonneg) :
    a.lt b ↔ (a.add ZPolyNonneg.one).le b := by
  have hsub : b.poly.sub (a.poly.add ZPoly.one) = (b.poly.sub a.poly).sub ZPoly.one :=
    ZPoly.ext fun i => by simp; omega
  constructor
  · intro hlt
    dsimp only [ZPolyNonneg.le, ZPolyNonneg.add, ZPolyNonneg.one]
    rw [hsub]
    exact ZPoly.isNonneg_sub_one_of_isPos hlt
  · intro hle
    dsimp only [ZPolyNonneg.le, ZPolyNonneg.add, ZPolyNonneg.one] at hle
    rw [hsub] at hle
    have h1pos : ZPoly.one.isPos = true := by decide
    have heq : b.poly.sub a.poly = ((b.poly.sub a.poly).sub ZPoly.one).add ZPoly.one :=
      (ZPoly.sub_add_cancel _ _).symm
    dsimp only [ZPolyNonneg.lt]
    rw [heq]
    rcases (ZPoly.isNonneg_iff _).mp hle with h0 | hpos
    · rw [h0, ZPoly.zero_add]; exact h1pos
    · exact ZPoly.isPos_add hpos h1pos

/-- `0 ≤ a` for all `a : ZPolyNonneg`. -/
theorem ZPolyNonneg.zero_le (a : ZPolyNonneg) : ZPolyNonneg.zero.le a := by
  dsimp only [ZPolyNonneg.le, ZPolyNonneg.zero]
  have heq : a.poly.sub ZPoly.zero = a.poly := ZPoly.ext fun i => by simp
  rw [heq]
  exact a.nonneg

/-- Monotonicity of addition in `ZPolyNonneg`. -/
theorem ZPolyNonneg.add_le_add {a b c d : ZPolyNonneg} (hab : a.le b) (hcd : c.le d) :
    (a.add c).le (b.add d) := by
  dsimp only [ZPolyNonneg.le, ZPolyNonneg.add] at hab hcd ⊢
  have heq : (b.poly.add d.poly).sub (a.poly.add c.poly) =
      (b.poly.sub a.poly).add (d.poly.sub c.poly) :=
    ZPoly.ext fun i => by simp; omega
  rw [heq]
  exact ZPoly.isNonneg_add hab hcd

/-- **Monotonicity of Multiplication (`mul_le_mul` in `ZPolyNonneg`):**
Proved cleanly via `b * d - a * c = (b - a) * d + a * (d - c)` (in contrast to naive idempotent
`Nat × Nat`, which fails `mul_le_mul`). -/
theorem ZPolyNonneg.mul_le_mul {a b c d : ZPolyNonneg} (hab : a.le b) (hcd : c.le d) :
    (a.mul c).le (b.mul d) := by
  dsimp only [ZPolyNonneg.le, ZPolyNonneg.mul] at hab hcd ⊢
  have heq : (b.poly.mul d.poly).sub (a.poly.mul c.poly) =
      ((b.poly.sub a.poly).mul d.poly).add (a.poly.mul (d.poly.sub c.poly)) := by
    rw [ZPoly.sub_mul, ZPoly.mul_sub]
    exact ZPoly.ext fun i => by simp
  rw [heq]
  exact ZPoly.isNonneg_add (ZPoly.isNonneg_mul hab d.nonneg) (ZPoly.isNonneg_mul a.nonneg hcd)

/-- **Constructive Nonstandard `TwoSortedV10Model` (`zPolyNonnegV10Model`):**
Satisfies ALL `17` fields of `TwoSortedV10Model` constructively (`0` `Classical.choice`) over
`ℤ[ω]≥0`! -/
def zPolyNonnegV10Model : TwoSortedV10Model where
  Num := ZPolyNonneg
  zero := ZPolyNonneg.zero
  one := ZPolyNonneg.one
  add := ZPolyNonneg.add
  mul := ZPolyNonneg.mul
  le := ZPolyNonneg.le
  le_refl := ZPolyNonneg.le_refl
  le_trans := fun hab hbc => ZPolyNonneg.le_trans hab hbc
  zero_le := ZPolyNonneg.zero_le
  add_le_add := fun hab hcd => ZPolyNonneg.add_le_add hab hcd
  mul_le_mul := fun hab hcd => ZPolyNonneg.mul_le_mul hab hcd
  zero_add := fun x => ZPolyNonneg.ext (ZPoly.zero_add x.poly)
  one_mul := fun x => ZPolyNonneg.ext (ZPoly.one_mul x.poly)
  mul_one := fun x => ZPolyNonneg.ext (ZPoly.mul_one x.poly)
  mul_assoc := fun x y z => ZPolyNonneg.ext (ZPoly.mul_assoc x.poly y.poly z.poly)
  add_self_le := fun x => by
    have heq : (ZPolyNonneg.one.add ZPolyNonneg.one).mul x = x.add x :=
      ZPolyNonneg.ext (by
        change (ZPoly.one.add ZPoly.one).mul x.poly = x.poly.add x.poly
        rw [ZPoly.add_mul, ZPoly.one_mul])
    rw [heq]
    exact ZPolyNonneg.le_refl _
  Pred := ZPolyNonneg → Prop
  mem := fun x P => P x

/-- Every standard natural number `n` is strictly below `ω` in `ZPolyNonneg`. -/
theorem ZPolyNonneg.ofNat_lt_omega (n : Nat) : (ZPolyNonneg.ofNat n).lt ZPolyNonneg.omega := by
  apply (ZPoly.isPos_iff _).mpr
  refine ⟨1, by simp [ZPolyNonneg.omega, ZPolyNonneg.ofNat], fun i hi => by
    simp [ZPolyNonneg.omega, ZPolyNonneg.ofNat, show i ≠ 0 by omega, show i ≠ 1 by omega]⟩

/-- In particular `1 ≤ ω` and `1 + 1 ≤ ω` in `ZPolyNonneg` (so `BoundedCut zPolyNonnegV10Model ω` is
closed under both addition and multiplication). -/
theorem ZPolyNonneg.two_le_omega :
    (ZPolyNonneg.one.add ZPolyNonneg.one).le ZPolyNonneg.omega := by
  have h1 : ZPolyNonneg.one.add ZPolyNonneg.one = ZPolyNonneg.ofNat 2 :=
    ZPolyNonneg.ext (ZPoly.ext fun i => by cases i <;> simp [ZPolyNonneg.one, ZPolyNonneg.ofNat, ZPolyNonneg.add])
  rw [h1]
  exact ((ZPolyNonneg.lt_iff_le_not_le _ _).mp (ZPolyNonneg.ofNat_lt_omega 2)).1

/-! ### Exact Euclidean Division by `ω` and `ω + 1` in `ZPolyNonneg` -/

/-- Exact division by `ω` in `ℤ[ω]`: splits any `p` as `p = ω · q₀ + const a₀`. -/
private def zpolySplitOmega (p : ZPoly) : ZPoly × Int :=
  match p.coeffs with
  | [] => (ZPoly.zero, 0)
  | a :: as => (ZPoly.mkTrim as, a)

private theorem zpolySplitOmega_eq (p : ZPoly) :
    p = (ZPoly.omega.mul (zpolySplitOmega p).1).add (ZPoly.const (zpolySplitOmega p).2) := by
  rw [ZPoly.omega_mul]
  cases hc : p.coeffs with
  | nil =>
      apply ZPoly.ext; intro i
      have hp0 : p = ZPoly.zero := ZPoly.ext fun k => by dsimp only [ZPoly.coeff]; rw [hc]; rfl
      have hsp : zpolySplitOmega p = (ZPoly.zero, 0) := by dsimp only [zpolySplitOmega]; rw [hc]
      rw [ZPoly.coeff_add, ZPoly.coeff_const, hsp, hp0]
      cases i with
      | zero => rw [ZPoly.coeff_shiftX_zero]; simp
      | succ j => rw [ZPoly.coeff_shiftX_succ]; simp
  | cons a as =>
      apply ZPoly.ext; intro i
      rw [ZPoly.coeff_add, ZPoly.coeff_const]
      cases i with
      | zero =>
          rw [ZPoly.coeff_shiftX_zero]
          simp [zpolySplitOmega, hc, ZPoly.coeff]
      | succ j =>
          rw [ZPoly.coeff_shiftX_succ]
          dsimp only [zpolySplitOmega]
          rw [hc]
          simp only [ZPoly.coeff_mkTrim, show j + 1 ≠ 0 by omega, ↓reduceIte, Int.add_zero]
          simp [ZPoly.coeff, hc]

/-- Constructive exact Euclidean quotient-remainder division `(q, r)` by `ω` in `ZPolyNonneg`. -/
def ZPolyNonneg.divModOmega (a : ZPolyNonneg) : ZPolyNonneg × ZPolyNonneg :=
  if hlt : a.lt ZPolyNonneg.omega then
    (ZPolyNonneg.zero, a)
  else
    let sp := zpolySplitOmega a.poly
    let q₀ := sp.1
    let r₀ := sp.2
    have hq₀_pos : q₀.isPos = true := by
      have ha_ge : ZPolyNonneg.omega.le a := by
        rcases ZPolyNonneg.le_total ZPolyNonneg.omega a with h | h
        · exact h
        · by_cases heq : a = ZPolyNonneg.omega
          · rw [heq]; exact ZPolyNonneg.le_refl _
          · exfalso
            exact hlt ((ZPolyNonneg.lt_iff_le_not_le _ _).mpr
              ⟨h, fun h2 => heq (ZPolyNonneg.le_antisymm h h2)⟩)
      have hdecomp := zpolySplitOmega_eq a.poly
      rcases ZPoly.trichotomy q₀ with h0 | hpos | hneg
      · exfalso
        have hconst : a.poly = ZPoly.const r₀ := by
          rw [hdecomp]; dsimp only [q₀, r₀, sp] at h0 ⊢; rw [h0, ZPoly.mul_zero, ZPoly.zero_add]
        have hsub : (a.poly.sub ZPoly.omega).coeff 1 = -1 := by
          rw [hconst]; simp
        have hgt1 : ∀ i : Nat, 1 < i → (a.poly.sub ZPoly.omega).coeff i = 0 := by
          intro i hi; rw [hconst]; simp [show i ≠ 0 by omega, show i ≠ 1 by omega]
        have hneg_sub : (a.poly.sub ZPoly.omega).neg.isPos = true :=
          (ZPoly.isPos_iff _).mpr ⟨1, by rw [ZPoly.coeff_neg, hsub]; decide,
            fun i hi => by rw [ZPoly.coeff_neg, hgt1 i hi]; rfl⟩
        rcases (ZPoly.isNonneg_iff _).mp ha_ge with hze | hpe
        · change a.poly.sub ZPoly.omega = ZPoly.zero at hze
          rw [hze] at hneg_sub; exact ZPoly.ne_zero_of_isPos hneg_sub rfl
        · exact ZPoly.not_isPos_neg_of_isPos hpe hneg_sub
      · exact hpos
      · exfalso
        have hwpos : ZPoly.omega.isPos = true := by decide
        have hprod_neg : (ZPoly.omega.mul q₀.neg).isPos = true := ZPoly.isPos_mul hwpos hneg
        obtain ⟨d, hd, hgt⟩ := (ZPoly.isPos_iff _).mp hprod_neg
        have hd1 : 1 ≤ d := by
          by_contra h0
          have hd0 : d = 0 := by omega
          subst hd0
          rw [ZPoly.omega_mul, ZPoly.coeff_shiftX_zero] at hd
          omega
        have haneg : a.poly.neg.isPos = true := by
          apply (ZPoly.isPos_iff _).mpr
          refine ⟨d, ?_, fun i hi => ?_⟩
          · rw [ZPoly.coeff_neg, hdecomp, ZPoly.coeff_add, ZPoly.coeff_const]
            have hne0 : d ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, Int.add_zero]
            have hpeq : (ZPoly.omega.mul q₀.neg).coeff d = -((ZPoly.omega.mul q₀).coeff d) := by
              rw [ZPoly.omega_mul, ZPoly.omega_mul]
              cases d with | zero => omega | succ j => simp
            change 0 < -((ZPoly.omega.mul q₀).coeff d)
            omega
          · rw [ZPoly.coeff_neg, hdecomp, ZPoly.coeff_add, ZPoly.coeff_const]
            have hne0 : i ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, Int.add_zero]
            have hpeq : (ZPoly.omega.mul q₀.neg).coeff i = -((ZPoly.omega.mul q₀).coeff i) := by
              rw [ZPoly.omega_mul, ZPoly.omega_mul]
              cases i with | zero => omega | succ j => simp
            have hz := hgt i hi
            change -((ZPoly.omega.mul q₀).coeff i) = 0
            omega
        rcases (ZPoly.isNonneg_iff _).mp a.nonneg with h0 | hpos
        · rw [h0] at haneg; exact ZPoly.ne_zero_of_isPos haneg rfl
        · exact ZPoly.not_isPos_neg_of_isPos hpos haneg
    if hr : 0 ≤ r₀ then
      (⟨q₀, (ZPoly.isNonneg_iff _).mpr (Or.inr hq₀_pos)⟩,
       ⟨ZPoly.const r₀, by
         by_cases hr0 : r₀ = 0
         · rw [hr0]; exact (ZPoly.isNonneg_iff _).mpr (Or.inl (ZPoly.ext fun i => by cases i <;> simp))
         · exact (ZPoly.isNonneg_iff _).mpr (Or.inr ((ZPoly.isPos_iff _).mpr
             ⟨0, by simp; omega, fun i hi => by simp [Nat.ne_of_gt hi]⟩))⟩)
    else
      (⟨q₀.sub ZPoly.one, ZPoly.isNonneg_sub_one_of_isPos hq₀_pos⟩,
       ⟨ZPoly.omega.add (ZPoly.const r₀), (ZPoly.isNonneg_iff _).mpr (Or.inr
         ((ZPoly.isPos_iff _).mpr ⟨1, by simp, fun i hi => by
           simp [show i ≠ 0 by omega, show i ≠ 1 by omega]⟩))⟩)

/-- Exact specification of `ZPolyNonneg.divModOmega`:
`a = ω * q + r` AND `r < ω`! -/
theorem ZPolyNonneg.divModOmega_spec (a : ZPolyNonneg) :
    let qr := a.divModOmega
    a = (ZPolyNonneg.omega.mul qr.1).add qr.2 ∧ qr.2.lt ZPolyNonneg.omega := by
  dsimp only [ZPolyNonneg.divModOmega]
  by_cases hlt : a.lt ZPolyNonneg.omega
  · simp only [hlt, ↓reduceDIte]
    exact ⟨ZPolyNonneg.ext (by simp [ZPolyNonneg.mul, ZPolyNonneg.add, ZPolyNonneg.zero,
      ZPoly.mul_zero, ZPoly.zero_add]), trivial⟩
  · simp only [hlt, ↓reduceDIte]
    by_cases hr : 0 ≤ (zpolySplitOmega a.poly).2
    · simp only [hr, ↓reduceDIte]
      refine ⟨ZPolyNonneg.ext (zpolySplitOmega_eq a.poly), ?_⟩
      apply (ZPoly.isPos_iff _).mpr
      refine ⟨1, by simp [ZPolyNonneg.omega], fun i hi => by
        simp [ZPolyNonneg.omega, show i ≠ 0 by omega, show i ≠ 1 by omega]⟩
    · simp only [hr, ↓reduceDIte]
      refine ⟨ZPolyNonneg.ext ?_, ?_⟩
      · dsimp only [ZPolyNonneg.add, ZPolyNonneg.mul, ZPolyNonneg.omega]
        have h1 : (ZPoly.omega.mul ((zpolySplitOmega a.poly).1.sub ZPoly.one)).add
            (ZPoly.omega.add (ZPoly.const (zpolySplitOmega a.poly).2)) =
            (ZPoly.omega.mul (zpolySplitOmega a.poly).1).add
              (ZPoly.const (zpolySplitOmega a.poly).2) := by
          rw [ZPoly.mul_sub, ZPoly.mul_one]
          exact ZPoly.ext fun i => by simp; omega
        rw [h1]
        exact zpolySplitOmega_eq a.poly
      · apply (ZPoly.isPos_iff _).mpr
        refine ⟨0, by simp [ZPolyNonneg.omega]; omega, fun i hi => by
          cases i with
          | zero => omega
          | succ j => cases j <;> simp [ZPolyNonneg.omega]⟩

/-- Horner synthetic division of a little-endian integer list by `ω + 1`:
returns `(qList, r)` such that `l = (ω + 1) * qList + r`. -/
def hornerDivXPlus1 : List Int → List Int × Int
  | [] => ([], 0)
  | [a] => ([], a)
  | a :: as =>
      let (q', r') := hornerDivXPlus1 as
      (r' :: q', a - r')

/-- Exact polynomial identity for Horner synthetic division by `ω + 1`. -/
theorem hornerDivXPlus1_eq (l : List Int) :
    let qr := hornerDivXPlus1 l
    ZPoly.mkTrim l =
      ((ZPoly.omega.add ZPoly.one).mul (ZPoly.mkTrim qr.1)).add (ZPoly.const qr.2) := by
  induction l with
  | nil =>
      dsimp only [hornerDivXPlus1]
      have h0 : ZPoly.mkTrim [] = ZPoly.zero := ZPoly.ext fun i => by simp
      have hc0 : ZPoly.const 0 = ZPoly.zero := ZPoly.ext fun i => by cases i <;> simp
      rw [h0, hc0, ZPoly.mul_zero, ZPoly.add_zero]
  | cons a as ih =>
      cases as with
      | nil =>
          dsimp only [hornerDivXPlus1]
          have h0 : ZPoly.mkTrim [] = ZPoly.zero := ZPoly.ext fun i => by simp
          rw [h0, ZPoly.mul_zero, ZPoly.zero_add]; rfl
      | cons b bs =>
          dsimp only [hornerDivXPlus1] at ih ⊢
          set qr := hornerDivXPlus1 (b :: bs)
          have hStep : ZPoly.mkTrim (a :: b :: bs) =
              (ZPoly.const a).add (ZPoly.omega.mul (ZPoly.mkTrim (b :: bs))) := by
            rw [ZPoly.omega_mul]
            apply ZPoly.ext; intro i
            cases i with
            | zero => simp
            | succ j => simp
          have hqStep : ZPoly.mkTrim (qr.2 :: qr.1) =
              (ZPoly.const qr.2).add (ZPoly.omega.mul (ZPoly.mkTrim qr.1)) := by
            rw [ZPoly.omega_mul]
            apply ZPoly.ext; intro i
            cases i with
            | zero => simp
            | succ j => simp
          rw [hStep, ih, hqStep]
          have hdist :
              ((ZPoly.omega.add ZPoly.one).mul
                ((ZPoly.const qr.2).add (ZPoly.omega.mul (ZPoly.mkTrim qr.1)))).add
                  (ZPoly.const (a - qr.2)) =
              (ZPoly.const a).add
                (ZPoly.omega.mul
                  (((ZPoly.omega.add ZPoly.one).mul (ZPoly.mkTrim qr.1)).add
                    (ZPoly.const qr.2))) := by
            rw [ZPoly.mul_add, ZPoly.mul_add, ZPoly.add_mul, ZPoly.one_mul,
              ZPoly.mul_comm ZPoly.omega (ZPoly.const qr.2),
              ← ZPoly.mul_assoc ZPoly.omega (ZPoly.omega.add ZPoly.one),
              ZPoly.mul_comm ZPoly.omega (ZPoly.omega.add ZPoly.one),
              ZPoly.mul_assoc (ZPoly.omega.add ZPoly.one) ZPoly.omega]
            apply ZPoly.ext; intro i
            cases i with
            | zero => simp; omega
            | succ j => simp; omega
          exact hdist.symm

/-- `ω + 1` in `ZPolyNonneg`. -/
def ZPolyNonneg.omegaSucc : ZPolyNonneg :=
  ZPolyNonneg.omega.add ZPolyNonneg.one

/-- Constructive exact Euclidean quotient-remainder division `(q, r)` by `ω + 1` in `ZPolyNonneg`. -/
def ZPolyNonneg.divModOmegaSucc (a : ZPolyNonneg) : ZPolyNonneg × ZPolyNonneg :=
  if hlt : a.lt ZPolyNonneg.omegaSucc then
    (ZPolyNonneg.zero, a)
  else
    let qr := hornerDivXPlus1 a.poly.coeffs
    let q₀ := ZPoly.mkTrim qr.1
    let r₀ := qr.2
    have hdecomp : a.poly = (ZPolyNonneg.omegaSucc.poly.mul q₀).add (ZPoly.const r₀) := by
      have ha_trim : ZPoly.mkTrim a.poly.coeffs = a.poly :=
        ZPoly.ext fun i => by rw [ZPoly.coeff_mkTrim]; rfl
      simpa only [ha_trim, ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega,
        ZPolyNonneg.one] using hornerDivXPlus1_eq a.poly.coeffs
    have hq₀_pos : q₀.isPos = true := by
      have ha_ge : ZPolyNonneg.omegaSucc.le a := by
        rcases ZPolyNonneg.le_total ZPolyNonneg.omegaSucc a with h | h
        · exact h
        · by_cases heq : a = ZPolyNonneg.omegaSucc
          · rw [heq]; exact ZPolyNonneg.le_refl _
          · exfalso
            exact hlt ((ZPolyNonneg.lt_iff_le_not_le _ _).mpr
              ⟨h, fun h2 => heq (ZPolyNonneg.le_antisymm h h2)⟩)
      rcases ZPoly.trichotomy q₀ with h0 | hpos | hneg
      · exfalso
        have hconst : a.poly = ZPoly.const r₀ := by
          rw [hdecomp, h0, ZPoly.mul_zero, ZPoly.zero_add]
        have hsub1 : (a.poly.sub ZPolyNonneg.omegaSucc.poly).coeff 1 = -1 := by
          rw [hconst]; simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one]
        have hgt1 : ∀ i : Nat, 1 < i → (a.poly.sub ZPolyNonneg.omegaSucc.poly).coeff i = 0 := by
          intro i hi
          rw [hconst]
          simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one,
            show i ≠ 0 by omega, show i ≠ 1 by omega]
        have hneg_sub : (a.poly.sub ZPolyNonneg.omegaSucc.poly).neg.isPos = true :=
          (ZPoly.isPos_iff _).mpr ⟨1, by rw [ZPoly.coeff_neg, hsub1]; decide,
            fun i hi => by rw [ZPoly.coeff_neg, hgt1 i hi]; rfl⟩
        rcases (ZPoly.isNonneg_iff _).mp ha_ge with hze | hpe
        · rw [hze] at hneg_sub; exact ZPoly.ne_zero_of_isPos hneg_sub rfl
        · exact ZPoly.not_isPos_neg_of_isPos hpe hneg_sub
      · exact hpos
      · exfalso
        have hwsPos : ZPolyNonneg.omegaSucc.poly.isPos = true := by decide
        have hprod_neg : (ZPolyNonneg.omegaSucc.poly.mul q₀.neg).isPos = true :=
          ZPoly.isPos_mul hwsPos hneg
        obtain ⟨d, hd, hgt⟩ := (ZPoly.isPos_iff _).mp hprod_neg
        have hd1 : 1 ≤ d := by
          obtain ⟨dq, hdq, hgtq⟩ := (ZPoly.isPos_iff _).mp hneg
          have htop : (ZPolyNonneg.omegaSucc.poly.mul q₀.neg).coeff (dq + 1) = q₀.neg.coeff dq := by
            dsimp only [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one]
            rw [ZPoly.add_mul, ZPoly.omega_mul, ZPoly.one_mul, ZPoly.coeff_add,
              ZPoly.coeff_shiftX_succ, hgtq (dq + 1) (Nat.lt_succ_self dq), Int.add_zero]
          by_contra h0
          have hd0 : d = 0 := by omega
          subst hd0
          have h0top := hgt (dq + 1) (Nat.succ_pos dq)
          rw [htop] at h0top
          omega
        have haneg : a.poly.neg.isPos = true := by
          apply (ZPoly.isPos_iff _).mpr
          have hmulneg : ∀ k : Nat, (ZPolyNonneg.omegaSucc.poly.mul q₀.neg).coeff k =
              -((ZPolyNonneg.omegaSucc.poly.mul q₀).coeff k) := fun k => by
            have hadd0 : (ZPolyNonneg.omegaSucc.poly.mul q₀.neg).add
                (ZPolyNonneg.omegaSucc.poly.mul q₀) = ZPoly.zero := by
              rw [← ZPoly.mul_add]
              have hq0 : q₀.neg.add q₀ = ZPoly.zero := by
                rw [ZPoly.add_comm]; exact ZPoly.sub_self q₀
              rw [hq0, ZPoly.mul_zero]
            have hc := congrArg (fun p => p.coeff k) hadd0
            simp only [ZPoly.coeff_add, ZPoly.coeff_zero] at hc
            omega
          refine ⟨d, ?_, fun i hi => ?_⟩
          · rw [ZPoly.coeff_neg, hdecomp, ZPoly.coeff_add, ZPoly.coeff_const]
            have hne0 : d ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, Int.add_zero]
            have := hmulneg d
            omega
          · rw [ZPoly.coeff_neg, hdecomp, ZPoly.coeff_add, ZPoly.coeff_const]
            have hne0 : i ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, Int.add_zero]
            have := hmulneg i
            have hz := hgt i hi
            omega
        rcases (ZPoly.isNonneg_iff _).mp a.nonneg with h0 | hpos
        · rw [h0] at haneg; exact ZPoly.ne_zero_of_isPos haneg rfl
        · exact ZPoly.not_isPos_neg_of_isPos hpos haneg
    if hr : 0 ≤ r₀ then
      (⟨q₀, (ZPoly.isNonneg_iff _).mpr (Or.inr hq₀_pos)⟩,
       ⟨ZPoly.const r₀, by
         by_cases hr0 : r₀ = 0
         · rw [hr0]; exact (ZPoly.isNonneg_iff _).mpr (Or.inl (ZPoly.ext fun i => by cases i <;> simp))
         · exact (ZPoly.isNonneg_iff _).mpr (Or.inr ((ZPoly.isPos_iff _).mpr
             ⟨0, by simp; omega, fun i hi => by simp [Nat.ne_of_gt hi]⟩))⟩)
    else
      (⟨q₀.sub ZPoly.one, ZPoly.isNonneg_sub_one_of_isPos hq₀_pos⟩,
       ⟨ZPolyNonneg.omegaSucc.poly.add (ZPoly.const r₀), (ZPoly.isNonneg_iff _).mpr (Or.inr
         ((ZPoly.isPos_iff _).mpr ⟨1,
           by simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one],
           fun i hi => by
             simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one,
               show i ≠ 0 by omega, show i ≠ 1 by omega]⟩))⟩)

/-- Exact specification of `ZPolyNonneg.divModOmegaSucc`:
`a = (ω + 1) * q + r` AND `r < ω + 1`! -/
theorem ZPolyNonneg.divModOmegaSucc_spec (a : ZPolyNonneg) :
    let qr := a.divModOmegaSucc
    a = (ZPolyNonneg.omegaSucc.mul qr.1).add qr.2 ∧ qr.2.lt ZPolyNonneg.omegaSucc := by
  dsimp only [ZPolyNonneg.divModOmegaSucc]
  by_cases hlt : a.lt ZPolyNonneg.omegaSucc
  · simp only [hlt, ↓reduceDIte]
    exact ⟨ZPolyNonneg.ext (by simp [ZPolyNonneg.mul, ZPolyNonneg.add, ZPolyNonneg.zero,
      ZPoly.mul_zero, ZPoly.zero_add]), trivial⟩
  · simp only [hlt, ↓reduceDIte]
    by_cases hr : 0 ≤ (hornerDivXPlus1 a.poly.coeffs).2
    · simp only [hr, ↓reduceDIte]
      refine ⟨ZPolyNonneg.ext ?_, ?_⟩
      · have ha_trim : ZPoly.mkTrim a.poly.coeffs = a.poly :=
          ZPoly.ext fun i => by rw [ZPoly.coeff_mkTrim]; rfl
        simpa only [ha_trim, ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.mul,
          ZPolyNonneg.omega, ZPolyNonneg.one] using hornerDivXPlus1_eq a.poly.coeffs
      · apply (ZPoly.isPos_iff _).mpr
        refine ⟨1,
          by simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one],
          fun i hi => by
            simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one,
              show i ≠ 0 by omega, show i ≠ 1 by omega]⟩
    · simp only [hr, ↓reduceDIte]
      refine ⟨ZPolyNonneg.ext ?_, ?_⟩
      · dsimp only [ZPolyNonneg.add, ZPolyNonneg.mul]
        have h1 : (ZPolyNonneg.omegaSucc.poly.mul
            ((ZPoly.mkTrim (hornerDivXPlus1 a.poly.coeffs).1).sub ZPoly.one)).add
            (ZPolyNonneg.omegaSucc.poly.add (ZPoly.const (hornerDivXPlus1 a.poly.coeffs).2)) =
            (ZPolyNonneg.omegaSucc.poly.mul (ZPoly.mkTrim (hornerDivXPlus1 a.poly.coeffs).1)).add
              (ZPoly.const (hornerDivXPlus1 a.poly.coeffs).2) := by
          rw [ZPoly.mul_sub, ZPoly.mul_one]
          exact ZPoly.ext fun i => by simp; omega
        rw [h1]
        have ha_trim : ZPoly.mkTrim a.poly.coeffs = a.poly :=
          ZPoly.ext fun i => by rw [ZPoly.coeff_mkTrim]; rfl
        simpa only [ha_trim, ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega,
          ZPolyNonneg.one] using hornerDivXPlus1_eq a.poly.coeffs
      · apply (ZPoly.isPos_iff _).mpr
        refine ⟨0,
          by simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one]; omega,
          fun i hi => by
            cases i with
            | zero => omega
            | succ j =>
                cases j <;> simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega,
                  ZPolyNonneg.one]⟩

/-- Uniqueness of Euclidean quotient and remainder for any divisor `d > 0` in `ZPolyNonneg`. -/
theorem ZPolyNonneg.divMod_unique {d q₁ r₁ q₂ r₂ : ZPolyNonneg}
    (heq : (d.mul q₁).add r₁ = (d.mul q₂).add r₂)
    (hr₁ : r₁.lt d) (hr₂ : r₂.lt d) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hadd_zero : ∀ u : ZPolyNonneg, u.add ZPolyNonneg.zero = u :=
    fun u => ZPolyNonneg.ext (ZPoly.add_zero u.poly)
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases ZPolyNonneg.le_total q₁ q₂ with hle | hle
    · have hlt : q₁.lt q₂ := (ZPolyNonneg.lt_iff_le_not_le _ _).mpr
        ⟨hle, fun h2 => hne (ZPolyNonneg.le_antisymm hle h2)⟩
      have hq1 : (q₁.add ZPolyNonneg.one).le q₂ := (ZPolyNonneg.lt_iff_add_one_le _ _).mp hlt
      have hd1 : (d.mul (q₁.add ZPolyNonneg.one)).le (d.mul q₂) :=
        ZPolyNonneg.mul_le_mul (ZPolyNonneg.le_refl d) hq1
      have hdist : d.mul (q₁.add ZPolyNonneg.one) = (d.mul q₁).add d :=
        ZPolyNonneg.ext (by
          dsimp only [ZPolyNonneg.mul, ZPolyNonneg.add, ZPolyNonneg.one]
          rw [ZPoly.mul_add, ZPoly.mul_one])
      have hstrict : ((d.mul q₁).add r₁).lt ((d.mul q₁).add d) := by
        have : (((d.mul q₁).add d).poly.sub ((d.mul q₁).add r₁).poly) = d.poly.sub r₁.poly :=
          ZPoly.ext fun i => by simp [ZPolyNonneg.add]
        dsimp only [ZPolyNonneg.lt]; rw [this]; exact hr₁
      have hle2 : ((d.mul q₁).add d).le ((d.mul q₂).add r₂) := by
        rw [← hdist]
        have h0r : (d.mul q₂).le ((d.mul q₂).add r₂) := by
          have := ZPolyNonneg.add_le_add (ZPolyNonneg.le_refl (d.mul q₂)) (ZPolyNonneg.zero_le r₂)
          rwa [hadd_zero] at this
        exact ZPolyNonneg.le_trans hd1 h0r
      rw [← heq] at hle2
      exact ((ZPolyNonneg.lt_iff_le_not_le _ _).mp hstrict).2 hle2
    · have hlt : q₂.lt q₁ := (ZPolyNonneg.lt_iff_le_not_le _ _).mpr
        ⟨hle, fun h2 => hne (ZPolyNonneg.le_antisymm h2 hle)⟩
      have hq2 : (q₂.add ZPolyNonneg.one).le q₁ := (ZPolyNonneg.lt_iff_add_one_le _ _).mp hlt
      have hd2 : (d.mul (q₂.add ZPolyNonneg.one)).le (d.mul q₁) :=
        ZPolyNonneg.mul_le_mul (ZPolyNonneg.le_refl d) hq2
      have hdist : d.mul (q₂.add ZPolyNonneg.one) = (d.mul q₂).add d :=
        ZPolyNonneg.ext (by
          dsimp only [ZPolyNonneg.mul, ZPolyNonneg.add, ZPolyNonneg.one]
          rw [ZPoly.mul_add, ZPoly.mul_one])
      have hstrict : ((d.mul q₂).add r₂).lt ((d.mul q₂).add d) := by
        have : (((d.mul q₂).add d).poly.sub ((d.mul q₂).add r₂).poly) = d.poly.sub r₂.poly :=
          ZPoly.ext fun i => by simp [ZPolyNonneg.add]
        dsimp only [ZPolyNonneg.lt]; rw [this]; exact hr₂
      have hle1 : ((d.mul q₂).add d).le ((d.mul q₁).add r₁) := by
        rw [← hdist]
        have h0r : (d.mul q₁).le ((d.mul q₁).add r₁) := by
          have := ZPolyNonneg.add_le_add (ZPolyNonneg.le_refl (d.mul q₁)) (ZPolyNonneg.zero_le r₁)
          rwa [hadd_zero] at this
        exact ZPolyNonneg.le_trans hd2 h0r
      rw [heq] at hle1
      exact ((ZPolyNonneg.lt_iff_le_not_le _ _).mp hstrict).2 hle1
  subst hq
  refine ⟨rfl, ZPolyNonneg.ext (ZPoly.ext fun i => ?_)⟩
  have hc := congrArg (fun x => x.poly.coeff i) heq
  simp only [ZPolyNonneg.add, ZPoly.coeff_add] at hc
  omega

end ZPolyNonnegCore

/-! ## Section 3: `InternalCutBijection`, Anti-Collapse, `NonstandardFoldModel`, & Repaired Lemma 12 -/

section NonstandardFoldAndRepair

/-- Strict order `x < y` derived from `M.le` on any `TwoSortedV10Model M`. -/
abbrev v10Lt (M : TwoSortedV10Model) (x y : M.Num) : Prop :=
  M.le x y ∧ ¬ M.le y x

/-- Internal cut bijection `{x : M.Num // v10Lt M x a} ↔ {y : M.Num // v10Lt M y b}` inside a
`TwoSortedV10Model M` (replacing meta-level `FinBijection (Fin (k + 1)) (Fin k)`!). -/
structure InternalCutBijection (M : TwoSortedV10Model) (a b : M.Num) where
  -- Forward map `{x < a} → {y < b}`.
  toFun : {x : M.Num // v10Lt M x a} → {y : M.Num // v10Lt M y b}
  -- Inverse map `{y < b} → {x < a}`.
  invFun : {y : M.Num // v10Lt M y b} → {x : M.Num // v10Lt M x a}
  -- Left-inverse law.
  left_inv : ∀ x, invFun (toFun x) = x
  -- Right-inverse law.
  right_inv : ∀ y, toFun (invFun y) = y

/-- Inverse of an `InternalCutBijection`. -/
def InternalCutBijection.symm {M : TwoSortedV10Model} {a b : M.Num}
    (e : InternalCutBijection M a b) : InternalCutBijection M b a where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Standard natural-number `TwoSortedV10Model` (`Num := Nat`). -/
def stdNatV10Model : TwoSortedV10Model where
  Num := Nat
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  le := (· ≤ ·)
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  zero_le := Nat.zero_le
  add_le_add := Nat.add_le_add
  mul_le_mul := Nat.mul_le_mul
  zero_add := Nat.zero_add
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  mul_assoc := Nat.mul_assoc
  add_self_le := fun x => by omega
  Pred := Nat → Prop
  mem := fun x P => P x

/-- **Unconditional Anti-Collapse on `stdNatV10Model`:**
Inside the standard model `ℕ`, `InternalCutBijection stdNatV10Model (k + 1) k` is unconditionally
`IsEmpty` for every `k : Nat` (so cut folding cannot collapse into standard finite arithmetic!). -/
theorem stdNatV10Model_internalCutBijection_isEmpty (k : Nat) :
    IsEmpty (InternalCutBijection stdNatV10Model (k + 1) k) := by
  refine ⟨fun e => ?_⟩
  have hfin : FinBijection (Fin (k + 1)) (Fin k) :=
    { toFun := fun x =>
        let y := e.toFun ⟨x.val, Nat.le_of_lt x.isLt, by change ¬ k + 1 ≤ x.val; omega⟩
        ⟨y.val, by have := y.property; dsimp only [v10Lt, stdNatV10Model] at this; omega⟩
      invFun := fun y =>
        let x := e.invFun ⟨y.val, Nat.le_of_lt y.isLt, by change ¬ k ≤ y.val; omega⟩
        ⟨x.val, by have := x.property; dsimp only [v10Lt, stdNatV10Model] at this; omega⟩
      left_inv := fun x => Fin.ext (congrArg Subtype.val
        (e.left_inv ⟨x.val, Nat.le_of_lt x.isLt, by change ¬ k + 1 ≤ x.val; omega⟩))
      right_inv := fun y => Fin.ext (congrArg Subtype.val
        (e.right_inv ⟨y.val, Nat.le_of_lt y.isLt, by change ¬ k ≤ y.val; omega⟩)) }
  exact (khaniki22_finBijection_succ_isEmpty k).false hfin

/-! ### Constructive Hilbert-Hotel `InternalCutBijection` `{x < ω + 1} ↔ {y < ω}` in `ZPolyNonneg` -/

/-- Exact shape of elements `x : ZPolyNonneg` strictly below `ω + 1`:
either `x.poly.coeffs = []`, `[a]` (`a > 0`), or `[a, 1]` with `a ≤ 0`. -/
private theorem zPolyNonneg_lt_omegaSucc_cases {x : ZPolyNonneg} (hx : x.lt ZPolyNonneg.omegaSucc) :
    x.poly.coeffs = [] ∨
    (∃ a : Int, 0 < a ∧ x.poly.coeffs = [a]) ∨
    (∃ a : Int, a ≤ 0 ∧ x.poly.coeffs = [a, 1]) := by
  cases hc : x.poly.coeffs with
  | nil => exact Or.inl rfl
  | cons a rest =>
      cases rest with
      | nil =>
          right; left
          have hpos : 0 < a := by
            rcases (ZPoly.isNonneg_iff _).mp x.nonneg with h0 | hp
            · have := congrArg ZPoly.coeffs h0; rw [hc] at this; cases this
            · dsimp only [ZPoly.isPos] at hp
              rw [decide_eq_true_eq] at hp
              dsimp only [ZPoly.lead] at hp
              rw [hc] at hp; simpa using hp
          exact ⟨a, hpos, rfl⟩
      | cons b rest2 =>
          cases rest2 with
          | nil =>
              right; right
              have hbpos : 0 < b := by
                rcases (ZPoly.isNonneg_iff _).mp x.nonneg with h0 | hp
                · have := congrArg ZPoly.coeffs h0; rw [hc] at this; cases this
                · dsimp only [ZPoly.isPos] at hp
                  rw [decide_eq_true_eq] at hp
                  dsimp only [ZPoly.lead] at hp
                  rw [hc] at hp; simpa using hp
              obtain ⟨d, hd, hgt⟩ := (ZPoly.isPos_iff _).mp hx
              have hsub1 : (ZPolyNonneg.omegaSucc.poly.sub x.poly).coeff 1 = 1 - b := by
                rw [ZPoly.coeff_sub]
                have hx1 : x.poly.coeff 1 = b := by dsimp only [ZPoly.coeff]; rw [hc]; rfl
                rw [hx1]
                simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one]
              have hsub0 : (ZPolyNonneg.omegaSucc.poly.sub x.poly).coeff 0 = 1 - a := by
                rw [ZPoly.coeff_sub]
                have hx0 : x.poly.coeff 0 = a := by dsimp only [ZPoly.coeff]; rw [hc]; rfl
                rw [hx0]
                simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one]
              have hsub_ge2 : ∀ i : Nat, 1 < i → (ZPolyNonneg.omegaSucc.poly.sub x.poly).coeff i = 0 := by
                intro i hi
                have hi0 : i ≠ 0 := by omega
                have hi1 : i ≠ 1 := by omega
                have hx0 : x.poly.coeff i = 0 := by
                  dsimp only [ZPoly.coeff]; rw [hc]; exact getD_eq_zero_of_ge [a, b] i (by simp; omega)
                simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one,
                  hi0, hi1, hx0]
              have hd_le1 : d ≤ 1 := by
                by_contra hgt1
                have := hsub_ge2 d (by omega)
                omega
              cases d with
              | zero =>
                  have hb1 : 1 - b = 0 := by rw [← hsub1]; exact hgt 1 (by decide)
                  have hb_eq : b = 1 := by omega
                  subst hb_eq
                  rw [hsub0] at hd
                  exact ⟨a, by omega, rfl⟩
              | succ d' =>
                  have hd1 : d' = 0 := by omega
                  subst hd1
                  rw [hsub1] at hd
                  omega
          | cons c cs =>
              exfalso
              have hlen : 3 ≤ x.poly.coeffs.length := by rw [hc]; simp
              have hne : x.poly.coeffs ≠ [] := by rw [hc]; simp
              have hlead_pos : 0 < x.poly.coeff (x.poly.coeffs.length - 1) := by
                rcases (ZPoly.isNonneg_iff _).mp x.nonneg with h0 | hp
                · have := congrArg ZPoly.coeffs h0; rw [hc] at this; cases this
                · dsimp only [ZPoly.isPos] at hp
                  rw [decide_eq_true_eq] at hp
                  dsimp only [ZPoly.lead] at hp
                  rw [getLast?_eq_getD_pred hne] at hp
                  exact hp
              have hdeg : 2 ≤ x.poly.coeffs.length - 1 := by omega
              have hneg_sub : (ZPolyNonneg.omegaSucc.poly.sub x.poly).neg.isPos = true := by
                apply (ZPoly.isPos_iff _).mpr
                refine ⟨x.poly.coeffs.length - 1, ?_, fun i hi => ?_⟩
                · rw [ZPoly.coeff_neg, ZPoly.coeff_sub]
                  have hws0 : ZPolyNonneg.omegaSucc.poly.coeff (x.poly.coeffs.length - 1) = 0 := by
                    simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one,
                      show x.poly.coeffs.length - 1 ≠ 0 by omega,
                      show x.poly.coeffs.length - 1 ≠ 1 by omega]
                  omega
                · rw [ZPoly.coeff_neg, ZPoly.coeff_sub]
                  have hws0 : ZPolyNonneg.omegaSucc.poly.coeff i = 0 := by
                    simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one,
                      show i ≠ 0 by omega, show i ≠ 1 by omega]
                  have hx0 : x.poly.coeff i = 0 :=
                    getD_eq_zero_of_ge x.poly.coeffs i (by omega)
                  simp [hws0, hx0]
              exact ZPoly.not_isPos_neg_of_isPos hx hneg_sub

/-- Exact shape of elements `y : ZPolyNonneg` strictly below `ω`:
either `y.poly.coeffs = []`, `[a]` (`a > 0`), or `[a, 1]` with `a < 0`. -/
private theorem zPolyNonneg_lt_omega_cases {y : ZPolyNonneg} (hy : y.lt ZPolyNonneg.omega) :
    y.poly.coeffs = [] ∨
    (∃ a : Int, 0 < a ∧ y.poly.coeffs = [a]) ∨
    (∃ a : Int, a < 0 ∧ y.poly.coeffs = [a, 1]) := by
  have hy_ws : y.lt ZPolyNonneg.omegaSucc := by
    have h1 : (ZPolyNonneg.omegaSucc.poly.sub y.poly) =
        (ZPoly.omega.sub y.poly).add ZPoly.one :=
      ZPoly.ext fun i => by
        simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one]; omega
    dsimp only [ZPolyNonneg.lt]
    rw [h1]
    exact ZPoly.isPos_add hy (by decide)
  rcases zPolyNonneg_lt_omegaSucc_cases hy_ws with hnil | ⟨a, ha, h1⟩ | ⟨a, ha, h2⟩
  · exact Or.inl hnil
  · exact Or.inr (Or.inl ⟨a, ha, h1⟩)
  · right; right
    refine ⟨a, ?_, h2⟩
    by_contra hge
    have ha0 : a = 0 := by omega
    subst ha0
    have heq : y = ZPolyNonneg.omega := ZPolyNonneg.ext (ZPoly.ext fun i => by
      dsimp only [ZPoly.coeff]; rw [h2]; cases i with
      | zero => rfl
      | succ j => cases j <;> rfl)
    subst heq
    rw [ZPolyNonneg.lt, ZPoly.sub_self] at hy
    exact ZPoly.ne_zero_of_isPos hy rfl

/-- Helper: construct `ω + c = [c, 1] ∈ ZPolyNonneg` for any integer `c : Int`. -/
private def mkLin1 (c : Int) : ZPolyNonneg :=
  ⟨⟨[c, 1], by simp⟩, by simp [ZPoly.isNonneg, ZPoly.isPos, ZPoly.lead]⟩

private theorem mkLin1_coeff_zero (c : Int) : (mkLin1 c).poly.coeff 0 = c := rfl

private theorem mkLin1_coeff_one (c : Int) : (mkLin1 c).poly.coeff 1 = 1 := rfl

private theorem mkLin1_coeff_gt_one (c : Int) (i : Nat) (hi : 1 < i) :
    (mkLin1 c).poly.coeff i = 0 := by
  dsimp only [mkLin1, ZPoly.coeff]; exact getD_eq_zero_of_ge [c, 1] i (by simp; omega)

/-- Constructive Hilbert-hotel forward map `{x < ω + 1} → {y < ω}`: shifts `[a, 1] ↦ [a - 1, 1]`
and fixes all finite degree-`0` elements (`[]` and `[a]`). -/
private def hilbertHotelTo (x : ZPolyNonneg) : ZPolyNonneg :=
  match x.poly.coeffs with
  | [a, 1] => mkLin1 (a - 1)
  | _ => x

/-- Constructive Hilbert-hotel inverse map `{y < ω} → {x < ω + 1}`: shifts `[b, 1] ↦ [b + 1, 1]`
and fixes all finite degree-`0` elements (`[]` and `[b]`). -/
private def hilbertHotelInv (y : ZPolyNonneg) : ZPolyNonneg :=
  match y.poly.coeffs with
  | [b, 1] => mkLin1 (b + 1)
  | _ => y

/-- **Constructive Hilbert-Hotel `InternalCutBijection` `{x < ω + 1} ↔ {y < ω}` in
`zPolyNonnegV10Model` (`0` `Classical.choice`!):**
Demonstrates constructively that Khaniki's nonstandard `PHP(ω + 1, ω)` bijection is inhabited inside
a genuine `TwoSortedV10Model`! -/
def zPolyNonnegHilbertHotel :
    InternalCutBijection zPolyNonnegV10Model ZPolyNonneg.omegaSucc ZPolyNonneg.omega where
  toFun x :=
    ⟨hilbertHotelTo x.val, by
      have hx : x.val.lt ZPolyNonneg.omegaSucc := (ZPolyNonneg.lt_iff_le_not_le _ _).mpr x.property
      apply (ZPolyNonneg.lt_iff_le_not_le _ _).mp
      rcases zPolyNonneg_lt_omegaSucc_cases hx with hnil | ⟨a, _, h1⟩ | ⟨a, ha, h2⟩
      · have hto : hilbertHotelTo x.val = x.val := by dsimp only [hilbertHotelTo]; rw [hnil]
        rw [hto]
        apply (ZPoly.isPos_iff _).mpr
        refine ⟨1, by
            rw [ZPoly.coeff_sub]
            have hx1 : x.val.poly.coeff 1 = 0 := by dsimp only [ZPoly.coeff]; rw [hnil]; rfl
            rw [hx1]; simp [ZPolyNonneg.omega],
          fun i hi => by
            have hx0 : x.val.poly.coeff i = 0 := by dsimp only [ZPoly.coeff]; rw [hnil]; rfl
            rw [ZPoly.coeff_sub, hx0]; simp [ZPolyNonneg.omega, show i ≠ 1 by omega]⟩
      · have hto : hilbertHotelTo x.val = x.val := by dsimp only [hilbertHotelTo]; rw [h1]
        rw [hto]
        apply (ZPoly.isPos_iff _).mpr
        refine ⟨1, by
            rw [ZPoly.coeff_sub]
            have hx1 : x.val.poly.coeff 1 = 0 := by dsimp only [ZPoly.coeff]; rw [h1]; rfl
            rw [hx1]; simp [ZPolyNonneg.omega],
          fun i hi => by
            have hx0 : x.val.poly.coeff i = 0 := by
              dsimp only [ZPoly.coeff]; rw [h1]; exact getD_eq_zero_of_ge [a] i (by simp; omega)
            rw [ZPoly.coeff_sub, hx0]; simp [ZPolyNonneg.omega, show i ≠ 1 by omega]⟩
      · have hto : hilbertHotelTo x.val = mkLin1 (a - 1) := by
          dsimp only [hilbertHotelTo]; rw [h2]; rfl
        rw [hto]
        apply (ZPoly.isPos_iff _).mpr
        refine ⟨0, by
            rw [ZPoly.coeff_sub, mkLin1_coeff_zero]; simp [ZPolyNonneg.omega]; omega,
          fun i hi => by
            cases i with
            | zero => omega
            | succ j =>
                cases j with
                | zero => rw [ZPoly.coeff_sub, mkLin1_coeff_one]; simp [ZPolyNonneg.omega]
                | succ k =>
                    rw [ZPoly.coeff_sub, mkLin1_coeff_gt_one _ _ (by omega)]
                    simp [ZPolyNonneg.omega]⟩⟩
  invFun y :=
    ⟨hilbertHotelInv y.val, by
      have hy : y.val.lt ZPolyNonneg.omega := (ZPolyNonneg.lt_iff_le_not_le _ _).mpr y.property
      apply (ZPolyNonneg.lt_iff_le_not_le _ _).mp
      rcases zPolyNonneg_lt_omega_cases hy with hnil | ⟨a, _, h1⟩ | ⟨a, ha, h2⟩
      · have hinv : hilbertHotelInv y.val = y.val := by dsimp only [hilbertHotelInv]; rw [hnil]
        rw [hinv]
        apply (ZPoly.isPos_iff _).mpr
        refine ⟨1, by
            rw [ZPoly.coeff_sub]
            have hy1 : y.val.poly.coeff 1 = 0 := by dsimp only [ZPoly.coeff]; rw [hnil]; rfl
            rw [hy1]
            simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one],
          fun i hi => by
            have hy0 : y.val.poly.coeff i = 0 := by dsimp only [ZPoly.coeff]; rw [hnil]; rfl
            rw [ZPoly.coeff_sub, hy0]
            simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one,
              show i ≠ 0 by omega, show i ≠ 1 by omega]⟩
      · have hinv : hilbertHotelInv y.val = y.val := by dsimp only [hilbertHotelInv]; rw [h1]
        rw [hinv]
        apply (ZPoly.isPos_iff _).mpr
        refine ⟨1, by
            rw [ZPoly.coeff_sub]
            have hy1 : y.val.poly.coeff 1 = 0 := by dsimp only [ZPoly.coeff]; rw [h1]; rfl
            rw [hy1]
            simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one],
          fun i hi => by
            have hy0 : y.val.poly.coeff i = 0 := by
              dsimp only [ZPoly.coeff]; rw [h1]; exact getD_eq_zero_of_ge [a] i (by simp; omega)
            rw [ZPoly.coeff_sub, hy0]
            simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one,
              show i ≠ 0 by omega, show i ≠ 1 by omega]⟩
      · have hinv : hilbertHotelInv y.val = mkLin1 (a + 1) := by
          dsimp only [hilbertHotelInv]; rw [h2]; rfl
        rw [hinv]
        apply (ZPoly.isPos_iff _).mpr
        refine ⟨0, by
            rw [ZPoly.coeff_sub, mkLin1_coeff_zero]
            simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega, ZPolyNonneg.one]
            omega,
          fun i hi => by
            cases i with
            | zero => omega
            | succ j =>
                cases j with
                | zero =>
                    rw [ZPoly.coeff_sub, mkLin1_coeff_one]
                    simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega,
                      ZPolyNonneg.one]
                | succ k =>
                    rw [ZPoly.coeff_sub, mkLin1_coeff_gt_one _ _ (by omega)]
                    simp [ZPolyNonneg.omegaSucc, ZPolyNonneg.add, ZPolyNonneg.omega,
                      ZPolyNonneg.one]⟩⟩
  left_inv x := by
    apply Subtype.ext
    change hilbertHotelInv (hilbertHotelTo x.val) = x.val
    have hx : x.val.lt ZPolyNonneg.omegaSucc := (ZPolyNonneg.lt_iff_le_not_le _ _).mpr x.property
    rcases zPolyNonneg_lt_omegaSucc_cases hx with hnil | ⟨a, _, h1⟩ | ⟨a, _, h2⟩
    · dsimp only [hilbertHotelTo, hilbertHotelInv]; rw [hnil]; dsimp only; rw [hnil]
    · dsimp only [hilbertHotelTo, hilbertHotelInv]; rw [h1]; dsimp only; rw [h1]
    · have hto : hilbertHotelTo x.val = mkLin1 (a - 1) := by
        dsimp only [hilbertHotelTo]; rw [h2]; rfl
      have hinv : hilbertHotelInv (mkLin1 (a - 1)) = mkLin1 ((a - 1) + 1) := rfl
      rw [hto, hinv]
      apply ZPolyNonneg.ext; apply ZPoly.ext; intro i
      dsimp only [mkLin1, ZPoly.coeff]; rw [h2]
      cases i with
      | zero => simp
      | succ j => cases j <;> rfl
  right_inv y := by
    apply Subtype.ext
    change hilbertHotelTo (hilbertHotelInv y.val) = y.val
    have hy : y.val.lt ZPolyNonneg.omega := (ZPolyNonneg.lt_iff_le_not_le _ _).mpr y.property
    rcases zPolyNonneg_lt_omega_cases hy with hnil | ⟨a, _, h1⟩ | ⟨a, _, h2⟩
    · dsimp only [hilbertHotelTo, hilbertHotelInv]; rw [hnil]; dsimp only; rw [hnil]
    · dsimp only [hilbertHotelTo, hilbertHotelInv]; rw [h1]; dsimp only; rw [h1]
    · have hinv : hilbertHotelInv y.val = mkLin1 (a + 1) := by
        dsimp only [hilbertHotelInv]; rw [h2]; rfl
      have hto : hilbertHotelTo (mkLin1 (a + 1)) = mkLin1 ((a + 1) - 1) := rfl
      rw [hinv, hto]
      apply ZPolyNonneg.ext; apply ZPoly.ext; intro i
      dsimp only [mkLin1, ZPoly.coeff]; rw [h2]
      cases i with
      | zero => simp
      | succ j => cases j <;> rfl

/-! ### `NonstandardFoldModel` & Non-Vacuous Internal Khaniki Lemma 12 + Lemma 3 -/

/-- Constructive interface for a nonstandard `TwoSortedV10Model` supporting Khaniki's Lemma 12
piecewise bijection folding: discrete ordered semiring arithmetic, exact truncated subtraction,
exact Euclidean division by both `k` and `k + 1`, and an `InternalCutBijection` `{x < k + 1} ↔ {y < k}`. -/
structure NonstandardFoldModel where
  -- Underlying `TwoSortedV10Model`.
  model : TwoSortedV10Model
  -- Decidable preorder `≤` on `model.Num`.
  decLe : DecidableRel model.le
  -- Totality of `≤`.
  le_total : ∀ a b : model.Num, model.le a b ∨ model.le b a
  -- Antisymmetry of `≤`.
  le_antisymm : ∀ {a b : model.Num}, model.le a b → model.le b a → a = b
  -- Additive commutativity.
  add_comm : ∀ a b : model.Num, model.add a b = model.add b a
  -- Additive associativity.
  add_assoc : ∀ a b c : model.Num, model.add (model.add a b) c = model.add a (model.add b c)
  -- Right additive identity.
  add_zero : ∀ a : model.Num, model.add a model.zero = a
  -- Multiplicative commutativity.
  mul_comm : ∀ a b : model.Num, model.mul a b = model.mul b a
  -- Left distributivity.
  mul_add : ∀ a b c : model.Num, model.mul a (model.add b c) = model.add (model.mul a b) (model.mul a c)
  -- Right distributivity.
  add_mul : ∀ a b c : model.Num, model.mul (model.add a b) c = model.add (model.mul a c) (model.mul b c)
  -- Additive cancellation on the left (`a + b = a + c → b = c`).
  add_left_cancel : ∀ {a b c : model.Num}, model.add a b = model.add a c → b = c
  -- Strict-to-weak discrete step equivalence `a < b ↔ a + 1 ≤ b`.
  lt_iff_add_one_le : ∀ a b : model.Num, v10Lt model a b ↔ model.le (model.add a model.one) b
  -- Truncated subtraction.
  sub : model.Num → model.Num → model.Num
  -- Exact cancellation `b ≤ a → (a - b) + b = a`.
  sub_add_cancel : ∀ {a b : model.Num}, model.le b a → model.add (sub a b) b = a
  -- Nonstandard parameter `k` (`1 ≤ k`).
  k : model.Num
  -- Positivity `1 ≤ k`.
  one_le_k : model.le model.one k
  -- Exact Euclidean division by `k`.
  divModK : model.Num → model.Num × model.Num
  -- Specification of `divModK`: `x = k * q + r ∧ r < k`.
  divModK_spec : ∀ x : model.Num,
    x = model.add (model.mul k (divModK x).1) (divModK x).2 ∧ v10Lt model (divModK x).2 k
  -- Exact Euclidean division by `k + 1`.
  divModK1 : model.Num → model.Num × model.Num
  -- Specification of `divModK1`: `x = (k + 1) * q + r ∧ r < k + 1`.
  divModK1_spec : ∀ x : model.Num,
    x = model.add (model.mul (model.add k model.one) (divModK1 x).1) (divModK1 x).2 ∧
    v10Lt model (divModK1 x).2 (model.add k model.one)
  -- Uniqueness of Euclidean division by `k`.
  divModK_unique : ∀ {q₁ r₁ q₂ r₂ : model.Num},
    model.add (model.mul k q₁) r₁ = model.add (model.mul k q₂) r₂ →
    v10Lt model r₁ k → v10Lt model r₂ k → q₁ = q₂ ∧ r₁ = r₂
  -- Uniqueness of Euclidean division by `k + 1`.
  divModK1_unique : ∀ {q₁ r₁ q₂ r₂ : model.Num},
    model.add (model.mul (model.add k model.one) q₁) r₁ =
      model.add (model.mul (model.add k model.one) q₂) r₂ →
    v10Lt model r₁ (model.add k model.one) → v10Lt model r₂ (model.add k model.one) → q₁ = q₂ ∧ r₁ = r₂
  -- Internal nonstandard `PHP(k + 1, k)` bijection `{x < k + 1} ↔ {y < k}`.
  sigma : InternalCutBijection model (model.add k model.one) k

/-- **Constructive Inhabitedness Witness (`zPolyNonnegFoldModel : NonstandardFoldModel`):**
Instantiates EVERY field of `NonstandardFoldModel` constructively (`0` `Classical.choice`!) over
`ℤ[ω]≥0` with `k = ω` and the Hilbert-hotel bijection `zPolyNonnegHilbertHotel`. -/
def zPolyNonnegFoldModel : NonstandardFoldModel where
  model := zPolyNonnegV10Model
  decLe := fun (a b : ZPolyNonneg) =>
    inferInstanceAs (Decidable ((b.poly.sub a.poly).isNonneg = true))
  le_total := ZPolyNonneg.le_total
  le_antisymm := ZPolyNonneg.le_antisymm
  add_comm := fun a b => ZPolyNonneg.ext (ZPoly.add_comm a.poly b.poly)
  add_assoc := fun a b c => ZPolyNonneg.ext (ZPoly.add_assoc a.poly b.poly c.poly)
  add_zero := fun a => ZPolyNonneg.ext (ZPoly.add_zero a.poly)
  mul_comm := fun a b => ZPolyNonneg.ext (ZPoly.mul_comm a.poly b.poly)
  mul_add := fun a b c => ZPolyNonneg.ext (ZPoly.mul_add a.poly b.poly c.poly)
  add_mul := fun a b c => ZPolyNonneg.ext (ZPoly.add_mul a.poly b.poly c.poly)
  add_left_cancel := fun {a b c} h => ZPolyNonneg.ext (ZPoly.ext fun i => by
    have hc := congrArg (fun x => x.poly.coeff i) h
    simp only [zPolyNonnegV10Model, ZPolyNonneg.add, ZPoly.coeff_add] at hc
    omega)
  lt_iff_add_one_le := fun (a b : ZPolyNonneg) => by
    change (a.le b ∧ ¬ b.le a) ↔ (a.add ZPolyNonneg.one).le b
    rw [← ZPolyNonneg.lt_iff_le_not_le, ZPolyNonneg.lt_iff_add_one_le]
  sub := ZPolyNonneg.sub
  sub_add_cancel := fun h => ZPolyNonneg.sub_add_cancel h
  k := ZPolyNonneg.omega
  one_le_k := ((ZPolyNonneg.lt_iff_le_not_le _ _).mp (ZPolyNonneg.ofNat_lt_omega 1)).1
  divModK := ZPolyNonneg.divModOmega
  divModK_spec := fun x => by
    obtain ⟨heq, hlt⟩ := ZPolyNonneg.divModOmega_spec x
    exact ⟨heq, (ZPolyNonneg.lt_iff_le_not_le _ _).mp hlt⟩
  divModK1 := ZPolyNonneg.divModOmegaSucc
  divModK1_spec := fun x => by
    obtain ⟨heq, hlt⟩ := ZPolyNonneg.divModOmegaSucc_spec x
    exact ⟨heq, (ZPolyNonneg.lt_iff_le_not_le _ _).mp hlt⟩
  divModK_unique := fun heq h1 h2 =>
    ZPolyNonneg.divMod_unique heq ((ZPolyNonneg.lt_iff_le_not_le _ _).mpr h1)
      ((ZPolyNonneg.lt_iff_le_not_le _ _).mpr h2)
  divModK1_unique := fun heq h1 h2 =>
    ZPolyNonneg.divMod_unique heq ((ZPolyNonneg.lt_iff_le_not_le _ _).mpr h1)
      ((ZPolyNonneg.lt_iff_le_not_le _ _).mpr h2)
  sigma := zPolyNonnegHilbertHotel

/-! ### Internal Arithmetic Helpers & Non-Vacuous Khaniki Lemma 12 over `NonstandardFoldModel` -/

namespace NonstandardFoldModel

/-- Shorthand for `F.model.add F.k F.model.one` (`k + 1`). -/
abbrev k1 (F : NonstandardFoldModel) : F.model.Num :=
  F.model.add F.k F.model.one

/-- Strict order `x < y` inside `F`. -/
abbrev lt (F : NonstandardFoldModel) (x y : F.model.Num) : Prop :=
  v10Lt F.model x y

/-- Decidability of `F.lt`. -/
def decLt (F : NonstandardFoldModel) (x y : F.model.Num) : Decidable (F.lt x y) :=
  letI := F.decLe
  inferInstanceAs (Decidable (F.model.le x y ∧ ¬ F.model.le y x))

/-- Maximum of two elements in `F`. -/
def maxNum (F : NonstandardFoldModel) (a b : F.model.Num) : F.model.Num :=
  letI := F.decLe
  if F.model.le a b then b else a

/-- Symmetric distance `|a - b|` in `F`. -/
def dist (F : NonstandardFoldModel) (a b : F.model.Num) : F.model.Num :=
  letI := F.decLe
  if F.model.le a b then F.sub b a else F.sub a b

/-- Helper: `a < b` and `b ≤ c` imply `a < c`. -/
theorem lt_of_lt_of_le (F : NonstandardFoldModel) {a b c : F.model.Num}
    (hab : F.lt a b) (hbc : F.model.le b c) : F.lt a c :=
  ⟨F.model.le_trans hab.1 hbc, fun hca => hab.2 (F.model.le_trans hbc hca)⟩

/-- Helper: `a ≤ b` and `b < c` imply `a < c`. -/
theorem lt_of_le_of_lt (F : NonstandardFoldModel) {a b c : F.model.Num}
    (hab : F.model.le a b) (hbc : F.lt b c) : F.lt a c :=
  ⟨F.model.le_trans hab hbc.1, fun hca => hbc.2 (F.model.le_trans hca hab)⟩

/-- Helper: `a ≤ a + b` in `F`. -/
theorem le_add_right (F : NonstandardFoldModel) (a b : F.model.Num) :
    F.model.le a (F.model.add a b) := by
  have h := F.model.add_le_add (F.model.le_refl a) (F.model.zero_le b)
  rwa [F.add_zero] at h

/-- Helper: `b ≤ a + b` in `F`. -/
theorem le_add_left (F : NonstandardFoldModel) (a b : F.model.Num) :
    F.model.le b (F.model.add a b) := by
  rw [F.add_comm]; exact F.le_add_right b a

/-- Helper: `a + c < b + c` whenever `a < b`. -/
theorem add_lt_add_right (F : NonstandardFoldModel) {a b : F.model.Num} (c : F.model.Num)
    (h : F.lt a b) : F.lt (F.model.add a c) (F.model.add b c) := by
  have h0 : F.model.le (F.model.add a F.model.one) b := (F.lt_iff_add_one_le a b).mp h
  have h1 := F.model.add_le_add h0 (F.model.le_refl c)
  rw [F.add_assoc, F.add_comm F.model.one c, ← F.add_assoc] at h1
  exact (F.lt_iff_add_one_le _ _).mpr h1

/-- Helper: `c + a < c + b` whenever `a < b`. -/
theorem add_lt_add_left (F : NonstandardFoldModel) (c : F.model.Num) {a b : F.model.Num}
    (h : F.lt a b) : F.lt (F.model.add c a) (F.model.add c b) := by
  rw [F.add_comm c a, F.add_comm c b]
  exact F.add_lt_add_right c h

/-- Helper: `a + c ≤ b + c → a ≤ b`. -/
theorem le_of_add_le_add_right (F : NonstandardFoldModel) {a b c : F.model.Num}
    (h : F.model.le (F.model.add a c) (F.model.add b c)) : F.model.le a b := by
  rcases F.le_total a b with hab | hba
  · exact hab
  · by_cases heq : a = b
    · rw [heq]; exact F.model.le_refl b
    · exfalso
      have hlt : F.lt b a := ⟨hba, fun hab => heq (F.le_antisymm hab hba)⟩
      exact (F.add_lt_add_right c hlt).2 h

/-- Helper: `c + a ≤ c + b → a ≤ b`. -/
theorem le_of_add_le_add_left (F : NonstandardFoldModel) {a b c : F.model.Num}
    (h : F.model.le (F.model.add c a) (F.model.add c b)) : F.model.le a b := by
  rw [F.add_comm c a, F.add_comm c b] at h
  exact F.le_of_add_le_add_right h

/-- Helper: `(a + b) - b = a`. -/
theorem add_sub_cancel_right (F : NonstandardFoldModel) (a b : F.model.Num) :
    F.sub (F.model.add a b) b = a := by
  have hle : F.model.le b (F.model.add a b) := F.le_add_left a b
  have h1 : F.model.add b (F.sub (F.model.add a b) b) = F.model.add b a := by
    rw [F.add_comm b (F.sub (F.model.add a b) b), F.sub_add_cancel hle, F.add_comm a b]
  exact F.add_left_cancel h1

/-- Helper: `(a + b) - a = b`. -/
theorem add_sub_cancel_left (F : NonstandardFoldModel) (a b : F.model.Num) :
    F.sub (F.model.add a b) a = b := by
  rw [F.add_comm]; exact F.add_sub_cancel_right b a

/-- Helper: `c ≤ a → a < b → a - c < b - c`. -/
theorem sub_lt_sub_right (F : NonstandardFoldModel) {a b c : F.model.Num}
    (hca : F.model.le c a) (hab : F.lt a b) : F.lt (F.sub a c) (F.sub b c) := by
  have hcb : F.model.le c b := F.model.le_trans hca hab.1
  constructor
  · apply F.le_of_add_le_add_right (c := c)
    rw [F.sub_add_cancel hca, F.sub_add_cancel hcb]
    exact hab.1
  · intro hle
    have h := F.model.add_le_add hle (F.model.le_refl c)
    rw [F.sub_add_cancel hcb, F.sub_add_cancel hca] at h
    exact hab.2 h

/-- Helper: `b ≤ a → a ≤ L → L - a ≤ L - b` and `dist (L - T) (L - γ) = dist T γ`. -/
theorem dist_symm (F : NonstandardFoldModel) (a b : F.model.Num) :
    F.dist a b = F.dist b a := by
  let _ := F.decLe
  dsimp only [dist]
  split_ifs with h1 h2
  · have heq := F.le_antisymm h1 h2; subst heq; rfl
  · rfl
  · rfl
  · exfalso; rcases F.le_total a b with h | h <;> contradiction

/-- `dist (L - a) (L - b) = dist a b` whenever `a ≤ L` and `b ≤ L`. -/
theorem dist_sub_eq (F : NonstandardFoldModel) {L a b : F.model.Num}
    (ha : F.model.le a L) (hb : F.model.le b L) :
    F.dist (F.sub L a) (F.sub L b) = F.dist a b := by
  let _ := F.decLe
  have hsub_le : ∀ {u v : F.model.Num}, F.model.le u L → F.model.le v L →
      F.model.le u v → F.model.le (F.sub L v) (F.sub L u) ∧
        F.sub (F.sub L u) (F.sub L v) = F.sub v u := by
    intro u v hu hv huv
    have hle : F.model.le (F.sub L v) (F.sub L u) := by
      have hstep : F.model.le (F.model.add (F.sub L v) u) (F.model.add (F.sub L v) v) :=
        F.model.add_le_add (F.model.le_refl _) huv
      have hEq : F.model.add (F.sub L v) v = F.model.add (F.sub L u) u := by
        rw [F.sub_add_cancel hv, F.sub_add_cancel hu]
      rw [hEq] at hstep
      exact F.le_of_add_le_add_right hstep
    refine ⟨hle, ?_⟩
    have hsum : F.model.add (F.sub L v) (F.sub (F.sub L u) (F.sub L v)) =
        F.model.add (F.sub L v) (F.sub v u) := by
      rw [F.add_comm (F.sub L v) (F.sub (F.sub L u) (F.sub L v)), F.sub_add_cancel hle]
      have h2 : F.model.add (F.model.add (F.sub L v) (F.sub v u)) u =
          F.model.add (F.sub L u) u := by
        rw [F.add_assoc, F.sub_add_cancel huv, F.sub_add_cancel hv, F.sub_add_cancel hu]
      rw [F.add_comm _ u, F.add_comm (F.sub L u) u] at h2
      exact (F.add_left_cancel h2).symm
    exact F.add_left_cancel hsum
  dsimp only [dist]
  by_cases h1 : F.model.le (F.sub L a) (F.sub L b) <;> by_cases h2 : F.model.le a b
  · simp only [h1, h2, ↓reduceIte]
    have h3 := hsub_le ha hb h2
    have heq := F.le_antisymm h1 h3.1
    have hab : a = b := by
      have hL : F.model.add (F.sub L a) a = F.model.add (F.sub L b) b := by
        rw [F.sub_add_cancel ha, F.sub_add_cancel hb]
      rw [heq] at hL
      exact F.add_left_cancel hL
    subst hab
    exact (hsub_le ha ha (F.model.le_refl a)).2
  · simp only [h1, h2, ↓reduceIte]
    have hba : F.model.le b a := (F.le_total a b).resolve_left h2
    exact (hsub_le hb ha hba).2
  · simp only [h1, h2, ↓reduceIte]
    exact (hsub_le ha hb h2).2
  · exfalso
    have hba : F.model.le b a := (F.le_total a b).resolve_left h2
    exact h1 (hsub_le hb ha hba).1

/-- Helper: if `d * q + r < d * w` with `r < d` and `1 ≤ d`, then `q < w`. -/
theorem lt_of_mul_add_lt_mul (F : NonstandardFoldModel) {d q r w : F.model.Num}
    (hlt : F.lt (F.model.add (F.model.mul d q) r) (F.model.mul d w)) : F.lt q w := by
  constructor
  · rcases F.le_total q w with h | h
    · exact h
    · exfalso
      have h1 : F.model.le (F.model.mul d w) (F.model.mul d q) :=
        F.model.mul_le_mul (F.model.le_refl d) h
      have h2 : F.model.le (F.model.mul d w) (F.model.add (F.model.mul d q) r) :=
        F.model.le_trans h1 (F.le_add_right _ r)
      exact hlt.2 h2
  · intro hwq
    have h1 : F.model.le (F.model.mul d w) (F.model.mul d q) :=
      F.model.mul_le_mul (F.model.le_refl d) hwq
    have h2 : F.model.le (F.model.mul d w) (F.model.add (F.model.mul d q) r) :=
      F.model.le_trans h1 (F.le_add_right _ r)
    exact hlt.2 h2

/-- Helper: if `q < w` and `r < d`, then `d * q + r < d * w`. -/
theorem mul_add_lt_mul_of_lt (F : NonstandardFoldModel) {d q r w : F.model.Num}
    (hq : F.lt q w) (hr : F.lt r d) :
    F.lt (F.model.add (F.model.mul d q) r) (F.model.mul d w) := by
  have hq1 : F.model.le (F.model.add q F.model.one) w := (F.lt_iff_add_one_le q w).mp hq
  have hmul : F.model.le (F.model.mul d (F.model.add q F.model.one)) (F.model.mul d w) :=
    F.model.mul_le_mul (F.model.le_refl d) hq1
  rw [F.mul_add, F.model.mul_one] at hmul
  exact F.lt_of_lt_of_le (F.add_lt_add_left (F.model.mul d q) hr) hmul

/-- Helper: `(k + 1) * w = k * w + w`. -/
theorem k1_mul (F : NonstandardFoldModel) (w : F.model.Num) :
    F.model.mul F.k1 w = F.model.add (F.model.mul F.k w) w := by
  dsimp only [k1]
  rw [F.add_mul, F.model.one_mul]

/-- **Repaired Internal Khaniki Lemma 12 — Core Block-Folding Bijection `G₀ / G₁`
(`internalFoldBlockBijection`):**
For ANY `F : NonstandardFoldModel`, ANY `m ≤ M` with `(k + 1) * (M - m) ≤ M`, constructs a genuine
non-vacuous `InternalCutBijection F.model M m` folding the first `M - m` blocks of size `k + 1`
into `M - m` blocks of size `k` via `F.sigma` and shifting the tail down by `M - m`! -/
def internalFoldBlockBijection (F : NonstandardFoldModel) (M m : F.model.Num)
    (hmM : F.model.le m M) (hfit : F.model.le (F.model.mul F.k1 (F.sub M m)) M) :
    InternalCutBijection F.model M m :=
  letI := F.decLe
  letI := F.decLt
  let w := F.sub M m
  have hw_eq : F.model.add w m = M := F.sub_add_cancel hmM
  have hkw_le_m : F.model.le (F.model.mul F.k w) m := by
    have h1 := hfit
    rw [F.k1_mul w, ← hw_eq, F.add_comm w m] at h1
    exact F.le_of_add_le_add_right h1
  { toFun := fun x =>
      if hx : F.lt x.val (F.model.mul F.k1 w) then
        let qr := F.divModK1 x.val
        let q := qr.1
        let r : {u : F.model.Num // v10Lt F.model u F.k1} := ⟨qr.2, (F.divModK1_spec x.val).2⟩
        let sr := F.sigma.toFun r
        ⟨F.model.add (F.model.mul F.k q) sr.val, by
          have hq : F.lt q w := F.lt_of_mul_add_lt_mul ((F.divModK1_spec x.val).1 ▸ hx)
          exact F.lt_of_lt_of_le (F.mul_add_lt_mul_of_lt hq sr.property) hkw_le_m⟩
      else
        ⟨F.sub x.val w, by
          have hwx : F.model.le w x.val := by
            have hk1x : F.model.le (F.model.mul F.k1 w) x.val := by
              rcases F.le_total (F.model.mul F.k1 w) x.val with h | h
              · exact h
              · by_cases heq : x.val = F.model.mul F.k1 w
                · rw [heq]; exact F.model.le_refl _
                · exfalso; exact hx ⟨h, fun h2 => heq (F.le_antisymm h h2)⟩
            have hwle : F.model.le w (F.model.mul F.k1 w) := by
              rw [F.k1_mul]; exact F.le_add_left _ w
            exact F.model.le_trans hwle hk1x
          have hlt := F.sub_lt_sub_right hwx x.property
          have hMsub : F.sub M w = m := by
            rw [← hw_eq, F.add_comm w m]; exact F.add_sub_cancel_right m w
          rwa [hMsub] at hlt⟩
    invFun := fun y =>
      if hy : F.lt y.val (F.model.mul F.k w) then
        let qr := F.divModK y.val
        let q := qr.1
        let r : {u : F.model.Num // v10Lt F.model u F.k} := ⟨qr.2, (F.divModK_spec y.val).2⟩
        let sr := F.sigma.invFun r
        ⟨F.model.add (F.model.mul F.k1 q) sr.val, by
          have hq : F.lt q w := F.lt_of_mul_add_lt_mul ((F.divModK_spec y.val).1 ▸ hy)
          exact F.lt_of_lt_of_le (F.mul_add_lt_mul_of_lt hq sr.property) hfit⟩
      else
        ⟨F.model.add y.val w, by
          have hlt := F.add_lt_add_right w y.property
          rwa [F.add_comm m w, hw_eq] at hlt⟩
    left_inv := fun x => by
      apply Subtype.ext
      dsimp only
      by_cases hx : F.lt x.val (F.model.mul F.k1 w)
      · simp only [eq_true hx, ↓reduceDIte]
        set qr := F.divModK1 x.val
        set r : {u : F.model.Num // v10Lt F.model u F.k1} := ⟨qr.2, (F.divModK1_spec x.val).2⟩
        set sr := F.sigma.toFun r
        have hq : F.lt qr.1 w := F.lt_of_mul_add_lt_mul ((F.divModK1_spec x.val).1 ▸ hx)
        have hy : F.lt (F.model.add (F.model.mul F.k qr.1) sr.val) (F.model.mul F.k w) :=
          F.mul_add_lt_mul_of_lt hq sr.property
        split_ifs with hcond
        · dsimp only
          have huniq := F.divModK_unique
            ((F.divModK_spec (F.model.add (F.model.mul F.k qr.1) sr.val)).1.symm)
            (F.divModK_spec _).2 sr.property
          have hr_sub : (⟨(F.divModK (F.model.add (F.model.mul F.k qr.1) sr.val)).2,
              (F.divModK_spec _).2⟩ : {u : F.model.Num // v10Lt F.model u F.k}) = sr :=
            Subtype.ext huniq.2
          rw [huniq.1, hr_sub, F.sigma.left_inv r]
          exact (F.divModK1_spec x.val).1.symm
        · exact absurd hy hcond
      · simp only [eq_false hx, ↓reduceDIte]
        have hk1x : F.model.le (F.model.mul F.k1 w) x.val := by
          rcases F.le_total (F.model.mul F.k1 w) x.val with h | h
          · exact h
          · by_cases heq : x.val = F.model.mul F.k1 w
            · rw [heq]; exact F.model.le_refl _
            · exfalso; exact hx ⟨h, fun h2 => heq (F.le_antisymm h h2)⟩
        have hwx : F.model.le w x.val :=
          F.model.le_trans (by rw [F.k1_mul]; exact F.le_add_left _ w) hk1x
        have hnoty : ¬ F.lt (F.sub x.val w) (F.model.mul F.k w) := by
          intro hlt
          have h1 := F.add_lt_add_right w hlt
          rw [F.sub_add_cancel hwx, ← F.k1_mul] at h1
          exact h1.2 hk1x
        simp only [eq_false hnoty, ↓reduceDIte]
        exact F.sub_add_cancel hwx
    right_inv := fun y => by
      apply Subtype.ext
      dsimp only
      by_cases hy : F.lt y.val (F.model.mul F.k w)
      · simp only [eq_true hy, ↓reduceDIte]
        set qr := F.divModK y.val
        set r : {u : F.model.Num // v10Lt F.model u F.k} := ⟨qr.2, (F.divModK_spec y.val).2⟩
        set sr := F.sigma.invFun r
        have hq : F.lt qr.1 w := F.lt_of_mul_add_lt_mul ((F.divModK_spec y.val).1 ▸ hy)
        have hx : F.lt (F.model.add (F.model.mul F.k1 qr.1) sr.val) (F.model.mul F.k1 w) :=
          F.mul_add_lt_mul_of_lt hq sr.property
        split_ifs with hcond
        · dsimp only
          have huniq := F.divModK1_unique
            ((F.divModK1_spec (F.model.add (F.model.mul F.k1 qr.1) sr.val)).1.symm)
            (F.divModK1_spec _).2 sr.property
          have hr_sub : (⟨(F.divModK1 (F.model.add (F.model.mul F.k1 qr.1) sr.val)).2,
              (F.divModK1_spec _).2⟩ : {u : F.model.Num // v10Lt F.model u F.k1}) = sr :=
            Subtype.ext huniq.2
          rw [huniq.1, hr_sub, F.sigma.right_inv r]
          exact (F.divModK_spec y.val).1.symm
        · exact absurd hx hcond
      · simp only [eq_false hy, ↓reduceDIte]
        have hky : F.model.le (F.model.mul F.k w) y.val := by
          rcases F.le_total (F.model.mul F.k w) y.val with h | h
          · exact h
          · by_cases heq : y.val = F.model.mul F.k w
            · rw [heq]; exact F.model.le_refl _
            · exfalso; exact hy ⟨h, fun h2 => heq (F.le_antisymm h h2)⟩
        have hnotx : ¬ F.lt (F.model.add y.val w) (F.model.mul F.k1 w) := by
          intro hlt
          rw [F.k1_mul] at hlt
          exact hlt.2 (F.model.add_le_add hky (F.model.le_refl w))
        simp only [eq_false hnotx, ↓reduceDIte]
        exact F.add_sub_cancel_right y.val w }

/-- Symmetric internal segment-folding bijection `{x < a} ↔ {y < b}` whenever
`(k + 1) * dist a b ≤ maxNum a b`. -/
def internalFoldSegBijection (F : NonstandardFoldModel) (a b : F.model.Num)
    (hfit : F.model.le (F.model.mul F.k1 (F.dist a b)) (F.maxNum a b)) :
    InternalCutBijection F.model a b :=
  letI := F.decLe
  if hab : F.model.le b a then
    F.internalFoldBlockBijection a b hab (by
      have hd : F.dist a b = F.sub a b := by
        dsimp only [dist]
        split_ifs with h1
        · have heq := F.le_antisymm h1 hab; subst heq; rfl
        · rfl
      have hmx : F.maxNum a b = a := by
        dsimp only [maxNum]
        split_ifs with h1
        · exact F.le_antisymm hab h1
        · rfl
      rwa [hd, hmx] at hfit)
  else
    have hba : F.model.le a b := (F.le_total a b).resolve_right hab
    (F.internalFoldBlockBijection b a hba (by
      have hd : F.dist a b = F.sub b a := by dsimp only [dist]; simp [hba]
      have hmx : F.maxNum a b = b := by dsimp only [maxNum]; simp [hba]
      rwa [hd, hmx] at hfit)).symm

/-- Internal indicator `onesPrefix` on `{x : F.model.Num // F.lt x L}`: `true` iff `x < T`. -/
def internalOnesPrefix (F : NonstandardFoldModel) (L T : F.model.Num) :
    {x : F.model.Num // F.lt x L} → Bool :=
  fun x => @decide (F.lt x.val T) (F.decLt x.val T)

/-- **Repaired Non-Vacuous Khaniki Lemma 12 (`internalPiecewiseFoldF`):**
For ANY `F : NonstandardFoldModel` and `T, γ ≤ L` with
`(k + 1) * dist T γ ≤ maxNum T γ` and `(k + 1) * dist T γ ≤ maxNum (L - T) (L - γ)`,
constructs a global `UnivBijection {x : F.model.Num // F.lt x L}` mapping `[0, T)` onto `[0, γ)`
and `[T, L)` onto `[γ, L)`! -/
def internalPiecewiseFoldF (F : NonstandardFoldModel) (L T γ : F.model.Num)
    (hT : F.model.le T L) (hγ : F.model.le γ L)
    (hlo : F.model.le (F.model.mul F.k1 (F.dist T γ)) (F.maxNum T γ))
    (hhi : F.model.le (F.model.mul F.k1 (F.dist T γ)) (F.maxNum (F.sub L T) (F.sub L γ))) :
    UnivBijection {x : F.model.Num // F.lt x L} :=
  letI := F.decLe
  letI := F.decLt
  let eLo := F.internalFoldSegBijection T γ hlo
  let eHi := F.internalFoldSegBijection (F.sub L T) (F.sub L γ) (by rwa [F.dist_sub_eq hT hγ])
  { toFun := fun x =>
      if hx : F.lt x.val T then
        let y := eLo.toFun ⟨x.val, hx⟩
        ⟨y.val, F.lt_of_lt_of_le y.property hγ⟩
      else
        have hTx : F.model.le T x.val := by
          rcases F.le_total T x.val with h | h
          · exact h
          · by_cases heq : x.val = T
            · rw [heq]; exact F.model.le_refl _
            · exfalso; exact hx ⟨h, fun h2 => heq (F.le_antisymm h h2)⟩
        let x' : {u : F.model.Num // v10Lt F.model u (F.sub L T)} :=
          ⟨F.sub x.val T, F.sub_lt_sub_right hTx x.property⟩
        let y' := eHi.toFun x'
        ⟨F.model.add γ y'.val, by
          have hlt := F.add_lt_add_left γ y'.property
          rwa [F.add_comm γ (F.sub L γ), F.sub_add_cancel hγ] at hlt⟩
    invFun := fun y =>
      if hy : F.lt y.val γ then
        let x := eLo.invFun ⟨y.val, hy⟩
        ⟨x.val, F.lt_of_lt_of_le x.property hT⟩
      else
        have hγy : F.model.le γ y.val := by
          rcases F.le_total γ y.val with h | h
          · exact h
          · by_cases heq : y.val = γ
            · rw [heq]; exact F.model.le_refl _
            · exfalso; exact hy ⟨h, fun h2 => heq (F.le_antisymm h h2)⟩
        let y' : {u : F.model.Num // v10Lt F.model u (F.sub L γ)} :=
          ⟨F.sub y.val γ, F.sub_lt_sub_right hγy y.property⟩
        let x' := eHi.invFun y'
        ⟨F.model.add T x'.val, by
          have hlt := F.add_lt_add_left T x'.property
          rwa [F.add_comm T (F.sub L T), F.sub_add_cancel hT] at hlt⟩
    left_inv := fun x => by
      apply Subtype.ext
      dsimp only
      by_cases hx : F.lt x.val T
      · simp only [eq_true hx, ↓reduceDIte]
        have hy : F.lt (eLo.toFun ⟨x.val, hx⟩).val γ := (eLo.toFun ⟨x.val, hx⟩).property
        simp only [eq_true hy, ↓reduceDIte]
        exact congrArg Subtype.val (eLo.left_inv ⟨x.val, hx⟩)
      · simp only [eq_false hx, ↓reduceDIte]
        have hTx : F.model.le T x.val := by
          rcases F.le_total T x.val with h | h
          · exact h
          · by_cases heq : x.val = T
            · rw [heq]; exact F.model.le_refl _
            · exfalso; exact hx ⟨h, fun h2 => heq (F.le_antisymm h h2)⟩
        let x' : {u : F.model.Num // v10Lt F.model u (F.sub L T)} :=
          ⟨F.sub x.val T, F.sub_lt_sub_right hTx x.property⟩
        have hnoty : ¬ F.lt (F.model.add γ (eHi.toFun x').val) γ :=
          fun hlt => hlt.2 (F.le_add_right γ _)
        change (if hy' : F.lt (F.model.add γ (eHi.toFun x').val) γ then
            (⟨(eLo.invFun ⟨_, hy'⟩).val, _⟩ : {u : F.model.Num // F.lt u L})
          else ⟨F.model.add T (eHi.invFun ⟨F.sub (F.model.add γ (eHi.toFun x').val) γ, _⟩).val, _⟩).val = x.val
        simp only [eq_false hnoty, ↓reduceDIte]
        have hsub_eq : (⟨F.sub (F.model.add γ (eHi.toFun x').val) γ,
            F.sub_lt_sub_right (F.le_add_right γ _) (by
              have hlt := F.add_lt_add_left γ (eHi.toFun x').property
              rwa [F.add_comm γ (F.sub L γ), F.sub_add_cancel hγ] at hlt)⟩ :
            {u : F.model.Num // v10Lt F.model u (F.sub L γ)}) = eHi.toFun x' :=
          Subtype.ext (F.add_sub_cancel_left γ (eHi.toFun x').val)
        change F.model.add T (eHi.invFun ⟨F.sub (F.model.add γ (eHi.toFun x').val) γ, _⟩).val = x.val
        rw [hsub_eq, eHi.left_inv x']
        dsimp only [x']
        rw [F.add_comm T (F.sub x.val T), F.sub_add_cancel hTx]
    right_inv := fun y => by
      apply Subtype.ext
      dsimp only
      by_cases hy : F.lt y.val γ
      · simp only [eq_true hy, ↓reduceDIte]
        have hx : F.lt (eLo.invFun ⟨y.val, hy⟩).val T := (eLo.invFun ⟨y.val, hy⟩).property
        simp only [eq_true hx, ↓reduceDIte]
        exact congrArg Subtype.val (eLo.right_inv ⟨y.val, hy⟩)
      · simp only [eq_false hy, ↓reduceDIte]
        have hγy : F.model.le γ y.val := by
          rcases F.le_total γ y.val with h | h
          · exact h
          · by_cases heq : y.val = γ
            · rw [heq]; exact F.model.le_refl _
            · exfalso; exact hy ⟨h, fun h2 => heq (F.le_antisymm h h2)⟩
        let y' : {u : F.model.Num // v10Lt F.model u (F.sub L γ)} :=
          ⟨F.sub y.val γ, F.sub_lt_sub_right hγy y.property⟩
        have hnotx : ¬ F.lt (F.model.add T (eHi.invFun y').val) T :=
          fun hlt => hlt.2 (F.le_add_right T _)
        change (if hx' : F.lt (F.model.add T (eHi.invFun y').val) T then
            (⟨(eLo.toFun ⟨_, hx'⟩).val, _⟩ : {u : F.model.Num // F.lt u L})
          else ⟨F.model.add γ (eHi.toFun ⟨F.sub (F.model.add T (eHi.invFun y').val) T, _⟩).val, _⟩).val = y.val
        simp only [eq_false hnotx, ↓reduceDIte]
        have hsub_eq : (⟨F.sub (F.model.add T (eHi.invFun y').val) T,
            F.sub_lt_sub_right (F.le_add_right T _) (by
              have hlt := F.add_lt_add_left T (eHi.invFun y').property
              rwa [F.add_comm T (F.sub L T), F.sub_add_cancel hT] at hlt)⟩ :
            {u : F.model.Num // v10Lt F.model u (F.sub L T)}) = eHi.invFun y' :=
          Subtype.ext (F.add_sub_cancel_left T (eHi.invFun y').val)
        change F.model.add γ (eHi.toFun ⟨F.sub (F.model.add T (eHi.invFun y').val) T, _⟩).val = y.val
        rw [hsub_eq, eHi.right_inv y']
        dsimp only [y']
        rw [F.add_comm γ (F.sub y.val γ), F.sub_add_cancel hγy] }

/-- **Repaired Internal Lemma 12 Indicator Preservation (`internalPiecewiseFoldF_preserves_onesPrefix`):**
`internalPiecewiseFoldF` maps `internalOnesPrefix L T` identically to `internalOnesPrefix L γ` on
every element `x` of the internal universe `{x : F.model.Num // F.lt x L}`! -/
theorem internalPiecewiseFoldF_preserves_onesPrefix (F : NonstandardFoldModel)
    (L T γ : F.model.Num) (hT : F.model.le T L) (hγ : F.model.le γ L)
    (hlo : F.model.le (F.model.mul F.k1 (F.dist T γ)) (F.maxNum T γ))
    (hhi : F.model.le (F.model.mul F.k1 (F.dist T γ)) (F.maxNum (F.sub L T) (F.sub L γ)))
    (x : {u : F.model.Num // F.lt u L}) :
    F.internalOnesPrefix L γ ((F.internalPiecewiseFoldF L T γ hT hγ hlo hhi).toFun x) =
      F.internalOnesPrefix L T x := by
  let _ := F.decLe
  let _ := F.decLt
  dsimp only [internalPiecewiseFoldF, internalOnesPrefix]
  by_cases hx : F.lt x.val T
  · simp only [eq_true hx, ↓reduceDIte]
    have hlt := ((F.internalFoldSegBijection T γ hlo).toFun ⟨x.val, hx⟩).property
    rw [decide_eq_true hlt]; rfl
  · simp only [eq_false hx, ↓reduceDIte]
    have hnot : ∀ u : F.model.Num, ¬ F.lt (F.model.add γ u) γ :=
      fun u hlt => hlt.2 (F.le_add_right γ u)
    rw [decide_eq_false (hnot _)]; rfl

end NonstandardFoldModel

/-- **Polymorphic `RelStructure` Invariance Bridge & Repaired Non-Vacuous Khaniki Lemma 3 / Lemma 12
(`repaired_khaniki_v10_model_falsifies_tauNW`):**
Over ANY `F : NonstandardFoldModel` (constructively inhabited by `zPolyNonnegFoldModel`!), given any
internal universe `U := {x : F.model.Num // F.lt x L}`, target row bit `b : Fin M → Bool`, toggle
thresholds `T₀, T₁ ≤ L`, internal row weights `γ : Fin M → F.model.Num` (`γ i ≤ L`), sorting
bijections `ω : Fin M → UnivBijection U` pulling row inputs `rowInput i : U → Bool` back to
`internalOnesPrefix L (γ i)`, and any `Σ¹₁ ∩ Π¹₁` relational sentences `(negBody, posBody)` witnessed
on `internalOnesPrefix L T₀` and `internalOnesPrefix L T₁`:
whenever `(k + 1) * |T_{b i} - γ i|` fits inside both `max T_{b i} (γ i)` and
`max (L - T_{b i}) (L - γ i)`, live polymorphic `relFormula_bijection_invariance` constructs a
nonstandard relational witness `w'_i` satisfying `posBody` (when `b i = true`) or `negBody` (when
`b i = false`) on every row `i` — realizing the target `b` inside the internal NW range! -/
theorem repaired_khaniki_v10_model_falsifies_tauNW (F : NonstandardFoldModel)
    {M : Nat} {negSig posSig : List Nat}
    (negBody : RelFormula negSig 0) (posBody : RelFormula posSig 0)
    (L T₀ T₁ : F.model.Num) (hT0 : F.model.le T₀ L) (hT1 : F.model.le T₁ L)
    (w₀ : (r : Fin negSig.length) → (Fin negSig[r] → {x : F.model.Num // F.lt x L}) → Bool)
    (w₁ : (r : Fin posSig.length) → (Fin posSig[r] → {x : F.model.Num // F.lt x L}) → Bool)
    (hw0 : (RelStructure.mk (F.internalOnesPrefix L T₀) w₀).sat negBody Fin.elim0)
    (hw1 : (RelStructure.mk (F.internalOnesPrefix L T₁) w₁).sat posBody Fin.elim0)
    (b : Fin M → Bool)
    (rowInput : Fin M → {x : F.model.Num // F.lt x L} → Bool)
    (γ : Fin M → F.model.Num) (hγ : ∀ i, F.model.le (γ i) L)
    (ω : Fin M → UnivBijection {x : F.model.Num // F.lt x L})
    (hω : ∀ i y, F.internalOnesPrefix L (γ i) ((ω i).invFun y) = rowInput i y)
    (hfit : ∀ i : Fin M,
      let Ti := if b i then T₁ else T₀
      F.model.le (F.model.mul F.k1 (F.dist Ti (γ i))) (F.maxNum Ti (γ i)) ∧
      F.model.le (F.model.mul F.k1 (F.dist Ti (γ i))) (F.maxNum (F.sub L Ti) (F.sub L (γ i)))) :
    ∀ i : Fin M,
      (b i = true → ∃ w', (RelStructure.mk (rowInput i) w').sat posBody Fin.elim0) ∧
      (b i = false → ∃ w', (RelStructure.mk (rowInput i) w').sat negBody Fin.elim0) := by
  intro i
  have pushSat : ∀ {sig : List Nat} (T : F.model.Num) (hT : F.model.le T L)
      (hlo : F.model.le (F.model.mul F.k1 (F.dist T (γ i))) (F.maxNum T (γ i)))
      (hhi : F.model.le (F.model.mul F.k1 (F.dist T (γ i)))
        (F.maxNum (F.sub L T) (F.sub L (γ i))))
      (w : (r : Fin sig.length) → (Fin sig[r] → {x : F.model.Num // F.lt x L}) → Bool)
      (body : RelFormula sig 0),
      (RelStructure.mk (F.internalOnesPrefix L T) w).sat body Fin.elim0 →
      ∃ w', (RelStructure.mk (rowInput i) w').sat body Fin.elim0 := by
    intro sig T hT hlo hhi w body hsat
    let Fi := F.internalPiecewiseFoldF L T (γ i) hT (hγ i) hlo hhi
    let Hi : UnivBijection {x : F.model.Num // F.lt x L} := (ω i).comp Fi
    have hp := (relFormula_bijection_invariance Hi
      (RelStructure.mk (F.internalOnesPrefix L T) w) body Fin.elim0).mp hsat
    have hin_eq : (fun y => F.internalOnesPrefix L T (Hi.invFun y)) = rowInput i := by
      funext y
      have h1 := F.internalPiecewiseFoldF_preserves_onesPrefix L T (γ i) hT (hγ i) hlo hhi
        (Fi.invFun ((ω i).invFun y))
      rw [Fi.right_inv] at h1
      exact h1.symm.trans (hω i y)
    have hfn : (fun j => Hi.toFun (Fin.elim0 j)) = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [hfn] at hp
    exact ⟨_, by simpa only [RelStructure.push, hin_eq] using hp⟩
  constructor
  · intro hbi
    have hfi := hfit i
    simp only [hbi, ↓reduceIte] at hfi
    exact pushSat T₁ hT1 hfi.1 hfi.2 w₁ posBody hw1
  · intro hbi
    have hfi := hfit i
    simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hfi
    exact pushSat T₀ hT0 hfi.1 hfi.2 w₀ negBody hw0

/-! ### Concrete Constructive Nonstandard Folding Witness at `L = 3ω², T = ω², γ = ω² + ω` -/

/-- Algebraic constructive instantiation of `internalPiecewiseFoldF` for ANY `NonstandardFoldModel`
at `L = 3k²`, `T = k²`, and `γ = k² + k`: proves all fitting inequalities algebraically from the
`NonstandardFoldModel` laws and produces an explicit `UnivBijection` mapping `[0, k²)` onto
`[0, k² + k)`. -/
theorem NonstandardFoldModel.concrete_fold_witness (F : NonstandardFoldModel) :
    let k := F.k
    let k2 := F.model.mul k k
    let L := F.model.add k2 (F.model.add k2 k2)
    let T := k2
    let γ := F.model.add k2 k
    ∃ (hT : F.model.le T L) (hγ : F.model.le γ L)
      (hlo : F.model.le (F.model.mul F.k1 (F.dist T γ)) (F.maxNum T γ))
      (hhi : F.model.le (F.model.mul F.k1 (F.dist T γ))
        (F.maxNum (F.sub L T) (F.sub L γ))),
      ∀ x : {u : F.model.Num // F.lt u L},
        F.internalOnesPrefix L γ
          ((F.internalPiecewiseFoldF L T γ hT hγ hlo hhi).toFun x) =
          F.internalOnesPrefix L T x := by
  let _ := F.decLe
  let k := F.k
  let k2 := F.model.mul k k
  let L := F.model.add k2 (F.model.add k2 k2)
  let T := k2
  let γ := F.model.add k2 k
  have hk_le_k2 : F.model.le k k2 := by
    have h := F.model.mul_le_mul F.one_le_k (F.model.le_refl k)
    rwa [F.model.one_mul] at h
  have hT : F.model.le T L := F.le_add_right k2 (F.model.add k2 k2)
  have hγ : F.model.le γ L := by
    have h1 : F.model.le k (F.model.add k2 k2) :=
      F.model.le_trans hk_le_k2 (F.le_add_right k2 k2)
    exact F.model.add_le_add (F.model.le_refl k2) h1
  have hTγ : F.model.le T γ := F.le_add_right k2 k
  have hdist : F.dist T γ = k := by
    dsimp only [NonstandardFoldModel.dist]
    simp only [eq_true hTγ, ↓reduceIte]
    exact F.add_sub_cancel_left k2 k
  have hmaxLo : F.maxNum T γ = γ := by
    dsimp only [NonstandardFoldModel.maxNum]
    simp only [eq_true hTγ, ↓reduceIte]
  have hlo : F.model.le (F.model.mul F.k1 (F.dist T γ)) (F.maxNum T γ) := by
    rw [hdist, hmaxLo, F.k1_mul]
    exact F.model.le_refl γ
  have hLT : F.sub L T = F.model.add k2 k2 := F.add_sub_cancel_left k2 (F.model.add k2 k2)
  have hsub_le_max : F.model.le (F.sub L T) (F.maxNum (F.sub L T) (F.sub L γ)) := by
    dsimp only [NonstandardFoldModel.maxNum]
    split_ifs with h
    · exact h
    · exact F.model.le_refl _
  have hhi : F.model.le (F.model.mul F.k1 (F.dist T γ))
      (F.maxNum (F.sub L T) (F.sub L γ)) := by
    rw [hdist, F.k1_mul]
    have hle2 : F.model.le (F.model.add k2 k) (F.sub L T) := by
      rw [hLT]
      exact F.model.add_le_add (F.model.le_refl k2) hk_le_k2
    exact F.model.le_trans hle2 hsub_le_max
  exact ⟨hT, hγ, hlo, hhi, fun x =>
    F.internalPiecewiseFoldF_preserves_onesPrefix L T γ hT hγ hlo hhi x⟩

/-- Concrete constructive instantiation of `internalPiecewiseFoldF` on `zPolyNonnegFoldModel` at
`L = 3ω²`, `T = ω²`, and `γ = ω² + ω` (where `zPolyNonnegFoldModel.k = ZPolyNonneg.omega`). -/
theorem zPolyNonneg_concrete_fold_witness :
    let F := zPolyNonnegFoldModel
    let ω := F.k
    let ω2 := F.model.mul ω ω
    let L := F.model.add ω2 (F.model.add ω2 ω2)
    let T := ω2
    let γ := F.model.add ω2 ω
    ∃ (hT : F.model.le T L) (hγ : F.model.le γ L)
      (hlo : F.model.le (F.model.mul F.k1 (F.dist T γ)) (F.maxNum T γ))
      (hhi : F.model.le (F.model.mul F.k1 (F.dist T γ))
        (F.maxNum (F.sub L T) (F.sub L γ))),
      ∀ x : {u : F.model.Num // F.lt u L},
        F.internalOnesPrefix L γ
          ((F.internalPiecewiseFoldF L T γ hT hγ hlo hhi).toFun x) =
          F.internalOnesPrefix L T x :=
  zPolyNonnegFoldModel.concrete_fold_witness

/-- **Repaired Krajíček–Khaniki `V¹₀` ↔ `F_d` Bridge (`RepairedKrajicekV10FregeBridge`):**
Replaces the uninhabitable meta-level `FinBijection (Fin (k + 1)) (Fin k)` in
`KrajicekV10FregeBridge` with genuine nonstandard `NonstandardFoldModel` structures (carrying an
`InternalCutBijection` `{x < k + 1} ↔ {y < k}` inside a `TwoSortedV10Model`), while pairing with
Sections 5–7's unconditional propositional `AC⁰`-Frege lower bounds! -/
structure RepairedKrajicekV10FregeBridge where
  -- Constructive nonstandard `V¹₀` cut-folding model carrying `InternalCutBijection (k + 1) k`.
  foldModel : NonstandardFoldModel
  -- Nonstandard parameter `k` lies inside its own polynomial bounded cut `BoundedCut`.
  k_in_cut : BoundedCut foldModel.model foldModel.k (foldModel.model.npow foldModel.k 1)
  -- Soundness anti-collapse: standard `ℕ` (`stdNatV10Model`) admits NO internal cut bijection
  -- `k + 1 ↔ k` for any `k : Nat`.
  std_no_cut_bijection : ∀ k : Nat, IsEmpty (InternalCutBijection stdNatV10Model (k + 1) k)
  -- Unconditional propositional `AC⁰`-Frege pullback from live Section 5–6 (`Parity` Part 1 &
  -- `Majority` Part 2 lower bounds).
  unconditional_parity_lb :
    ∀ d p q c : Nat, 1 ≤ p → p < q → 1 ≤ c →
      let d_row := max paritySigma11Pi11Def.negDef.body.depth
        paritySigma11Pi11Def.posDef.body.depth + 3
      let E' := 16 * 1 * q * 5 ^ (max (d + 2) d_row + 2)
      ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        let M := n ^ c; let L := natRoot q (n ^ p)
        ∀ (A : SparseMatrix M n L) (b : Fin M → Bool), ¬ InNWRange parityFn A b →
        ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M n L)) d
            ⟨[], [tauNWFormula A b parityNegBody parityPosBody]⟩,
          2 ^ (natRoot E' n) ≤ π.symbolSize
  unconditional_majority_lb :
    ∀ d r : Nat, 1 ≤ r →
      let d_row := max majoritySigma11Pi11Def.negDef.body.depth
        majoritySigma11Pi11Def.posDef.body.depth + 3
      let s₀ := r * (8 * 2 * 5 ^ (max (d + 2) d_row + 2) + 12 * 2 + 1)
      ∀ (c s t : Nat), s₀ ≤ s → s ≤ r * t → t ≤ s →
      ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        let M := 2 ^ n; let N := n ^ s; let L := n ^ t
        ∀ (A : SparseMatrix M N L) (b : Fin M → Bool), ¬ InNWRange majorityFn A b →
        ∀ π : AC0FregeDerivation ([] : CNF (tauNWVars [2] [2] M N L)) d
            ⟨[], [tauNWFormula A b majorityNegBody majorityPosBody]⟩,
          2 ^ (c * n) ≤ π.symbolSize

/-- **Constructive Inhabitedness of `RepairedKrajicekV10FregeBridge`:**
Unlike live `KrajicekV10FregeBridge k` (which is `IsEmpty` for every `k : Nat`),
`RepairedKrajicekV10FregeBridge` is constructively inhabited by `zPolyNonnegFoldModel`! -/
def repairedKrajicekV10FregeBridgeWitness : RepairedKrajicekV10FregeBridge where
  foldModel := zPolyNonnegFoldModel
  k_in_cut := boundedCut_npow zPolyNonnegV10Model ZPolyNonneg.omega 1
  std_no_cut_bijection := stdNatV10Model_internalCutBijection_isEmpty
  unconditional_parity_lb := khaniki22_parity_part1_ac0_frege_lb
  unconditional_majority_lb := khaniki22_majority_part2_ac0_frege_lb

/-- Non-emptiness theorem contrasting `RepairedKrajicekV10FregeBridge` against `IsEmpty (KrajicekV10FregeBridge k)`. -/
theorem repairedKrajicekV10FregeBridge_inhabited :
    Nonempty RepairedKrajicekV10FregeBridge :=
  ⟨repairedKrajicekV10FregeBridgeWitness⟩

/-- **Unified M3 Khaniki Nonstandard `V¹₀` Cut-Folding Repair Summary:**
Synthesizes the `IsEmpty` refutations, naive-model refutations, constructive `ℤ[ω]≥0` nonstandard
model & Hilbert-hotel bijection, `stdNatV10Model` anti-collapse, concrete Lemma 12 folding witness,
and inhabited `RepairedKrajicekV10FregeBridge`. -/
theorem m3_khaniki22_nonstandard_v10_repair_summary :
    (∀ k : Nat, IsEmpty (FinBijection (Fin (k + 1)) (Fin k))) ∧
    (∀ k : Nat, IsEmpty (KrajicekV10FregeBridge k)) ∧
    ¬ idempNatPairLe (idempNatPairMul (0, 10) (1, 0)) (idempNatPairMul (1, 0) (1, 0)) ∧
    (∀ k : Nat, IsEmpty (InternalCutBijection stdNatV10Model (k + 1) k)) ∧
    Nonempty (InternalCutBijection zPolyNonnegV10Model ZPolyNonneg.omegaSucc ZPolyNonneg.omega) ∧
    Nonempty RepairedKrajicekV10FregeBridge :=
  ⟨khaniki22_finBijection_succ_isEmpty,
   khaniki22_krajicekV10FregeBridge_isEmpty,
   khaniki22_idempotent_natPair_mul_le_mul_refuted.2.2.2.2,
   stdNatV10Model_internalCutBijection_isEmpty,
   ⟨zPolyNonnegHilbertHotel⟩,
   repairedKrajicekV10FregeBridge_inhabited⟩

end NonstandardFoldAndRepair

end PNP.NonstandardV10CutFoldingRepair
