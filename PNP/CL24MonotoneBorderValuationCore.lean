/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IdealProofSystemAndValiant
import PNP.WeaklySkewAndABPEquivCore
import PNP.MultDisjointCircuitEquivCore

/-!
# Chaugule–Limaye (`CL24`) Core 1: Positive Laurent Cone & Tropical `ε`-Valuation Rescaling

Formalizes the monotone border-complexity foundation of Prasad Chaugule and Nutan Limaye,
*"On the Closures of Monotone Algebraic Classes and Variants of the Determinant"*,
*Algorithmica* 86:2024 (`doi:10.1007/s00453-024-01221-8`), *COCOON 2022* LNCS 13595:442–453
(`doi:10.1007/978-3-031-20624-5_37`), and *ECCC* TR24-021
(`https://eccc.weizmann.ac.il/report/2024/021/`), replacing the flawed top-down marking procedure
(`Algorithms 1–2` / `Lemma 4`) and eliminating external citations (`Raz '08`, `BIMPS '20`) via
exact size-preserving **Tropical `ε`-Valuation Rescaling**:

1. **Non-Negative Subsemiring `NN K` & Positive Laurent Cone `PosLaurent K`:**
   - Constructs `NN K` and `PosLaurent K` as `Subsemiring`s with canonical `ofNN : NN K →+* PosLaurent K`.
   - Proves analytic equivalence (`isPosLaurent_iff_eventually_nonneg`) with `CL24` §2.3's condition
     `∃ β > 0, ∀ ε ∈ (0, β], p(ε) ≥ 0` over every linearly ordered field.
   - Proves zero-cancellation tropical laws `val (p + q) = min (val p) (val q)` and
     `val (p * q) = val p + val q` even when higher-order `ε` coefficients are negative.
2. **Multivariate `polyVal`, `leadPoly`, & `[CL24-E8]` Dichotomy:**
   - Lifts `val` and `leadCoeff` to `MvPolynomial (Fin N) (PosLaurent K)` and proves the
     `[CL24-E8]` `f₀ = 0` vs `f₀ ≠ 0` border limit dichotomy.
3. **Unconditional Border Collapse Across All Four Monotone Classes:**
   - Proves `\overline{mVF} = mVF` (`Lemma 6`), `\overline{mVBP} = mVBP` (`BIMPS '20`),
     `\overline{mVP} = mVP` (`Theorem 1`), and `\overline{mVNP} = mVNP` (`Lemma 5`).
4. **Formal Refutations & Guards (`[CL24-E1]`, `[CL24-E7]`, `[CL24-E8]`):**
   - Refutes `Algorithms 1–2 / Lemma 4` on a 5-layer multiplicatively disjoint circuit
     (`2 x₀ + x₁ ≠ x₀ + x₁`), proves the `[CL24-E7]` `packWitnessLiterals` counterexample and
     realizable-support repair, and witnesses the `[CL24-E8]` `f₀ = 0` guard.
-/

set_option autoImplicit false

namespace PNP.CL24MonotoneBorderValuationCore

open scoped BigOperators
open LaurentPolynomial

/-! ## Section 1: Non-Negative Subsemiring `NN K`, Positive Laurent Cone `PosLaurent K`, & `val` -/

/-- The non-negative subsemiring `{ c : K | 0 ≤ c }` of a linearly ordered commutative ring `K`. -/
def nnSubsemiring (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] : Subsemiring K where
  carrier := { c : K | 0 ≤ c }
  mul_mem' ha hb := mul_nonneg ha hb
  one_mem' := zero_le_one
  add_mem' ha hb := add_nonneg ha hb
  zero_mem' := le_rfl

/-- Type of non-negative scalars in `K` (inherits `CommSemiring` from `nnSubsemiring K`). -/
abbrev NN (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] := nnSubsemiring K

/-- Canonical inclusion `NN K →+* K`. -/
def nnToRing {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] : NN K →+* K :=
  (nnSubsemiring K).subtype

/-- Algebraic characterization of `CL24` §2.3's positive Laurent cone `K_+[ε, ε⁻¹]`:
a Laurent polynomial is either `0` or has strictly positive lowest-order coefficient. -/
def IsPosLaurent {K : Type*} [CommRing K] [LinearOrder K] (p : LaurentPolynomial K) : Prop :=
  p = 0 ∨ ∃ v : ℤ, (∀ e : ℤ, e < v → p.coeff e = 0) ∧ 0 < p.coeff v

/-- Evaluation of a `LaurentPolynomial F` at a field element `ε` via `zpow`. -/
def laurentEval {F : Type*} [Field F] (p : LaurentPolynomial F) (ε : F) : F :=
  ∑ e ∈ p.coeff.support, p.coeff e * ε ^ e

private theorem lcoeff_zero_of_lt_min' {K : Type*} [CommRing K] {p : LaurentPolynomial K}
    (hp : p.coeff.support.Nonempty) {e : ℤ} (he : e < p.coeff.support.min' hp) : p.coeff e = 0 := by
  by_contra hne; exact not_lt_of_ge (Finset.min'_le _ e (Finsupp.mem_support_iff.mpr hne)) he

private theorem isPosLaurent_iff_min' {K : Type*} [CommRing K] [LinearOrder K]
    (p : LaurentPolynomial K) :
    IsPosLaurent p ↔ ∀ (hp : p.coeff.support.Nonempty), 0 < p.coeff (p.coeff.support.min' hp) := by
  constructor
  · rintro (rfl | ⟨v, hlt, hpos⟩) hp
    · simp at hp
    · have hv : v ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (ne_of_gt hpos)
      have hge : v ≤ p.coeff.support.min' hp := by
        by_contra h; exact (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hp)) (hlt _ (lt_of_not_ge h))
      rwa [le_antisymm (Finset.min'_le _ v hv) hge]
  · intro h
    by_cases hp : p.coeff.support.Nonempty
    · exact Or.inr ⟨p.coeff.support.min' hp, fun e he => lcoeff_zero_of_lt_min' hp he, h hp⟩
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hp
      exact Or.inl (AddMonoidAlgebra.ext hp)

private theorem coeff_mul_eq_zero_of_lt {K : Type*} [CommRing K] {p q : LaurentPolynomial K}
    {a b e : ℤ} (hp : ∀ x < a, p.coeff x = 0) (hq : ∀ y < b, q.coeff y = 0) (he : e < a + b) :
    (p * q).coeff e = 0 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun x hx => ?_; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun y hy => ?_
  have hxa : a ≤ x := by by_contra h; exact (Finsupp.mem_support_iff.mp hx) (hp x (lt_of_not_ge h))
  have hyb : b ≤ y := by by_contra h; exact (Finsupp.mem_support_iff.mp hy) (hq y (lt_of_not_ge h))
  have hne : x + y ≠ e := by omega
  simp [hne]

private theorem coeff_mul_add_of_vanish {K : Type*} [CommRing K] {p q : LaurentPolynomial K}
    {a b : ℤ} (hp : ∀ x < a, p.coeff x = 0) (hq : ∀ y < b, q.coeff y = 0) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hkill : ∀ (x : ℤ), x ∈ p.coeff.support → x ≠ a →
      (q.coeff.sum fun y r => if x + y = a + b then p.coeff x * r else 0) = 0 := by
    intro x hx hxne; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun y hy => ?_
    have hxa : a ≤ x := by by_contra h; exact (Finsupp.mem_support_iff.mp hx) (hp x (lt_of_not_ge h))
    have hyb : b ≤ y := by by_contra h; exact (Finsupp.mem_support_iff.mp hy) (hq y (lt_of_not_ge h))
    have hne : x + y ≠ a + b := by omega
    simp [hne]
  by_cases ha : p.coeff a = 0
  · rw [ha, zero_mul]
    exact Finset.sum_eq_zero fun x hx => hkill x hx (fun h => (Finsupp.mem_support_iff.mp hx) (h ▸ ha))
  · rw [Finset.sum_eq_single a (fun x hx hne => hkill x hx hne)
      (fun h => absurd (Finsupp.mem_support_iff.mpr ha) h), Finsupp.sum]
    by_cases hb : q.coeff b = 0
    · rw [hb, mul_zero]; refine Finset.sum_eq_zero fun y hy => ?_
      have hyne : y ≠ b := fun h => (Finsupp.mem_support_iff.mp hy) (h ▸ hb)
      have hne : a + y ≠ a + b := by omega
      simp [hne]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hyne
        have hne : a + y ≠ a + b := by omega
        simp [hne]
      · intro h; exact absurd (Finsupp.mem_support_iff.mpr hb) h

/-- **Analytic Equivalence of `CL24` §2.3 (`isPosLaurent_iff_eventually_nonneg`):**
Over every linearly ordered field `F`, `IsPosLaurent p` holds iff `∃ β > 0, ∀ ε ∈ (0, β], p(ε) ≥ 0`. -/
theorem isPosLaurent_iff_eventually_nonneg {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (p : LaurentPolynomial F) :
    IsPosLaurent p ↔ ∃ β : F, 0 < β ∧ ∀ ε : F, 0 < ε → ε ≤ β → 0 ≤ laurentEval p ε := by
  have hpos : ∀ (q : LaurentPolynomial F) (hq : q.coeff.support.Nonempty),
      0 < q.coeff (q.coeff.support.min' hq) →
      ∃ β : F, 0 < β ∧ ∀ ε : F, 0 < ε → ε ≤ β → 0 < laurentEval q ε := by
    intro q hq hlead
    set v := q.coeff.support.min' hq; set rest := q.coeff.support.erase v
    set M : F := ∑ e ∈ rest, |q.coeff e|
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set β : F := min 1 (q.coeff v / (2 * (M + 1)))
    refine ⟨β, lt_min zero_lt_one (div_pos hlead (by linarith)), fun ε hε hεβ => ?_⟩
    have hε1 : ε ≤ 1 := le_trans hεβ (min_le_left _ _)
    have hε2 : ε ≤ q.coeff v / (2 * (M + 1)) := le_trans hεβ (min_le_right _ _)
    have hsplit : laurentEval q ε = q.coeff v * ε ^ v + ∑ e ∈ rest, q.coeff e * ε ^ e := by
      unfold laurentEval
      rw [← Finset.add_sum_erase q.coeff.support (fun e => q.coeff e * ε ^ e) (Finset.min'_mem _ hq)]
    have hrest : ∑ e ∈ rest, -(q.coeff e * ε ^ e) ≤ ε ^ v * (ε * M) := by
      calc ∑ e ∈ rest, -(q.coeff e * ε ^ e)
          ≤ ∑ e ∈ rest, ε ^ v * (ε * |q.coeff e|) := Finset.sum_le_sum fun e he => by
            have hne : e ≠ v := (Finset.mem_erase.mp he).1
            have hge : v ≤ e := Finset.min'_le _ e (Finset.mem_erase.mp he).2
            have hd : 0 ≤ e - (v + 1) := by omega
            have hep : ε ^ e ≤ ε ^ (v + 1) := by
              rw [show ε ^ e = ε ^ (v + 1) * ε ^ (e - (v + 1)) by
                rw [← zpow_add₀ (ne_of_gt hε)]; congr 1; omega]
              refine mul_le_of_le_one_right (le_of_lt (zpow_pos hε (v + 1))) ?_
              lift e - (v + 1) to ℕ using hd with k hk
              rw [zpow_natCast]; exact pow_le_one₀ (le_of_lt hε) hε1
            have h1 : -(q.coeff e * ε ^ e) ≤ |q.coeff e| * ε ^ e := by
              rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) (le_of_lt (zpow_pos hε e))
            have h2 : |q.coeff e| * ε ^ e ≤ |q.coeff e| * (ε ^ v * ε) := by
              rw [← zpow_add_one₀ (ne_of_gt hε)]; exact mul_le_mul_of_nonneg_left hep (abs_nonneg _)
            linarith
        _ = ε ^ v * (ε * M) := by dsimp [M]; rw [Finset.mul_sum, Finset.mul_sum]
    have hεM : ε * M < q.coeff v := by
      have h1 : ε * (2 * (M + 1)) ≤ q.coeff v := (le_div_iff₀ (by linarith)).mp hε2
      nlinarith
    have hlt : ∑ e ∈ rest, -(q.coeff e * ε ^ e) < q.coeff v * ε ^ v :=
      lt_of_le_of_lt hrest (by rw [mul_comm (q.coeff v)]; exact mul_lt_mul_of_pos_left hεM (zpow_pos hε v))
    have hsn : -(∑ e ∈ rest, q.coeff e * ε ^ e) = ∑ e ∈ rest, -(q.coeff e * ε ^ e) := by
      rw [Finset.sum_neg_distrib]
    rw [hsplit]; linarith
  constructor
  · intro h
    by_cases hp : p.coeff.support.Nonempty
    · obtain ⟨β, hβ, hv⟩ := hpos p hp ((isPosLaurent_iff_min' p).mp h hp)
      exact ⟨β, hβ, fun ε hε hεβ => le_of_lt (hv ε hε hεβ)⟩
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hp
      exact ⟨1, zero_lt_one, fun ε _ _ => by rw [AddMonoidAlgebra.ext hp]; simp [laurentEval]⟩
  · rintro ⟨β, hβ, hnn⟩; rw [isPosLaurent_iff_min']; intro hp
    have hne : p.coeff (p.coeff.support.min' hp) ≠ 0 :=
      Finsupp.mem_support_iff.mp (Finset.min'_mem _ hp)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exfalso
      have hns : (-p).coeff.support = p.coeff.support := by
        rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg]
      have hnp : (-p).coeff.support.Nonempty := hns ▸ hp
      have hmin : (-p).coeff.support.min' hnp = p.coeff.support.min' hp := by congr 1
      have hnl : 0 < (-p).coeff ((-p).coeff.support.min' hnp) := by
        rw [hmin, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; linarith
      obtain ⟨β', hβ', hv'⟩ := hpos (-p) hnp hnl
      have h1 := hnn (min β β') (lt_min hβ hβ') (min_le_left _ _)
      have h2 := hv' (min β β') (lt_min hβ hβ') (min_le_right _ _)
      have h3 : laurentEval (-p) (min β β') = -laurentEval p (min β β') := by
        unfold laurentEval; rw [hns, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by simp [AddMonoidAlgebra.coeff_neg]
      linarith
    · exact hgt

private theorem coeff_one_laurent {K : Type*} [CommRing K] (e : ℤ) :
    (1 : LaurentPolynomial K).coeff e = if e = 0 then 1 else 0 := by
  change (AddMonoidAlgebra.single (0 : ℤ) (1 : K)).coeff e = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : e = 0 <;> simp [h, eq_comm]

/-- Positive Laurent cone `K_+[ε, ε⁻¹]` as a `Subsemiring` of `LaurentPolynomial K`. -/
def posLaurentSubsemiring (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] :
    Subsemiring (LaurentPolynomial K) where
  carrier := { p | IsPosLaurent p }
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr ⟨0, fun e he => by simp [coeff_one_laurent, ne_of_lt he],
    by rw [coeff_one_laurent]; simp⟩
  add_mem' := fun {p q} hp hq => by
    rcases hp with rfl | ⟨vp, hplt, hppos⟩
    · simpa using hq
    · rcases hq with rfl | ⟨vq, hqlt, hqpos⟩
      · rw [add_zero]; exact Or.inr ⟨vp, hplt, hppos⟩
      · right; rcases lt_trichotomy vp vq with hlt | rfl | hgt
        · exact ⟨vp, fun e he => by simp [AddMonoidAlgebra.coeff_add, hplt e he, hqlt e (lt_trans he hlt)],
            by simp [AddMonoidAlgebra.coeff_add, hqlt vp hlt, hppos]⟩
        · exact ⟨vp, fun e he => by simp [AddMonoidAlgebra.coeff_add, hplt e he, hqlt e he],
            by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; linarith⟩
        · exact ⟨vq, fun e he => by simp [AddMonoidAlgebra.coeff_add, hplt e (lt_trans he hgt), hqlt e he],
            by simp [AddMonoidAlgebra.coeff_add, hplt vq hgt, hqpos]⟩
  mul_mem' := fun {p q} hp hq => by
    rcases hp with rfl | ⟨vp, hplt, hppos⟩
    · left; simp
    · rcases hq with rfl | ⟨vq, hqlt, hqpos⟩
      · left; simp
      · exact Or.inr ⟨vp + vq, fun e he => coeff_mul_eq_zero_of_lt hplt hqlt he,
          by rw [coeff_mul_add_of_vanish hplt hqlt]; exact mul_pos hppos hqpos⟩

/-- The positive Laurent cone `K_+[ε, ε⁻¹]` (inherits `CommSemiring` from `posLaurentSubsemiring K`). -/
abbrev PosLaurent (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] :=
  posLaurentSubsemiring K

/-- Embed a non-negative scalar `c ≥ 0` into `PosLaurent K` at `ε^e`. -/
noncomputable def PosLaurent.term {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : ℤ) (c : K) (hc : 0 ≤ c) : PosLaurent K :=
  ⟨AddMonoidAlgebra.single e c, by
    rcases eq_or_lt_of_le hc with rfl | hpos
    · left; simp
    · exact Or.inr ⟨e, fun e' he' => by
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (ne_of_lt he')],
        by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; exact hpos⟩⟩

/-- Canonical `ε^0` embedding `ofNN : NN K →+* PosLaurent K`. -/
noncomputable def ofNN {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] :
    NN K →+* PosLaurent K where
  toFun c := PosLaurent.term 0 c.1 c.2
  map_one' := Subtype.ext rfl
  map_mul' a b := Subtype.ext (by
    change AddMonoidAlgebra.single (0 : ℤ) (a.1 * b.1) =
      AddMonoidAlgebra.single 0 a.1 * AddMonoidAlgebra.single 0 b.1
    rw [AddMonoidAlgebra.single_mul_single, add_zero])
  map_zero' := Subtype.ext (by simp [PosLaurent.term])
  map_add' a b := Subtype.ext (by
    change AddMonoidAlgebra.single (0 : ℤ) (a.1 + b.1) =
      AddMonoidAlgebra.single 0 a.1 + AddMonoidAlgebra.single 0 b.1
    rw [AddMonoidAlgebra.single_add])

section ValuationProps

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Lowest-order `ε`-valuation `val : PosLaurent K → WithTop ℤ` (`⊤` iff `p = 0`). -/
noncomputable def val (p : PosLaurent K) : WithTop ℤ :=
  if h : p.1.coeff.support.Nonempty then (p.1.coeff.support.min' h : WithTop ℤ) else ⊤

/-- Leading (lowest-order `ε`) coefficient `leadCoeff : PosLaurent K → NN K` (`0` iff `p = 0`). -/
noncomputable def leadCoeff (p : PosLaurent K) : NN K :=
  if h : p.1.coeff.support.Nonempty then
    ⟨p.1.coeff (p.1.coeff.support.min' h), le_of_lt ((isPosLaurent_iff_min' p.1).mp p.2 h)⟩
  else 0

/-- `val p = ⊤` if and only if `p = 0`. -/
theorem val_eq_top_iff (p : PosLaurent K) : val p = ⊤ ↔ p = 0 := by
  unfold val; by_cases h : p.1.coeff.support.Nonempty
  · simp only [h, ↓reduceDIte, WithTop.coe_ne_top, false_iff]; intro hp; rw [hp] at h; simp at h
  · simp only [h, ↓reduceDIte, true_iff]
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    exact Subtype.ext (AddMonoidAlgebra.ext h)

/-- `val 0 = ⊤`. -/
@[simp] theorem val_zero : val (0 : PosLaurent K) = ⊤ := (val_eq_top_iff 0).mpr rfl

private theorem val_eq_of_lt_and_pos {p : PosLaurent K} {v : ℤ}
    (hlt : ∀ e : ℤ, e < v → p.1.coeff e = 0) (hpos : 0 < p.1.coeff v) :
    val p = (v : WithTop ℤ) ∧ (leadCoeff p).1 = p.1.coeff v := by
  have hv : v ∈ p.1.coeff.support := Finsupp.mem_support_iff.mpr (ne_of_gt hpos)
  have hne : p.1.coeff.support.Nonempty := ⟨v, hv⟩
  have hmin : p.1.coeff.support.min' hne = v := by
    refine le_antisymm (Finset.min'_le _ v hv) (Finset.le_min' p.1.coeff.support hne v fun e he => ?_)
    by_contra h; exact (Finsupp.mem_support_iff.mp he) (hlt e (lt_of_not_ge h))
  unfold val leadCoeff; simp only [hne, ↓reduceDIte, hmin, and_self]

/-- `val 1 = 0`. -/
@[simp] theorem val_one : val (1 : PosLaurent K) = (0 : ℤ) :=
  (val_eq_of_lt_and_pos (p := (1 : PosLaurent K)) (v := 0)
    (fun e he => by change (1 : LaurentPolynomial K).coeff e = 0; rw [coeff_one_laurent]; simp [ne_of_lt he])
    (by change 0 < (1 : LaurentPolynomial K).coeff 0; rw [coeff_one_laurent]; simp)).1

/-- `leadCoeff 0 = 0`. -/
@[simp] theorem leadCoeff_zero : leadCoeff (0 : PosLaurent K) = 0 := by
  apply Subtype.ext; unfold leadCoeff; simp

/-- `leadCoeff 1 = 1`. -/
@[simp] theorem leadCoeff_one : leadCoeff (1 : PosLaurent K) = 1 := by
  apply Subtype.ext
  have h := (val_eq_of_lt_and_pos (p := (1 : PosLaurent K)) (v := 0)
    (fun e he => by change (1 : LaurentPolynomial K).coeff e = 0; rw [coeff_one_laurent]; simp [ne_of_lt he])
    (by change 0 < (1 : LaurentPolynomial K).coeff 0; rw [coeff_one_laurent]; simp)).2
  rw [h]; change (1 : LaurentPolynomial K).coeff 0 = 1; rw [coeff_one_laurent]; simp

/-- Every nonzero `p : PosLaurent K` has strictly positive leading coefficient. -/
theorem leadCoeff_pos {p : PosLaurent K} (hp : p ≠ 0) : 0 < (leadCoeff p).1 := by
  have hne : p.1.coeff.support.Nonempty := by
    by_contra h; exact hp ((val_eq_top_iff p).mp (by unfold val; simp [h]))
  unfold leadCoeff; simp only [hne, ↓reduceDIte]; exact (isPosLaurent_iff_min' p.1).mp p.2 hne

/-- Exact coefficient vanishing below `val p`. -/
theorem coeff_eq_zero_of_lt_val (p : PosLaurent K) {e : ℤ} (he : (e : WithTop ℤ) < val p) :
    p.1.coeff e = 0 := by
  unfold val at he; by_cases h : p.1.coeff.support.Nonempty
  · simp only [h, ↓reduceDIte] at he; exact lcoeff_zero_of_lt_min' h (WithTop.coe_lt_coe.mp he)
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h; rw [AddMonoidAlgebra.ext h]; simp

/-- Exact characterization of `leadCoeff p` when `val p = v`. -/
theorem coeff_eq_leadCoeff_of_val_eq {p : PosLaurent K} {v : ℤ} (hv : val p = (v : WithTop ℤ)) :
    p.1.coeff v = (leadCoeff p).1 := by
  unfold val at hv; by_cases h : p.1.coeff.support.Nonempty
  · simp only [h, ↓reduceDIte] at hv; unfold leadCoeff; simp only [h, ↓reduceDIte, WithTop.coe_eq_coe.mp hv]
  · simp [h] at hv

/-- **Tropical Addition Valuation Law (Zero Cancellation):** `val (p + q) = min (val p) (val q)`. -/
theorem val_add (p q : PosLaurent K) : val (p + q) = min (val p) (val q) := by
  by_cases hp : p = 0
  · subst hp; simp
  · by_cases hq : q = 0
    · subst hq; simp
    · obtain ⟨vp, hvp⟩ := WithTop.ne_top_iff_exists.mp (mt (val_eq_top_iff p).mp hp)
      obtain ⟨vq, hvq⟩ := WithTop.ne_top_iff_exists.mp (mt (val_eq_top_iff q).mp hq)
      have hp_pos : 0 < p.1.coeff vp := (coeff_eq_leadCoeff_of_val_eq hvp.symm) ▸ leadCoeff_pos hp
      have hq_pos : 0 < q.1.coeff vq := (coeff_eq_leadCoeff_of_val_eq hvq.symm) ▸ leadCoeff_pos hq
      have hplt : ∀ e < vp, p.1.coeff e = 0 := fun e he =>
        coeff_eq_zero_of_lt_val p (hvp ▸ WithTop.coe_lt_coe.mpr he)
      have hqlt : ∀ e < vq, q.1.coeff e = 0 := fun e he =>
        coeff_eq_zero_of_lt_val q (hvq ▸ WithTop.coe_lt_coe.mpr he)
      rw [← hvp, ← hvq]
      rcases lt_trichotomy vp vq with hlt | rfl | hgt
      · rw [(val_eq_of_lt_and_pos (p := p + q) (v := vp)
          (fun e he => by simp [AddMonoidAlgebra.coeff_add, hplt e he, hqlt e (lt_trans he hlt)])
          (by simp [AddMonoidAlgebra.coeff_add, hqlt vp hlt, hp_pos])).1,
          min_eq_left (WithTop.coe_le_coe.mpr (le_of_lt hlt))]
      · rw [(val_eq_of_lt_and_pos (p := p + q) (v := vp)
          (fun e he => by simp [AddMonoidAlgebra.coeff_add, hplt e he, hqlt e he])
          (by change 0 < (p.1 + q.1).coeff vp; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; linarith)).1,
          min_self]
      · rw [(val_eq_of_lt_and_pos (p := p + q) (v := vq)
          (fun e he => by simp [AddMonoidAlgebra.coeff_add, hplt e (lt_trans he hgt), hqlt e he])
          (by simp [AddMonoidAlgebra.coeff_add, hplt vq hgt, hq_pos])).1,
          min_eq_right (WithTop.coe_le_coe.mpr (le_of_lt hgt))]

/-- **Tropical Multiplication Valuation Law:** `val (p * q) = val p + val q` and
`leadCoeff (p * q) = leadCoeff p * leadCoeff q`. -/
theorem val_mul_and_leadCoeff (p q : PosLaurent K) :
    val (p * q) = val p + val q ∧ leadCoeff (p * q) = leadCoeff p * leadCoeff q := by
  by_cases hp : p = 0
  · subst hp; simp
  · by_cases hq : q = 0
    · subst hq; simp
    · obtain ⟨vp, hvp⟩ := WithTop.ne_top_iff_exists.mp (mt (val_eq_top_iff p).mp hp)
      obtain ⟨vq, hvq⟩ := WithTop.ne_top_iff_exists.mp (mt (val_eq_top_iff q).mp hq)
      have hp_eq := coeff_eq_leadCoeff_of_val_eq hvp.symm
      have hq_eq := coeff_eq_leadCoeff_of_val_eq hvq.symm
      have hplt : ∀ e < vp, p.1.coeff e = 0 := fun e he =>
        coeff_eq_zero_of_lt_val p (hvp ▸ WithTop.coe_lt_coe.mpr he)
      have hqlt : ∀ e < vq, q.1.coeff e = 0 := fun e he =>
        coeff_eq_zero_of_lt_val q (hvq ▸ WithTop.coe_lt_coe.mpr he)
      have hres := val_eq_of_lt_and_pos (p := p * q) (v := vp + vq)
        (fun e he => coeff_mul_eq_zero_of_lt hplt hqlt he)
        (by change 0 < (p.1 * q.1).coeff (vp + vq)
            rw [coeff_mul_add_of_vanish hplt hqlt, hp_eq, hq_eq]
            exact mul_pos (leadCoeff_pos hp) (leadCoeff_pos hq))
      refine ⟨by rw [← hvp, ← hvq, hres.1]; rfl, Subtype.ext ?_⟩
      change (leadCoeff (p * q)).1 = (leadCoeff p).1 * (leadCoeff q).1
      rw [hres.2]; change (p.1 * q.1).coeff (vp + vq) = _
      rw [coeff_mul_add_of_vanish hplt hqlt, hp_eq, hq_eq]

/-- `val (p * q) = val p + val q`. -/
theorem val_mul (p q : PosLaurent K) : val (p * q) = val p + val q :=
  (val_mul_and_leadCoeff p q).1

/-! ## Section 2: Multivariate `polyVal`, `leadPoly`, & Border Approximation -/

/-- Minimum `ε`-valuation across all nonzero monomials of `P : MvPolynomial (Fin N) (PosLaurent K)`. -/
noncomputable def polyVal {N : Nat} (P : MvPolynomial (Fin N) (PosLaurent K)) : WithTop ℤ :=
  P.support.inf (fun m => val (P.coeff m))

/-- `polyVal 0 = ⊤`. -/
@[simp] theorem polyVal_zero {N : Nat} : polyVal (0 : MvPolynomial (Fin N) (PosLaurent K)) = ⊤ := by
  simp [polyVal]

/-- `polyVal P = ⊤` if and only if `P = 0`. -/
theorem polyVal_eq_top_iff {N : Nat} (P : MvPolynomial (Fin N) (PosLaurent K)) :
    polyVal P = ⊤ ↔ P = 0 := by
  unfold polyVal; rw [Finset.inf_eq_top_iff]
  constructor
  · intro h; apply MvPolynomial.ext; intro m
    by_cases hm : m ∈ P.support
    · exact absurd ((val_eq_top_iff _).mp (h m hm)) (MvPolynomial.mem_support_iff.mp hm)
    · simpa [MvPolynomial.mem_support_iff] using hm
  · rintro rfl m hm; simp at hm

/-- For every monomial `m`, `polyVal P ≤ val (P.coeff m)`. -/
theorem polyVal_le_coeff {N : Nat} (P : MvPolynomial (Fin N) (PosLaurent K)) (m : Fin N →₀ ℕ) :
    polyVal P ≤ val (P.coeff m) := by
  by_cases hm : m ∈ P.support
  · exact Finset.inf_le hm
  · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    rw [h0, val_zero]; exact le_top

/-- Existence of a monomial attaining `polyVal P` whenever `P ≠ 0`. -/
theorem exists_coeff_val_eq_polyVal {N : Nat} {P : MvPolynomial (Fin N) (PosLaurent K)}
    (hP : P ≠ 0) : ∃ m ∈ P.support, val (P.coeff m) = polyVal P := by
  have hne : P.support.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hP; apply MvPolynomial.ext; intro m; have : m ∉ P.support := by simp [h]
    simpa [MvPolynomial.mem_support_iff] using this
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image P.support (fun m => val (P.coeff m)) hne
  exact ⟨m, hm, le_antisymm (Finset.le_inf fun m' hm' => hmin m' hm') (Finset.inf_le hm)⟩

/-- `polyVal (C c) = val c`. -/
@[simp] theorem polyVal_C {N : Nat} (c : PosLaurent K) :
    polyVal (MvPolynomial.C c : MvPolynomial (Fin N) (PosLaurent K)) = val c := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine le_antisymm (by simpa using polyVal_le_coeff (MvPolynomial.C c : MvPolynomial (Fin N) _) 0)
      (Finset.le_inf fun m hm => ?_)
    have hm0 : m = 0 := by
      by_contra hne; exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C]; simp [Ne.symm hne])
    subst hm0; simp

/-- `polyVal (X i) = 0`. -/
@[simp] theorem polyVal_X {N : Nat} (i : Fin N) :
    polyVal (MvPolynomial.X i : MvPolynomial (Fin N) (PosLaurent K)) = (0 : ℤ) := by
  have hle0 : polyVal (MvPolynomial.X i : MvPolynomial (Fin N) (PosLaurent K)) ≤ (0 : ℤ) := by
    have h := polyVal_le_coeff (MvPolynomial.X i : MvPolynomial (Fin N) (PosLaurent K)) (Finsupp.single i 1)
    simpa [MvPolynomial.coeff_X] using h
  refine le_antisymm hle0 (Finset.le_inf fun m hm => ?_)
  have hmeq : m = Finsupp.single i 1 := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_X]; simp [Ne.symm hne])
  subst hmeq; simp [MvPolynomial.coeff_X]

/-- **Multivariate Tropical Addition Law:** `polyVal (P + Q) = min (polyVal P) (polyVal Q)`. -/
theorem polyVal_add {N : Nat} (P Q : MvPolynomial (Fin N) (PosLaurent K)) :
    polyVal (P + Q) = min (polyVal P) (polyVal Q) := by
  refine le_antisymm (le_min ?_ ?_) (Finset.le_inf fun m _ => ?_)
  · by_cases hP : P = 0
    · subst hP; simp
    · obtain ⟨m, _, hm⟩ := exists_coeff_val_eq_polyVal hP
      calc polyVal (P + Q) ≤ val ((P + Q).coeff m) := polyVal_le_coeff _ m
        _ = min (val (P.coeff m)) (val (Q.coeff m)) := by simp [val_add]
        _ ≤ polyVal P := hm ▸ min_le_left _ _
  · by_cases hQ : Q = 0
    · subst hQ; simp
    · obtain ⟨m, _, hm⟩ := exists_coeff_val_eq_polyVal hQ
      calc polyVal (P + Q) ≤ val ((P + Q).coeff m) := polyVal_le_coeff _ m
        _ = min (val (P.coeff m)) (val (Q.coeff m)) := by simp [val_add]
        _ ≤ polyVal Q := hm ▸ min_le_right _ _
  · rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp, val_add]
    exact min_le_min (polyVal_le_coeff P m) (polyVal_le_coeff Q m)

/-- **Multivariate Tropical Multiplication Law:** `polyVal (P * Q) = polyVal P + polyVal Q`. -/
theorem polyVal_mul {N : Nat} (P Q : MvPolynomial (Fin N) (PosLaurent K)) :
    polyVal (P * Q) = polyVal P + polyVal Q := by
  by_cases hP : P = 0
  · subst hP; simp
  · by_cases hQ : Q = 0
    · subst hQ; simp
    · obtain ⟨vp, hvp⟩ := WithTop.ne_top_iff_exists.mp (mt (polyVal_eq_top_iff P).mp hP)
      obtain ⟨vq, hvq⟩ := WithTop.ne_top_iff_exists.mp (mt (polyVal_eq_top_iff Q).mp hQ)
      obtain ⟨mp, _, hmp⟩ := exists_coeff_val_eq_polyVal hP
      obtain ⟨mq, _, hmq⟩ := exists_coeff_val_eq_polyVal hQ
      have hpair : val ((P * Q).coeff (mp + mq)) ≤ (vp + vq : WithTop ℤ) := by
        have hmem : (mp, mq) ∈ Finset.antidiagonal (mp + mq) := Finset.mem_antidiagonal.mpr rfl
        rw [MvPolynomial.coeff_mul,
          ← Finset.add_sum_erase (Finset.antidiagonal (mp + mq)) (fun x => P.coeff x.1 * Q.coeff x.2) hmem,
          val_add, val_mul, hmp, hmq, ← hvp, ← hvq]
        exact min_le_left _ _
      rw [← hvp, ← hvq]
      refine le_antisymm (le_trans (polyVal_le_coeff _ (mp + mq)) hpair) (Finset.le_inf fun m _ => ?_)
      rw [MvPolynomial.coeff_mul]
      have hsum : ∀ (s : Finset ((Fin N →₀ ℕ) × (Fin N →₀ ℕ))),
          (vp + vq : WithTop ℤ) ≤ val (∑ ab ∈ s, P.coeff ab.1 * Q.coeff ab.2) := by
        intro s; induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, val_add, val_mul]
            exact le_min (add_le_add (hvp.symm ▸ polyVal_le_coeff P a.1)
              (hvq.symm ▸ polyVal_le_coeff Q a.2)) ih
      exact hsum _

/-- Extract the coefficient of `ε^v` from every monomial of `P` into `MvPolynomial (Fin N) K`. -/
noncomputable def sliceAt {N : Nat} (v : ℤ) (P : MvPolynomial (Fin N) (PosLaurent K)) :
    MvPolynomial (Fin N) K :=
  ∑ m ∈ P.support, MvPolynomial.monomial m ((P.coeff m).1.coeff v)

/-- Monomial coefficient lookup for `sliceAt`. -/
@[simp] theorem coeff_sliceAt {N : Nat} (v : ℤ) (P : MvPolynomial (Fin N) (PosLaurent K))
    (m : Fin N →₀ ℕ) : (sliceAt v P).coeff m = (P.coeff m).1.coeff v := by
  unfold sliceAt; rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun m' _ hne => by simp [MvPolynomial.coeff_monomial, hne])
      (fun h => absurd hm h)]; simp
  · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    rw [h0]; change _ = (0 : LaurentPolynomial K).coeff v; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    have hne : m' ≠ m := fun h => hm (h ▸ hm')
    rw [MvPolynomial.coeff_monomial]; simp [hne]

private theorem sliceAt_add {N : Nat} (v : ℤ) (P Q : MvPolynomial (Fin N) (PosLaurent K)) :
    sliceAt v (P + Q) = sliceAt v P + sliceAt v Q := by
  ext m; simp [coeff_sliceAt, AddMonoidAlgebra.coeff_add]

private theorem sliceAt_eq_zero_of_lt {N : Nat} {v : ℤ} {P : MvPolynomial (Fin N) (PosLaurent K)}
    (h : (v : WithTop ℤ) < polyVal P) : sliceAt v P = 0 := by
  ext m; simp only [coeff_sliceAt, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact coeff_eq_zero_of_lt_val (P.coeff m) (lt_of_lt_of_le h (polyVal_le_coeff P m))

private theorem sliceAt_mul_of_ge {N : Nat} {a b : ℤ} {P Q : MvPolynomial (Fin N) (PosLaurent K)}
    (hP : (a : WithTop ℤ) ≤ polyVal P) (hQ : (b : WithTop ℤ) ≤ polyVal Q) :
    sliceAt (a + b) (P * Q) = sliceAt a P * sliceAt b Q := by
  ext m; rw [coeff_sliceAt, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hsc : ∀ (s : Finset ((Fin N →₀ ℕ) × (Fin N →₀ ℕ)))
      (f : (Fin N →₀ ℕ) × (Fin N →₀ ℕ) → PosLaurent K),
      (∑ x ∈ s, f x).1.coeff (a + b) = ∑ x ∈ s, (f x).1.coeff (a + b) := by
    intro s f; induction s using Finset.induction with
    | empty => change (0 : LaurentPolynomial K).coeff _ = 0; simp
    | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        change ((f x).1 + (∑ y ∈ s, f y).1).coeff (a + b) = _
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [hsc]; refine Finset.sum_congr rfl fun ab _ => ?_
  rw [coeff_sliceAt, coeff_sliceAt]
  exact coeff_mul_add_of_vanish
    (fun e he => coeff_eq_zero_of_lt_val _ (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr he)
      (le_trans hP (polyVal_le_coeff P ab.1))))
    (fun e he => coeff_eq_zero_of_lt_val _ (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr he)
      (le_trans hQ (polyVal_le_coeff Q ab.2))))

/-- **Rescaled Leading Polynomial `leadPoly`:** `0` if `P = 0`, else `sliceAt v P` where `polyVal P = v`. -/
noncomputable def leadPoly {N : Nat} (P : MvPolynomial (Fin N) (PosLaurent K)) :
    MvPolynomial (Fin N) K :=
  match polyVal P with | ⊤ => 0 | (v : ℤ) => sliceAt v P

/-- `leadPoly 0 = 0`. -/
@[simp] theorem leadPoly_zero {N : Nat} :
    leadPoly (0 : MvPolynomial (Fin N) (PosLaurent K)) = 0 := by simp [leadPoly]

/-- `leadPoly (C c) = C (leadCoeff c).1`. -/
@[simp] theorem leadPoly_C {N : Nat} (c : PosLaurent K) :
    leadPoly (MvPolynomial.C c : MvPolynomial (Fin N) (PosLaurent K)) =
      MvPolynomial.C (leadCoeff c).1 := by
  by_cases hc : c = 0
  · subst hc; simp
  · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (mt (val_eq_top_iff c).mp hc)
    unfold leadPoly; rw [polyVal_C, ← hv]; ext m
    rw [coeff_sliceAt, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs
    · exact coeff_eq_leadCoeff_of_val_eq hv.symm
    · change (0 : LaurentPolynomial K).coeff v = 0; simp

/-- `leadPoly (X i) = X i`. -/
@[simp] theorem leadPoly_X {N : Nat} (i : Fin N) :
    leadPoly (MvPolynomial.X i : MvPolynomial (Fin N) (PosLaurent K)) = MvPolynomial.X i := by
  unfold leadPoly; rw [polyVal_X]; ext m
  rw [coeff_sliceAt, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  split_ifs
  · exact (coeff_eq_leadCoeff_of_val_eq (val_one (K := K))).trans (congrArg Subtype.val leadCoeff_one)
  · change (0 : LaurentPolynomial K).coeff 0 = 0; simp

/-- **Tropical Leading Polynomial Addition (`<` case).** -/
theorem leadPoly_add_lt {N : Nat} {P Q : MvPolynomial (Fin N) (PosLaurent K)}
    (h : polyVal P < polyVal Q) : leadPoly (P + Q) = leadPoly P := by
  have hP : P ≠ 0 := fun h0 => by subst h0; simp at h
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (mt (polyVal_eq_top_iff P).mp hP)
  have hm : polyVal (P + Q) = (v : WithTop ℤ) := by rw [polyVal_add, min_eq_left (le_of_lt h), ← hv]
  unfold leadPoly; rw [hm, ← hv]; dsimp only
  rw [sliceAt_add, sliceAt_eq_zero_of_lt (P := Q) (hv.trans_lt h), add_zero]

/-- **Tropical Leading Polynomial Addition (`>` case).** -/
theorem leadPoly_add_gt {N : Nat} {P Q : MvPolynomial (Fin N) (PosLaurent K)}
    (h : polyVal Q < polyVal P) : leadPoly (P + Q) = leadPoly Q := by
  rw [add_comm]; exact leadPoly_add_lt h

/-- **Tropical Leading Polynomial Addition (`=` case).** -/
theorem leadPoly_add_eq {N : Nat} {P Q : MvPolynomial (Fin N) (PosLaurent K)}
    (h : polyVal P = polyVal Q) : leadPoly (P + Q) = leadPoly P + leadPoly Q := by
  by_cases hP : P = 0
  · subst hP; have hQ : Q = 0 := (polyVal_eq_top_iff Q).mp (by rw [← h, polyVal_zero]); subst hQ; simp
  · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (mt (polyVal_eq_top_iff P).mp hP)
    have hQ : polyVal Q = (v : WithTop ℤ) := h.symm.trans hv.symm
    have hm : polyVal (P + Q) = (v : WithTop ℤ) := by rw [polyVal_add, h, min_self, hQ]
    unfold leadPoly; rw [hm, ← hv, hQ]; dsimp only; rw [sliceAt_add]

/-- **Tropical Leading Polynomial Multiplication:** `leadPoly (P * Q) = leadPoly P * leadPoly Q`. -/
theorem leadPoly_mul {N : Nat} (P Q : MvPolynomial (Fin N) (PosLaurent K)) :
    leadPoly (P * Q) = leadPoly P * leadPoly Q := by
  by_cases hP : P = 0
  · subst hP; simp
  · by_cases hQ : Q = 0
    · subst hQ; simp
    · obtain ⟨vp, hvp⟩ := WithTop.ne_top_iff_exists.mp (mt (polyVal_eq_top_iff P).mp hP)
      obtain ⟨vq, hvq⟩ := WithTop.ne_top_iff_exists.mp (mt (polyVal_eq_top_iff Q).mp hQ)
      have hmv : polyVal (P * Q) = ((vp + vq : ℤ) : WithTop ℤ) := by rw [polyVal_mul, ← hvp, ← hvq]; rfl
      unfold leadPoly; rw [hmv, ← hvp, ← hvq]; exact sliceAt_mul_of_ge (le_of_eq hvp) (le_of_eq hvq)

/-- **Monotone Border Approximation (`IsBorderApprox P f₀`):**
`P ∈ K_+[ε, ε⁻¹][X]` has no negative `ε` powers (`0 ≤ polyVal P`) and `sliceAt 0 P = f₀`. -/
def IsBorderApprox {N : Nat} (P : MvPolynomial (Fin N) (PosLaurent K))
    (f₀ : MvPolynomial (Fin N) K) : Prop :=
  (0 : WithTop ℤ) ≤ polyVal P ∧ sliceAt 0 P = f₀

/-- Universal lifting theorem: mapping any non-negative polynomial `P` via `ofNN` yields an exact
border approximation of `P.map nnToRing`. -/
theorem isBorderApprox_map_ofNN {N : Nat} (P : MvPolynomial (Fin N) (NN K)) :
    IsBorderApprox (MvPolynomial.map ofNN P) (MvPolynomial.map nnToRing P) := by
  refine ⟨Finset.le_inf fun m _ => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]
    by_cases h0 : (P.coeff m).1 = 0
    · have : ofNN (P.coeff m) = 0 := Subtype.ext (by simp [ofNN, PosLaurent.term, h0])
      rw [this, val_zero]; exact le_top
    · have hve := (val_eq_of_lt_and_pos (p := ofNN (P.coeff m)) (v := 0)
        (fun e he => by
          change (AddMonoidAlgebra.single (0 : ℤ) (P.coeff m).1).coeff e = 0
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (ne_of_lt he)])
        (by
          change 0 < (AddMonoidAlgebra.single (0 : ℤ) (P.coeff m).1).coeff 0
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          exact lt_of_le_of_ne (P.coeff m).2 (Ne.symm h0))).1
      rw [hve]; exact le_rfl
  · ext m; rw [coeff_sliceAt, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    change (AddMonoidAlgebra.single (0 : ℤ) (P.coeff m).1).coeff 0 = (P.coeff m).1
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- **`[CL24-E8]` Border Limit Dichotomy:**
`f₀ ≠ 0 → polyVal P = 0 ∧ leadPoly P = f₀`, while `f₀ = 0 → 0 < polyVal P`. -/
theorem borderApprox_dichotomy {N : Nat} {P : MvPolynomial (Fin N) (PosLaurent K)}
    {f₀ : MvPolynomial (Fin N) K} (h : IsBorderApprox P f₀) :
    (f₀ ≠ 0 → polyVal P = (0 : ℤ) ∧ leadPoly P = f₀) ∧
    (f₀ = 0 → (0 : WithTop ℤ) < polyVal P) := by
  constructor
  · intro hf0
    rcases eq_or_lt_of_le h.1 with heq | hlt
    · exact ⟨heq.symm, by unfold leadPoly; rw [← heq]; exact h.2⟩
    · exact absurd (h.2.symm.trans (sliceAt_eq_zero_of_lt hlt)) hf0
  · intro hf0
    rcases eq_or_lt_of_le h.1 with heq | hlt
    · exfalso
      have hP : P ≠ 0 := fun h0 => by rw [h0, polyVal_zero] at heq; exact WithTop.coe_ne_top heq
      obtain ⟨m, hm, hvm⟩ := exists_coeff_val_eq_polyVal hP
      have hpos : 0 < (P.coeff m).1.coeff 0 :=
        (coeff_eq_leadCoeff_of_val_eq (hvm.trans heq.symm)) ▸ leadCoeff_pos (MvPolynomial.mem_support_iff.mp hm)
      have hz : (P.coeff m).1.coeff 0 = 0 := by
        simpa [coeff_sliceAt] using congrArg (fun q : MvPolynomial (Fin N) K => q.coeff m) (h.2.trans hf0)
      linarith
    · exact hlt

/-! ## Section 3: `K`-Weighted Monotone Models & Unconditional Border Collapse -/

/-- Formal `K`-polynomial family with variable count and `MvPolynomial` entries. -/
structure KPolyFamily (K : Type*) [CommRing K] where
  numVars : Nat → Nat
  poly : (n : Nat) → MvPolynomial (Fin (numVars n)) K

/-- Monotone algebraic formula tree over `N` variables with constants in semiring `S`. -/
inductive KMonoFormula (S : Type*) (N : Nat) where
  | const (c : S) | var (i : Fin N) | add (a b : KMonoFormula S N) | mul (a b : KMonoFormula S N)

/-- Node count of `KMonoFormula S N`. -/
def KMonoFormula.size {S : Type*} {N : Nat} : KMonoFormula S N → Nat
  | .const _ => 1 | .var _ => 1 | .add a b => 1 + a.size + b.size | .mul a b => 1 + a.size + b.size

/-- Formal `MvPolynomial (Fin N) S` computed by `KMonoFormula S N`. -/
noncomputable def KMonoFormula.toMvPoly {S : Type*} [CommSemiring S] {N : Nat} :
    KMonoFormula S N → MvPolynomial (Fin N) S
  | .const c => MvPolynomial.C c | .var i => MvPolynomial.X i
  | .add a b => a.toMvPoly + b.toMvPoly | .mul a b => a.toMvPoly * b.toMvPoly

/-- Functorial map on constants of a `KMonoFormula`. -/
def KMonoFormula.mapConst {S T : Type*} {N : Nat} (f : S → T) : KMonoFormula S N → KMonoFormula T N
  | .const c => .const (f c) | .var i => .var i
  | .add a b => .add (a.mapConst f) (b.mapConst f) | .mul a b => .mul (a.mapConst f) (b.mapConst f)

private theorem KMonoFormula.mapConst_spec {S T : Type*} [CommSemiring S] [CommSemiring T] {N : Nat}
    (f : S →+* T) : ∀ Φ : KMonoFormula S N,
      (Φ.mapConst f).size = Φ.size ∧ (Φ.mapConst f).toMvPoly = MvPolynomial.map f Φ.toMvPoly
  | .const _ => ⟨rfl, by simp [mapConst, toMvPoly]⟩
  | .var _ => ⟨rfl, by simp [mapConst, toMvPoly]⟩
  | .add a b => by
      have ha := mapConst_spec f a; have hb := mapConst_spec f b
      exact ⟨by dsimp [mapConst, size]; omega, by simp [mapConst, toMvPoly, ha.2, hb.2]⟩
  | .mul a b => by
      have ha := mapConst_spec f a; have hb := mapConst_spec f b
      exact ⟨by dsimp [mapConst, size]; omega, by simp [mapConst, toMvPoly, ha.2, hb.2]⟩

/-- Edge label in a monotone ABP (`c` or `c * x_i`). -/
inductive KMonoABPLabel (S : Type*) (N : Nat) where
  | const (c : S) | scaleVar (c : S) (i : Fin N)

/-- Formal `MvPolynomial` denoted by `KMonoABPLabel S N`. -/
noncomputable def KMonoABPLabel.toMvPoly {S : Type*} [CommSemiring S] {N : Nat} :
    KMonoABPLabel S N → MvPolynomial (Fin N) S
  | .const c => MvPolynomial.C c | .scaleVar c i => MvPolynomial.C c * MvPolynomial.X i

/-- Map constants of a `KMonoABPLabel`. -/
def KMonoABPLabel.mapConst {S T : Type*} {N : Nat} (f : S → T) : KMonoABPLabel S N → KMonoABPLabel T N
  | .const c => .const (f c) | .scaleVar c i => .scaleVar (f c) i

/-- Directed topological edge in `KMonoABP S N`. -/
structure KMonoABPEdge (S : Type*) (N : Nat) where
  u : Nat
  v : Nat
  label : KMonoABPLabel S N

/-- Topological DAG-ordered monotone ABP over `S` from source `0` to sink `numVerts - 1`. -/
structure KMonoABP (S : Type*) (N : Nat) where
  numVerts : Nat
  hV : 2 ≤ numVerts
  edges : List (KMonoABPEdge S N)
  wf : ∀ e ∈ edges, e.u < e.v ∧ e.v < numVerts

/-- Total vertex + edge size of `KMonoABP S N`. -/
def KMonoABP.size {S : Type*} {N : Nat} (A : KMonoABP S N) : Nat := A.numVerts + A.edges.length

/-- Evaluate the formal `MvPolynomial` at vertex `v` of `KMonoABP S N`. -/
noncomputable def kMonoABPVertPoly {S : Type*} [CommSemiring S] {N : Nat}
    (edges : List (KMonoABPEdge S N)) : Nat → MvPolynomial (Fin N) S
  | 0 => 1
  | v + 1 => (edges.map fun e =>
      if e.v = v + 1 ∧ e.u < v + 1 then kMonoABPVertPoly edges e.u * e.label.toMvPoly else 0).sum

/-- Formal `MvPolynomial` computed by `A : KMonoABP S N` at sink `A.numVerts - 1`. -/
noncomputable def KMonoABP.toMvPoly {S : Type*} [CommSemiring S] {N : Nat} (A : KMonoABP S N) :
    MvPolynomial (Fin N) S := kMonoABPVertPoly A.edges (A.numVerts - 1)

/-- Functorial constant map on a `KMonoABP`. -/
def KMonoABP.mapConst {S T : Type*} {N : Nat} (f : S → T) (A : KMonoABP S N) : KMonoABP T N where
  numVerts := A.numVerts; hV := A.hV
  edges := A.edges.map fun e => ⟨e.u, e.v, e.label.mapConst f⟩
  wf := fun e' he' => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'; exact A.wf e he

private theorem KMonoABP.mapConst_spec {S T : Type*} [CommSemiring S] [CommSemiring T] {N : Nat}
    (f : S →+* T) (A : KMonoABP S N) :
    (A.mapConst f).size = A.size ∧ (A.mapConst f).toMvPoly = MvPolynomial.map f A.toMvPoly := by
  have hsum : ∀ (xs : List (MvPolynomial (Fin N) S)),
      (xs.map (MvPolynomial.map f)).sum = MvPolynomial.map f xs.sum := by
    intro xs; induction xs with | nil => simp | cons x xs ih => simp [ih]
  have hv : ∀ v, kMonoABPVertPoly (A.mapConst f).edges v = MvPolynomial.map f (kMonoABPVertPoly A.edges v) := by
    intro v; induction v using Nat.strong_induction_on with
    | h v ih =>
      cases v with
      | zero => simp [kMonoABPVertPoly]
      | succ w =>
          rw [kMonoABPVertPoly, kMonoABPVertPoly]; dsimp only [mapConst]
          rw [← hsum, List.map_map, List.map_map]
          congr 1; apply List.map_congr_left; intro e _; dsimp only [Function.comp_def]
          split_ifs with hc
          · change kMonoABPVertPoly (A.mapConst f).edges e.u * _ = _
            rw [ih e.u hc.2, map_mul]; cases e.label <;> simp [KMonoABPLabel.mapConst, KMonoABPLabel.toMvPoly]
          · simp
  exact ⟨by simp [mapConst, size], hv (A.numVerts - 1)⟩

/-- Wire reference in a monotone DAG circuit `KMonoCirc S N`. -/
inductive KMonoWire (S : Type*) (N : Nat) where | const (c : S) | var (i : Fin N) | gate (idx : Nat)

/-- Gate in a monotone DAG circuit `KMonoCirc S N`. -/
inductive KMonoGate (S : Type*) (N : Nat) where | add (l r : KMonoWire S N) | mul (l r : KMonoWire S N)

/-- Straight-line monotone DAG circuit over `S` and `N` variables. -/
structure KMonoCirc (S : Type*) (N : Nat) where
  gates : List (KMonoGate S N)
  output : KMonoWire S N

/-- Gate count of `KMonoCirc S N`. -/
def KMonoCirc.size {S : Type*} {N : Nat} (C : KMonoCirc S N) : Nat := C.gates.length

/-- Wire acyclicity bound `< bound`. -/
def KMonoWire.valid {S : Type*} {N : Nat} (bound : Nat) : KMonoWire S N → Bool
  | .const _ => true | .var _ => true | .gate idx => decide (idx < bound)

/-- Gate acyclicity bound `< bound`. -/
def KMonoGate.valid {S : Type*} {N : Nat} (bound : Nat) : KMonoGate S N → Bool
  | .add l r => l.valid bound && r.valid bound | .mul l r => l.valid bound && r.valid bound

/-- Topological well-formedness of `KMonoCirc S N`. -/
def KMonoCirc.WellFormed {S : Type*} {N : Nat} (C : KMonoCirc S N) : Prop :=
  C.output.valid C.gates.length = true ∧ ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

/-- Evaluate a `KMonoWire S N` to `MvPolynomial (Fin N) S`. -/
noncomputable def KMonoWire.toMvPoly {S : Type*} [CommSemiring S] {N : Nat}
    (vals : List (MvPolynomial (Fin N) S)) : KMonoWire S N → MvPolynomial (Fin N) S
  | .const c => MvPolynomial.C c | .var i => MvPolynomial.X i | .gate idx => vals.getD idx 0

/-- Evaluate a `KMonoGate S N` to `MvPolynomial (Fin N) S`. -/
noncomputable def KMonoGate.toMvPoly {S : Type*} [CommSemiring S] {N : Nat}
    (vals : List (MvPolynomial (Fin N) S)) : KMonoGate S N → MvPolynomial (Fin N) S
  | .add l r => l.toMvPoly vals + r.toMvPoly vals | .mul l r => l.toMvPoly vals * r.toMvPoly vals

/-- Sequentially compute the gate polynomials of `KMonoCirc S N`. -/
noncomputable def evalKMonoGates {S : Type*} [CommSemiring S] {N : Nat}
    (gs : List (KMonoGate S N)) (acc : List (MvPolynomial (Fin N) S)) : List (MvPolynomial (Fin N) S) :=
  gs.foldl (fun vals g => vals ++ [g.toMvPoly vals]) acc

/-- Formal `MvPolynomial` computed by `C : KMonoCirc S N`. -/
noncomputable def KMonoCirc.toMvPoly {S : Type*} [CommSemiring S] {N : Nat} (C : KMonoCirc S N) :
    MvPolynomial (Fin N) S := C.output.toMvPoly (evalKMonoGates C.gates [])

/-- Map constants of a `KMonoWire`. -/
def KMonoWire.mapConst {S T : Type*} {N : Nat} (f : S → T) : KMonoWire S N → KMonoWire T N
  | .const c => .const (f c) | .var i => .var i | .gate idx => .gate idx

/-- Map constants of a `KMonoGate`. -/
def KMonoGate.mapConst {S T : Type*} {N : Nat} (f : S → T) : KMonoGate S N → KMonoGate T N
  | .add l r => .add (l.mapConst f) (r.mapConst f) | .mul l r => .mul (l.mapConst f) (r.mapConst f)

/-- Functorial constant map on a `KMonoCirc`. -/
def KMonoCirc.mapConst {S T : Type*} {N : Nat} (f : S → T) (C : KMonoCirc S N) : KMonoCirc T N :=
  ⟨C.gates.map (KMonoGate.mapConst f), C.output.mapConst f⟩

private theorem KMonoWire.mapConst_eval {S T : Type*} [CommSemiring S] [CommSemiring T] {N : Nat}
    (f : S →+* T) (vals : List (MvPolynomial (Fin N) S)) (w : KMonoWire S N) :
    (w.mapConst f).toMvPoly (vals.map (MvPolynomial.map f)) = MvPolynomial.map f (w.toMvPoly vals) := by
  cases w with
  | const _ => simp [mapConst, toMvPoly]
  | var _ => simp [mapConst, toMvPoly]
  | gate idx =>
      dsimp [mapConst, toMvPoly]
      by_cases h : idx < vals.length
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem h]; simp
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_none (le_of_not_gt h)]; simp

private theorem KMonoCirc.mapConst_spec {S T : Type*} [CommSemiring S] [CommSemiring T] {N : Nat}
    (f : S →+* T) (C : KMonoCirc S N) (hwf : C.WellFormed) :
    (C.mapConst f).WellFormed ∧ (C.mapConst f).size = C.size ∧
    (C.mapConst f).toMvPoly = MvPolynomial.map f C.toMvPoly := by
  have hwv : ∀ b (w : KMonoWire S N), (w.mapConst f).valid b = w.valid b := fun _ w => by cases w <;> rfl
  have hgv : ∀ b (g : KMonoGate S N), (g.mapConst f).valid b = g.valid b := fun b g => by
    cases g <;> simp [KMonoGate.mapConst, KMonoGate.valid, hwv]
  have hfold : ∀ (gs : List (KMonoGate S N)) (acc : List (MvPolynomial (Fin N) S)),
      evalKMonoGates (gs.map (KMonoGate.mapConst f)) (acc.map (MvPolynomial.map f)) =
        (evalKMonoGates gs acc).map (MvPolynomial.map f) := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        have hs : (g.mapConst f).toMvPoly (acc.map (MvPolynomial.map f)) = MvPolynomial.map f (g.toMvPoly acc) := by
          cases g <;> simp [KMonoGate.mapConst, KMonoGate.toMvPoly, KMonoWire.mapConst_eval]
        change evalKMonoGates (gs.map (KMonoGate.mapConst f))
          (acc.map (MvPolynomial.map f) ++ [(g.mapConst f).toMvPoly (acc.map (MvPolynomial.map f))]) = _
        rw [hs, ← List.map_singleton, ← List.map_append, ih]; rfl
  refine ⟨⟨by dsimp [mapConst]; rw [List.length_map, hwv]; exact hwf.1,
    fun i hi => by dsimp [mapConst] at hi ⊢; rw [List.getElem_map, hgv]; exact hwf.2 i (by simpa using hi)⟩,
    by simp [mapConst, size], ?_⟩
  dsimp [mapConst, toMvPoly]
  rw [show evalKMonoGates (C.gates.map (KMonoGate.mapConst f)) [] =
    (evalKMonoGates C.gates []).map (MvPolynomial.map f) from hfold C.gates [], KMonoWire.mapConst_eval]

/-- Substitute Boolean witness bits `e : Fin w → Bool` into the last `w` variables of `P`. -/
noncomputable def substBoolWitness {S : Type*} [CommSemiring S] {N w : Nat}
    (P : MvPolynomial (Fin (N + w)) S) (e : Fin w → Bool) : MvPolynomial (Fin N) S :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun idx : Fin (N + w) =>
    if h : idx.val < N then MvPolynomial.X ⟨idx.val, h⟩
    else if e ⟨idx.val - N, by omega⟩ then 1 else 0) P

/-- Boolean hypercube witness sum `∑_{e ∈ {0,1}^w} P(X, e)` (`CL24` Definitions 9 & 11). -/
noncomputable def boolHypercubeSum {S : Type*} [CommSemiring S] {N w : Nat}
    (P : MvPolynomial (Fin (N + w)) S) : MvPolynomial (Fin N) S :=
  ∑ e : Fin w → Bool, substBoolWitness P e

/-- Polynomial growth predicate `∃ c k, ∀ n, f n ≤ c * (n + 2) ^ k`. -/
abbrev IsPolyBound := PNP.IdealProofSystem.IsPolyBounded

/-- Exact monotone algebraic formula class `mVF` over ordered ring `K`. -/
def InKMVF (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
    ∃ Φ : (n : Nat) → KMonoFormula (NN K) (F.numVars n),
      IsPolyBound (fun n => (Φ n).size) ∧ ∀ n, MvPolynomial.map nnToRing (Φ n).toMvPoly = F.poly n

/-- Border monotone algebraic formula class `\overline{mVF}` over `K_+[ε, ε⁻¹]`. -/
def InKMVFBar (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
    ∃ Φ : (n : Nat) → KMonoFormula (PosLaurent K) (F.numVars n),
      IsPolyBound (fun n => (Φ n).size) ∧ ∀ n, IsBorderApprox (Φ n).toMvPoly (F.poly n)

/-- Exact monotone ABP class `mVBP` over ordered ring `K`. -/
def InKMVBP (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
    ∃ A : (n : Nat) → KMonoABP (NN K) (F.numVars n),
      IsPolyBound (fun n => (A n).size) ∧ ∀ n, MvPolynomial.map nnToRing (A n).toMvPoly = F.poly n

/-- Border monotone ABP class `\overline{mVBP}` over `K_+[ε, ε⁻¹]`. -/
def InKMVBPBar (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
    ∃ A : (n : Nat) → KMonoABP (PosLaurent K) (F.numVars n),
      IsPolyBound (fun n => (A n).size) ∧ ∀ n, IsBorderApprox (A n).toMvPoly (F.poly n)

/-- Exact monotone algebraic circuit class `mVP` over ordered ring `K`. -/
def InKMVP (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
    ∃ C : (n : Nat) → KMonoCirc (NN K) (F.numVars n),
      (∀ n, (C n).WellFormed) ∧ IsPolyBound (fun n => (C n).size) ∧
      ∀ n, MvPolynomial.map nnToRing (C n).toMvPoly = F.poly n

/-- Border monotone algebraic circuit class `\overline{mVP}` over `K_+[ε, ε⁻¹]`. -/
def InKMVPBar (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
    ∃ C : (n : Nat) → KMonoCirc (PosLaurent K) (F.numVars n),
      (∀ n, (C n).WellFormed) ∧ IsPolyBound (fun n => (C n).size) ∧
      ∀ n, IsBorderApprox (C n).toMvPoly (F.poly n)

/-- Exact monotone `VNP` class `mVNP` (`CL24` Def. 9) over ordered ring `K`. -/
def InKMVNP (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
    ∃ (w : Nat → Nat) (C : (n : Nat) → KMonoCirc (NN K) (F.numVars n + w n)),
      IsPolyBound w ∧ (∀ n, (C n).WellFormed) ∧ IsPolyBound (fun n => (C n).size) ∧
      ∀ n, boolHypercubeSum (MvPolynomial.map nnToRing (C n).toMvPoly) = F.poly n

/-- Border monotone `VNP` class `\overline{mVNP}` (`CL24` Def. 11) over `K_+[ε, ε⁻¹]`. -/
def InKMVNPBar (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
    ∃ (w : Nat → Nat) (C : (n : Nat) → KMonoCirc (PosLaurent K) (F.numVars n + w n)),
      IsPolyBound w ∧ (∀ n, (C n).WellFormed) ∧ IsPolyBound (fun n => (C n).size) ∧
      ∀ n, IsBorderApprox (boolHypercubeSum (C n).toMvPoly) (F.poly n)

/-! ### Tropical `ε`-Valuation Rescaling Compilers & Four Unconditional Closures -/

/-- Tropical `ε`-valuation rescaling of a monotone formula with exact size `≤ Φ.size`. -/
noncomputable def rescaleKMonoFormula {N : Nat} : KMonoFormula (PosLaurent K) N → KMonoFormula (NN K) N
  | .const c => .const (leadCoeff c) | .var i => .var i
  | .mul a b => .mul (rescaleKMonoFormula a) (rescaleKMonoFormula b)
  | .add a b =>
      if polyVal a.toMvPoly < polyVal b.toMvPoly then rescaleKMonoFormula a
      else if polyVal b.toMvPoly < polyVal a.toMvPoly then rescaleKMonoFormula b
      else .add (rescaleKMonoFormula a) (rescaleKMonoFormula b)

/-- **Exact Tropical Formula Rescaling Spec:** `size ≤ Φ.size` and computes `leadPoly Φ.toMvPoly`. -/
theorem rescaleKMonoFormula_spec {N : Nat} :
    ∀ Φ : KMonoFormula (PosLaurent K) N,
      (rescaleKMonoFormula Φ).size ≤ Φ.size ∧
      MvPolynomial.map nnToRing (rescaleKMonoFormula Φ).toMvPoly = leadPoly Φ.toMvPoly
  | .const c => ⟨le_rfl, by simp [rescaleKMonoFormula, KMonoFormula.toMvPoly, nnToRing]⟩
  | .var i => ⟨le_rfl, by simp [rescaleKMonoFormula, KMonoFormula.toMvPoly]⟩
  | .mul a b => by
      have ha := rescaleKMonoFormula_spec a; have hb := rescaleKMonoFormula_spec b
      exact ⟨by dsimp [rescaleKMonoFormula, KMonoFormula.size]; omega,
        by simp [rescaleKMonoFormula, KMonoFormula.toMvPoly, ha.2, hb.2, leadPoly_mul]⟩
  | .add a b => by
      have ha := rescaleKMonoFormula_spec a; have hb := rescaleKMonoFormula_spec b
      dsimp only [rescaleKMonoFormula]; split_ifs with hlt hgt
      · exact ⟨by dsimp [KMonoFormula.size]; omega, ha.2.trans (leadPoly_add_lt hlt).symm⟩
      · exact ⟨by dsimp [KMonoFormula.size]; omega, hb.2.trans (leadPoly_add_gt hgt).symm⟩
      · exact ⟨by dsimp [KMonoFormula.size]; omega, by
          simp only [KMonoFormula.toMvPoly, map_add, ha.2, hb.2]
          exact (leadPoly_add_eq (le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt))).symm⟩

/-- **Unconditional Monotone Formula Border Collapse (`CL24` Lemma 6):**
`\overline{mVF} = mVF` over every linearly ordered commutative ring `K` (`[CL24-E8]` guarded). -/
theorem cl24_mVF_eq_mVFBar (F : KPolyFamily K) : InKMVFBar K F ↔ InKMVF K F := by
  constructor
  · rintro ⟨hv, hd, Φ, ⟨c, k, hsz⟩, hba⟩
    refine ⟨hv, hd, fun n => if F.poly n = 0 then .const 0 else rescaleKMonoFormula (Φ n),
      ⟨c + 1, k, fun n => by
        dsimp only
        have h1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
        split_ifs
        · dsimp [KMonoFormula.size]; rw [Nat.add_mul, Nat.one_mul]; omega
        · have := (rescaleKMonoFormula_spec (Φ n)).1.trans (hsz n); rw [Nat.add_mul, Nat.one_mul]; omega⟩,
      fun n => by
        dsimp only; split_ifs with hf0
        · simp [KMonoFormula.toMvPoly, hf0]
        · exact (rescaleKMonoFormula_spec (Φ n)).2.trans ((borderApprox_dichotomy (hba n)).1 hf0).2⟩
  · rintro ⟨hv, hd, Φ, ⟨c, k, hsz⟩, heq⟩
    exact ⟨hv, hd, fun n => (Φ n).mapConst ofNN,
      ⟨c, k, fun n => by dsimp only; rw [(KMonoFormula.mapConst_spec ofNN (Φ n)).1]; exact hsz n⟩,
      fun n => by dsimp only; rw [(KMonoFormula.mapConst_spec ofNN (Φ n)).2, ← heq n]; exact isBorderApprox_map_ofNN _⟩

/-- Tropical `ε`-valuation rescaling of a `KMonoABPLabel (PosLaurent K) N`. -/
noncomputable def rescaleKMonoABPLabel {N : Nat} : KMonoABPLabel (PosLaurent K) N → KMonoABPLabel (NN K) N
  | .const c => .const (leadCoeff c) | .scaleVar c i => .scaleVar (leadCoeff c) i

private theorem rescaleKMonoABPLabel_spec {N : Nat} (lbl : KMonoABPLabel (PosLaurent K) N) :
    MvPolynomial.map nnToRing (rescaleKMonoABPLabel lbl).toMvPoly = leadPoly lbl.toMvPoly := by
  cases lbl <;> simp [rescaleKMonoABPLabel, KMonoABPLabel.toMvPoly, leadPoly_mul, nnToRing]

/-- Tropical `ε`-valuation rescaling of a monotone ABP: retains tight edges only (`size ≤`). -/
noncomputable def rescaleKMonoABP {N : Nat} (A : KMonoABP (PosLaurent K) N) : KMonoABP (NN K) N where
  numVerts := A.numVerts; hV := A.hV
  edges := A.edges.filterMap fun e =>
    let vv := polyVal (kMonoABPVertPoly A.edges e.v)
    if vv ≠ ⊤ ∧ polyVal (kMonoABPVertPoly A.edges e.u) + polyVal e.label.toMvPoly = vv then
      some ⟨e.u, e.v, rescaleKMonoABPLabel e.label⟩ else none
  wf := fun e' he' => by
    obtain ⟨e, he, hm⟩ := List.mem_filterMap.mp he'
    dsimp only at hm; split_ifs at hm
    injection hm with h; subst h; exact A.wf e he

private theorem list_sum_polyVal_le_mem {N : Nat} (xs : List (MvPolynomial (Fin N) (PosLaurent K)))
    {p : MvPolynomial (Fin N) (PosLaurent K)} (hp : p ∈ xs) : polyVal xs.sum ≤ polyVal p := by
  induction xs with
  | nil => cases hp
  | cons q qs ih =>
      rw [List.sum_cons, polyVal_add]
      rcases List.mem_cons.mp hp with rfl | hq
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hq)

private theorem list_sliceAt_sum {N : Nat} (v : ℤ) (xs : List (MvPolynomial (Fin N) (PosLaurent K))) :
    sliceAt v xs.sum = (xs.map (sliceAt v)).sum := by
  induction xs with
  | nil => ext m; simp
  | cons p ps ih => rw [List.sum_cons, sliceAt_add, List.map_cons, List.sum_cons, ih]

/-- **Exact Tropical ABP Rescaling Spec:** `size ≤ A.size` and computes `leadPoly A.toMvPoly`. -/
theorem rescaleKMonoABP_spec {N : Nat} (A : KMonoABP (PosLaurent K) N) :
    (rescaleKMonoABP A).size ≤ A.size ∧
    MvPolynomial.map nnToRing (rescaleKMonoABP A).toMvPoly = leadPoly A.toMvPoly := by
  have hsz : (rescaleKMonoABP A).size ≤ A.size := by
    have hfm : ∀ (xs : List (KMonoABPEdge (PosLaurent K) N))
        (f : KMonoABPEdge (PosLaurent K) N → Option (KMonoABPEdge (NN K) N)),
        (xs.filterMap f).length ≤ xs.length := by
      intro xs f; induction xs with
      | nil => simp
      | cons x xs ih => dsimp [List.filterMap]; cases f x <;> simp <;> omega
    exact Nat.add_le_add_left (hfm A.edges _) A.numVerts
  have hmap_sum : ∀ (xs : List (MvPolynomial (Fin N) (NN K))),
      MvPolynomial.map nnToRing xs.sum = (xs.map (MvPolynomial.map nnToRing)).sum := by
    intro xs; induction xs with | nil => simp | cons x xs ih => simp [ih]
  have hvert : ∀ v : Nat, MvPolynomial.map nnToRing (kMonoABPVertPoly (rescaleKMonoABP A).edges v) =
      leadPoly (kMonoABPVertPoly A.edges v) := by
    intro v; induction v using Nat.strong_induction_on with
    | h v ih =>
      cases v with
      | zero =>
          rw [kMonoABPVertPoly, kMonoABPVertPoly]
          rw [map_one, show (1 : MvPolynomial (Fin N) (PosLaurent K)) = MvPolynomial.C 1 from rfl,
            leadPoly_C, leadCoeff_one]; rfl
      | succ w =>
          rw [kMonoABPVertPoly]; rw [hmap_sum, List.map_map]
          set vv := polyVal (kMonoABPVertPoly A.edges (w + 1))
          by_cases htop : vv = ⊤
          · rw [(polyVal_eq_top_iff _).mp htop, leadPoly_zero]
            refine List.sum_eq_zero fun x hx => ?_
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
            obtain ⟨e, _, hm⟩ := List.mem_filterMap.mp he'
            dsimp only at hm; split_ifs at hm with hc
            injection hm with h; subst h
            dsimp only [Function.comp_def]
            split_ifs with hm2
            · exact absurd (hm2.1.symm ▸ htop) hc.1
            · simp
          · obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp htop
            have hlp : leadPoly (kMonoABPVertPoly A.edges (w + 1)) =
                sliceAt z (kMonoABPVertPoly A.edges (w + 1)) := by
              unfold leadPoly; rw [show polyVal (kMonoABPVertPoly A.edges (w + 1)) = z from hz.symm]
            rw [hlp, kMonoABPVertPoly, list_sliceAt_sum, List.map_map]
            have hfold : ∀ (es : List (KMonoABPEdge (PosLaurent K) N)),
                (∀ e ∈ es, e.v = w + 1 ∧ e.u < w + 1 →
                  (z : WithTop ℤ) ≤ polyVal (kMonoABPVertPoly A.edges e.u) + polyVal e.label.toMvPoly) →
                ((es.filterMap fun e =>
                  if polyVal (kMonoABPVertPoly A.edges e.v) ≠ ⊤ ∧
                      polyVal (kMonoABPVertPoly A.edges e.u) + polyVal e.label.toMvPoly =
                        polyVal (kMonoABPVertPoly A.edges e.v) then
                    some (KMonoABPEdge.mk e.u e.v (rescaleKMonoABPLabel e.label)) else none).map
                  (MvPolynomial.map nnToRing ∘ fun e' =>
                    if e'.v = w + 1 ∧ e'.u < w + 1 then
                      kMonoABPVertPoly (rescaleKMonoABP A).edges e'.u * e'.label.toMvPoly else 0)).sum =
                (es.map (sliceAt z ∘ fun e =>
                  if e.v = w + 1 ∧ e.u < w + 1 then
                    kMonoABPVertPoly A.edges e.u * e.label.toMvPoly else 0)).sum := by
              intro es hes; induction es with
              | nil => simp
              | cons e es ihes =>
                  have htl := ihes fun e' he' => hes e' (List.mem_cons_of_mem e he')
                  dsimp only [List.filterMap]
                  split_ifs with hc
                  · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, htl]
                    congr 1; dsimp only [Function.comp_def]
                    by_cases hm : e.v = w + 1 ∧ e.u < w + 1
                    · rw [ite_eq_left hm, ite_eq_left hm, map_mul]
                      rw [ih e.u hm.2, rescaleKMonoABPLabel_spec e.label, ← leadPoly_mul]
                      unfold leadPoly; rw [polyVal_mul, hc.2, hm.1]
                      change (match vv with | none => 0 | some v => sliceAt v _) = _
                      rw [← hz]
                    · rw [ite_eq_right hm, ite_eq_right hm, map_zero]
                      symm; ext m; simp
                  · rw [List.map_cons, List.sum_cons, htl]
                    dsimp only [Function.comp_def]
                    by_cases hm : e.v = w + 1 ∧ e.u < w + 1
                    · rw [ite_eq_left hm]
                      have hgt : (z : WithTop ℤ) < polyVal (kMonoABPVertPoly A.edges e.u * e.label.toMvPoly) := by
                        rw [polyVal_mul]
                        exact lt_of_le_of_ne (hes e List.mem_cons_self hm) (Ne.symm fun heq =>
                          hc (hm.1.symm ▸ ⟨htop, heq.trans hz⟩))
                      rw [sliceAt_eq_zero_of_lt hgt, zero_add]
                    · rw [ite_eq_right hm]
                      rw [show sliceAt z (0 : MvPolynomial (Fin N) (PosLaurent K)) = 0 by ext m; simp, zero_add]
            exact hfold A.edges fun e he hm => by
              have hmem : kMonoABPVertPoly A.edges e.u * e.label.toMvPoly ∈
                  (A.edges.map fun e =>
                    if e.v = w + 1 ∧ e.u < w + 1 then
                      kMonoABPVertPoly A.edges e.u * e.label.toMvPoly else 0) :=
                List.mem_map.mpr ⟨e, he, ite_eq_left hm⟩
              have hle := list_sum_polyVal_le_mem _ hmem
              have hle' : vv ≤ polyVal (kMonoABPVertPoly A.edges e.u * e.label.toMvPoly) := by
                simpa [vv, kMonoABPVertPoly] using hle
              rw [polyVal_mul] at hle'; exact hz ▸ hle'
  exact ⟨hsz, hvert (A.numVerts - 1)⟩

/-- **Unconditional Monotone ABP Border Collapse (`BIMPS '20` via Tropical Rescaling):**
`\overline{mVBP} = mVBP` over every linearly ordered commutative ring `K` (`0` black boxes). -/
theorem cl24_mVBP_eq_mVBPBar (F : KPolyFamily K) : InKMVBPBar K F ↔ InKMVBP K F := by
  constructor
  · rintro ⟨hv, hd, A, ⟨c, k, hsz⟩, hba⟩
    let zeroA (N : Nat) : KMonoABP (NN K) N := ⟨2, le_rfl, [], fun _ h => by cases h⟩
    refine ⟨hv, hd, fun n => if F.poly n = 0 then zeroA (F.numVars n) else rescaleKMonoABP (A n),
      ⟨c + 2, k, fun n => by
        dsimp only
        have h1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
        split_ifs
        · dsimp [zeroA, KMonoABP.size]; rw [Nat.add_mul]; omega
        · have := (rescaleKMonoABP_spec (A n)).1.trans (hsz n); rw [Nat.add_mul]; omega⟩,
      fun n => by
        dsimp only; split_ifs with hf0
        · simp [zeroA, KMonoABP.toMvPoly, kMonoABPVertPoly, hf0]
        · exact (rescaleKMonoABP_spec (A n)).2.trans ((borderApprox_dichotomy (hba n)).1 hf0).2⟩
  · rintro ⟨hv, hd, A, ⟨c, k, hsz⟩, heq⟩
    exact ⟨hv, hd, fun n => (A n).mapConst ofNN,
      ⟨c, k, fun n => by dsimp only; rw [(KMonoABP.mapConst_spec ofNN (A n)).1]; exact hsz n⟩,
      fun n => by dsimp only; rw [(KMonoABP.mapConst_spec ofNN (A n)).2, ← heq n]; exact isBorderApprox_map_ofNN _⟩

/-- Rescale a `KMonoWire (PosLaurent K) N` into `KMonoWire (NN K) N`. -/
noncomputable def rescaleKMonoWire {N : Nat} : KMonoWire (PosLaurent K) N → KMonoWire (NN K) N
  | .const c => .const (leadCoeff c) | .var i => .var i | .gate idx => .gate idx

/-- Rescale a `KMonoGate (PosLaurent K) N` keeping identical gate indices (`size = C.size`). -/
noncomputable def rescaleKMonoGate {N : Nat} (vals : List (MvPolynomial (Fin N) (PosLaurent K))) :
    KMonoGate (PosLaurent K) N → KMonoGate (NN K) N
  | .mul l r => .mul (rescaleKMonoWire l) (rescaleKMonoWire r)
  | .add l r =>
      if polyVal (l.toMvPoly vals) < polyVal (r.toMvPoly vals) then .add (rescaleKMonoWire l) (.const 0)
      else if polyVal (r.toMvPoly vals) < polyVal (l.toMvPoly vals) then .add (.const 0) (rescaleKMonoWire r)
      else .add (rescaleKMonoWire l) (rescaleKMonoWire r)

private noncomputable def rescaleKMonoGatesAux {N : Nat} :
    List (KMonoGate (PosLaurent K) N) → List (MvPolynomial (Fin N) (PosLaurent K)) → List (KMonoGate (NN K) N)
  | [], _ => []
  | g :: gs, acc => rescaleKMonoGate acc g :: rescaleKMonoGatesAux gs (acc ++ [g.toMvPoly acc])

/-- **1-Shot Tropical `ε`-Valuation Rescaling of a Monotone DAG Circuit (`rescaleKMonoCirc`):**
preserves exact gate count (`size = C.size`), acyclicity, and computes `leadPoly C.toMvPoly`. -/
noncomputable def rescaleKMonoCirc {N : Nat} (C : KMonoCirc (PosLaurent K) N) : KMonoCirc (NN K) N :=
  ⟨rescaleKMonoGatesAux C.gates [], rescaleKMonoWire C.output⟩

private theorem rescaleKMonoGatesAux_len {N : Nat} (gs : List (KMonoGate (PosLaurent K) N))
    (acc : List (MvPolynomial (Fin N) (PosLaurent K))) : (rescaleKMonoGatesAux gs acc).length = gs.length := by
  induction gs generalizing acc with | nil => rfl | cons _ _ ih => simp [rescaleKMonoGatesAux, ih]

private theorem rescaleKMonoWire_valid {N : Nat} (b : Nat) (w : KMonoWire (PosLaurent K) N) :
    (rescaleKMonoWire w).valid b = w.valid b := by cases w <;> rfl

private theorem rescaleKMonoWire_eval {N : Nat}
    (vals : List (MvPolynomial (Fin N) (PosLaurent K))) (vs : List (MvPolynomial (Fin N) (NN K)))
    (hvs : vs.map (MvPolynomial.map nnToRing) = vals.map leadPoly) (w : KMonoWire (PosLaurent K) N) :
    MvPolynomial.map nnToRing ((rescaleKMonoWire w).toMvPoly vs) = leadPoly (w.toMvPoly vals) := by
  cases w with
  | const _ => simp [rescaleKMonoWire, KMonoWire.toMvPoly, nnToRing]
  | var _ => simp [rescaleKMonoWire, KMonoWire.toMvPoly]
  | gate idx =>
      dsimp [rescaleKMonoWire, KMonoWire.toMvPoly]
      have hlen : vs.length = vals.length := by have := congrArg List.length hvs; simpa using this
      by_cases h : idx < vals.length
      · have h1 : idx < vs.length := hlen ▸ h
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h]
        have hget := congrArg (fun l => l[idx]?) hvs
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h] at hget
        exact Option.some.inj hget
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (le_of_not_gt h)]; simp

/-- **Exact Tropical DAG Circuit Rescaling Spec:** `WellFormed`, `size = C.size`, and `leadPoly`. -/
theorem rescaleKMonoCirc_spec {N : Nat} (C : KMonoCirc (PosLaurent K) N) (hwf : C.WellFormed) :
    (rescaleKMonoCirc C).WellFormed ∧ (rescaleKMonoCirc C).size = C.size ∧
    MvPolynomial.map nnToRing (rescaleKMonoCirc C).toMvPoly = leadPoly C.toMvPoly := by
  have haux : ∀ (gs : List (KMonoGate (PosLaurent K) N)) (acc : List (MvPolynomial (Fin N) (PosLaurent K)))
      (vs : List (MvPolynomial (Fin N) (NN K))),
      vs.map (MvPolynomial.map nnToRing) = acc.map leadPoly →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid (acc.length + i) = true) →
      let rs := rescaleKMonoGatesAux gs acc
      (∀ (i : Nat) (hi : i < rs.length), rs[i].valid (acc.length + i) = true) ∧
      (evalKMonoGates rs vs).map (MvPolynomial.map nnToRing) =
        (evalKMonoGates gs acc).map leadPoly := by
    intro gs; induction gs with
    | nil => intro acc vs hvs _; exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), hvs⟩
    | cons g gs ih =>
      intro acc vs hvs hval
      have hg0 : g.valid acc.length = true := by simpa using hval 0 (Nat.zero_lt_succ _)
      have hgv : (rescaleKMonoGate acc g).valid acc.length = true := by
        cases g with
        | mul l r => simpa [rescaleKMonoGate, KMonoGate.valid, rescaleKMonoWire_valid] using hg0
        | add l r =>
            simp only [KMonoGate.valid, Bool.and_eq_true] at hg0; dsimp only [rescaleKMonoGate]
            split_ifs
            · simp only [KMonoGate.valid, Bool.and_eq_true, rescaleKMonoWire_valid]
              exact ⟨hg0.1, rfl⟩
            · simp only [KMonoGate.valid, Bool.and_eq_true, rescaleKMonoWire_valid]
              exact ⟨rfl, hg0.2⟩
            · simp only [KMonoGate.valid, Bool.and_eq_true, rescaleKMonoWire_valid]
              exact hg0
      have hgev : MvPolynomial.map nnToRing ((rescaleKMonoGate acc g).toMvPoly vs) =
          leadPoly (g.toMvPoly acc) := by
        cases g with
        | mul l r =>
            dsimp [rescaleKMonoGate, KMonoGate.toMvPoly]
            rw [map_mul, rescaleKMonoWire_eval acc vs hvs, rescaleKMonoWire_eval acc vs hvs, leadPoly_mul]
        | add l r =>
            dsimp only [rescaleKMonoGate]; split_ifs with hlt hgt
            · dsimp only [KMonoGate.toMvPoly]
              rw [map_add, rescaleKMonoWire_eval acc vs hvs,
                show MvPolynomial.map nnToRing ((KMonoWire.const (0 : NN K)).toMvPoly vs) = 0 by
                  simp [KMonoWire.toMvPoly],
                add_zero, leadPoly_add_lt hlt]
            · dsimp only [KMonoGate.toMvPoly]
              rw [map_add, rescaleKMonoWire_eval acc vs hvs,
                show MvPolynomial.map nnToRing ((KMonoWire.const (0 : NN K)).toMvPoly vs) = 0 by
                  simp [KMonoWire.toMvPoly],
                zero_add, leadPoly_add_gt hgt]
            · dsimp only [KMonoGate.toMvPoly]
              rw [map_add, rescaleKMonoWire_eval acc vs hvs, rescaleKMonoWire_eval acc vs hvs,
                leadPoly_add_eq (le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt))]
      have hvs' : (vs ++ [(rescaleKMonoGate acc g).toMvPoly vs]).map (MvPolynomial.map nnToRing) =
          (acc ++ [g.toMvPoly acc]).map leadPoly := by simp [hvs, hgev]
      obtain ⟨ihwf, ihev⟩ := ih (acc ++ [g.toMvPoly acc]) (vs ++ [(rescaleKMonoGate acc g).toMvPoly vs]) hvs'
        fun i hi => by
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 i] using hval (i + 1) (Nat.succ_lt_succ hi)
      refine ⟨fun i hi => ?_, ihev⟩
      cases i with
      | zero => simpa [rescaleKMonoGatesAux] using hgv
      | succ j =>
          simpa [rescaleKMonoGatesAux, List.length_append, Nat.add_assoc, Nat.add_comm 1 j] using
            ihwf j (by simpa [rescaleKMonoGatesAux] using Nat.lt_of_succ_lt_succ hi)
  obtain ⟨hwf', hev'⟩ := haux C.gates [] [] rfl (fun i hi => by simpa using hwf.2 i hi)
  refine ⟨⟨by dsimp [rescaleKMonoCirc]; rw [rescaleKMonoWire_valid, rescaleKMonoGatesAux_len]; exact hwf.1,
    fun i hi => by dsimp only [rescaleKMonoCirc]; simpa using hwf' i hi⟩, rescaleKMonoGatesAux_len C.gates [], ?_⟩
  exact rescaleKMonoWire_eval (evalKMonoGates C.gates []) (evalKMonoGates (rescaleKMonoGatesAux C.gates []) [])
    hev' C.output

/-- **Unconditional Monotone Circuit Border Collapse (`CL24` Theorem 1, zero black boxes):**
`\overline{mVP} = mVP` over every linearly ordered commutative ring `K` (`[CL24-E8]` guarded). -/
theorem cl24_mVP_eq_mVPBar (F : KPolyFamily K) : InKMVPBar K F ↔ InKMVP K F := by
  constructor
  · rintro ⟨hv, hd, C, hwf, ⟨c, k, hsz⟩, hba⟩
    let zeroC (N : Nat) : KMonoCirc (NN K) N := ⟨[], .const 0⟩
    refine ⟨hv, hd, fun n => if F.poly n = 0 then zeroC (F.numVars n) else rescaleKMonoCirc (C n),
      fun n => by
        dsimp only; split_ifs
        · exact ⟨rfl, fun _ h => by cases h⟩
        · exact (rescaleKMonoCirc_spec (C n) (hwf n)).1,
      ⟨c, k, fun n => by
        dsimp only; split_ifs; exact Nat.zero_le _
        rw [(rescaleKMonoCirc_spec (C n) (hwf n)).2.1]; exact hsz n⟩,
      fun n => by
        dsimp only; split_ifs with hf0
        · simp [zeroC, KMonoCirc.toMvPoly, KMonoWire.toMvPoly, hf0]
        · exact (rescaleKMonoCirc_spec (C n) (hwf n)).2.2.trans ((borderApprox_dichotomy (hba n)).1 hf0).2⟩
  · rintro ⟨hv, hd, C, hwf, ⟨c, k, hsz⟩, heq⟩
    exact ⟨hv, hd, fun n => (C n).mapConst ofNN,
      fun n => (KMonoCirc.mapConst_spec ofNN (C n) (hwf n)).1,
      ⟨c, k, fun n => by dsimp only; rw [(KMonoCirc.mapConst_spec ofNN (C n) (hwf n)).2.1]; exact hsz n⟩,
      fun n => by
        dsimp only; rw [(KMonoCirc.mapConst_spec ofNN (C n) (hwf n)).2.2, ← heq n]
        exact isBorderApprox_map_ofNN _⟩

private theorem substBoolWitness_monomial_eq {S : Type*} [CommSemiring S] {N w : Nat}
    (m : Fin (N + w) →₀ ℕ) (c : S) (e : Fin w → Bool) :
    substBoolWitness (MvPolynomial.monomial m c) e =
      if ∀ (j : Fin (N + w)), j ∈ m.support → (h : ¬ j.val < N) → e ⟨j.val - N, by omega⟩ = true then
        MvPolynomial.monomial (Finsupp.comapDomain (Fin.castAdd w) m
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))) c
      else 0 := by
  unfold substBoolWitness; rw [MvPolynomial.eval₂Hom_monomial]
  split_ifs with hall
  · rw [Finsupp.prod, ← Finset.prod_filter_mul_prod_filter_not m.support (fun j => j.val < N)]
    have htail : (∏ j ∈ m.support.filter (fun j => ¬ j.val < N),
        (if h : j.val < N then (MvPolynomial.X ⟨j.val, h⟩ : MvPolynomial (Fin N) S)
         else if e ⟨j.val - N, by omega⟩ then 1 else 0) ^ m j) = 1 :=
      Finset.prod_eq_one fun j hj => by
        have hm := Finset.mem_filter.mp hj; simp [hm.2, hall j hm.1 hm.2]
    rw [htail, mul_one, MvPolynomial.monomial_eq, Finsupp.prod]; congr 1
    refine Finset.prod_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin N))
      (fun j hj => by
        rw [Finsupp.mem_support_iff]
        change m (Fin.castAdd w ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ≠ 0
        have h1 : m j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1
        have h2 : Fin.castAdd w ⟨j.val, (Finset.mem_filter.mp hj).2⟩ = j := Fin.ext rfl
        rwa [h2])
      (fun a _ b _ h => Fin.ext (by simpa using h))
      (fun i hi => ⟨Fin.castAdd w i, Finset.mem_filter.mpr ⟨by
        rw [Finsupp.mem_support_iff] at hi ⊢; exact hi, i.isLt⟩, Fin.ext rfl⟩)
      (fun j hj => by
        have hlt : j.val < N := (Finset.mem_filter.mp hj).2
        simp only [hlt, ↓reduceDIte]
        change _ ^ m j = _ ^ m (Fin.castAdd w ⟨j.val, hlt⟩)
        congr 1)
  · push Not at hall; obtain ⟨j, hj, hnot, hne⟩ := hall
    have hf : e ⟨j.val - N, by omega⟩ = false := Bool.eq_false_iff.mpr hne
    rw [Finsupp.prod, Finset.prod_eq_zero hj (by simp [hnot, hf, zero_pow (Finsupp.mem_support_iff.mp hj)]), mul_zero]

/-- Zero-cancellation convergence propagation (`y = (1, ..., 1)`) for `CL24` `Lemma 5`. -/
theorem witness_convergence_of_hypercubeSum {N w : Nat} {P : MvPolynomial (Fin (N + w)) (PosLaurent K)}
    (hconv : (0 : WithTop ℤ) ≤ polyVal (boolHypercubeSum P)) : (0 : WithTop ℤ) ≤ polyVal P := by
  let allTrue : Fin w → Bool := fun _ => true
  have h1 : (0 : WithTop ℤ) ≤ polyVal (substBoolWitness P allTrue) := by
    unfold boolHypercubeSum at hconv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ allTrue), polyVal_add] at hconv
    exact le_trans hconv (min_le_left _ _)
  unfold polyVal; refine Finset.le_inf fun m hm => ?_
  let projX (m' : Fin (N + w) →₀ ℕ) :=
    Finsupp.comapDomain (Fin.castAdd w) m' (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
  have hc : (substBoolWitness P allTrue).coeff (projX m) =
      ∑ m' ∈ P.support, if projX m' = projX m then P.coeff m' else 0 := by
    conv_lhs => rw [P.as_sum]; unfold substBoolWitness; rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun m' _ => by
      change (substBoolWitness (MvPolynomial.monomial m' (P.coeff m')) allTrue).coeff (projX m) = _
      rw [substBoolWitness_monomial_eq, ite_eq_left (fun _ _ _ => rfl), MvPolynomial.coeff_monomial]
  have hle := le_trans h1 (polyVal_le_coeff _ (projX m))
  rw [hc, ← Finset.add_sum_erase _ _ hm, ite_eq_left rfl, val_add] at hle
  exact le_trans hle (min_le_left _ _)

private theorem sliceAt_zero_substBoolWitness {N w : Nat}
    (P : MvPolynomial (Fin (N + w)) (PosLaurent K)) (e : Fin w → Bool) :
    sliceAt 0 (substBoolWitness P e) = substBoolWitness (sliceAt 0 P) e := by
  have hlin : ∀ (s : Finset (Fin (N + w) →₀ ℕ)) (f : (Fin (N + w) →₀ ℕ) → MvPolynomial (Fin N) (PosLaurent K)),
      sliceAt 0 (∑ m ∈ s, f m) = ∑ m ∈ s, sliceAt 0 (f m) := by
    intro s f; induction s using Finset.induction with
    | empty => ext m; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sliceAt_add, ih]
  conv_lhs => rw [P.as_sum]; unfold substBoolWitness; rw [map_sum, hlin]
  conv_rhs => unfold sliceAt substBoolWitness; rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change sliceAt 0 (substBoolWitness (MvPolynomial.monomial m (P.coeff m)) e) =
    substBoolWitness (MvPolynomial.monomial m ((P.coeff m).1.coeff 0)) e
  rw [substBoolWitness_monomial_eq, substBoolWitness_monomial_eq]; split_ifs
  · ext m'; rw [coeff_sliceAt, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]; split_ifs <;> simp
  · ext m'; simp

private theorem substBoolWitness_map_comm {R T : Type*} [CommSemiring R] [CommSemiring T]
    {N w' : Nat} (f : R →+* T) (e : Fin w' → Bool) (Q : MvPolynomial (Fin (N + w')) R) :
    substBoolWitness (MvPolynomial.map f Q) e = MvPolynomial.map f (substBoolWitness Q e) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
      unfold substBoolWitness
      simp only [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
  | add p q ihp ihq =>
      unfold substBoolWitness at ihp ihq ⊢
      rw [map_add, map_add, map_add, map_add, ihp, ihq]
  | mul_X p idx ihp =>
      unfold substBoolWitness at ihp ⊢
      rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.eval₂Hom_X',
        map_mul, MvPolynomial.eval₂Hom_X', map_mul, ihp]
      congr 1; split_ifs <;> simp

private theorem boolHypercubeSum_map_comm {R T : Type*} [CommSemiring R] [CommSemiring T]
    {N w' : Nat} (f : R →+* T) (Q : MvPolynomial (Fin (N + w')) R) :
    boolHypercubeSum (MvPolynomial.map f Q) = MvPolynomial.map f (boolHypercubeSum Q) := by
  unfold boolHypercubeSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ => substBoolWitness_map_comm f e Q

/-- **Unconditional Monotone `VNP` Border Collapse (`CL24` Lemma 5):**
`\overline{mVNP} = mVNP` over every linearly ordered commutative ring `K`. -/
theorem cl24_mVNP_eq_mVNPBar (F : KPolyFamily K) : InKMVNPBar K F ↔ InKMVNP K F := by
  have hsum_sl : ∀ {N w : Nat} (P : MvPolynomial (Fin (N + w)) (PosLaurent K)),
      sliceAt 0 (boolHypercubeSum P) = boolHypercubeSum (sliceAt 0 P) := by
    intro N w P; unfold boolHypercubeSum
    have hlin : ∀ (s : Finset (Fin w → Bool)),
        sliceAt 0 (∑ e ∈ s, substBoolWitness P e) = ∑ e ∈ s, sliceAt 0 (substBoolWitness P e) := by
      intro s; induction s using Finset.induction with
      | empty => ext m; simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sliceAt_add, ih]
    rw [hlin]; exact Finset.sum_congr rfl fun e _ => sliceAt_zero_substBoolWitness P e
  constructor
  · rintro ⟨hv, hd, w, C, hw, hwf, ⟨c, k, hsz⟩, hba⟩
    have hconvC : ∀ n, (0 : WithTop ℤ) ≤ polyVal (C n).toMvPoly :=
      fun n => witness_convergence_of_hypercubeSum (hba n).1
    let zeroC (N : Nat) : KMonoCirc (NN K) N := ⟨[], .const 0⟩
    refine ⟨hv, hd, w, fun n => if sliceAt 0 (C n).toMvPoly = 0 then zeroC (F.numVars n + w n)
        else rescaleKMonoCirc (C n), hw,
      fun n => by
        dsimp only; split_ifs
        · exact ⟨rfl, fun _ h => by cases h⟩
        · exact (rescaleKMonoCirc_spec (C n) (hwf n)).1,
      ⟨c, k, fun n => by
        dsimp only; split_ifs
        · exact Nat.zero_le _
        · rw [(rescaleKMonoCirc_spec (C n) (hwf n)).2.1]; exact hsz n⟩, fun n => ?_⟩
    have hEqC : MvPolynomial.map nnToRing (if sliceAt 0 (C n).toMvPoly = 0 then zeroC (F.numVars n + w n)
        else rescaleKMonoCirc (C n)).toMvPoly = sliceAt 0 (C n).toMvPoly := by
      split_ifs with h0
      · rw [h0]; simp [zeroC, KMonoCirc.toMvPoly, KMonoWire.toMvPoly]
      · exact (rescaleKMonoCirc_spec (C n) (hwf n)).2.2.trans ((borderApprox_dichotomy ⟨hconvC n, rfl⟩).1 h0).2
    dsimp only; rw [hEqC, ← hsum_sl, (hba n).2]
  · rintro ⟨hv, hd, w, C, hw, hwf, ⟨c, k, hsz⟩, heq⟩
    exact ⟨hv, hd, w, fun n => (C n).mapConst ofNN, hw,
      fun n => (KMonoCirc.mapConst_spec ofNN (C n) (hwf n)).1,
      ⟨c, k, fun n => by dsimp only; rw [(KMonoCirc.mapConst_spec ofNN (C n) (hwf n)).2.1]; exact hsz n⟩,
      fun n => by
        dsimp only
        rw [(KMonoCirc.mapConst_spec ofNN (C n) (hwf n)).2.2, boolHypercubeSum_map_comm ofNN (C n).toMvPoly,
          ← heq n, boolHypercubeSum_map_comm nnToRing (C n).toMvPoly]
        exact isBorderApprox_map_ofNN _⟩

end ValuationProps

/-! ## Section 4: Formal Refutations & Guards (`[CL24-E1]`, `[CL24-E7]`, `[CL24-E8]`) -/

/-- **`[CL24-E1]` 5-Layer Multiplicatively Disjoint Counterexample to `CL24` `Algorithms 1–2`:**
Computes `ε (x₀ + x₁ + ε x₀)` with unmarked `+`-gate `b = ε x₀ + x₁` sharing marked child `z = ε x₀`. -/
noncomputable def cl24E1Circuit : KMonoCirc (PosLaurent ℤ) 2 :=
  let eps : PosLaurent ℤ := PosLaurent.term 1 1 zero_le_one
  { gates :=
      [ .mul (.const eps) (.var 0), .add (.gate 0) (.const 0), .add (.gate 0) (.var 1),
        .mul (.gate 1) (.const 1), .mul (.gate 2) (.const 1), .mul (.const eps) (.gate 4),
        .add (.gate 3) (.gate 5), .mul (.gate 6) (.const 1) ]
    output := .gate 7 }

/-- **`[CL24-E1]` Formal Refutation & Exact Repair (`cl24_e1_alg12_refutation_and_repair`):**
Literal `Algorithms 1–2` output `2 x₀ + x₁ ≠ x₀ + x₁`, whereas `rescaleKMonoCirc` computes `x₀ + x₁`. -/
theorem cl24_e1_alg12_refutation_and_repair :
    let target : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 + MvPolynomial.X 1
    let alg12Out : MvPolynomial (Fin 2) ℤ := MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1
    alg12Out ≠ target ∧ (rescaleKMonoCirc cl24E1Circuit).WellFormed ∧
    (rescaleKMonoCirc cl24E1Circuit).size = cl24E1Circuit.size ∧
    MvPolynomial.map nnToRing (rescaleKMonoCirc cl24E1Circuit).toMvPoly = target := by
  have hwf : cl24E1Circuit.WellFormed := ⟨rfl, fun i hi => by
    have : i < 8 := hi; interval_cases i <;> rfl⟩
  have hsp := rescaleKMonoCirc_spec cl24E1Circuit hwf
  refine ⟨fun heq => by
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) ℤ => p.coeff (Finsupp.single 0 1)) heq
    have hne : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    have hlhs : (MvPolynomial.C (2 : ℤ) * MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1).coeff
        (Finsupp.single 0 1) = 2 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      simp [hne]
    have hrhs : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).coeff
        (Finsupp.single 0 1) = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      simp [hne]
    rw [hlhs, hrhs] at h0; omega, hsp.1, hsp.2.1, ?_⟩
  rw [hsp.2.2]
  let eps : PosLaurent ℤ := PosLaurent.term 1 1 zero_le_one
  have heps := val_eq_of_lt_and_pos (p := eps) (v := 1)
    (fun e he => by
      change (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)).coeff e = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (ne_of_lt he)])
    (by
      change 0 < (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)).coeff 1
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; omega)
  have hlc : (leadCoeff eps).1 = 1 := by
    rw [heps.2]; change (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)).coeff 1 = 1
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hcirc : cl24E1Circuit.toMvPoly =
      MvPolynomial.C eps * MvPolynomial.X 0 +
        MvPolynomial.C eps * (MvPolynomial.C eps * MvPolynomial.X 0 + MvPolynomial.X 1) := by
    simp [cl24E1Circuit, KMonoCirc.toMvPoly, evalKMonoGates, KMonoGate.toMvPoly, KMonoWire.toMvPoly, eps]
  rw [hcirc]
  have hX0 : polyVal (MvPolynomial.C eps * MvPolynomial.X 0 : MvPolynomial (Fin 2) (PosLaurent ℤ)) = (1 : ℤ) := by
    rw [polyVal_mul, polyVal_C, polyVal_X, heps.1]; rfl
  have hb_lt : polyVal (MvPolynomial.X 1 : MvPolynomial (Fin 2) (PosLaurent ℤ)) <
      polyVal (MvPolynomial.C eps * MvPolynomial.X 0 : MvPolynomial (Fin 2) (PosLaurent ℤ)) := by
    rw [hX0, polyVal_X]; exact WithTop.coe_lt_coe.mpr (by omega)
  have hb_val : polyVal (MvPolynomial.C eps * MvPolynomial.X 0 + MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (PosLaurent ℤ)) = (0 : ℤ) := by
    rw [polyVal_add, hX0, polyVal_X]; exact min_eq_right (WithTop.coe_le_coe.mpr zero_le_one)
  have ht2 : polyVal (MvPolynomial.C eps * (MvPolynomial.C eps * MvPolynomial.X 0 + MvPolynomial.X 1) :
      MvPolynomial (Fin 2) (PosLaurent ℤ)) = (1 : ℤ) := by
    rw [polyVal_mul, polyVal_C, heps.1, hb_val]; rfl
  rw [leadPoly_add_eq (hX0.trans ht2.symm), leadPoly_mul, leadPoly_mul, leadPoly_C, hlc,
    map_one, one_mul, one_mul, leadPoly_X, leadPoly_add_gt hb_lt, leadPoly_X]

/-- **`[CL24-E7]` Dead-Literal Counterexample Under `packWitnessLiterals`:**
`g(x, y, ȳ) = ε⁻¹ y ȳ + x` has convergent Boolean sum `2 x` yet formal `polyVal g = -1 < 0`. -/
theorem cl24_e7_packWitness_dead_literal_counterexample :
    let epsInv : PosLaurent ℤ := PosLaurent.term (-1) 1 zero_le_one
    let g : MvPolynomial (Fin 3) (PosLaurent ℤ) :=
      MvPolynomial.C epsInv * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0
    let evalLit (b : Bool) : MvPolynomial (Fin 1) (PosLaurent ℤ) :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 3 => match i.val with
        | 0 => (MvPolynomial.X 0 : MvPolynomial (Fin 1) (PosLaurent ℤ))
        | 1 => if b then 1 else 0 | _ => if b then 0 else 1) g
    polyVal g = (-1 : ℤ) ∧
    IsBorderApprox (evalLit false + evalLit true) (MvPolynomial.C 2 * MvPolynomial.X 0) := by
  intro epsInv g evalLit
  have hvi := (val_eq_of_lt_and_pos (p := epsInv) (v := -1)
    (fun e he => by
      change (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)).coeff e = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (ne_of_lt he)])
    (by
      change 0 < (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)).coeff (-1)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; omega)).1
  have hsum : evalLit false + evalLit true =
      MvPolynomial.map ofNN (MvPolynomial.X 0 + MvPolynomial.X 0) := by
    dsimp [evalLit, g]; simp [map_add]
  refine ⟨by
    dsimp [g]
    rw [polyVal_add, polyVal_mul, polyVal_mul, polyVal_C, polyVal_X, polyVal_X, polyVal_X, hvi]
    change min (((-1 : ℤ) : WithTop ℤ) + 0 + 0) (0 : ℤ) = (-1 : ℤ)
    rw [show ((-1 : ℤ) : WithTop ℤ) + 0 + 0 = ((-1 : ℤ) : WithTop ℤ) from rfl]
    exact min_eq_left (WithTop.coe_le_coe.mpr (by omega)), ?_⟩
  rw [hsum, show (MvPolynomial.C (2 : ℤ) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) =
    MvPolynomial.map nnToRing (MvPolynomial.X 0 + MvPolynomial.X 0) by
      rw [map_add, MvPolynomial.map_X, show (2 : ℤ) = 1 + 1 from rfl, map_add, map_one, add_mul, one_mul]]
  exact isBorderApprox_map_ofNN _

/-- **`[CL24-E7]` Realizable-Support Guard Repair:**
When every monomial in `g.support` is realized by some `b : Fin w → Bool`, convergence of the
`packWitnessLiterals` hypercube sum implies `0 ≤ polyVal g`. -/
theorem cl24_e7_packWitness_realizable_guard {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {N w : Nat} (g : MvPolynomial (Fin (N + 2 * w)) (PosLaurent K))
    (hreal : ∀ m ∈ g.support, ∃ b : Fin w → Bool,
      ∀ j : Fin w, (b j = false → m ⟨N + j.val, by omega⟩ = 0) ∧
        (b j = true → m ⟨N + w + j.val, by omega⟩ = 0))
    (hconv : (0 : WithTop ℤ) ≤ polyVal (∑ b : Fin w → Bool,
      MvPolynomial.eval₂Hom MvPolynomial.C (fun idx : Fin (N + 2 * w) =>
        if h : idx.val < N then MvPolynomial.X ⟨idx.val, h⟩
        else if h2 : idx.val - N < w then if b ⟨idx.val - N, h2⟩ then 1 else 0
        else if b ⟨idx.val - N - w, by omega⟩ then 0 else 1) g)) :
    (0 : WithTop ℤ) ≤ polyVal g := by
  unfold polyVal; refine Finset.le_inf fun m hm => ?_
  obtain ⟨b, hb⟩ := hreal m hm
  let evalB (b' : Fin w → Bool) := MvPolynomial.eval₂Hom MvPolynomial.C (fun idx : Fin (N + 2 * w) =>
    if h : idx.val < N then (MvPolynomial.X ⟨idx.val, h⟩ : MvPolynomial (Fin N) (PosLaurent K))
    else if h2 : idx.val - N < w then if b' ⟨idx.val - N, h2⟩ then 1 else 0
    else if b' ⟨idx.val - N - w, by omega⟩ then 0 else 1) g
  have h1 : (0 : WithTop ℤ) ≤ polyVal (evalB b) := by
    change (0 : WithTop ℤ) ≤ polyVal (∑ b' : Fin w → Bool, evalB b') at hconv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), polyVal_add] at hconv
    exact le_trans hconv (min_le_left _ _)
  let projX (m' : Fin (N + 2 * w) →₀ ℕ) :=
    Finsupp.comapDomain (Fin.castAdd (2 * w)) m' (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
  have hmt : (MvPolynomial.eval₂Hom MvPolynomial.C (fun idx : Fin (N + 2 * w) =>
      if h : idx.val < N then (MvPolynomial.X ⟨idx.val, h⟩ : MvPolynomial (Fin N) (PosLaurent K))
      else if h2 : idx.val - N < w then if b ⟨idx.val - N, h2⟩ then 1 else 0
      else if b ⟨idx.val - N - w, by omega⟩ then 0 else 1)
      (MvPolynomial.monomial m (g.coeff m))).coeff (projX m) = g.coeff m := by
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod,
      ← Finset.prod_filter_mul_prod_filter_not m.support (fun j => j.val < N)]
    have htail : (∏ j ∈ m.support.filter (fun j => ¬ j.val < N),
        (if h : j.val < N then (MvPolynomial.X ⟨j.val, h⟩ : MvPolynomial (Fin N) (PosLaurent K))
         else if h2 : j.val - N < w then if b ⟨j.val - N, h2⟩ then 1 else 0
         else if b ⟨j.val - N - w, by omega⟩ then 0 else 1) ^ m j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hnz : m j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1
      have hnot : ¬ j.val < N := (Finset.mem_filter.mp hj).2
      simp only [hnot, ↓reduceDIte]
      split_ifs with h2 hb1 hb2
      · simp
      · exact absurd (show m j = 0 from (show j = ⟨N + (j.val - N), by omega⟩ from Fin.ext (by dsimp; omega)) ▸
          (hb ⟨j.val - N, h2⟩).1 (Bool.eq_false_iff.mpr hb1)) hnz
      · exact absurd (show m j = 0 from (show j = ⟨N + w + (j.val - N - w), by omega⟩ from Fin.ext (by dsimp; omega)) ▸
          (hb ⟨j.val - N - w, by omega⟩).2 hb2) hnz
      · simp
    rw [htail, mul_one]
    have hp : (∏ j ∈ m.support.filter (fun j => j.val < N),
        (if h : j.val < N then (MvPolynomial.X ⟨j.val, h⟩ : MvPolynomial (Fin N) (PosLaurent K))
         else if h2 : j.val - N < w then if b ⟨j.val - N, h2⟩ then 1 else 0
         else if b ⟨j.val - N - w, by omega⟩ then 0 else 1) ^ m j) = MvPolynomial.monomial (projX m) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin N))
        (fun j hj => by
          rw [Finsupp.mem_support_iff]
          change m (Fin.castAdd (2 * w) ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ≠ 0
          have h1 : m j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1
          have h2 : Fin.castAdd (2 * w) ⟨j.val, (Finset.mem_filter.mp hj).2⟩ = j := Fin.ext rfl
          rwa [h2])
        (fun a _ b _ h => Fin.ext (by simpa using h))
        (fun i hi => ⟨Fin.castAdd (2 * w) i, Finset.mem_filter.mpr ⟨by
          rw [Finsupp.mem_support_iff] at hi ⊢; exact hi, i.isLt⟩, Fin.ext rfl⟩)
        (fun j hj => by
          have hlt : j.val < N := (Finset.mem_filter.mp hj).2
          simp only [hlt, ↓reduceDIte]
          change _ ^ m j = _ ^ m (Fin.castAdd (2 * w) ⟨j.val, hlt⟩)
          congr 1)
    rw [hp, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  have hle := le_trans h1 (polyVal_le_coeff (evalB b) (projX m))
  have hc : (evalB b).coeff (projX m) = ∑ m' ∈ g.support, (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun idx : Fin (N + 2 * w) =>
        if h : idx.val < N then (MvPolynomial.X ⟨idx.val, h⟩ : MvPolynomial (Fin N) (PosLaurent K))
        else if h2 : idx.val - N < w then if b ⟨idx.val - N, h2⟩ then 1 else 0
        else if b ⟨idx.val - N - w, by omega⟩ then 0 else 1)
      (MvPolynomial.monomial m' (g.coeff m'))).coeff (projX m) := by
    dsimp only [evalB]
    conv_lhs => rw [g.as_sum, map_sum, MvPolynomial.coeff_sum]
  rw [hc, ← Finset.add_sum_erase _ _ hm, hmt, val_add] at hle
  exact le_trans hle (min_le_left _ _)

/-- **`[CL24-E8]` Zero-Target Boundary Witness (`f₀ = 0`):**
`P = ε x₀` border-approximates `0` (`polyVal P = 1 > 0`), yet `leadPoly P = x₀ ≠ 0`. -/
theorem cl24_e8_zero_target_witness :
    let eps : PosLaurent ℤ := PosLaurent.term 1 1 zero_le_one
    let P : MvPolynomial (Fin 1) (PosLaurent ℤ) := MvPolynomial.C eps * MvPolynomial.X 0
    IsBorderApprox P 0 ∧ polyVal P = (1 : ℤ) ∧ leadPoly P = MvPolynomial.X 0 ∧
      leadPoly P ≠ (0 : MvPolynomial (Fin 1) ℤ) := by
  intro eps P
  have he := val_eq_of_lt_and_pos (p := eps) (v := 1)
    (fun e he => by
      change (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)).coeff e = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (ne_of_lt he)])
    (by
      change 0 < (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)).coeff 1
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; omega)
  have hlc : (leadCoeff eps).1 = 1 := by
    rw [he.2]; change (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)).coeff 1 = 1
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hvp : polyVal P = (1 : ℤ) := by dsimp [P]; rw [polyVal_mul, polyVal_C, polyVal_X, he.1]; rfl
  have hlp : leadPoly P = MvPolynomial.X 0 := by
    dsimp [P]; rw [leadPoly_mul, leadPoly_C, hlc, map_one, one_mul, leadPoly_X]
  exact ⟨⟨by rw [hvp]; exact WithTop.coe_le_coe.mpr zero_le_one,
    sliceAt_eq_zero_of_lt (by rw [hvp]; exact WithTop.coe_lt_coe.mpr zero_lt_one)⟩,
    hvp, hlp, hlp.symm ▸ MvPolynomial.X_ne_zero 0⟩

section ParseTreeReduction
open scoped BigOperators
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.WeaklySkewAndABPEquivCore
open PNP.MultDisjointCircuitEquivCore

/-- Exact equivalence between summing over the enumerated list `allAssignments w` and summing over
the finite type `Assignment w = Fin w → Bool`. -/
theorem allAssignments_sum_eq_finset_sum {S : Type} [CommRing S] :
    ∀ (w : Nat) (f : (Fin w → Bool) → S),
      ((allAssignments w).map f).sum = ∑ e : (Fin w → Bool), f e
  | 0, f => by
      simp only [allAssignments, List.map_singleton, List.sum_singleton]
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
        ext e; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [huniv, Finset.sum_singleton]
  | w + 1, f => by
      simp only [allAssignments, List.map_append, List.sum_append, List.map_map]
      rw [allAssignments_sum_eq_finset_sum w (f ∘ consAssign false),
        allAssignments_sum_eq_finset_sum w (f ∘ consAssign true)]
      have heq : (∑ e : (Fin (w + 1) → Bool), f e) =
          ∑ p : Bool × (Fin w → Bool), f (consAssign p.1 p.2) := by
        symm
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (w + 1) => Bool)) _ _ fun p => ?_
        congr 1
      rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl

/-! ## Section 2: Inline Malod–Portier Parse-Tree Reduction (`inVNP_exists_uniformSimpleABP`) -/

private theorem gatesValidFrom_getElem_s2 {F : Type} {n : Nat} :
    ∀ (gs : List (ArithGate F n)) (idx k : Nat) (hk : k < gs.length),
      ArithDAG.gatesValidFrom idx gs = true → (gs[k]'hk).valid (idx + k) = true
  | _ :: _, idx, 0, _, h => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at h; simpa using h.1
  | _ :: gs, idx, k + 1, hk, h => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at h
      have ih := gatesValidFrom_getElem_s2 gs (idx + 1) k (by simp at hk; omega) h.2
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih

private theorem evalWires_getD_eq_s2 {R S : Type} [CommRing R] [CommRing S] {M : Nat}
    (D : ArithDAG R M) (hval : ArithDAG.gatesValidFrom 0 D.gates = true)
    (ι : R →+* S) (x : Fin M → S) (k : Nat) (hk : k < D.gates.length) :
    (ArithDAG.evalWires ι x D.gates).getD k 0 =
      match D.gates[k]'hk with
      | .const c => ι c
      | .var i => x i
      | .add u v =>
          (ArithDAG.evalWires ι x D.gates).getD u 0 + (ArithDAG.evalWires ι x D.gates).getD v 0
      | .mul u v =>
          (ArithDAG.evalWires ι x D.gates).getD u 0 * (ArithDAG.evalWires ι x D.gates).getD v 0 := by
  have hsplit : D.gates = (D.gates.take k ++ [D.gates[k]'hk]) ++ D.gates.drop (k + 1) := by
    conv_lhs => rw [(List.take_append_drop k D.gates).symm]
    rw [List.drop_eq_getElem_cons hk]; simp
  have htk : (D.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hpref : (ArithDAG.evalWires ι x D.gates).getD k 0 =
      (D.gates[k]'hk).evalStep ι x (ArithDAG.evalWires ι x (D.gates.take k)) := by
    conv_lhs => rw [hsplit]
    rw [evalWires_getD_append_left ι x (D.gates.take k ++ [D.gates[k]'hk]) (D.gates.drop (k + 1))
      (by rw [List.length_append, List.length_singleton, htk]; omega)]
    have hsnoc : ArithDAG.evalWires ι x (D.gates.take k ++ [D.gates[k]'hk]) =
        ArithDAG.evalWires ι x (D.gates.take k) ++
          [(D.gates[k]'hk).evalStep ι x (ArithDAG.evalWires ι x (D.gates.take k))] := by
      unfold ArithDAG.evalWires; rw [List.foldl_append]; rfl
    rw [hsnoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [ArithDAG.evalWires_length, htk])]
    simp [ArithDAG.evalWires_length, htk]
  have htake_u : ∀ u < k, (ArithDAG.evalWires ι x (D.gates.take k)).getD u 0 =
      (ArithDAG.evalWires ι x D.gates).getD u 0 := fun u hu => by
    conv_rhs => rw [(List.take_append_drop k D.gates).symm]
    exact (evalWires_getD_append_left ι x (D.gates.take k) (D.gates.drop k) (by rw [htk]; exact hu)).symm
  have hgv : (D.gates[k]'hk).valid k = true := by
    simpa using gatesValidFrom_getElem_s2 D.gates 0 k hk hval
  rw [hpref]
  cases hg : D.gates[k]'hk with
  | const c => rfl
  | var i => rfl
  | add u v =>
      simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
      simp only [ArithGate.evalStep, htake_u u hgv.1, htake_u v hgv.2]
  | mul u v =>
      simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
      simp only [ArithGate.evalStep, htake_u u hgv.1, htake_u v hgv.2]

private def isAddGate {R : Type} {M : Nat} : ArithGate R M → Bool
  | .add _ _ => true
  | _ => false

private def childSel {R : Type} {M : Nat} (D : ArithDAG R M)
    (ch : Fin D.gates.length → Bool) (m k : Fin D.gates.length) : Bool :=
  match D.gates[m] with
  | .add u v => if ch m then decide (k.val = v) else decide (k.val = u)
  | .mul u v => decide (k.val = u) || decide (k.val = v)
  | _ => false

private def ptInDeg {R : Type} {M : Nat} (D : ArithDAG R M)
    (act ch : Fin D.gates.length → Bool) (k : Fin D.gates.length) : Nat :=
  (Finset.univ.filter fun m : Fin D.gates.length => act m && childSel D ch m k).card

private def isValidParseTree {R : Type} {M : Nat} (D : ArithDAG R M)
    (r : Fin D.gates.length) (act ch : Fin D.gates.length → Bool) : Bool :=
  act r && decide (ptInDeg D act ch r = 0) &&
    (List.finRange D.gates.length).all fun k =>
      (decide (k = r) || decide (ptInDeg D act ch k = if act k then 1 else 0)) &&
      (if act k && isAddGate D.gates[k] then true else !ch k)

private def ptLeafVal {R S : Type} [CommRing R] [CommRing S] {M : Nat} (D : ArithDAG R M)
    (ι : R →+* S) (x : Fin M → S) (act : Fin D.gates.length → Bool) (k : Fin D.gates.length) : S :=
  if act k then
    match D.gates[k] with
    | .const c => ι c
    | .var i => x i
    | _ => 1
  else 1

private theorem isValidParseTree_iff {R : Type} {M : Nat} (D : ArithDAG R M)
    (r : Fin D.gates.length) (act ch : Fin D.gates.length → Bool) :
    isValidParseTree D r act ch = true ↔
      act r = true ∧ ptInDeg D act ch r = 0 ∧
      (∀ k : Fin D.gates.length, k ≠ r → ptInDeg D act ch k = if act k then 1 else 0) ∧
      (∀ k : Fin D.gates.length, (act k = false ∨ isAddGate D.gates[k] = false) → ch k = false) := by
  unfold isValidParseTree
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_true_left, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨har, hdeg0⟩, hall⟩
    refine ⟨har, hdeg0, fun k hne => (hall k).1.resolve_left hne, fun k hor => ?_⟩
    have hc := (hall k).2
    cases ha : act k <;> cases hg : isAddGate D.gates[k] <;> simp_all
  · rintro ⟨har, hdeg0, hdeg, hch⟩
    refine ⟨⟨har, hdeg0⟩, fun k => ⟨?_, ?_⟩⟩
    · by_cases hkr : k = r
      · exact Or.inl hkr
      · exact Or.inr (hdeg k hkr)
    · cases ha : act k <;> cases hg : isAddGate D.gates[k]
      · simp [hch k (Or.inl ha)]
      · simp [hch k (Or.inl ha)]
      · simp [hch k (Or.inr hg)]
      · simp

private theorem childSel_lt_and_uses {R : Type} {M : Nat} (D : ArithDAG R M)
    (hval : ArithDAG.gatesValidFrom 0 D.gates = true) (ch : Fin D.gates.length → Bool)
    (m k : Fin D.gates.length) (h : childSel D ch m k = true) :
    k.val < m.val ∧ gateUsesWire k.val D.gates[m] = true := by
  have hgv : D.gates[m].valid m.val = true := by
    simpa using gatesValidFrom_getElem_s2 D.gates 0 m.val m.isLt hval
  unfold childSel at h
  cases hg : D.gates[m] with
  | const _ | var _ => simp [hg] at h
  | add u v =>
      simp only [hg] at h
      simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
      cases hcm : ch m <;> simp only [hcm, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      · exact ⟨h ▸ hgv.1, by simp [gateUsesWire, h]⟩
      · exact ⟨h ▸ hgv.2, by simp [gateUsesWire, h]⟩
  | mul u v =>
      simp only [hg, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
      rcases h with rfl | rfl
      · exact ⟨hgv.1, by simp [gateUsesWire]⟩
      · exact ⟨hgv.2, by simp [gateUsesWire]⟩

private theorem parseTree_active_subset_reach {R : Type} {M : Nat} (D : ArithDAG R M)
    (hval : ArithDAG.gatesValidFrom 0 D.gates = true)
    (r : Fin D.gates.length) (act ch : Fin D.gates.length → Bool)
    (hv : isValidParseTree D r act ch = true) :
    ∀ m : Fin D.gates.length, act m = true → m.val ∈ reachGates D r.val := by
  by_contra hnot; push Not at hnot; obtain ⟨m₁, hm1a, hm1n⟩ := hnot
  let S : Finset (Fin D.gates.length) :=
    Finset.univ.filter fun m => act m = true ∧ m.val ∉ reachGates D r.val
  have hne : S.Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1a, hm1n⟩⟩
  set m₀ : Fin D.gates.length := S.max' hne
  obtain ⟨hm0a, hm0n⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hm0_ne_r : m₀ ≠ r := fun heq =>
    hm0n (by change m₀.val ∈ reachGates D r.val; rw [heq]; exact mem_reachGates_self D r.isLt)
  have hdeg1 : ptInDeg D act ch m₀ = 1 := by
    rw [((isValidParseTree_iff D r act ch).mp hv).2.2.1 m₀ hm0_ne_r, hm0a]; rfl
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by unfold ptInDeg at hdeg1; rw [hdeg1]; exact Nat.zero_lt_one)
  have hp2 := (Finset.mem_filter.mp hp).2; simp only [Bool.and_eq_true] at hp2
  obtain ⟨hlt, huse⟩ := childSel_lt_and_uses D hval ch p m₀ hp2.2
  have hp_reach : p.val ∈ reachGates D r.val := by
    by_contra hpnot
    have hle : p ≤ m₀ := Finset.le_max' S p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2.1, hpnot⟩)
    have hvl : p.val ≤ m₀.val := hle; omega
  exact hm0n (mem_reachGates_of_usesWire D hval r.isLt hp_reach p.isLt huse)

private theorem ptInDeg_eq_zero_of_disj {R : Type} {M : Nat} (D : ArithDAG R M)
    (hval : ArithDAG.gatesValidFrom 0 D.gates = true)
    (r : Fin D.gates.length) (act ch : Fin D.gates.length → Bool)
    (hsub : ∀ m : Fin D.gates.length, act m = true → m.val ∈ reachGates D r.val)
    (k : Fin D.gates.length) (hk : k.val ∉ reachGates D r.val) :
    ptInDeg D act ch k = 0 := by
  unfold ptInDeg; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hmc; simp only [Bool.and_eq_true] at hmc
  have ⟨_, huse⟩ := childSel_lt_and_uses D hval ch m k hmc.2
  exact hk (mem_reachGates_of_usesWire D hval r.isLt (hsub m hmc.1) m.isLt huse)

private theorem pt_leaf_sum_eq {R S : Type} [CommRing R] [CommRing S] {M : Nat}
    (D : ArithDAG R M) (hval : ArithDAG.gatesValidFrom 0 D.gates = true)
    (ι : R →+* S) (x : Fin M → S) (r : Fin D.gates.length)
    (hreach : reachGates D r.val = {r.val}) (hnoAdd : isAddGate D.gates[r] = false)
    (hnoChild : ∀ ch k, childSel D ch r k = false) :
    (∑ p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool),
      if isValidParseTree D r p.1 p.2 then ∏ k, ptLeafVal D ι x p.1 k else 0) =
      ptLeafVal D ι x (fun _ => true) r := by
  let p₀ : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) :=
    (fun m => decide (m = r), fun _ => false)
  have hp0_val : isValidParseTree D r p₀.1 p₀.2 = true := by
    rw [isValidParseTree_iff]
    have hdeg0 : ∀ k, ptInDeg D p₀.1 p₀.2 k = 0 := fun k => by
      unfold ptInDeg; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _ hm; simp only [p₀, Bool.and_eq_true, decide_eq_true_eq] at hm
      rcases hm with ⟨rfl, hcs⟩; rw [hnoChild] at hcs; cases hcs
    refine ⟨by simp [p₀], hdeg0 r, fun k hne => by simp [p₀, hne, hdeg0 k], fun _ _ => rfl⟩
  rw [Finset.sum_eq_single p₀]
  · rw [ite_eq_left hp0_val, Finset.prod_eq_single r]
    · simp [ptLeafVal, p₀]
    · intro k _ hne; simp [ptLeafVal, p₀, hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro p _ hne; apply ite_eq_right; intro hv
    have hsub := parseTree_active_subset_reach D hval r p.1 p.2 hv
    have hv' := (isValidParseTree_iff D r p.1 p.2).mp hv
    apply hne; apply Prod.ext
    · funext m; by_cases hmr : m = r
      · rw [hmr]; simp [p₀, hv'.1]
      · simp only [p₀, hmr, decide_false]
        cases hm : p.1 m with
        | false => rfl
        | true =>
            have hmem := hsub m hm; rw [hreach, Finset.mem_singleton] at hmem
            exact absurd (Fin.ext hmem) hmr
    · funext m; by_cases hmr : m = r
      · rw [hmr]; exact hv'.2.2.2 r (Or.inr hnoAdd)
      · apply hv'.2.2.2 m; left
        cases hm : p.1 m with
        | false => rfl
        | true =>
            have hmem := hsub m hm; rw [hreach, Finset.mem_singleton] at hmem
            exact absurd (Fin.ext hmem) hmr
  · intro h; exact absurd (Finset.mem_univ p₀) h

/-- Exact parse-tree sum decomposition of a multiplicatively disjoint arithmetic DAG. -/
theorem mdDAG_evalWires_eq_sum_parseTrees {R S : Type} [CommRing R] [CommRing S] {M : Nat}
    (D : ArithDAG R M) (hmd : dagIsMultDisjoint D = true) (ι : R →+* S) (x : Fin M → S) :
    ∀ (r : Fin D.gates.length),
      (ArithDAG.evalWires ι x D.gates).getD r.val 0 =
        ∑ p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool),
          if isValidParseTree D r p.1 p.2 then ∏ k, ptLeafVal D ι x p.1 k else 0 := by
  obtain ⟨⟨hval, _⟩, hdisj⟩ := (isMultDisjoint_iff D).mp hmd
  intro r
  induction hrv : r.val using Nat.strong_induction_on generalizing r with
  | h rv ih =>
      rw [← hrv, evalWires_getD_eq_s2 D hval ι x r.val r.isLt]
      have hgv : D.gates[r].valid r.val = true := by
        simpa using gatesValidFrom_getElem_s2 D.gates 0 r.val r.isLt hval
      cases hg : D.gates[r] with
      | const c =>
          dsimp only
          have hgr : D.gates[r.val]'r.isLt = .const c := hg
          have hreach : reachGates D r.val = {r.val} := by rw [reachGates_eq_of_lt D hval r.isLt, hgr]
          rw [pt_leaf_sum_eq D hval ι x r hreach (by simp [isAddGate, hg])
            (fun ch k => by unfold childSel; simp [hg])]
          simp [ptLeafVal, hg]
      | var i =>
          dsimp only
          have hgr : D.gates[r.val]'r.isLt = .var i := hg
          have hreach : reachGates D r.val = {r.val} := by rw [reachGates_eq_of_lt D hval r.isLt, hgr]
          rw [pt_leaf_sum_eq D hval ι x r hreach (by simp [isAddGate, hg])
            (fun ch k => by unfold childSel; simp [hg])]
          simp [ptLeafVal, hg]
      | add u v =>
          dsimp only
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          let uF : Fin D.gates.length := ⟨u, by omega⟩
          let vF : Fin D.gates.length := ⟨v, by omega⟩
          rw [ih u (by omega) uF rfl, ih v (by omega) vF rfl]
          have hbranch : ∀ (b : Bool) (cF : Fin D.gates.length), cF.val < r.val →
              (∀ k : Fin D.gates.length,
                childSel D (fun m => if m = r then b else false) r k = decide (k = cF)) →
              (∑ p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool),
                if isValidParseTree D cF p.1 p.2 then ∏ k, ptLeafVal D ι x p.1 k else 0) =
              ∑ p ∈ Finset.univ.filter
                  (fun p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) => p.2 r = b),
                if isValidParseTree D r p.1 p.2 then ∏ k, ptLeafVal D ι x p.1 k else 0 := by
            intro b cF hc_lt hsel_r
            let lift (p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool)) :=
              (fun m => if m = r then true else p.1 m, fun m => if m = r then b else p.2 m)
            have hdeg_lift : ∀ (act ch : Fin D.gates.length → Bool), act r = false →
                ∀ k, ptInDeg D (fun m => if m = r then true else act m)
                  (fun m => if m = r then b else ch m) k =
                  ptInDeg D act ch k + if k = cF then 1 else 0 := fun act ch har k => by
              unfold ptInDeg
              have hset : (Finset.univ.filter fun m =>
                  (if m = r then true else act m) &&
                    childSel D (fun m' => if m' = r then b else ch m') m k) =
                  (if k = cF then {r} else ∅) ∪
                    (Finset.univ.filter fun m => act m && childSel D ch m k) := by
                ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                by_cases hmr : m = r
                · subst m
                  have hsel : childSel D (fun m' => if m' = r then b else ch m') r k =
                      decide (k = cF) := by
                    have h1 := hsel_r k; unfold childSel at h1 ⊢; simp [hg] at h1 ⊢; exact h1
                  rw [ite_eq_left rfl, Bool.true_and, hsel, har, Bool.false_and]
                  by_cases hkc : k = cF <;> simp [hkc]
                · rw [ite_eq_right hmr]
                  have hsel : childSel D (fun m' => if m' = r then b else ch m') m k =
                      childSel D ch m k := by
                    unfold childSel; cases D.gates[m] <;> simp [hmr]
                  rw [hsel]; by_cases hkc : k = cF <;> simp [hkc, hmr]
              rw [hset, Finset.card_union_of_disjoint]
              · by_cases hkc : k = cF <;> simp [hkc, Nat.add_comm]
              · rw [Finset.disjoint_left]; intro m hm1 hm2
                by_cases hkc : k = cF
                · simp [hkc] at hm1; subst hm1; simp [har] at hm2
                · simp [hkc] at hm1
            have hvalid_lift : ∀ p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool),
                isValidParseTree D cF p.1 p.2 = true →
                isValidParseTree D r (lift p).1 (lift p).2 = true := fun p hp => by
              have hsub := parseTree_active_subset_reach D hval cF p.1 p.2 hp
              have hp' := (isValidParseTree_iff D cF p.1 p.2).mp hp
              have hnr : r.val ∉ reachGates D cF.val := fun hr => by
                have := reachGates_le D hval cF.val cF.isLt r.val hr; omega
              have har : p.1 r = false := by
                cases h : p.1 r with | false => rfl | true => exact absurd (hsub r h) hnr
              have hr_deg0 := ptInDeg_eq_zero_of_disj D hval cF p.1 p.2 hsub r hnr
              rw [isValidParseTree_iff]
              refine ⟨by simp [lift], ?_, fun k hne => ?_, fun k hor => ?_⟩
              · rw [hdeg_lift p.1 p.2 har r, hr_deg0,
                  ite_eq_right (fun h => by have := congrArg Fin.val h; omega)]
              · rw [hdeg_lift p.1 p.2 har k]; simp only [lift, hne, ↓reduceIte]
                by_cases hkc : k = cF
                · subst k; rw [hp'.2.1, hp'.1]; simp
                · rw [hp'.2.2.1 k hkc, ite_eq_right hkc, Nat.add_zero]
              · dsimp only [lift] at hor ⊢
                by_cases hkr : k = r
                · rw [hkr] at hor; simp [isAddGate, hg] at hor
                · simp only [hkr, ↓reduceIte] at hor ⊢; exact hp'.2.2.2 k hor
            rw [← Finset.sum_subset (Finset.filter_subset
                (fun p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) =>
                  isValidParseTree D cF p.1 p.2 = true) Finset.univ)]
            · symm
              rw [← Finset.sum_subset (Finset.filter_subset
                  (fun p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) =>
                    isValidParseTree D r p.1 p.2 = true)
                  (Finset.univ.filter fun p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) =>
                    p.2 r = b))]
              · symm; refine Finset.sum_bij (fun p _ => lift p) ?_ ?_ ?_ ?_
                · intro p hp
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [lift]⟩,
                    hvalid_lift p (Finset.mem_filter.mp hp).2⟩
                · intro p₁ hp₁ p₂ hp₂ heq
                  have hsub1 := parseTree_active_subset_reach D hval cF p₁.1 p₁.2 (Finset.mem_filter.mp hp₁).2
                  have hsub2 := parseTree_active_subset_reach D hval cF p₂.1 p₂.2 (Finset.mem_filter.mp hp₂).2
                  have hnr : r.val ∉ reachGates D cF.val := fun hr => by
                    have := reachGates_le D hval cF.val cF.isLt r.val hr; omega
                  have har1 : p₁.1 r = false := by
                    cases h : p₁.1 r with | false => rfl | true => exact absurd (hsub1 r h) hnr
                  have har2 : p₂.1 r = false := by
                    cases h : p₂.1 r with | false => rfl | true => exact absurd (hsub2 r h) hnr
                  have hcr1 := ((isValidParseTree_iff D cF p₁.1 p₁.2).mp
                    (Finset.mem_filter.mp hp₁).2).2.2.2 r (Or.inl har1)
                  have hcr2 := ((isValidParseTree_iff D cF p₂.1 p₂.2).mp
                    (Finset.mem_filter.mp hp₂).2).2.2.2 r (Or.inl har2)
                  apply Prod.ext
                  · funext m; by_cases hmr : m = r
                    · rw [hmr, har1, har2]
                    · have h := congrFun (congrArg Prod.fst heq) m; simpa [lift, hmr] using h
                  · funext m; by_cases hmr : m = r
                    · rw [hmr, hcr1, hcr2]
                    · have h := congrFun (congrArg Prod.snd heq) m; simpa [lift, hmr] using h
                · intro q hq
                  have hqb := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
                  have hqv' := (isValidParseTree_iff D r q.1 q.2).mp (Finset.mem_filter.mp hq).2
                  let p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) :=
                    (fun m => if m = r then false else q.1 m, fun m => if m = r then false else q.2 m)
                  have hlp : lift p = q := by
                    apply Prod.ext
                    · funext m; by_cases hmr : m = r
                      · rw [hmr]; simp [lift, hqv'.1]
                      · simp [lift, p, hmr]
                    · funext m; by_cases hmr : m = r
                      · rw [hmr]; simp [lift, hqb]
                      · simp [lift, p, hmr]
                  have hp_val : isValidParseTree D cF p.1 p.2 = true := by
                    have hdeg_q : ∀ k, ptInDeg D q.1 q.2 k =
                        ptInDeg D p.1 p.2 k + if k = cF then 1 else 0 := fun k => by
                      have h0 := hdeg_lift p.1 p.2 (by simp [p]) k
                      rw [show (fun m => if m = r then true else p.1 m) = q.1 from congrArg Prod.fst hlp,
                        show (fun m => if m = r then b else p.2 m) = q.2 from congrArg Prod.snd hlp] at h0
                      exact h0
                    have hc_ne_r : cF ≠ r := fun h => by have := congrArg Fin.val h; omega
                    have hqc := hqv'.2.2.1 cF hc_ne_r; rw [hdeg_q cF, ite_eq_left rfl] at hqc
                    have hq_c_true : q.1 cF = true := by cases h : q.1 cF <;> simp [h] at hqc; rfl
                    rw [hq_c_true] at hqc; rw [isValidParseTree_iff]
                    refine ⟨by simp [p, hc_ne_r, hq_c_true], by simp at hqc; omega, fun k hkc => ?_,
                      fun k hor => ?_⟩
                    · have hd := hdeg_q k; rw [ite_eq_right hkc, Nat.add_zero] at hd
                      by_cases hkr : k = r
                      · rw [hkr] at hd ⊢; rw [← hd, hqv'.2.1]; simp [p]
                      · simp only [p, hkr, ↓reduceIte, ← hd]; exact hqv'.2.2.1 k hkr
                    · by_cases hkr : k = r
                      · rw [hkr]; simp [p]
                      · simp only [p, hkr, ↓reduceIte] at hor ⊢; exact hqv'.2.2.2 k hor
                  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_val⟩, hlp⟩
                · intro p hp
                  have hpv := (Finset.mem_filter.mp hp).2
                  rw [ite_eq_left hpv, ite_eq_left (hvalid_lift p hpv)]
                  refine Finset.prod_congr rfl fun k _ => ?_
                  by_cases hkr : k = r
                  · rw [hkr]; simp [ptLeafVal, lift, hg]
                  · simp [ptLeafVal, lift, hkr]
              · intro p hp hnot
                exact ite_eq_right fun hv => hnot (Finset.mem_filter.mpr ⟨hp, hv⟩)
            · intro p _ hnot
              exact ite_eq_right fun hv => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
          rw [hbranch false uF hgv.1 (fun k => by unfold childSel; simp [hg, Fin.ext_iff, uF]),
            hbranch true vF hgv.2 (fun k => by unfold childSel; simp [hg, Fin.ext_iff, vF])]
          have hpart := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) => p.2 r = false)
            (f := fun p => if isValidParseTree D r p.1 p.2 then ∏ k, ptLeafVal D ι x p.1 k else 0))
          rw [← hpart]; congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl); ext p; simp
      | mul u v =>
          dsimp only
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          let uF : Fin D.gates.length := ⟨u, by omega⟩
          let vF : Fin D.gates.length := ⟨v, by omega⟩
          have huv_disj : Disjoint (reachGates D u) (reachGates D v) := hdisj r.val r.isLt u v hg
          have hu_in : u ∈ reachGates D u := mem_reachGates_self D uF.isLt
          have hv_in : v ∈ reachGates D v := mem_reachGates_self D vF.isLt
          have hr_not_u : r.val ∉ reachGates D u := fun hr => by
            have := reachGates_le D hval u uF.isLt r.val hr; omega
          have hr_not_v : r.val ∉ reachGates D v := fun hr => by
            have := reachGates_le D hval v vF.isLt r.val hr; omega
          rw [ih u (by omega) uF rfl, ih v (by omega) vF rfl]
          have hfilt_eq : ∀ (cF : Fin D.gates.length),
              (∑ p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool),
                if isValidParseTree D cF p.1 p.2 then ∏ k, ptLeafVal D ι x p.1 k else 0) =
              ∑ p ∈ Finset.univ.filter
                  (fun p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) =>
                    isValidParseTree D cF p.1 p.2 = true), ∏ k, ptLeafVal D ι x p.1 k := fun cF => by
            rw [← Finset.sum_subset (Finset.filter_subset
              (fun p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) =>
                isValidParseTree D cF p.1 p.2 = true) Finset.univ)]
            · exact Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2
            · intro p _ hn; exact ite_eq_right fun hv => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
          rw [hfilt_eq uF, hfilt_eq vF, hfilt_eq r, Finset.sum_mul_sum, ← Finset.sum_product']
          let comb (pq : ((Fin D.gates.length → Bool) × (Fin D.gates.length → Bool)) ×
              ((Fin D.gates.length → Bool) × (Fin D.gates.length → Bool))) :
              (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) :=
            (fun m => decide (m = r) || pq.1.1 m || pq.2.1 m, fun m => pq.1.2 m || pq.2.2 m)
          have hdeg_comb : ∀ (p q : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool)),
              isValidParseTree D uF p.1 p.2 = true → isValidParseTree D vF q.1 q.2 = true →
              ∀ k, ptInDeg D (comb (p, q)).1 (comb (p, q)).2 k =
                ptInDeg D p.1 p.2 k + ptInDeg D q.1 q.2 k + (if k = uF ∨ k = vF then 1 else 0) := by
            intro p q hp hq k
            have hsu := parseTree_active_subset_reach D hval uF p.1 p.2 hp
            have hsv := parseTree_active_subset_reach D hval vF q.1 q.2 hq
            have hp' := (isValidParseTree_iff D uF p.1 p.2).mp hp
            have hq' := (isValidParseTree_iff D vF q.1 q.2).mp hq
            unfold ptInDeg
            let Su := Finset.univ.filter fun m => p.1 m && childSel D p.2 m k
            let Sv := Finset.univ.filter fun m => q.1 m && childSel D q.2 m k
            let Sr : Finset (Fin D.gates.length) := if k = uF ∨ k = vF then {r} else ∅
            have hset : (Finset.univ.filter fun m =>
                (comb (p, q)).1 m && childSel D (comb (p, q)).2 m k) = (Su ∪ Sv) ∪ Sr := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Su, Sv, Sr]
              by_cases hmr : m = r
              · subst m
                have hp0 : p.1 r = false := by
                  cases h : p.1 r with | false => rfl | true => exact absurd (hsu r h) hr_not_u
                have hq0 : q.1 r = false := by
                  cases h : q.1 r with | false => rfl | true => exact absurd (hsv r h) hr_not_v
                have hsel : childSel D (comb (p, q)).2 r k = decide (k = uF ∨ k = vF) := by
                  unfold childSel; simp [hg, Fin.ext_iff, uF, vF]
                simp [comb, hp0, hq0, hsel]; by_cases hkv : k = uF ∨ k = vF <;> simp [hkv]
              · have hnotSr : m ∉ (if k = uF ∨ k = vF then ({r} : Finset _) else ∅) := by
                  by_cases hkv : k = uF ∨ k = vF <;> simp [hkv, hmr]
                simp only [hnotSr, or_false]
                by_cases hpu : p.1 m = true
                · have hqv0 : q.1 m = false := by
                    cases h : q.1 m with
                    | false => rfl
                    | true => exact absurd (hsv m h) (Finset.disjoint_left.mp huv_disj (hsu m hpu))
                  have hqc0 := hq'.2.2.2 m (Or.inl hqv0)
                  have hsel : childSel D (comb (p, q)).2 m k = childSel D p.2 m k := by
                    unfold childSel; cases D.gates[m] <;> simp [comb, hqc0]
                  simp [comb, hmr, hpu, hqv0, hsel]
                · have hpu0 : p.1 m = false := Bool.eq_false_iff.mpr hpu
                  have hpc0 := hp'.2.2.2 m (Or.inl hpu0)
                  have hsel : childSel D (comb (p, q)).2 m k = childSel D q.2 m k := by
                    unfold childSel; cases D.gates[m] <;> simp [comb, hpc0]
                  simp [comb, hmr, hpu0, hsel]
            have hdisj_uv : Disjoint Su Sv := by
              rw [Finset.disjoint_left]; intro m hm1 hm2
              have h1 := (Finset.mem_filter.mp hm1).2; simp only [Bool.and_eq_true] at h1
              have h2 := (Finset.mem_filter.mp hm2).2; simp only [Bool.and_eq_true] at h2
              exact Finset.disjoint_left.mp huv_disj (hsu m h1.1) (hsv m h2.1)
            have hdisj_r : Disjoint (Su ∪ Sv) Sr := by
              rw [Finset.disjoint_right]; intro m hmS hmUV
              have hmr : m = r := by by_cases hkv : k = uF ∨ k = vF <;> simp [Sr, hkv] at hmS; exact hmS
              subst m
              rcases Finset.mem_union.mp hmUV with hm1 | hm2
              · have h1 := (Finset.mem_filter.mp hm1).2; simp only [Bool.and_eq_true] at h1
                exact hr_not_u (hsu r h1.1)
              · have h2 := (Finset.mem_filter.mp hm2).2; simp only [Bool.and_eq_true] at h2
                exact hr_not_v (hsv r h2.1)
            rw [hset, Finset.card_union_of_disjoint hdisj_r, Finset.card_union_of_disjoint hdisj_uv]
            congr 1; by_cases hkv : k = uF ∨ k = vF <;> simp [Sr, hkv]
          have hvalid_comb : ∀ p q, isValidParseTree D uF p.1 p.2 = true →
              isValidParseTree D vF q.1 q.2 = true →
              isValidParseTree D r (comb (p, q)).1 (comb (p, q)).2 = true := by
            intro p q hp hq
            have hsu := parseTree_active_subset_reach D hval uF p.1 p.2 hp
            have hsv := parseTree_active_subset_reach D hval vF q.1 q.2 hq
            have hp' := (isValidParseTree_iff D uF p.1 p.2).mp hp
            have hq' := (isValidParseTree_iff D vF q.1 q.2).mp hq
            rw [isValidParseTree_iff]
            refine ⟨by simp [comb], ?_, fun k hne => ?_, fun k hor => ?_⟩
            · rw [hdeg_comb p q hp hq r, ptInDeg_eq_zero_of_disj D hval uF p.1 p.2 hsu r hr_not_u,
                ptInDeg_eq_zero_of_disj D hval vF q.1 q.2 hsv r hr_not_v,
                ite_eq_right (by rintro (h | h) <;> have := congrArg Fin.val h <;> dsimp [uF, vF] at this <;> omega)]
            · rw [hdeg_comb p q hp hq k]; simp only [comb, hne, decide_false, Bool.false_or]
              by_cases hku : k = uF
              · subst k
                have hq0 : q.1 uF = false := by
                  cases h : q.1 uF with
                  | false => rfl
                  | true => exact absurd (hsv uF h) (Finset.disjoint_left.mp huv_disj hu_in)
                have hdv0 := ptInDeg_eq_zero_of_disj D hval vF q.1 q.2 hsv uF
                  (Finset.disjoint_left.mp huv_disj hu_in)
                rw [hp'.2.1, hdv0, hp'.1, hq0]; simp
              · by_cases hkv : k = vF
                · subst k
                  have hp0 : p.1 vF = false := by
                    cases h : p.1 vF with
                    | false => rfl
                    | true => exact absurd (hsu vF h) (Finset.disjoint_right.mp huv_disj hv_in)
                  have hdu0 := ptInDeg_eq_zero_of_disj D hval uF p.1 p.2 hsu vF
                    (Finset.disjoint_right.mp huv_disj hv_in)
                  rw [hdu0, hq'.2.1, hp0, hq'.1]; simp
                · rw [ite_eq_right (by push Not; exact ⟨hku, hkv⟩), Nat.add_zero,
                    hp'.2.2.1 k hku, hq'.2.2.1 k hkv]
                  cases hpk : p.1 k <;> cases hqk : q.1 k
                  · rfl
                  · rfl
                  · rfl
                  · exact absurd (hsv k hqk) (Finset.disjoint_left.mp huv_disj (hsu k hpk))
            · dsimp only [comb] at hor ⊢
              rcases hor with hfa | hfg
              · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfa
                rw [hp'.2.2.2 k (Or.inl hfa.1.2), hq'.2.2.2 k (Or.inl hfa.2)]; rfl
              · rw [hp'.2.2.2 k (Or.inr hfg), hq'.2.2.2 k (Or.inr hfg)]; rfl
          refine Finset.sum_bij (fun pq _ => comb pq) ?_ ?_ ?_ ?_
          · intro pq hpq; rw [Finset.mem_product] at hpq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hvalid_comb pq.1 pq.2 (Finset.mem_filter.mp hpq.1).2 (Finset.mem_filter.mp hpq.2).2⟩
          · intro a ha b hb heq
            rw [Finset.mem_product] at ha hb
            have hsuA := parseTree_active_subset_reach D hval uF a.1.1 a.1.2 (Finset.mem_filter.mp ha.1).2
            have hsvA := parseTree_active_subset_reach D hval vF a.2.1 a.2.2 (Finset.mem_filter.mp ha.2).2
            have hsuB := parseTree_active_subset_reach D hval uF b.1.1 b.1.2 (Finset.mem_filter.mp hb.1).2
            have hsvB := parseTree_active_subset_reach D hval vF b.2.1 b.2.2 (Finset.mem_filter.mp hb.2).2
            have ha1' := (isValidParseTree_iff D uF a.1.1 a.1.2).mp (Finset.mem_filter.mp ha.1).2
            have ha2' := (isValidParseTree_iff D vF a.2.1 a.2.2).mp (Finset.mem_filter.mp ha.2).2
            have hb1' := (isValidParseTree_iff D uF b.1.1 b.1.2).mp (Finset.mem_filter.mp hb.1).2
            have hb2' := (isValidParseTree_iff D vF b.2.1 b.2.2).mp (Finset.mem_filter.mp hb.2).2
            have hinj_side : ∀ (S1 S2 : Finset Nat)
                (pA qA pB qB : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool)),
                Disjoint S1 S2 → r.val ∉ S1 →
                (∀ m, pA.1 m = true → m.val ∈ S1) → (∀ m, qA.1 m = true → m.val ∈ S2) →
                (∀ m, pB.1 m = true → m.val ∈ S1) → (∀ m, qB.1 m = true → m.val ∈ S2) →
                (∀ m, pA.1 m = false → pA.2 m = false) → (∀ m, qA.1 m = false → qA.2 m = false) →
                (∀ m, pB.1 m = false → pB.2 m = false) → (∀ m, qB.1 m = false → qB.2 m = false) →
                (∀ m, (decide (m = r) || pA.1 m || qA.1 m) = (decide (m = r) || pB.1 m || qB.1 m)) →
                (∀ m, (pA.2 m || qA.2 m) = (pB.2 m || qB.2 m)) → pA = pB := by
              intro S1 S2 pA qA pB qB hd hrn hpA hqA hpB hqB hcPA hcQA hcPB hcQB he1 he2
              apply Prod.ext
              · funext m; by_cases hm : m.val ∈ S1
                · have hmr : m ≠ r := fun h => hrn (h ▸ hm)
                  have hq1 : qA.1 m = false := by
                    cases h : qA.1 m with
                    | false => rfl | true => exact absurd (hqA m h) (Finset.disjoint_left.mp hd hm)
                  have hq2 : qB.1 m = false := by
                    cases h : qB.1 m with
                    | false => rfl | true => exact absurd (hqB m h) (Finset.disjoint_left.mp hd hm)
                  have h := he1 m; simpa [hmr, hq1, hq2] using h
                · have hp1 : pA.1 m = false := by
                    cases h : pA.1 m with | false => rfl | true => exact absurd (hpA m h) hm
                  have hp2 : pB.1 m = false := by
                    cases h : pB.1 m with | false => rfl | true => exact absurd (hpB m h) hm
                  rw [hp1, hp2]
              · funext m; by_cases hm : m.val ∈ S1
                · have hq1 : qA.1 m = false := by
                    cases h : qA.1 m with
                    | false => rfl | true => exact absurd (hqA m h) (Finset.disjoint_left.mp hd hm)
                  have hq2 : qB.1 m = false := by
                    cases h : qB.1 m with
                    | false => rfl | true => exact absurd (hqB m h) (Finset.disjoint_left.mp hd hm)
                  have h := he2 m; simpa [hcQA m hq1, hcQB m hq2] using h
                · have hp1 : pA.1 m = false := by
                    cases h : pA.1 m with | false => rfl | true => exact absurd (hpA m h) hm
                  have hp2 : pB.1 m = false := by
                    cases h : pB.1 m with | false => rfl | true => exact absurd (hpB m h) hm
                  rw [hcPA m hp1, hcPB m hp2]
            have he1 := fun m => congrFun (congrArg Prod.fst heq) m
            have he2 := fun m => congrFun (congrArg Prod.snd heq) m
            exact Prod.ext
              (hinj_side _ _ a.1 a.2 b.1 b.2 huv_disj hr_not_u hsuA hsvA hsuB hsvB
                (fun m h => ha1'.2.2.2 m (Or.inl h)) (fun m h => ha2'.2.2.2 m (Or.inl h))
                (fun m h => hb1'.2.2.2 m (Or.inl h)) (fun m h => hb2'.2.2.2 m (Or.inl h)) he1 he2)
              (hinj_side _ _ a.2 a.1 b.2 b.1 huv_disj.symm hr_not_v hsvA hsuA hsvB hsuB
                (fun m h => ha2'.2.2.2 m (Or.inl h)) (fun m h => ha1'.2.2.2 m (Or.inl h))
                (fun m h => hb2'.2.2.2 m (Or.inl h)) (fun m h => hb1'.2.2.2 m (Or.inl h))
                (fun m => by
                  have h := he1 m; dsimp only [comb] at h
                  rw [Bool.or_assoc, Bool.or_comm (a.2.1 m), ← Bool.or_assoc, h,
                    Bool.or_assoc, Bool.or_comm (b.1.1 m), ← Bool.or_assoc])
                (fun m => by have h := he2 m; dsimp only [comb] at h; rw [Bool.or_comm, h, Bool.or_comm]))
          · intro w hw
            have hwv := (Finset.mem_filter.mp hw).2
            have hwv' := (isValidParseTree_iff D r w.1 w.2).mp hwv
            have hsub := parseTree_active_subset_reach D hval r w.1 w.2 hwv
            have hgr : D.gates[r.val]'r.isLt = .mul u v := hg
            have hreach_r : reachGates D r.val = insert r.val (reachGates D u ∪ reachGates D v) := by
              rw [reachGates_eq_of_lt D hval r.isLt, hgr]
            let p : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) :=
              (fun m => w.1 m && decide (m.val ∈ reachGates D u),
               fun m => w.2 m && decide (m.val ∈ reachGates D u))
            let q : (Fin D.gates.length → Bool) × (Fin D.gates.length → Bool) :=
              (fun m => w.1 m && decide (m.val ∈ reachGates D v),
               fun m => w.2 m && decide (m.val ∈ reachGates D v))
            have hpart_w : ∀ (cF cOther : Fin D.gates.length),
                (cF = uF ∧ cOther = vF) ∨ (cF = vF ∧ cOther = uF) →
                isValidParseTree D cF
                  (fun m => w.1 m && decide (m.val ∈ reachGates D cF.val))
                  (fun m => w.2 m && decide (m.val ∈ reachGates D cF.val)) = true := by
              intro cF cOther hor
              have hc_in : cF.val ∈ reachGates D cF.val := mem_reachGates_self D cF.isLt
              have hcd : Disjoint (reachGates D cF.val) (reachGates D cOther.val) := by
                rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv_disj; exact huv_disj.symm
              have hr_nc : r.val ∉ reachGates D cF.val := by
                rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hr_not_u; exact hr_not_v
              have hc_ne_r : cF ≠ r := fun h => hr_nc (h ▸ hc_in)
              have hdeg_split : ∀ k : Fin D.gates.length, k.val ∈ reachGates D cF.val →
                  ptInDeg D w.1 w.2 k =
                    ptInDeg D (fun m => w.1 m && decide (m.val ∈ reachGates D cF.val))
                      (fun m => w.2 m && decide (m.val ∈ reachGates D cF.val)) k +
                    if k = cF then 1 else 0 := by
                intro k hk; unfold ptInDeg
                let Sloc := Finset.univ.filter fun m =>
                  (w.1 m && decide (m.val ∈ reachGates D cF.val)) &&
                    childSel D (fun m' => w.2 m' && decide (m'.val ∈ reachGates D cF.val)) m k
                have hset : (Finset.univ.filter fun m => w.1 m && childSel D w.2 m k) =
                    Sloc ∪ (if k = cF then {r} else ∅) := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Sloc]
                  by_cases hmr : m = r
                  · subst m
                    have hsel_rk : childSel D w.2 r k = decide (k = cF) := by
                      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · unfold childSel; simp only [hg, Fin.ext_iff, uF]
                        have hnv : k.val ≠ v := fun h => Finset.disjoint_left.mp huv_disj hk (h ▸ hv_in)
                        simp [hnv]
                      · unfold childSel; simp only [hg, Fin.ext_iff, vF]
                        have hnu : k.val ≠ u := fun h => Finset.disjoint_right.mp huv_disj hk (h ▸ hu_in)
                        simp [hnu]
                    simp [hr_nc, hwv'.1, hsel_rk]; by_cases hkc : k = cF <;> simp [hkc]
                  · have hnotR : m ∉ (if k = cF then ({r} : Finset _) else ∅) := by
                      by_cases hkc : k = cF <;> simp [hkc, hmr]
                    simp only [hnotR, or_false]
                    by_cases hmc : m.val ∈ reachGates D cF.val
                    · have hsel_eq : childSel D (fun m' => w.2 m' && decide (m'.val ∈ reachGates D cF.val)) m k =
                          childSel D w.2 m k := by
                        unfold childSel; cases D.gates[m] <;> simp [hmc]
                      simp [hmc, hsel_eq]
                    · simp only [hmc, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
                        iff_false, Bool.and_eq_true, not_and]
                      intro hwm hsel
                      have hm_r := hsub m hwm
                      rw [hreach_r, Finset.mem_insert, Finset.mem_union] at hm_r
                      have hm_other : m.val ∈ reachGates D cOther.val := by
                        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · rcases hm_r with hm0 | hm0 | hm0
                          · exact absurd (Fin.ext hm0) hmr
                          · exact absurd hm0 hmc
                          · exact hm0
                        · rcases hm_r with hm0 | hm0 | hm0
                          · exact absurd (Fin.ext hm0) hmr
                          · exact hm0
                          · exact absurd hm0 hmc
                      have ⟨_, huse⟩ := childSel_lt_and_uses D hval w.2 m k hsel
                      exact Finset.disjoint_left.mp hcd hk
                        (mem_reachGates_of_usesWire D hval cOther.isLt hm_other m.isLt huse)
                rw [hset, Finset.card_union_of_disjoint]
                · congr 1; by_cases hkc : k = cF <;> simp [hkc]
                · rw [Finset.disjoint_right]; intro m hmR hmL
                  have hmr : m = r := by by_cases hkc : k = cF <;> simp [hkc] at hmR; exact hmR
                  subst m; simp [Sloc, hr_nc] at hmL
              have hwc := hwv'.2.2.1 cF hc_ne_r; rw [hdeg_split cF hc_in, ite_eq_left rfl] at hwc
              have hw_c_true : w.1 cF = true := by cases h : w.1 cF <;> simp [h] at hwc; rfl
              rw [hw_c_true] at hwc; rw [isValidParseTree_iff]
              refine ⟨by simp [hw_c_true, hc_in], by simp at hwc; omega, fun k hkc => ?_, fun k hhor => ?_⟩
              · by_cases hkin : k.val ∈ reachGates D cF.val
                · have hkr : k ≠ r := fun h => hr_nc (h ▸ hkin)
                  have hd := hdeg_split k hkin; rw [ite_eq_right hkc, Nat.add_zero] at hd
                  rw [← hd, hwv'.2.2.1 k hkr]; simp [hkin]
                · have h0 := ptInDeg_eq_zero_of_disj D hval cF
                    (fun m => w.1 m && decide (m.val ∈ reachGates D cF.val))
                    (fun m => w.2 m && decide (m.val ∈ reachGates D cF.val))
                    (fun m hm => by simp at hm; exact hm.2) k hkin
                  simp [h0, hkin]
              · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hhor ⊢
                rcases hhor with (hfa | hnot) | hfg
                · exact Or.inl (hwv'.2.2.2 k (Or.inl hfa))
                · exact Or.inr hnot
                · exact Or.inl (hwv'.2.2.2 k (Or.inr hfg))
            refine ⟨(p, q), Finset.mem_product.mpr ⟨
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart_w uF vF (Or.inl ⟨rfl, rfl⟩)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart_w vF uF (Or.inr ⟨rfl, rfl⟩)⟩⟩, ?_⟩
            apply Prod.ext
            · funext m; by_cases hmr : m = r
              · rw [hmr]; simp [comb, hwv'.1]
              · dsimp only [comb, p, q]; rw [decide_eq_false hmr, Bool.false_or]
                cases hwm : w.1 m with
                | false => simp
                | true =>
                    have hm_r := hsub m hwm; rw [hreach_r, Finset.mem_insert, Finset.mem_union] at hm_r
                    rcases hm_r with hm0 | hmu | hmv
                    · exact absurd (Fin.ext hm0) hmr
                    · simp [hmu]
                    · simp [hmv]
            · funext m; dsimp only [comb, p, q]
              cases hwm : w.1 m with
              | false => simp [hwv'.2.2.2 m (Or.inl hwm)]
              | true =>
                  by_cases hmr : m = r
                  · rw [hmr]; simp [hwv'.2.2.2 r (Or.inr (by simp [isAddGate, hg]))]
                  · have hm_r := hsub m hwm; rw [hreach_r, Finset.mem_insert, Finset.mem_union] at hm_r
                    rcases hm_r with hm0 | hmu | hmv
                    · exact absurd (Fin.ext hm0) hmr
                    · cases w.2 m <;> simp [hmu]
                    · cases w.2 m <;> simp [hmv]
          · intro pq hpq; rw [Finset.mem_product] at hpq
            have hsu := parseTree_active_subset_reach D hval uF pq.1.1 pq.1.2 (Finset.mem_filter.mp hpq.1).2
            have hsv := parseTree_active_subset_reach D hval vF pq.2.1 pq.2.2 (Finset.mem_filter.mp hpq.2).2
            rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ => ?_
            by_cases hkr : k = r
            · subst k
              have hp0 : pq.1.1 r = false := by
                cases h : pq.1.1 r with | false => rfl | true => exact absurd (hsu r h) hr_not_u
              have hq0 : pq.2.1 r = false := by
                cases h : pq.2.1 r with | false => rfl | true => exact absurd (hsv r h) hr_not_v
              simp [ptLeafVal, comb, hp0, hq0, hg]
            · cases hp1 : pq.1.1 k <;> cases hq1 : pq.2.1 k
              · simp [ptLeafVal, comb, hkr, hp1, hq1]
              · simp [ptLeafVal, comb, hkr, hp1, hq1]
              · simp [ptLeafVal, comb, hkr, hp1, hq1]
              · exact absurd (hsv k hq1) (Finset.disjoint_left.mp huv_disj (hsu k hp1))

private theorem evalABPVerts_length_s2 {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ k : Nat, (evalABPVerts src edges φ x k).length = k
  | 0 => rfl
  | k + 1 => by simp [evalABPVerts, evalABPVerts_length_s2 src edges φ x k]

private theorem evalABPVerts_getD_lt_s2 {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ {k m : Nat}, k < m →
      (evalABPVerts src edges φ x m).getD k 0 = (evalABPVerts src edges φ x (k + 1)).getD k 0
  | k, 0, h => absurd h (Nat.not_lt_zero _)
  | k, m + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · dsimp only [evalABPVerts]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [evalABPVerts_length_s2]; exact hlt),
          ← List.getD_eq_getElem?_getD]
        exact evalABPVerts_getD_lt_s2 src edges φ x hlt
      · rfl

private theorem evalABPVerts_step_s2 {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (hwf : ∀ e ∈ edges, e.u < e.v)
    (φ : F →+* R) (x : Fin n → R) {k m : Nat} (hkm : k < m) :
    (evalABPVerts src edges φ x m).getD k 0 =
      (if k = src then 1 else 0) +
        ((edges.filter fun e => e.v == k).map fun e =>
          (evalABPVerts src edges φ x m).getD e.u 0 * e.label.eval φ x).sum := by
  rw [evalABPVerts_getD_lt_s2 src edges φ x hkm]
  dsimp only [evalABPVerts]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [evalABPVerts_length_s2]), evalABPVerts_length_s2, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some, stepABPVal, evalABPVerts_length_s2]
  congr 1; congr 1
  refine List.map_congr_left fun e he => ?_
  simp only [List.mem_filter, beq_iff_eq] at he
  have hlt : e.u < k := he.2 ▸ hwf e he.1
  rw [evalABPVerts_getD_lt_s2 src edges φ x hlt,
    evalABPVerts_getD_lt_s2 src edges φ x (Nat.lt_trans hlt hkm)]

/-- Series composition of two `ABP`s multiplying their evaluated polynomials. -/
def abpSeries {R : Type} [One R] {N : Nat} (A B : ABP R N) : ABP R N where
  numVerts := A.numVerts + B.numVerts
  src := A.src
  snk := A.numVerts + B.snk
  edges := A.edges ++ [{ u := A.snk, v := A.numVerts + B.src, label := .const 1 }] ++
    B.edges.map fun e => { u := A.numVerts + e.u, v := A.numVerts + e.v, label := e.label }

/-- Exact specification of `abpSeries`: well-formedness, vertex/edge counts, and exact product
evaluation `A.evalRing * B.evalRing`. -/
theorem abpSeries_spec {R : Type} [CommRing R] {N : Nat} (A B : ABP R N)
    (hwfA : A.WellFormed = true) (hwfB : B.WellFormed = true) :
    (abpSeries A B).WellFormed = true ∧
    (abpSeries A B).numVerts = A.numVerts + B.numVerts ∧
    (abpSeries A B).edges.length = A.edges.length + B.edges.length + 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
      (abpSeries A B).evalRing ι x = A.evalRing ι x * B.evalRing ι x := by
  simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwfA hwfB
  rcases hwfA with ⟨⟨hAs, hAt⟩, hAe⟩
  rcases hwfB with ⟨⟨hBs, hBt⟩, hBe⟩
  have hwfE : ∀ e ∈ (abpSeries A B).edges, e.u < e.v ∧ e.v < (abpSeries A B).numVerts := by
    intro e he; dsimp only [abpSeries] at he ⊢
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at he
    rcases he with (heA | rfl) | ⟨eB, heB, rfl⟩
    · have h := hAe e heA; exact ⟨h.1, by omega⟩
    · dsimp only; exact ⟨by omega, by omega⟩
    · dsimp only; have h := hBe eB heB; exact ⟨by omega, by omega⟩
  refine ⟨?_, rfl, by simp [abpSeries]; omega, fun {S} _ ι x => ?_⟩
  · simp only [ABP.WellFormed, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by dsimp [abpSeries]; omega, by dsimp [abpSeries]; omega⟩, hwfE⟩
  · let C := abpSeries A B
    have hwfEC : ∀ e ∈ C.edges, e.u < e.v := fun e he => (hwfE e he).1
    have hpref : ∀ k < A.numVerts,
        (evalABPVerts C.src C.edges ι x C.numVerts).getD k 0 =
        (evalABPVerts A.src A.edges ι x A.numVerts).getD k 0 := by
      intro k; induction k using Nat.strong_induction_on with
      | h k ih =>
          intro hk
          rw [evalABPVerts_step_s2 C.src C.edges hwfEC ι x (by dsimp [C, abpSeries]; omega),
            evalABPVerts_step_s2 A.src A.edges (fun e he => (hAe e he).1) ι x hk]
          have hfilt : C.edges.filter (fun e => e.v == k) = A.edges.filter (fun e => e.v == k) := by
            dsimp only [C, abpSeries]; rw [List.filter_append, List.filter_append]
            have h1 : ([({ u := A.snk, v := A.numVerts + B.src, label := .const 1 } : ABPEdge R N)].filter
                fun e => e.v == k) = [] := by simp [show A.numVerts + B.src ≠ k by omega]
            have h2 : ((B.edges.map fun e : ABPEdge R N =>
                  ({ u := A.numVerts + e.u, v := A.numVerts + e.v, label := e.label } : ABPEdge R N)).filter
                fun e => e.v == k) = [] := by
              rw [List.filter_eq_nil_iff]; intro e he; simp only [List.mem_map] at he
              obtain ⟨eB, _, rfl⟩ := he; simp [show A.numVerts + eB.v ≠ k by omega]
            rw [h1, h2, List.append_nil, List.append_nil]
          rw [hfilt]; congr 1; congr 1
          refine List.map_congr_left fun e he => ?_
          simp only [List.mem_filter, beq_iff_eq] at he
          have hlt : e.u < k := he.2 ▸ (hAe e he.1).1
          rw [ih e.u hlt (Nat.lt_trans hlt hk)]
    have hsuf : ∀ j < B.numVerts,
        (evalABPVerts C.src C.edges ι x C.numVerts).getD (A.numVerts + j) 0 =
        A.evalRing ι x * (evalABPVerts B.src B.edges ι x B.numVerts).getD j 0 := by
      intro j; induction j using Nat.strong_induction_on with
      | h j ih =>
          intro hj
          rw [evalABPVerts_step_s2 C.src C.edges hwfEC ι x (by dsimp [C, abpSeries]; omega),
            evalABPVerts_step_s2 B.src B.edges (fun e he => (hBe e he).1) ι x hj]
          have hne_src : A.numVerts + j ≠ C.src := by dsimp [C, abpSeries]; omega
          rw [ite_eq_right hne_src, zero_add]
          have hfilt : C.edges.filter (fun e => e.v == A.numVerts + j) =
              (if j = B.src then [({ u := A.snk, v := A.numVerts + B.src, label := .const 1 } : ABPEdge R N)]
                else []) ++
              (B.edges.filter fun e => e.v == j).map fun e : ABPEdge R N =>
                ({ u := A.numVerts + e.u, v := A.numVerts + e.v, label := e.label } : ABPEdge R N) := by
            dsimp only [C, abpSeries]; rw [List.filter_append, List.filter_append]
            have hA0 : A.edges.filter (fun e => e.v == A.numVerts + j) = [] := by
              rw [List.filter_eq_nil_iff]; intro e he
              have := (hAe e he).2; simp [show e.v ≠ A.numVerts + j by omega]
            have hB : ((B.edges.map fun e : ABPEdge R N =>
                  ({ u := A.numVerts + e.u, v := A.numVerts + e.v, label := e.label } : ABPEdge R N)).filter
                fun e => e.v == A.numVerts + j) =
                (B.edges.filter fun e => e.v == j).map fun e : ABPEdge R N =>
                  ({ u := A.numVerts + e.u, v := A.numVerts + e.v, label := e.label } : ABPEdge R N) := by
              rw [List.filter_map]; congr 1
              refine List.filter_congr fun e _ => by
                change (A.numVerts + e.v == A.numVerts + j) = (e.v == j)
                by_cases h : e.v = j <;> simp [h]
            rw [hA0, List.nil_append, hB]; by_cases hjs : j = B.src <;> simp [hjs, Ne.symm]
          rw [hfilt, List.map_append, List.sum_append, mul_add]; congr 1
          · by_cases hjs : j = B.src
            · subst hjs
              simp only [↓reduceIte, List.map_singleton, List.sum_singleton, ABPLabel.eval, map_one, mul_one]
              exact hpref A.snk hAt
            · simp [hjs]
          · rw [List.map_map, ← List.sum_map_mul_left]
            congr 1; refine List.map_congr_left fun e he => ?_
            simp only [List.mem_filter, beq_iff_eq] at he
            have hlt : e.u < j := he.2 ▸ (hBe e he.1).1
            dsimp only [Function.comp_def]; rw [ih e.u hlt (Nat.lt_trans hlt hj), mul_assoc]
    exact hsuf B.snk hBt

private def abpOne (R : Type) [One R] (N : Nat) : ABP R N where
  numVerts := 2
  src := 0
  snk := 1
  edges := [{ u := 0, v := 1, label := .const 1 }]

private theorem abpOne_spec (R : Type) [CommRing R] (N : Nat) :
    (abpOne R N).WellFormed = true ∧ (abpOne R N).numVerts = 2 ∧ (abpOne R N).edges.length = 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S), (abpOne R N).evalRing ι x = 1 := by
  refine ⟨by simp [ABP.WellFormed, abpOne], rfl, rfl, fun {S} _ ι x => ?_⟩
  simp [abpOne, ABP.evalRing, evalABPVerts, stepABPVal, ABPLabel.eval]

private def abpProdList {R : Type} [One R] {N : Nat} : List (ABP R N) → ABP R N
  | [] => abpOne R N
  | A :: As => abpSeries A (abpProdList As)

private theorem abpProdList_spec {R : Type} [CommRing R] {N : Nat} :
    ∀ (As : List (ABP R N)), (∀ A ∈ As, A.WellFormed = true) →
      (abpProdList As).WellFormed = true ∧
      (abpProdList As).numVerts = (As.map fun A => A.numVerts).sum + 2 ∧
      (abpProdList As).edges.length = (As.map fun A => A.edges.length).sum + As.length + 1 ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
        (abpProdList As).evalRing ι x = (As.map fun A => A.evalRing ι x).prod
  | [], _ => by
      have h := abpOne_spec R N
      exact ⟨h.1, by simp [abpProdList, h.2.1], by simp [abpProdList, h.2.2.1],
        fun ι x => by simp [abpProdList, h.2.2.2]⟩
  | A :: As, hwf => by
      have hih := abpProdList_spec As fun B hB => hwf B (List.mem_cons_of_mem A hB)
      have hs := abpSeries_spec A (abpProdList As) (hwf A List.mem_cons_self) hih.1
      refine ⟨hs.1, ?_, ?_, fun ι x => ?_⟩
      · dsimp only [abpProdList]; rw [hs.2.1, hih.2.1]; simp; omega
      · dsimp only [abpProdList]; rw [hs.2.2.1, hih.2.2.1]; simp; omega
      · dsimp only [abpProdList]; rw [hs.2.2.2, hih.2.2.2]; simp

/-- Packs witness `e`, active-gate flags `act`, and add-gate choices `ch` into one vector. -/
def packPTWitness {w s : Nat} (e : Fin w → Bool) (act ch : Fin s → Bool)
    (idx : Fin (w + 2 * s)) : Bool :=
  if h1 : idx.val < w then e ⟨idx.val, h1⟩
  else if h2 : idx.val < w + s then act ⟨idx.val - w, by omega⟩
  else ch ⟨idx.val - (w + s), by omega⟩

private theorem packPTWitness_eval {S : Type} [CommRing S] {N w s : Nat}
    (x : Fin N → S) (e : Fin w → Bool) (act ch : Fin s → Bool) :
    (∀ i : Fin (N + w),
      concatBoolWitness x (packPTWitness e act ch) ⟨i.val, by have := i.isLt; omega⟩ =
        concatBoolWitness x e i) ∧
    (∀ k : Fin s,
      concatBoolWitness x (packPTWitness e act ch) ⟨N + w + k.val, by have := k.isLt; omega⟩ =
        if act k then (1 : S) else 0) ∧
    (∀ k : Fin s,
      concatBoolWitness x (packPTWitness e act ch) ⟨N + w + s + k.val, by have := k.isLt; omega⟩ =
        if ch k then (1 : S) else 0) := by
  refine ⟨fun i => ?_, fun k => ?_, fun k => ?_⟩
  · dsimp only [concatBoolWitness, packPTWitness]
    by_cases hlt : i.val < N
    · simp [hlt]
    · have hltw : i.val - N < w := by have := i.isLt; omega
      simp [hlt, hltw]
  · dsimp only [concatBoolWitness, packPTWitness]
    have h1 : ¬ N + w + k.val < N := by omega
    have h2 : ¬ N + w + k.val - N < w := by omega
    have h3 : N + w + k.val - N < w + s := by have := k.isLt; omega
    simp only [h1, ↓reduceDIte, h2, h3]
    rw [show (⟨N + w + k.val - N - w, by have := k.isLt; omega⟩ : Fin s) = k from Fin.ext (by dsimp; omega)]
  · dsimp only [concatBoolWitness, packPTWitness]
    have h1 : ¬ N + w + s + k.val < N := by omega
    have h2 : ¬ N + w + s + k.val - N < w := by omega
    have h3 : ¬ N + w + s + k.val - N < w + s := by omega
    simp only [h1, ↓reduceDIte, h2, h3]
    rw [show (⟨N + w + s + k.val - N - (w + s), by have := k.isLt; omega⟩ : Fin s) = k from
      Fin.ext (by dsimp; omega)]

private def leafFactorABP {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (k : Fin D.gates.length) : ABP R (N + (w + 2 * D.gates.length)) :=
  let actV : Fin (N + (w + 2 * D.gates.length)) := ⟨N + w + k.val, by omega⟩
  match D.gates[k] with
  | .const c =>
      { numVerts := 2, src := 0, snk := 1,
        edges := [{ u := 0, v := 1, label := .const 1 }, { u := 0, v := 1, label := .scaleVar (c - 1) actV }] }
  | .var i =>
      let iV : Fin (N + (w + 2 * D.gates.length)) := ⟨i.val, by have := i.isLt; omega⟩
      { numVerts := 3, src := 0, snk := 2,
        edges := [{ u := 0, v := 2, label := .const 1 }, { u := 0, v := 2, label := .scaleVar (-1) actV },
          { u := 0, v := 1, label := .var iV }, { u := 1, v := 2, label := .var actV }] }
  | _ => abpOne R (N + (w + 2 * D.gates.length))

private theorem leafFactorABP_spec {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (k : Fin D.gates.length) :
    (leafFactorABP D k).WellFormed = true ∧
    (leafFactorABP D k).numVerts ≤ 3 ∧ (leafFactorABP D k).edges.length ≤ 4 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S) (e : Fin w → Bool)
      (act ch : Fin D.gates.length → Bool),
      (leafFactorABP D k).evalRing ι (concatBoolWitness x (packPTWitness e act ch)) =
        ptLeafVal D ι (concatBoolWitness x e) act k := by
  unfold leafFactorABP ptLeafVal
  cases hg : D.gates[k] with
  | const c =>
      refine ⟨by simp [ABP.WellFormed], by simp, by simp, fun {S} _ ι x e act ch => ?_⟩
      have hpw := packPTWitness_eval x e act ch
      simp only [ABP.evalRing, evalABPVerts, stepABPVal, ABPLabel.eval]
      simp [hpw.2.1 k]; cases act k <;> simp
  | var i =>
      refine ⟨by simp [ABP.WellFormed], by simp, by simp, fun {S} _ ι x e act ch => ?_⟩
      have hpw := packPTWitness_eval x e act ch
      simp only [ABP.evalRing, evalABPVerts, stepABPVal, ABPLabel.eval]
      simp [hpw.1 i, hpw.2.1 k]; cases act k <;> simp
  | add _ _ | mul _ _ =>
      have h1 := abpOne_spec R (N + (w + 2 * D.gates.length))
      refine ⟨h1.1, by simp [abpOne], by simp [abpOne], fun {S} _ ι x e act ch => ?_⟩
      change (abpOne R (N + (w + 2 * D.gates.length))).evalRing ι _ = _
      rw [h1.2.2.2]; cases act k <;> rfl

private def chNormFactorABP {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (k : Fin D.gates.length) : ABP R (N + (w + 2 * D.gates.length)) :=
  let actV : Fin (N + (w + 2 * D.gates.length)) := ⟨N + w + k.val, by omega⟩
  let chV : Fin (N + (w + 2 * D.gates.length)) := ⟨N + w + D.gates.length + k.val, by omega⟩
  if isAddGate D.gates[k] then
    { numVerts := 3, src := 0, snk := 2,
      edges := [{ u := 0, v := 2, label := .const 1 }, { u := 0, v := 2, label := .scaleVar (-1) chV },
        { u := 0, v := 1, label := .var actV }, { u := 1, v := 2, label := .var chV }] }
  else
    { numVerts := 2, src := 0, snk := 1,
      edges := [{ u := 0, v := 1, label := .const 1 }, { u := 0, v := 1, label := .scaleVar (-1) chV }] }

private theorem chNormFactorABP_spec {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (k : Fin D.gates.length) :
    (chNormFactorABP D k).WellFormed = true ∧
    (chNormFactorABP D k).numVerts ≤ 3 ∧ (chNormFactorABP D k).edges.length ≤ 4 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S) (e : Fin w → Bool)
      (act ch : Fin D.gates.length → Bool),
      (chNormFactorABP D k).evalRing ι (concatBoolWitness x (packPTWitness e act ch)) =
        if (if act k && isAddGate D.gates[k] then true else !ch k) then 1 else 0 := by
  unfold chNormFactorABP
  cases ha : isAddGate D.gates[k] with
  | true =>
      simp only [↓reduceIte, Bool.and_true]
      refine ⟨by simp [ABP.WellFormed], by simp, by simp, fun {S} _ ι x e act ch => ?_⟩
      have hpw := packPTWitness_eval x e act ch
      simp only [ABP.evalRing, evalABPVerts, stepABPVal, ABPLabel.eval]
      simp [hpw.2.1 k, hpw.2.2 k]; cases act k <;> cases ch k <;> simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      refine ⟨by simp [ABP.WellFormed], by simp, by simp, fun {S} _ ι x e act ch => ?_⟩
      have hpw := packPTWitness_eval x e act ch
      simp only [ABP.evalRing, evalABPVerts, stepABPVal, ABPLabel.eval]
      simp [hpw.2.2 k]; cases ch k <;> simp

private def demandStepEdges {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (k m : Fin D.gates.length) : List (ABPEdge R (N + (w + 2 * D.gates.length))) :=
  let s0 := 4 * m.val; let s1 := 4 * m.val + 1
  let t0 := 4 * m.val + 2; let t1 := 4 * m.val + 3
  let n0 := 4 * m.val + 4; let n1 := 4 * m.val + 5
  let actV : Fin (N + (w + 2 * D.gates.length)) := ⟨N + w + m.val, by omega⟩
  let chV : Fin (N + (w + 2 * D.gates.length)) := ⟨N + w + D.gates.length + m.val, by omega⟩
  match D.gates[m] with
  | .mul u v =>
      if k.val = u ∨ k.val = v then
        [{ u := s0, v := n0, label := .const 1 }, { u := s0, v := n0, label := .scaleVar (-1) actV },
         { u := s0, v := n1, label := .var actV },
         { u := s1, v := n1, label := .const 1 }, { u := s1, v := n1, label := .scaleVar (-1) actV }]
      else
        [{ u := s0, v := n0, label := .const 1 }, { u := s1, v := n1, label := .const 1 }]
  | .add u v =>
      if k.val = u ∧ k.val = v then
        [{ u := s0, v := n0, label := .const 1 }, { u := s0, v := n0, label := .scaleVar (-1) actV },
         { u := s0, v := n1, label := .var actV },
         { u := s1, v := n1, label := .const 1 }, { u := s1, v := n1, label := .scaleVar (-1) actV }]
      else if k.val = u then
        [{ u := s0, v := t0, label := .var actV }, { u := s1, v := t1, label := .var actV },
         { u := s0, v := n0, label := .const 1 }, { u := s0, v := n0, label := .scaleVar (-1) actV },
         { u := t0, v := n0, label := .var chV },
         { u := t0, v := n1, label := .const 1 }, { u := t0, v := n1, label := .scaleVar (-1) chV },
         { u := s1, v := n1, label := .const 1 }, { u := s1, v := n1, label := .scaleVar (-1) actV },
         { u := t1, v := n1, label := .var chV }]
      else if k.val = v then
        [{ u := s0, v := t0, label := .var actV }, { u := s1, v := t1, label := .var actV },
         { u := s0, v := n0, label := .const 1 }, { u := s0, v := n0, label := .scaleVar (-1) actV },
         { u := t0, v := n0, label := .const 1 }, { u := t0, v := n0, label := .scaleVar (-1) chV },
         { u := t0, v := n1, label := .var chV },
         { u := s1, v := n1, label := .const 1 }, { u := s1, v := n1, label := .scaleVar (-1) actV },
         { u := t1, v := n1, label := .const 1 }, { u := t1, v := n1, label := .scaleVar (-1) chV }]
      else
        [{ u := s0, v := n0, label := .const 1 }, { u := s1, v := n1, label := .const 1 }]
  | _ => [{ u := s0, v := n0, label := .const 1 }, { u := s1, v := n1, label := .const 1 }]

private def demandFinEdges {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (r k : Fin D.gates.length) : List (ABPEdge R (N + (w + 2 * D.gates.length))) :=
  let s := D.gates.length
  let actK : Fin (N + (w + 2 * s)) := ⟨N + w + k.val, by omega⟩
  if k = r then [{ u := 4 * s, v := 4 * s + 2, label := .var actK }]
  else [{ u := 4 * s, v := 4 * s + 2, label := .const 1 },
        { u := 4 * s, v := 4 * s + 2, label := .scaleVar (-1) actK },
        { u := 4 * s + 1, v := 4 * s + 2, label := .var actK }]

private def demandFactorABP {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (r k : Fin D.gates.length) : ABP R (N + (w + 2 * D.gates.length)) :=
  { numVerts := 4 * D.gates.length + 3, src := 0, snk := 4 * D.gates.length + 2,
    edges := ((List.finRange D.gates.length).map (demandStepEdges D k)).flatten ++ demandFinEdges D r k }

private theorem demandStepEdges_props {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (k m : Fin D.gates.length) :
    (demandStepEdges D k m).length ≤ 11 ∧
    ∀ e ∈ demandStepEdges D k m,
      e.u < e.v ∧ 4 * m.val + 2 ≤ e.v ∧ e.v ≤ 4 * m.val + 5 := by
  unfold demandStepEdges
  cases hg : D.gates[m] with
  | const _ | var _ => simp
  | mul u v => simp only; split_ifs <;> simp
  | add u v => simp only; split_ifs <;> simp

private theorem list_flatten_filter {α : Type} (p : α → Bool) :
    ∀ (xss : List (List α)), xss.flatten.filter p = (xss.map (List.filter p)).flatten
  | [] => rfl
  | xs :: xss => by simp [List.filter_append, list_flatten_filter p xss]

private theorem list_flatten_eq_singleton_filter {α β : Type} (f : α → List β) (p : β → Bool) :
    ∀ (xs : List α) (a₀ : α), a₀ ∈ xs → xs.Nodup →
      (∀ a ∈ xs, a ≠ a₀ → (f a).filter p = []) →
      (xs.map f).flatten.filter p = (f a₀).filter p
  | [], _, ha, _, _ => absurd ha List.not_mem_nil
  | a :: xs, a₀, ha, hnd, h0 => by
      simp only [List.map_cons, List.flatten_cons, List.filter_append]
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hrest : (xs.map f).flatten.filter p = [] := by
          rw [list_flatten_filter, List.flatten_eq_nil_iff]
          intro l hl; simp only [List.mem_map] at hl
          obtain ⟨ys, ⟨b, hb, rfl⟩, rfl⟩ := hl
          exact h0 b (List.mem_cons_of_mem a₀ hb) (fun h => hnd.1 (h ▸ hb))
        rw [hrest, List.append_nil]
      · have ha0 : (f a).filter p = [] := h0 a List.mem_cons_self (fun h => hnd.1 (h ▸ hmem))
        rw [ha0, List.nil_append]
        exact list_flatten_eq_singleton_filter f p xs a₀ hmem hnd.2
          (fun b hb hne => h0 b (List.mem_cons_of_mem a hb) hne)

private theorem demandFactorABP_spec {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (r k : Fin D.gates.length) :
    (demandFactorABP D r k).WellFormed = true ∧
    (demandFactorABP D r k).numVerts = 4 * D.gates.length + 3 ∧
    (demandFactorABP D r k).edges.length ≤ 11 * D.gates.length + 3 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S) (e : Fin w → Bool)
      (act ch : Fin D.gates.length → Bool),
      (demandFactorABP D r k).evalRing ι (concatBoolWitness x (packPTWitness e act ch)) =
        if (if k = r then act r && decide (ptInDeg D act ch r = 0)
            else decide (ptInDeg D act ch k = if act k then 1 else 0)) then 1 else 0 := by
  let A := demandFactorABP D r k
  have hwfE : ∀ ed ∈ A.edges, ed.u < ed.v ∧ ed.v < 4 * D.gates.length + 3 := by
    intro ed hed; dsimp only [A, demandFactorABP, demandFinEdges] at hed
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hed
    rcases hed with ⟨_, ⟨m, rfl⟩, hm⟩ | hfin
    · have hp := (demandStepEdges_props D k m).2 ed hm; exact ⟨hp.1, by have := m.isLt; omega⟩
    · split_ifs at hfin <;> simp at hfin
      · subst hfin; dsimp only; omega
      · rcases hfin with rfl | rfl | rfl <;> dsimp only <;> omega
  have hlen : A.edges.length ≤ 11 * D.gates.length + 3 := by
    dsimp only [A, demandFactorABP, demandFinEdges]; rw [List.length_append]
    have hstep : (((List.finRange D.gates.length).map (demandStepEdges D k)).flatten).length ≤
        11 * D.gates.length := by
      rw [List.length_flatten]
      have hle : ∀ (ls : List (Fin D.gates.length)),
          ((ls.map (demandStepEdges D k)).map List.length).sum ≤ ls.length * 11 := fun ls => by
        induction ls with
        | nil => simp
        | cons m ms ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := (demandStepEdges_props D k m).1; omega
      have h := hle (List.finRange D.gates.length); rw [List.length_finRange] at h; omega
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  refine ⟨?_, rfl, hlen, fun {S} _ ι x e act ch => ?_⟩
  · simp only [ABP.WellFormed, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by dsimp [demandFactorABP]; omega, by dsimp [demandFactorABP]; omega⟩, hwfE⟩
  · let xy := concatBoolWitness x (packPTWitness e act ch)
    have hpw := packPTWitness_eval x e act ch
    let vals := evalABPVerts A.src A.edges ι xy A.numVerts
    have hstep_v : ∀ v < 4 * D.gates.length + 3, vals.getD v 0 =
        (if v = 0 then 1 else 0) +
          ((A.edges.filter fun ed => ed.v == v).map fun ed => vals.getD ed.u 0 * ed.label.eval ι xy).sum :=
      fun v hv => evalABPVerts_step_s2 A.src A.edges (fun ed hed => (hwfE ed hed).1) ι xy hv
    let cnt (t : Nat) : Nat :=
      (Finset.univ.filter fun m : Fin D.gates.length => m.val < t ∧ (act m && childSel D ch m k) = true).card
    have hcnt_succ : ∀ (m : Fin D.gates.length),
        cnt (m.val + 1) = cnt m.val + if act m && childSel D ch m k then 1 else 0 := fun m => by
      dsimp only [cnt]
      have hset : (Finset.univ.filter fun j : Fin D.gates.length =>
            j.val < m.val + 1 ∧ (act j && childSel D ch j k) = true) =
          (Finset.univ.filter fun j : Fin D.gates.length =>
            j.val < m.val ∧ (act j && childSel D ch j k) = true) ∪
          (if act m && childSel D ch m k then {m} else ∅) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hjm : j = m
        · subst hjm; by_cases hc : (act j && childSel D ch j k) = true <;> simp [hc]
        · have hne : j.val ≠ m.val := fun h => hjm (Fin.ext h)
          have hlt_iff : j.val < m.val + 1 ↔ j.val < m.val := by omega
          by_cases hc : (act m && childSel D ch m k) = true <;> simp [hc, hjm, hlt_iff]
      rw [hset, Finset.card_union_of_disjoint]
      · by_cases hc : (act m && childSel D ch m k) = true <;> simp [hc]
      · rw [Finset.disjoint_right]; intro j hj1 hj2
        by_cases hc : (act m && childSel D ch m k) = true
        · simp [hc] at hj1; subst hj1; simp at hj2
        · simp [hc] at hj1
    have hfilt_block : ∀ (m : Fin D.gates.length) (v : Nat), 4 * m.val + 2 ≤ v → v ≤ 4 * m.val + 5 →
        A.edges.filter (fun ed => ed.v == v) = (demandStepEdges D k m).filter (fun ed => ed.v == v) := by
      intro m v hv1 hv2
      dsimp only [A, demandFactorABP]; rw [List.filter_append]
      have hfin0 : (demandFinEdges D r k).filter (fun ed => ed.v == v) = [] := by
        have hvlt : v < 4 * D.gates.length + 2 := by have := m.isLt; omega
        unfold demandFinEdges; by_cases hkr : k = r <;> simp [hkr, show 4 * D.gates.length + 2 ≠ v by omega]
      rw [hfin0, List.append_nil]
      exact list_flatten_eq_singleton_filter (demandStepEdges D k) (fun ed => ed.v == v)
        (List.finRange D.gates.length) m (List.mem_finRange m) (List.nodup_finRange _) (fun m' _ hne => by
          rw [List.filter_eq_nil_iff]; intro ed hed
          have hp := (demandStepEdges_props D k m').2 ed hed
          have hnev : m'.val ≠ m.val := fun h => hne (Fin.ext h)
          simp [show ed.v ≠ v by omega])
    have hinv : ∀ t ≤ D.gates.length,
        vals.getD (4 * t) 0 = (if cnt t = 0 then 1 else 0) ∧
        vals.getD (4 * t + 1) 0 = (if cnt t = 1 then 1 else 0) := by
      intro t; induction t with
      | zero =>
          intro _
          have h0 : A.edges.filter (fun ed => ed.v == 0) = [] := by
            rw [List.filter_eq_nil_iff]; intro ed hed; have := (hwfE ed hed).1; simp [show ed.v ≠ 0 by omega]
          have h1 : A.edges.filter (fun ed => ed.v == 1) = [] := by
            rw [List.filter_eq_nil_iff]; intro ed hed
            dsimp only [A, demandFactorABP, demandFinEdges] at hed
            simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hed
            rcases hed with ⟨_, ⟨m, rfl⟩, hm⟩ | hfin
            · have := (demandStepEdges_props D k m).2 ed hm; simp [show ed.v ≠ 1 by omega]
            · split_ifs at hfin <;> simp at hfin
              · subst hfin; simp
              · rcases hfin with rfl | rfl | rfl <;> simp
          have hc0 : cnt 0 = 0 := by simp [cnt]
          exact ⟨by rw [hstep_v 0 (by omega), h0]; simp [hc0],
            by rw [hstep_v 1 (by omega), h1]; simp [hc0]⟩
      | succ t ih =>
          intro ht
          let m : Fin D.gates.length := ⟨t, by omega⟩
          obtain ⟨ih0, ih1⟩ := ih (by omega)
          have h_n0 := hstep_v (4 * t + 4) (by omega)
          have h_n1 := hstep_v (4 * t + 5) (by omega)
          have h_t0 := hstep_v (4 * t + 2) (by omega)
          have h_t1 := hstep_v (4 * t + 3) (by omega)
          rw [hfilt_block m (4 * t + 4) (by dsimp [m]; omega) (by dsimp [m]; omega)] at h_n0
          rw [hfilt_block m (4 * t + 5) (by dsimp [m]; omega) (by dsimp [m]; omega)] at h_n1
          rw [hfilt_block m (4 * t + 2) (by dsimp [m]; omega) (by dsimp [m]; omega)] at h_t0
          rw [hfilt_block m (4 * t + 3) (by dsimp [m]; omega) (by dsimp [m]; omega)] at h_t1
          have hcs := hcnt_succ m
          change cnt (t + 1) = cnt t + if act m && childSel D ch m k then 1 else 0 at hcs
          have hstep_id : (act m && childSel D ch m k) = false →
              vals.getD (4 * t + 4) 0 = vals.getD (4 * t) 0 →
              vals.getD (4 * t + 5) 0 = vals.getD (4 * t + 1) 0 →
              vals.getD (4 * (t + 1)) 0 = (if cnt (t + 1) = 0 then 1 else 0) ∧
              vals.getD (4 * (t + 1) + 1) 0 = (if cnt (t + 1) = 1 then 1 else 0) := fun hf h4 h5 => by
            rw [hcs, hf, show 4 * (t + 1) = 4 * t + 4 by omega,
              show 4 * t + 4 + 1 = 4 * t + 5 by omega, h4, h5, ih0, ih1]; simp
          have hstep_inc : (act m && childSel D ch m k) = true →
              vals.getD (4 * t + 4) 0 = 0 →
              vals.getD (4 * t + 5) 0 = vals.getD (4 * t) 0 →
              vals.getD (4 * (t + 1)) 0 = (if cnt (t + 1) = 0 then 1 else 0) ∧
              vals.getD (4 * (t + 1) + 1) 0 = (if cnt (t + 1) = 1 then 1 else 0) := fun ht' h4 h5 => by
            rw [hcs, ht']
            simp only [↓reduceIte, show 4 * (t + 1) = 4 * t + 4 by omega, h4, h5, ih0]
            exact ⟨by simp, by by_cases hc : cnt t = 0 <;> simp [hc]⟩
          have hne0_2 : 4 * t + 2 ≠ 0 := by omega
          have hne0_3 : 4 * t + 3 ≠ 0 := by omega
          have hne0_4 : 4 * t + 4 ≠ 0 := by omega
          have hne0_5 : 4 * t + 5 ≠ 0 := by omega
          have hne23 : 4 * t + 2 ≠ 4 * t + 3 := by omega
          have hne24 : 4 * t + 2 ≠ 4 * t + 4 := by omega
          have hne25 : 4 * t + 2 ≠ 4 * t + 5 := by omega
          have hne34 : 4 * t + 3 ≠ 4 * t + 4 := by omega
          have hne35 : 4 * t + 3 ≠ 4 * t + 5 := by omega
          have hne45 : 4 * t + 4 ≠ 4 * t + 5 := by omega
          unfold demandStepEdges at h_n0 h_n1 h_t0 h_t1
          dsimp only at h_n0 h_n1 h_t0 h_t1
          cases hg : D.gates[m] with
          | const _ | var _ =>
              simp only [hg] at h_n0 h_n1
              have h4 : vals.getD (4 * t + 4) 0 = vals.getD (4 * t) 0 := by
                rw [h_n0]; dsimp only [m]; simp [ABPLabel.eval]
              have h5 : vals.getD (4 * t + 5) 0 = vals.getD (4 * t + 1) 0 := by
                rw [h_n1]; dsimp only [m]; simp [ABPLabel.eval]
              exact hstep_id (by simp [childSel, hg]) h4 h5
          | mul u v =>
              simp only [hg] at h_n0 h_n1
              by_cases huv : k.val = u ∨ k.val = v
              · simp only [huv, ↓reduceIte] at h_n0 h_n1
                have h4 : vals.getD (4 * t + 4) 0 = vals.getD (4 * t) 0 * (1 - if act m then 1 else 0) := by
                  rw [h_n0]; simp only [hne0_4, ↓reduceIte, zero_add, m,
                    List.filter_cons, List.filter_nil,
                    beq_self_eq_true, hne45.symm, beq_iff_eq,
                    List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, map_one, map_neg, xy, hpw.2.1 m]; ring
                have h5 : vals.getD (4 * t + 5) 0 =
                    vals.getD (4 * t) 0 * (if act m then 1 else 0) +
                    vals.getD (4 * t + 1) 0 * (1 - if act m then 1 else 0) := by
                  rw [h_n1]; simp only [hne0_5, ↓reduceIte, zero_add, m,
                    List.filter_cons, List.filter_nil,
                    beq_self_eq_true, hne45, beq_iff_eq,
                    List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, map_one, map_neg, xy, hpw.2.1 m]; ring
                have hsel : childSel D ch m k = true := by unfold childSel; simp [hg, huv]
                cases ham : act m
                · exact hstep_id (by simp [ham]) (by rw [h4, ham]; simp) (by rw [h5, ham]; simp)
                · exact hstep_inc (by simp [ham, hsel]) (by rw [h4, ham]; simp) (by rw [h5, ham]; simp)
              · simp only [huv, ↓reduceIte] at h_n0 h_n1
                have h4 : vals.getD (4 * t + 4) 0 = vals.getD (4 * t) 0 := by
                  rw [h_n0]; dsimp only [m]; simp [ABPLabel.eval]
                have h5 : vals.getD (4 * t + 5) 0 = vals.getD (4 * t + 1) 0 := by
                  rw [h_n1]; dsimp only [m]; simp [ABPLabel.eval]
                push Not at huv; exact hstep_id (by unfold childSel; simp [hg, huv.1, huv.2]) h4 h5
          | add u v =>
              simp only [hg] at h_n0 h_n1 h_t0 h_t1
              by_cases hboth : k.val = u ∧ k.val = v
              · rw [ite_eq_left hboth] at h_n0 h_n1
                have h4 : vals.getD (4 * t + 4) 0 = vals.getD (4 * t) 0 * (1 - if act m then 1 else 0) := by
                  rw [h_n0]; simp only [hne0_4, ↓reduceIte, zero_add, m,
                    List.filter_cons, List.filter_nil,
                    beq_self_eq_true, hne45.symm, beq_iff_eq,
                    List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, map_one, map_neg, xy, hpw.2.1 m]; ring
                have h5 : vals.getD (4 * t + 5) 0 =
                    vals.getD (4 * t) 0 * (if act m then 1 else 0) +
                    vals.getD (4 * t + 1) 0 * (1 - if act m then 1 else 0) := by
                  rw [h_n1]; simp only [hne0_5, ↓reduceIte, zero_add, m,
                    List.filter_cons, List.filter_nil,
                    beq_self_eq_true, hne45, beq_iff_eq,
                    List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, map_one, map_neg, xy, hpw.2.1 m]; ring
                have hsel : childSel D ch m k = true := by
                  unfold childSel; simp [hg, hboth.1, Or.inr (hboth.1.symm.trans hboth.2)]
                cases ham : act m
                · exact hstep_id (by simp [ham]) (by rw [h4, ham]; simp) (by rw [h5, ham]; simp)
                · exact hstep_inc (by simp [ham, hsel]) (by rw [h4, ham]; simp) (by rw [h5, ham]; simp)
              · simp only [hboth, ↓reduceIte] at h_n0 h_n1 h_t0 h_t1
                by_cases hku : k.val = u
                · simp only [hku, ↓reduceIte] at h_n0 h_n1 h_t0 h_t1
                  have hkv : k.val ≠ v := fun h => hboth ⟨hku, h⟩
                  have ht0 : vals.getD (4 * t + 2) 0 = vals.getD (4 * t) 0 * (if act m then 1 else 0) := by
                    rw [h_t0]; simp only [hne0_2, ↓reduceIte, zero_add, m,
                      List.filter_cons, List.filter_nil,
                      beq_self_eq_true, hne23.symm, hne24.symm, hne25.symm,
                      beq_iff_eq, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, xy, hpw.2.1 m, add_zero]
                  have ht1 : vals.getD (4 * t + 3) 0 = vals.getD (4 * t + 1) 0 * (if act m then 1 else 0) := by
                    rw [h_t1]; simp only [hne0_3, ↓reduceIte, zero_add, m,
                      List.filter_cons, List.filter_nil,
                      beq_self_eq_true, hne23, hne34.symm, hne35.symm,
                      beq_iff_eq, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, xy, hpw.2.1 m, add_zero]
                  have h4 : vals.getD (4 * t + 4) 0 =
                      vals.getD (4 * t) 0 * (1 - if act m then 1 else 0) +
                      vals.getD (4 * t + 2) 0 * (if ch m then 1 else 0) := by
                    rw [h_n0]; simp only [hne0_4, ↓reduceIte, zero_add, m,
                    List.filter_cons, List.filter_nil,
                      beq_self_eq_true, hne24, hne34, hne45.symm,
                      beq_iff_eq, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, map_one, map_neg, xy, hpw.2.1 m,
                      hpw.2.2 m]; ring
                  have h5 : vals.getD (4 * t + 5) 0 =
                      vals.getD (4 * t + 2) 0 * (1 - if ch m then 1 else 0) +
                      vals.getD (4 * t + 1) 0 * (1 - if act m then 1 else 0) +
                      vals.getD (4 * t + 3) 0 * (if ch m then 1 else 0) := by
                    rw [h_n1]; simp only [hne0_5, ↓reduceIte, zero_add, m,
                    List.filter_cons, List.filter_nil,
                      beq_self_eq_true, hne25, hne35, hne45,
                      beq_iff_eq, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, map_one, map_neg, xy, hpw.2.1 m,
                      hpw.2.2 m]; ring
                  rw [ht0] at h4 h5; rw [ht1] at h5
                  cases ham : act m <;> cases hcm : ch m
                  · exact hstep_id (by simp [ham]) (by rw [h4, ham, hcm]; simp) (by rw [h5, ham, hcm]; simp)
                  · exact hstep_id (by simp [ham]) (by rw [h4, ham, hcm]; simp) (by rw [h5, ham, hcm]; simp)
                  · exact hstep_inc (by unfold childSel; simp [hg, ham, hcm, hku])
                      (by rw [h4, ham, hcm]; simp) (by rw [h5, ham, hcm]; simp)
                  · exact hstep_id (by unfold childSel; simp [hg, ham, hcm, hkv])
                      (by rw [h4, ham, hcm]; simp) (by rw [h5, ham, hcm]; simp)
                · simp only [hku, ↓reduceIte] at h_n0 h_n1 h_t0 h_t1
                  by_cases hkv : k.val = v
                  · simp only [hkv, ↓reduceIte] at h_n0 h_n1 h_t0 h_t1
                    have ht0 : vals.getD (4 * t + 2) 0 = vals.getD (4 * t) 0 * (if act m then 1 else 0) := by
                      rw [h_t0]; simp only [hne0_2, ↓reduceIte, zero_add, m,
                      List.filter_cons, List.filter_nil,
                        beq_self_eq_true, hne23.symm, hne24.symm, hne25.symm,
                      beq_iff_eq, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, xy, hpw.2.1 m, add_zero]
                    have ht1 : vals.getD (4 * t + 3) 0 = vals.getD (4 * t + 1) 0 * (if act m then 1 else 0) := by
                      rw [h_t1]; simp only [hne0_3, ↓reduceIte, zero_add, m,
                      List.filter_cons, List.filter_nil,
                        beq_self_eq_true, hne23, hne34.symm, hne35.symm,
                      beq_iff_eq, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, xy, hpw.2.1 m, add_zero]
                    have h4 : vals.getD (4 * t + 4) 0 =
                        vals.getD (4 * t) 0 * (1 - if act m then 1 else 0) +
                        vals.getD (4 * t + 2) 0 * (1 - if ch m then 1 else 0) := by
                      rw [h_n0]; simp only [hne0_4, ↓reduceIte, zero_add, m,
                    List.filter_cons, List.filter_nil,
                        beq_self_eq_true, hne24, hne34, hne45.symm,
                      beq_iff_eq, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, map_one, map_neg, xy, hpw.2.1 m,
                        hpw.2.2 m]; ring
                    have h5 : vals.getD (4 * t + 5) 0 =
                        vals.getD (4 * t + 2) 0 * (if ch m then 1 else 0) +
                        vals.getD (4 * t + 1) 0 * (1 - if act m then 1 else 0) +
                        vals.getD (4 * t + 3) 0 * (1 - if ch m then 1 else 0) := by
                      rw [h_n1]; simp only [hne0_5, ↓reduceIte, zero_add, m,
                    List.filter_cons, List.filter_nil,
                        beq_self_eq_true, hne25, hne35, hne45,
                      beq_iff_eq, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, ABPLabel.eval, map_one, map_neg, xy, hpw.2.1 m,
                        hpw.2.2 m]; ring
                    rw [ht0] at h4 h5; rw [ht1] at h5
                    cases ham : act m <;> cases hcm : ch m
                    · exact hstep_id (by simp [ham]) (by rw [h4, ham, hcm]; simp) (by rw [h5, ham, hcm]; simp)
                    · exact hstep_id (by simp [ham]) (by rw [h4, ham, hcm]; simp) (by rw [h5, ham, hcm]; simp)
                    · exact hstep_id (by unfold childSel; simp [hg, ham, hcm, hku])
                        (by rw [h4, ham, hcm]; simp) (by rw [h5, ham, hcm]; simp)
                    · exact hstep_inc (by unfold childSel; simp [hg, ham, hcm, hkv])
                        (by rw [h4, ham, hcm]; simp) (by rw [h5, ham, hcm]; simp)
                  · simp only [hkv, ↓reduceIte] at h_n0 h_n1
                    have h4 : vals.getD (4 * t + 4) 0 = vals.getD (4 * t) 0 := by
                      rw [h_n0]; dsimp only [m]; simp [ABPLabel.eval]
                    have h5 : vals.getD (4 * t + 5) 0 = vals.getD (4 * t + 1) 0 := by
                      rw [h_n1]; dsimp only [m]; simp [ABPLabel.eval]
                    exact hstep_id (by unfold childSel; cases ch m <;> simp [hg, hku, hkv]) h4 h5
    obtain ⟨hs0, hs1⟩ := hinv D.gates.length (le_refl _)
    have hcnt_s : cnt D.gates.length = ptInDeg D act ch k := by
      dsimp only [cnt, ptInDeg]; congr 1; ext m; simp
    rw [hcnt_s] at hs0 hs1
    change vals.getD (4 * D.gates.length + 2) 0 = _
    rw [hstep_v (4 * D.gates.length + 2) (by omega)]
    have hfilt_snk : A.edges.filter (fun ed => ed.v == 4 * D.gates.length + 2) = demandFinEdges D r k := by
      dsimp only [A, demandFactorABP]; rw [List.filter_append]
      have hst0 : (((List.finRange D.gates.length).map (demandStepEdges D k)).flatten).filter
          (fun ed => ed.v == 4 * D.gates.length + 2) = [] := by
        rw [List.filter_eq_nil_iff]; intro ed hed
        simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hed
        obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hed
        have := (demandStepEdges_props D k m).2 ed hm
        have := m.isLt; simp [show ed.v ≠ 4 * D.gates.length + 2 by omega]
      rw [hst0, List.nil_append]; unfold demandFinEdges; by_cases hkr : k = r <;> simp [hkr]
    rw [hfilt_snk]; unfold demandFinEdges
    by_cases hkr : k = r
    · subst hkr
      simp only [↓reduceIte, show 4 * D.gates.length + 2 ≠ 0 by omega, zero_add, List.map_singleton,
        List.sum_singleton, ABPLabel.eval, xy, hpw.2.1 k, hs0]
      cases act k <;> by_cases hd : ptInDeg D act ch k = 0 <;> simp [hd]
    · simp only [hkr, ↓reduceIte, show 4 * D.gates.length + 2 ≠ 0 by omega, zero_add, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, ABPLabel.eval, xy, hpw.2.1 k, hs0, hs1, map_one, map_neg]
      cases act k <;> by_cases hd0 : ptInDeg D act ch k = 0 <;> by_cases hd1 : ptInDeg D act ch k = 1 <;>
        simp [hd0, hd1]

private theorem list_finRange_prod_eq {M : Type*} [CommMonoid M] (n : Nat) (f : Fin n → M) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hts : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← hts, List.prod_toFinset f hnd]

/-- Full Malod–Portier parse-tree verifier `ABP` for a multiplicatively disjoint `ArithDAG D`. -/
def parseTreeABP {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (hout : D.output < D.gates.length) : ABP R (N + (w + 2 * D.gates.length)) :=
  let r : Fin D.gates.length := ⟨D.output, hout⟩
  abpProdList
    (((List.finRange D.gates.length).map (leafFactorABP D)) ++
     ((List.finRange D.gates.length).map (chNormFactorABP D)) ++
     ((List.finRange D.gates.length).map (demandFactorABP D r)))

/-- Exact specification of `parseTreeABP`: well-formedness, `O(s^2)` vertex/edge counts, and
exact parse-tree evaluation over Boolean `(act, ch)` witnesses. -/
theorem parseTreeABP_spec {R : Type} [CommRing R] {N w : Nat} (D : ArithDAG R (N + w))
    (hout : D.output < D.gates.length) :
    let s := D.gates.length
    let r : Fin s := ⟨D.output, hout⟩
    (parseTreeABP D hout).WellFormed = true ∧
    (parseTreeABP D hout).numVerts ≤ 4 * s * s + 9 * s + 2 ∧
    (parseTreeABP D hout).edges.length ≤ 11 * s * s + 14 * s + 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S) (e : Fin w → Bool)
      (act ch : Fin s → Bool),
      (parseTreeABP D hout).evalRing ι (concatBoolWitness x (packPTWitness e act ch)) =
        if isValidParseTree D r act ch then
          ∏ k : Fin s, ptLeafVal D ι (concatBoolWitness x e) act k
        else 0 := by
  let s := D.gates.length
  let r : Fin s := ⟨D.output, hout⟩
  let L1 := (List.finRange s).map (leafFactorABP D)
  let L2 := (List.finRange s).map (chNormFactorABP D)
  let L3 := (List.finRange s).map (demandFactorABP D r)
  have hwf : ∀ A ∈ L1 ++ L2 ++ L3, A.WellFormed = true := by
    intro A hA
    simp only [L1, L2, L3, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hA
    rcases hA with (⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · exact (leafFactorABP_spec D k).1
    · exact (chNormFactorABP_spec D k).1
    · exact (demandFactorABP_spec D r k).1
  have hprod := abpProdList_spec (L1 ++ L2 ++ L3) hwf
  have hsum_le : ∀ {α : Type} (ls : List α) (f : α → Nat) (B : Nat),
      (∀ a ∈ ls, f a ≤ B) → (ls.map f).sum ≤ ls.length * B := fun ls f B hf => by
    induction ls with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hf a List.mem_cons_self
        have h2 := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
        omega
  refine ⟨hprod.1, ?_, ?_, fun {S} _ ι x e act ch => ?_⟩
  · change (abpProdList (L1 ++ L2 ++ L3)).numVerts ≤ _
    rw [hprod.2.1, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have h1 := hsum_le L1 (fun A => A.numVerts) 3 (fun A hA => by
      simp only [L1, List.mem_map] at hA; obtain ⟨k, _, rfl⟩ := hA; exact (leafFactorABP_spec D k).2.1)
    have h2 := hsum_le L2 (fun A => A.numVerts) 3 (fun A hA => by
      simp only [L2, List.mem_map] at hA; obtain ⟨k, _, rfl⟩ := hA; exact (chNormFactorABP_spec D k).2.1)
    have h3 := hsum_le L3 (fun A => A.numVerts) (4 * s + 3) (fun A hA => by
      simp only [L3, List.mem_map] at hA; obtain ⟨k, _, rfl⟩ := hA
      exact Nat.le_of_eq (demandFactorABP_spec D r k).2.1)
    have hl1 : L1.length = s := by simp [L1]
    have hl2 : L2.length = s := by simp [L2]
    have hl3 : L3.length = s := by simp [L3]
    rw [hl1] at h1; rw [hl2] at h2; rw [hl3] at h3
    have hr : s * (4 * s + 3) = 4 * D.gates.length * D.gates.length + 3 * s := by dsimp [s]; ring
    rw [hr] at h3; omega
  · change (abpProdList (L1 ++ L2 ++ L3)).edges.length ≤ _
    rw [hprod.2.2.1, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have h1 := hsum_le L1 (fun A => A.edges.length) 4 (fun A hA => by
      simp only [L1, List.mem_map] at hA; obtain ⟨k, _, rfl⟩ := hA; exact (leafFactorABP_spec D k).2.2.1)
    have h2 := hsum_le L2 (fun A => A.edges.length) 4 (fun A hA => by
      simp only [L2, List.mem_map] at hA; obtain ⟨k, _, rfl⟩ := hA; exact (chNormFactorABP_spec D k).2.2.1)
    have h3 := hsum_le L3 (fun A => A.edges.length) (11 * s + 3) (fun A hA => by
      simp only [L3, List.mem_map] at hA; obtain ⟨k, _, rfl⟩ := hA; exact (demandFactorABP_spec D r k).2.2.1)
    have hl1 : L1.length = s := by simp [L1]
    have hl2 : L2.length = s := by simp [L2]
    have hl3 : L3.length = s := by simp [L3]
    rw [hl1] at h1; rw [hl2] at h2; rw [hl3] at h3
    have hltot : (L1 ++ L2 ++ L3).length = 3 * s := by simp [hl1, hl2, hl3]; omega
    rw [hltot]
    have hr : s * (11 * s + 3) = 11 * D.gates.length * D.gates.length + 3 * s := by dsimp [s]; ring
    rw [hr] at h3; omega
  · change (abpProdList (L1 ++ L2 ++ L3)).evalRing ι (concatBoolWitness x (packPTWitness e act ch)) = _
    rw [hprod.2.2.2, List.map_append, List.map_append, List.prod_append, List.prod_append]
    have hp1 : (L1.map fun A => A.evalRing ι (concatBoolWitness x (packPTWitness e act ch))).prod =
        ∏ k : Fin s, ptLeafVal D ι (concatBoolWitness x e) act k := by
      dsimp only [L1]; rw [List.map_map, list_finRange_prod_eq]
      exact Finset.prod_congr rfl fun k _ => (leafFactorABP_spec D k).2.2.2 ι x e act ch
    have hp2 : (L2.map fun A => A.evalRing ι (concatBoolWitness x (packPTWitness e act ch))).prod =
        ∏ k : Fin s, if (if act k && isAddGate D.gates[k] then true else !ch k) then (1 : S) else 0 := by
      dsimp only [L2]; rw [List.map_map, list_finRange_prod_eq]
      exact Finset.prod_congr rfl fun k _ => (chNormFactorABP_spec D k).2.2.2 ι x e act ch
    have hp3 : (L3.map fun A => A.evalRing ι (concatBoolWitness x (packPTWitness e act ch))).prod =
        ∏ k : Fin s, if (if k = r then act r && decide (ptInDeg D act ch r = 0)
            else decide (ptInDeg D act ch k = if act k then 1 else 0)) then (1 : S) else 0 := by
      dsimp only [L3]; rw [List.map_map, list_finRange_prod_eq]
      exact Finset.prod_congr rfl fun k _ => (demandFactorABP_spec D r k).2.2.2 ι x e act ch
    rw [hp1, hp2, hp3]
    by_cases hv : isValidParseTree D r act ch = true
    · rw [ite_eq_left hv]
      have hv' := (isValidParseTree_iff D r act ch).mp hv
      have h2_1 : (∏ k : Fin s,
          if (if act k && isAddGate D.gates[k] then true else !ch k) then (1 : S) else 0) = 1 :=
        Finset.prod_eq_one fun k _ => by
          cases ha : act k <;> cases hg : isAddGate D.gates[k]
          · simp [hv'.2.2.2 k (Or.inl ha)]
          · simp [hv'.2.2.2 k (Or.inl ha)]
          · simp [hv'.2.2.2 k (Or.inr hg)]
          · simp
      have h3_1 : (∏ k : Fin s, if (if k = r then act r && decide (ptInDeg D act ch r = 0)
          else decide (ptInDeg D act ch k = if act k then 1 else 0)) then (1 : S) else 0) = 1 :=
        Finset.prod_eq_one fun k _ => by
          by_cases hkr : k = r
          · subst hkr; simp [hv'.1, hv'.2.1]
          · simp [hkr, hv'.2.2.1 k hkr]
      rw [h2_1, h3_1, mul_one, mul_one]
    · rw [ite_eq_right hv]
      rw [isValidParseTree_iff] at hv; push Not at hv
      by_cases hcond : act r = true ∧ ptInDeg D act ch r = 0 ∧
          (∀ k : Fin s, k ≠ r → ptInDeg D act ch k = if act k then 1 else 0)
      · obtain ⟨k₀, hor, hch_ne⟩ := hv hcond.1 hcond.2.1 hcond.2.2
        have hch_t : ch k₀ = true := Bool.eq_true_of_not_eq_false hch_ne
        have h2_0 : (∏ k : Fin s,
            if (if act k && isAddGate D.gates[k] then true else !ch k) then (1 : S) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k₀) (by
            rcases hor with ha | hg
            · simp [ha, hch_t]
            · have hg' : isAddGate D.gates[k₀.val] = false := hg; simp [hg', hch_t])
        rw [h2_0, mul_zero, zero_mul]
      · have h3_0 : (∏ k : Fin s, if (if k = r then act r && decide (ptInDeg D act ch r = 0)
            else decide (ptInDeg D act ch k = if act k then 1 else 0)) then (1 : S) else 0) = 0 := by
          by_cases hr0 : act r = true ∧ ptInDeg D act ch r = 0
          · have hnotk : ¬ ∀ k : Fin s, k ≠ r → ptInDeg D act ch k = if act k then 1 else 0 :=
              fun hk => hcond ⟨hr0.1, hr0.2, hk⟩
            push Not at hnotk; obtain ⟨k₀, hne, hdeg_ne⟩ := hnotk
            exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hne, hdeg_ne])
          · exact Finset.prod_eq_zero (Finset.mem_univ r) (by
              simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hr0])
        rw [h3_0, mul_zero]

end ParseTreeReduction

end PNP.CL24MonotoneBorderValuationCore
