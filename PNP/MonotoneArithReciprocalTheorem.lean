/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ReciprocalLaurentElimCore
import PNP.SchwartzZippelAndPITCore
import PNP.JerrumSnirMonotoneSeparations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Arithmetic Reciprocal Elimination & Exponential Lower Bounds (`TR20-178`)

This module formalizes the arithmetic theorems of Stasys Jukna, Hannes Seiwert, and Igor Sergeev,
*Reciprocal Inputs in Arithmetic and Tropical Circuits* (*ECCC* `TR20-178`,
`https://eccc.weizmann.ac.il/report/2020/178/` , Keldysh preprint DOI `10.20948/mvk-2022-61`):

1. **`RecipMonoAlgCirc`, `MvPolynomial` Lifting, & `[TR20-E4]` Denominator Clearing (`Section 1`):**
   - Models `(+, ·, x_i⁻¹)` monotone arithmetic circuits `RecipMonoAlgCirc N` over `ℚ_{>0}^N`,
     bridges non-Laurent `LaurentPoly NNRat N` to `MvPolynomial (Fin N) ℚ`, and proves
     right cancellation by non-negative monomials.
   - Implements `[TR20-E4]` denominator clearing (`plusMulCirc_clearDenom`): every well-formed
     `PlusMulCirc NNRat N` of size `s` clears to a well-formed `Nat`-constant `MonotoneAlgCirc N`
     of size `≤ 3 * s` computing `D_out * F` for an explicit `D_out ≥ 1`.

2. **Theorem 1, Corollary 1 (`co-P`), & Proposition 1 (`[TR20-E3]`, `Section 2`):**
   - **Theorem 1 (`recip_arith_theorem1`):** Any well-formed `(+, ·, x_i⁻¹)` circuit `Φ` of size
     `s` agreeing on `ℚ_{>0}^N` with a non-Laurent polynomial `P` computes `P` identically as a
     formal polynomial via `PNP.SchwartzZippelPIT.schwartz_zippel_nonzero_point_exists` on the
     positive grid `{1, …, d + 1}^N`, yielding a `(+, ·)` circuit of size `≤ 85 * N * s^2 + 12 * s`
     (`≤ 85 * N * s^2` for `N ≥ 1`) and a cleared `Nat`-constant circuit of size `≤ 255 * N * s^2 + 36 * s`.
   - **Corollary 1 (`recip_arith_corollary1_coP`):** Complement polynomial `co-P(x) = (∏ x_i) P(1/x)`
     for multilinear `(+, ·)` circuits of size `s` admits `(+, ·)` size `O(N s^2 + N^3)`.
   - **Proposition 1 (`prop1_harmRecip_to_divCirc`, `prop1_divCirc_to_harmRecip`):** Mutual linear-factor
     simulation between `(+, ·, /)` and `(+, ·, ⊕, x_i⁻¹)` (`x ⊕ y = x y / (x + y)`) on `ℚ_{>0}^N`,
     plus explicit `[TR20-E3]` `x_0 = 0` boundary failure witnesses.

3. **Exponential `(+, ·, x_i⁻¹)` Lower Bounds & Complexity Separations (`Section 3`):**
   - Proves `2^((n+2)/3) ≤ 510 * n^3 * s^2` for `Permanent` (`perm_recip_mono_exp_lower_bound`)
     and `2^(n/3) ≤ 1020 * n^4 * s^2` for directed spanning `arborescenceFamily`
     (`arborescence_recip_mono_exp_lower_bound`), yielding `¬ InRecipMVP permFamily` and
     `InVP arborescenceFamily ∧ ¬ InRecipMVP arborescenceFamily`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MonotoneArithReciprocalTheorem

open scoped BigOperators NNRat
open PNP.MonotoneAlgebraicCore
open PNP.JerrumSnirMonotoneSeparations
open PNP.SchwartzZippelPIT
open PNP.ReciprocalLaurentElimCore

/-! ## Section 1: `RecipMonoAlgCirc`, `MvPolynomial` Lifting, & `[TR20-E4]` Denominator Clearing -/

/-- Canonical `(+, ·, x_i⁻¹)` monotone arithmetic circuit model over `NNRat`. -/
abbrev RecipMonoAlgCirc (N : Nat) : Type := RecipCirc NNRat N

/-- Cast a non-negative rational vector `Fin N → NNRat` to `Fin N → ℚ`. -/
def nnratToRatVec {N : Nat} (x : Fin N → NNRat) : Fin N → ℚ := fun i => (x i : ℚ)

/-- Reciprocal vector `fun i => (x i)⁻¹` on `Fin N → NNRat`. -/
def nnratInvVec {N : Nat} (x : Fin N → NNRat) : Fin N → NNRat := fun i => (x i)⁻¹

/-- Positivity on all coordinates guarantees `x i * (x i)⁻¹ = 1` in `NNRat`. -/
theorem nnrat_pos_mul_inv {N : Nat} {x : Fin N → NNRat} (hx : ∀ i, 0 < (x i : ℚ)) :
    ∀ i : Fin N, x i * nnratInvVec x i = 1 := by
  intro i
  exact NNRat.coe_injective (by
    rw [NNRat.coe_mul, nnratInvVec, NNRat.coe_inv]
    exact mul_inv_cancel₀ (ne_of_gt (hx i)))

/-- Positive `ℚ`-grid `{1, …, d + 1}` of cardinality `d + 1`. -/
noncomputable def posRatGrid (d : Nat) : Finset ℚ :=
  (Finset.range (d + 1)).image (fun k => ((k + 1 : Nat) : ℚ))

/-- Exact cardinality `(posRatGrid d).card = d + 1`. -/
theorem card_posRatGrid (d : Nat) : (posRatGrid d).card = d + 1 := by
  rw [posRatGrid, Finset.card_image_of_injective _ (fun a b h => by
    have : ((a + 1 : Nat) : ℚ) = ((b + 1 : Nat) : ℚ) := h
    have hab : a + 1 = b + 1 := Nat.cast_injective this
    omega), Finset.card_range]

/-- Every element of `posRatGrid d` comes from a positive natural `k + 1` with `0 < ((k + 1 : Nat) : ℚ)`. -/
theorem mem_posRatGrid_iff {d : Nat} {q : ℚ} :
    q ∈ posRatGrid d ↔ ∃ k < d + 1, q = ((k + 1 : Nat) : ℚ) := by
  simp only [posRatGrid, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨k, hk, heq⟩ => ⟨k, hk, heq.symm⟩, fun ⟨k, hk, heq⟩ => ⟨k, hk, heq.symm⟩⟩

/-- Every element of `posRatGrid d` is strictly positive (`≥ 1`). -/
theorem pos_of_mem_posRatGrid {d : Nat} {q : ℚ} (hq : q ∈ posRatGrid d) : 0 < q := by
  obtain ⟨k, _, rfl⟩ := mem_posRatGrid_iff.mp hq
  exact_mod_cast Nat.succ_pos k

/-- Convert `LaurentMonom N` exponent tuple (via `Int.toNat`) into `Fin N →₀ Nat`. -/
noncomputable def laurentMonomToFinsupp {N : Nat} (m : LaurentMonom N) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (m.exp i).toNat)

/-- Coordinate lookup on `laurentMonomToFinsupp`. -/
@[simp] theorem laurentMonomToFinsupp_apply {N : Nat} (m : LaurentMonom N) (i : Fin N) :
    laurentMonomToFinsupp m i = (m.exp i).toNat := rfl

/-- Injectivity of `laurentMonomToFinsupp` on non-negative Laurent monomials. -/
theorem laurentMonomToFinsupp_injOn {N : Nat} {a b : LaurentMonom N}
    (ha : LaurentMonom.IsNonNegMonom a) (hb : LaurentMonom.IsNonNegMonom b)
    (heq : laurentMonomToFinsupp a = laurentMonomToFinsupp b) : a = b := by
  ext i
  have h1 := congrArg (fun f : Fin N →₀ ℕ => (f i : Int)) heq
  simp only [laurentMonomToFinsupp_apply] at h1
  rwa [Int.toNat_of_nonneg (ha i), Int.toNat_of_nonneg (hb i)] at h1

/-- Formal degree of the non-negative projection `∑ i, (m.exp i).toNat`. -/
def nonNegDeg {N : Nat} (m : LaurentMonom N) : Nat :=
  ∑ i : Fin N, (m.exp i).toNat

/-- Sum of `Finsupp` exponents equals `nonNegDeg`. -/
theorem finsupp_sum_laurentMonomToFinsupp {N : Nat} (m : LaurentMonom N) :
    ((laurentMonomToFinsupp m).sum fun _ e => e) = nonNegDeg m := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

/-- Lift a `LaurentPoly NNRat N` (using its non-negative exponents) to `MvPolynomial (Fin N) ℚ`. -/
noncomputable def laurentToMvPoly {N : Nat} (P : LaurentPoly NNRat N) : MvPolynomial (Fin N) ℚ :=
  ∑ m ∈ P.supp, MvPolynomial.monomial (laurentMonomToFinsupp m) ((P.coeff m : NNRat) : ℚ)

/-- Evaluation of `laurentToMvPoly P` at `nnratToRatVec x` equals `(P.evalNonNeg x : ℚ)`. -/
theorem laurentToMvPoly_eval_nnrat {N : Nat} (P : LaurentPoly NNRat N) (x : Fin N → NNRat) :
    MvPolynomial.eval (nnratToRatVec x) (laurentToMvPoly P) = (P.evalNonNeg x : ℚ) := by
  unfold laurentToMvPoly LaurentPoly.evalNonNeg
  rw [map_sum]
  change _ = NNRat.coeHom (∑ m ∈ P.supp, P.coeff m * LaurentPoly.evalNonNegMonom x m)
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul]
  congr 1
  unfold LaurentPoly.evalNonNegMonom
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (nnratToRatVec x i) ^ (laurentMonomToFinsupp m) i = NNRat.coeHom (x i ^ (m.exp i).toNat)
  simp [nnratToRatVec, laurentMonomToFinsupp_apply]

/-- Total degree bound on `laurentToMvPoly P`. -/
theorem laurentToMvPoly_totalDegree_le {N : Nat} (P : LaurentPoly NNRat N) :
    (laurentToMvPoly P).totalDegree ≤ P.supp.sup nonNegDeg := by
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  calc (MvPolynomial.monomial (laurentMonomToFinsupp m) ((P.coeff m : NNRat) : ℚ)).totalDegree
      ≤ (laurentMonomToFinsupp m).sum fun _ => id := MvPolynomial.totalDegree_monomial_le _ _
    _ = nonNegDeg m := finsupp_sum_laurentMonomToFinsupp m
    _ ≤ P.supp.sup nonNegDeg := Finset.le_sup hm

/-- Injectivity of `laurentToMvPoly` on non-Laurent polynomials `LaurentPoly NNRat N`. -/
theorem laurentPoly_eq_of_laurentToMvPoly_eq {N : Nat} {P Q : LaurentPoly NNRat N}
    (hP : P.IsNonLaurent) (hQ : Q.IsNonLaurent)
    (heq : laurentToMvPoly P = laurentToMvPoly Q) : P = Q := by
  apply LaurentPoly.ext
  intro m
  by_cases hm : LaurentMonom.IsNonNegMonom m
  · have hcoeff := congrArg (fun F : MvPolynomial (Fin N) ℚ => F.coeff (laurentMonomToFinsupp m)) heq
    have extract : ∀ R : LaurentPoly NNRat N, R.IsNonLaurent →
        (laurentToMvPoly R).coeff (laurentMonomToFinsupp m) = ((R.coeff m : NNRat) : ℚ) := by
      intro R hR
      rw [laurentToMvPoly, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hmR : m ∈ R.supp
      · rw [Finset.sum_eq_single m]
        · simp
        · intro m' hm' hne
          have hne_f : laurentMonomToFinsupp m' ≠ laurentMonomToFinsupp m := fun h =>
            hne (laurentMonomToFinsupp_injOn (hR m' hm') hm h)
          simp [hne_f]
        · intro hn; exact False.elim (hn hmR)
      · have h0 : R.coeff m = 0 := not_not.mp (mt (R.mem_supp_iff m).mpr hmR)
        rw [h0, NNRat.coe_zero]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        have hne_f : laurentMonomToFinsupp m' ≠ laurentMonomToFinsupp m := fun h =>
          hmR ((laurentMonomToFinsupp_injOn (hR m' hm') hm h) ▸ hm')
        simp [hne_f]
    rw [extract P hP, extract Q hQ] at hcoeff
    exact NNRat.coe_injective hcoeff
  · have hmP : m ∉ P.supp := fun h => hm (hP m h)
    have hmQ : m ∉ Q.supp := fun h => hm (hQ m h)
    have hP0 : P.coeff m = 0 := not_not.mp (mt (P.mem_supp_iff m).mpr hmP)
    have hQ0 : Q.coeff m = 0 := not_not.mp (mt (Q.mem_supp_iff m).mpr hmQ)
    rw [hP0, hQ0]

/-- Right cancellation by a single monomial `LaurentPoly.monom S a` in any `IsPosZeroSemiring`. -/
theorem laurentPoly_mul_monom_right_cancel {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} {P Q : LaurentPoly S N} (a : LaurentMonom N)
    (h : P.mul (LaurentPoly.monom S a) = Q.mul (LaurentPoly.monom S a)) : P = Q := by
  ext m
  have hc := congrArg (fun R : LaurentPoly S N => R.coeff (m + a)) h
  simpa [LaurentPoly.coeff_mul_monom, LaurentMonom.add_sub_cancel_right] using hc

/-- Lift `MonotoneAlgebraicCore.Monomial N` to `Fin N →₀ ℕ`. -/
noncomputable def monomialToFinsupp {N : Nat} (m : Monomial N) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m.exp

/-- Lift `MonoFormalPoly N` to `MvPolynomial (Fin N) ℚ`. -/
noncomputable def monoFormalToMvPoly {N : Nat} (P : MonoFormalPoly N) : MvPolynomial (Fin N) ℚ :=
  ∑ m ∈ P.supp, MvPolynomial.monomial (monomialToFinsupp m) ((P.coeff m : Nat) : ℚ)

/-- Evaluation of `monoFormalToMvPoly P` at `fun i => (x i : ℚ)` matches `(P.eval x : ℚ)`. -/
theorem monoFormalToMvPoly_eval_nat {N : Nat} (P : MonoFormalPoly N) (x : Fin N → Nat) :
    MvPolynomial.eval (fun i => (x i : ℚ)) (monoFormalToMvPoly P) = ((P.eval x : Nat) : ℚ) := by
  unfold monoFormalToMvPoly MonoFormalPoly.eval
  rw [map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Nat.cast_mul]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [monomialToFinsupp, Monomial.eval]

/-- Total degree of `monoFormalToMvPoly P` is bounded by `P.supp.sup Monomial.degree`. -/
theorem monoFormalToMvPoly_totalDegree_le {N : Nat} (P : MonoFormalPoly N) :
    (monoFormalToMvPoly P).totalDegree ≤ P.supp.sup Monomial.degree := by
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  calc (MvPolynomial.monomial (monomialToFinsupp m) ((P.coeff m : Nat) : ℚ)).totalDegree
      ≤ (monomialToFinsupp m).sum fun _ => id := MvPolynomial.totalDegree_monomial_le _ _
    _ = m.degree := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
    _ ≤ P.supp.sup Monomial.degree := Finset.le_sup hm

/-- Injectivity of `monoFormalToMvPoly` on valid `MonoFormalPoly N` polynomials. -/
theorem monoFormalPoly_eq_of_mvPoly_eq {N : Nat} {P Q : MonoFormalPoly N}
    (hP : P.Valid) (hQ : Q.Valid)
    (heq : monoFormalToMvPoly P = monoFormalToMvPoly Q) :
    (∀ m : Monomial N, P.coeff m = Q.coeff m) ∧ P.supp = Q.supp := by
  have hc : ∀ m : Monomial N, P.coeff m = Q.coeff m := by
    intro m
    have hcoeff := congrArg (fun F : MvPolynomial (Fin N) ℚ => F.coeff (monomialToFinsupp m)) heq
    have extract : ∀ R : MonoFormalPoly N, R.Valid →
        (monoFormalToMvPoly R).coeff (monomialToFinsupp m) = ((R.coeff m : Nat) : ℚ) := by
      intro R hR
      rw [monoFormalToMvPoly, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hmR : m ∈ R.supp
      · rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hne
          have hne_f : monomialToFinsupp m' ≠ monomialToFinsupp m := fun h => by
            apply hne; ext i; exact congrArg (fun f : Fin N →₀ ℕ => f i) h
          simp [hne_f]
        · intro hn; exact False.elim (hn hmR)
      · have h0 : R.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hR m).mpr hmR)
        rw [h0, Nat.cast_zero]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        have hne_f : monomialToFinsupp m' ≠ monomialToFinsupp m := fun h => by
          have : m' = m := by ext i; exact congrArg (fun f : Fin N →₀ ℕ => f i) h
          exact hmR (this ▸ hm')
        simp [hne_f]
    rw [extract P hP, extract Q hQ] at hcoeff
    exact Nat.cast_injective hcoeff
  refine ⟨hc, ?_⟩
  ext m
  rw [hP m, hQ m, hc m]

/-- Map `evalMonotone` over `Nat` to `ℚ` via `Nat.cast`. -/
theorem evalMonotone_natCast_rat {N : Nat} (C : MonotoneAlgCirc N) (x : Fin N → Nat) :
    evalMonotone C (fun i => (x i : ℚ)) = ((evalMonotone C x : Nat) : ℚ) := by
  have hg : ∀ (gs : List (MonoAlgGate N)) (acc : List Nat),
      evalMonoAlgGates (fun i => (x i : ℚ)) gs (acc.map Nat.cast) =
        (evalMonoAlgGates x gs acc).map Nat.cast := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        have hw : ∀ w : MonoAlgWire N,
            w.eval (fun i => (x i : ℚ)) (acc.map Nat.cast) = ((w.eval x acc : Nat) : ℚ) := by
          intro w; cases w with
          | const c => rfl
          | var i => rfl
          | gate idx =>
              simp only [MonoAlgWire.eval]
              induction acc generalizing idx with
              | nil => simp [List.getD]
              | cons a as iha => cases idx with | zero => simp | succ k => simpa using iha k
        have hgate : g.eval (fun i => (x i : ℚ)) (acc.map Nat.cast) =
            ((g.eval x acc : Nat) : ℚ) := by
          cases g with
          | add l r => simp [MonoAlgGate.eval, hw]
          | mul l r => simp [MonoAlgGate.eval, hw]
        change evalMonoAlgGates (fun i => (x i : ℚ)) gs
          (acc.map Nat.cast ++ [g.eval (fun i => (x i : ℚ)) (acc.map Nat.cast)]) = _
        rw [hgate, ← List.map_singleton (f := Nat.cast), ← List.map_append]
        exact ih (acc ++ [g.eval x acc])
  unfold evalMonotone
  have h1 := hg C.gates []
  simp only [List.map_nil] at h1
  rw [h1]
  cases C.output with
  | const c => rfl
  | var i => rfl
  | gate idx =>
      simp only [MonoAlgWire.eval]
      induction (evalMonoAlgGates x C.gates []) generalizing idx with
      | nil => simp [List.getD]
      | cons a as ih => cases idx with | zero => simp | succ k => simpa using ih k

/-! ### `[TR20-E4]` Denominator Clearing for `PlusMulCirc NNRat N` -/

/-- Scale-pair representation resolving a `PlusMulWire NNRat N` to `(w, d)` with `w = d * wire`. -/
def clearWirePair {N : Nat} (outMap : List (MonoAlgWire N × Nat)) :
    PlusMulWire NNRat N → MonoAlgWire N × Nat
  | .const c => (.const c.num, c.den)
  | .var i => (.var i, 1)
  | .gate idx => outMap.getD idx (.const 0, 1)

/-- Loop building a `MonotoneAlgCirc N` clearing all `NNRat` denominators locally (`≤ 3 * s`). -/
def clearDenomLoop {N : Nat} :
    List (PlusMulGate NNRat N) → List (MonoAlgGate N) → List (MonoAlgWire N × Nat) →
      List (MonoAlgGate N) × List (MonoAlgWire N × Nat)
  | [], accG, outMap => (accG, outMap)
  | g :: gs, accG, outMap =>
      let b := accG.length
      match g with
      | .mul l r =>
          let (wl, dl) := clearWirePair outMap l
          let (wr, dr) := clearWirePair outMap r
          clearDenomLoop gs (accG ++ [.mul wl wr]) (outMap ++ [(.gate b, dl * dr)])
      | .add l r =>
          let (wl, dl) := clearWirePair outMap l
          let (wr, dr) := clearWirePair outMap r
          let g0 : MonoAlgGate N := .mul (.const dr) wl
          let g1 : MonoAlgGate N := .mul (.const dl) wr
          let g2 : MonoAlgGate N := .add (.gate b) (.gate (b + 1))
          clearDenomLoop gs (accG ++ [g0, g1, g2]) (outMap ++ [(.gate (b + 2), dl * dr)])

/-- Compile `C : PlusMulCirc NNRat N` into `(M : MonotoneAlgCirc N, D_out : Nat)` clearing denominators. -/
def clearPlusMulCircDenom {N : Nat} (C : PlusMulCirc NNRat N) : MonotoneAlgCirc N × Nat :=
  let (gs, outMap) := clearDenomLoop C.gates [] []
  let (wOut, dOut) := clearWirePair outMap C.output
  (⟨gs, wOut⟩, dOut)

/-- Invariant for `clearDenomLoop` across arbitrary `x : Fin N → NNRat`. -/
def ClearDenomInv {N : Nat} (x : Fin N → NNRat) (proc : List (PlusMulGate NNRat N))
    (accG : List (MonoAlgGate N)) (outMap : List (MonoAlgWire N × Nat)) : Prop :=
  outMap.length = proc.length ∧
    ∀ (k : Nat) (hk : k < outMap.length),
      let (w, d) := outMap[k]'hk
      0 < d ∧ w.valid accG.length = true ∧
        (w.eval (nnratToRatVec x) (evalMonoAlgGates (nnratToRatVec x) accG []) : ℚ) =
          (d : ℚ) * ((evalPlusMulGates x proc []).getD k 0 : ℚ)

/-- Local validity invariant on `MonoAlgGate` lists starting at index `base`. -/
def MonoGatesValidFrom {N : Nat} (base : Nat) (gs : List (MonoAlgGate N)) : Prop :=
  ∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).valid (base + j) = true

/-- Length of `evalMonoAlgGates gs acc`. -/
theorem evalMonoAlgGates_length {N : Nat} {R : Type*} [Semiring R] (x : Fin N → R) :
    ∀ (gs : List (MonoAlgGate N)) (acc : List R),
      (evalMonoAlgGates x gs acc).length = acc.length + gs.length
  | [], _ => rfl
  | g :: gs, acc => by
      change (evalMonoAlgGates x gs (acc ++ [g.eval x acc])).length = _
      rw [evalMonoAlgGates_length x gs _, List.length_append, List.length_singleton]
      simp only [List.length_cons]; omega

/-- Prefix invariance for `evalMonoAlgGates`. -/
theorem evalMonoAlgGates_getD_prefix {N : Nat} {R : Type*} [Semiring R] (x : Fin N → R) :
    ∀ (gs : List (MonoAlgGate N)) (acc : List R) (i : Nat),
      i < acc.length → (evalMonoAlgGates x gs acc).getD i 0 = acc.getD i 0
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      have hi' : i < (acc ++ [g.eval x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      change (evalMonoAlgGates x gs (acc ++ [g.eval x acc])).getD i 0 = acc.getD i 0
      rw [evalMonoAlgGates_getD_prefix x gs _ i hi',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Prefix invariance for `MonoAlgWire.eval` under gate-list append. -/
theorem monoAlgWire_eval_append {N : Nat} {R : Type*} [Semiring R] (x : Fin N → R)
    (g₁ g₂ : List (MonoAlgGate N)) {w : MonoAlgWire N} (hw : w.valid g₁.length = true) :
    w.eval x (evalMonoAlgGates x (g₁ ++ g₂) []) = w.eval x (evalMonoAlgGates x g₁ []) := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      have hidx : idx < (evalMonoAlgGates x g₁ []).length := by
        rw [evalMonoAlgGates_length x g₁ []]; simp only [List.length_nil, Nat.zero_add]
        exact of_decide_eq_true hw
      change (evalMonoAlgGates x (g₁ ++ g₂) []).getD idx 0 = (evalMonoAlgGates x g₁ []).getD idx 0
      rw [evalMonoAlgGates, List.foldl_append]
      exact evalMonoAlgGates_getD_prefix x g₂ _ idx hidx

/-- Reading gate `gs.length` after appending `g` returns `g.eval x (evalMonoAlgGates x gs [])`. -/
theorem evalMonoAlgGates_snoc_getD {N : Nat} {R : Type*} [Semiring R] (x : Fin N → R)
    (gs : List (MonoAlgGate N)) (g : MonoAlgGate N) :
    (evalMonoAlgGates x (gs ++ [g]) []).getD gs.length 0 =
      g.eval x (evalMonoAlgGates x gs []) := by
  have hg : (evalMonoAlgGates x gs []).length = gs.length := by
    rw [evalMonoAlgGates_length x gs []]; simp
  have happ : evalMonoAlgGates x (gs ++ [g]) [] =
      evalMonoAlgGates x gs [] ++ [g.eval x (evalMonoAlgGates x gs [])] := by
    simp [evalMonoAlgGates, List.foldl_append]
  rw [happ, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hg), hg,
    Nat.sub_self]
  rfl

/-- Reading index `gs.length` after appending `g` in `evalPlusMulGates` returns `g.eval x (...)`. -/
theorem evalPlusMulGates_snoc_getD {S : Type*} [CommSemiring S] {N : Nat} (x : Fin N → S)
    (gs : List (PlusMulGate S N)) (g : PlusMulGate S N) :
    (evalPlusMulGates x (gs ++ [g]) []).getD gs.length 0 = g.eval x (evalPlusMulGates x gs []) := by
  have hlen : ∀ (L : List (PlusMulGate S N)) (acc : List S),
      (evalPlusMulGates x L acc).length = acc.length + L.length := fun L => by
    induction L with
    | nil => intro acc; simp [evalPlusMulGates]
    | cons _ _ ih => intro acc; simp only [evalPlusMulGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
  have hg : (evalPlusMulGates x gs []).length = gs.length := by rw [hlen gs []]; simp
  have happ : evalPlusMulGates x (gs ++ [g]) [] =
      evalPlusMulGates x gs [] ++ [g.eval x (evalPlusMulGates x gs [])] := by
    simp [evalPlusMulGates, List.foldl_append]
  rw [happ, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hg), hg,
    Nat.sub_self]
  rfl

/-- Prefix stability of `evalPlusMulGates`. -/
theorem evalPlusMulGates_getD_prefix {S : Type*} [CommSemiring S] {N : Nat} (x : Fin N → S) :
    ∀ (gs : List (PlusMulGate S N)) (acc : List S) (i : Nat),
      i < acc.length → (evalPlusMulGates x gs acc).getD i 0 = acc.getD i 0
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      have hi' : i < (acc ++ [g.eval x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      change (evalPlusMulGates x gs (acc ++ [g.eval x acc])).getD i 0 = acc.getD i 0
      rw [evalPlusMulGates_getD_prefix x gs _ i hi',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Soundness of `clearWirePair` under `ClearDenomInv`. -/
theorem clearWirePair_spec {N : Nat} {x : Fin N → NNRat}
    {proc : List (PlusMulGate NNRat N)} {accG : List (MonoAlgGate N)}
    {outMap : List (MonoAlgWire N × Nat)} (hinv : ClearDenomInv x proc accG outMap)
    {w : PlusMulWire NNRat N} (hw : w.valid proc.length = true) :
    let (mw, d) := clearWirePair outMap w
    0 < d ∧ mw.valid accG.length = true ∧
      mw.eval (nnratToRatVec x) (evalMonoAlgGates (nnratToRatVec x) accG []) =
        (d : ℚ) * ((w.eval x (evalPlusMulGates x proc []) : NNRat) : ℚ) := by
  cases w with
  | const c =>
      refine ⟨c.den_pos, rfl, ?_⟩
      simp only [clearWirePair, MonoAlgWire.eval, PlusMulWire.eval]
      exact_mod_cast (NNRat.den_mul_eq_num c).symm
  | var i =>
      refine ⟨Nat.one_pos, rfl, ?_⟩
      simp [clearWirePair, MonoAlgWire.eval, PlusMulWire.eval, nnratToRatVec]
  | gate idx =>
      have hidx : idx < outMap.length := by rw [hinv.1]; exact of_decide_eq_true hw
      simpa [clearWirePair, List.getD_eq_getElem?_getD, hidx, PlusMulWire.eval] using hinv.2 idx hidx

/-- Monotonicity of `MonoAlgWire.valid` under increasing gate count. -/
theorem monoAlgWire_valid_mono {N b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {w : MonoAlgWire N}, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h | .var _, h => h
  | .gate _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)

/-- Inductive correctness of `clearDenomLoop`. -/
theorem clearDenomLoop_spec {N : Nat} (x : Fin N → NNRat) :
    ∀ (gs proc : List (PlusMulGate NNRat N)) (accG : List (MonoAlgGate N))
      (outMap : List (MonoAlgWire N × Nat)),
      (∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).valid (proc.length + i) = true) →
      MonoGatesValidFrom 0 accG → ClearDenomInv x proc accG outMap →
      let res := clearDenomLoop gs accG outMap
      res.1.length ≤ accG.length + 3 * gs.length ∧ MonoGatesValidFrom 0 res.1 ∧
        ClearDenomInv x (proc ++ gs) res.1 res.2
  | [], proc, accG, outMap, _, hWF_G, hinv => by
      refine ⟨by simp [clearDenomLoop], ?_, ?_⟩
      · simpa [clearDenomLoop] using hWF_G
      · simpa [clearDenomLoop] using hinv
  | g :: gs, proc, accG, outMap, hWF_gs, hWF_G, hinv => by
      have hg_v : g.valid proc.length = true := by simpa using hWF_gs 0 (Nat.zero_lt_succ _)
      have hgs_v : ∀ i (hi : i < gs.length), (gs[i]'hi).valid ((proc ++ [g]).length + i) = true :=
        fun i hi => by
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 i] using hWF_gs (i + 1) (Nat.succ_lt_succ hi)
      have hlen_p : (evalPlusMulGates x proc []).length = proc.length := by
        have : ∀ L acc, (evalPlusMulGates x L acc).length = acc.length + L.length := fun L => by
          induction L with
          | nil => intro acc; simp [evalPlusMulGates]
          | cons _ _ ih => intro acc; simp only [evalPlusMulGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
        rw [this proc []]; simp
      have hsnoc_inv : ∀ (tailG : List (MonoAlgGate N)) (mw : MonoAlgWire N) (d : Nat),
          MonoGatesValidFrom accG.length tailG → 0 < d → mw.valid (accG ++ tailG).length = true →
          mw.eval (nnratToRatVec x) (evalMonoAlgGates (nnratToRatVec x) (accG ++ tailG) []) =
            (d : ℚ) * ((g.eval x (evalPlusMulGates x proc []) : NNRat) : ℚ) →
          ClearDenomInv x (proc ++ [g]) (accG ++ tailG) (outMap ++ [(mw, d)]) := by
        intro tailG mw d _ hd hmv hev
        refine ⟨by simp [hinv.1], fun k hk => ?_⟩
        let outMap' := outMap ++ [(mw, d)]
        change let (w, d_1) := outMap'[k]'hk
          0 < d_1 ∧ w.valid (accG ++ tailG).length = true ∧
            (w.eval (nnratToRatVec x) (evalMonoAlgGates (nnratToRatVec x) (accG ++ tailG) []) : ℚ) =
              (d_1 : ℚ) * ((evalPlusMulGates x (proc ++ [g]) []).getD k 0 : ℚ)
        by_cases hlt : k < outMap.length
        · obtain ⟨hk_d, hk_v, hk_e⟩ := hinv.2 k hlt
          have hkeq : outMap'[k]'hk = outMap[k]'hlt := List.getElem_append_left hlt
          have hpeq : (evalPlusMulGates x (proc ++ [g]) []).getD k 0 =
              (evalPlusMulGates x proc []).getD k 0 := by
            have hkp : k < (evalPlusMulGates x proc []).length := by rw [hlen_p, ← hinv.1]; exact hlt
            rw [evalPlusMulGates, List.foldl_append]
            exact evalPlusMulGates_getD_prefix x [g] _ k hkp
          rw [hkeq, hpeq]
          exact ⟨hk_d, monoAlgWire_valid_mono (by simp : accG.length ≤ (accG ++ tailG).length) hk_v,
            by rw [monoAlgWire_eval_append (nnratToRatVec x) accG tailG hk_v]; exact hk_e⟩
        · have hkeq : k = outMap.length := by rw [List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          have h1 : outMap'[outMap.length]'hk = (mw, d) := by simp [outMap']
          have h2 : (evalPlusMulGates x (proc ++ [g]) []).getD outMap.length 0 =
              g.eval x (evalPlusMulGates x proc []) := by
            rw [hinv.1]; exact evalPlusMulGates_snoc_getD x proc g
          rw [h1, h2]; exact ⟨hd, hmv, hev⟩
      have happend_WF : ∀ tailG : List (MonoAlgGate N), MonoGatesValidFrom accG.length tailG →
          MonoGatesValidFrom 0 (accG ++ tailG) := by
        intro tailG htail j hj
        by_cases hlt : j < accG.length
        · rw [List.getElem_append_left hlt]; exact hWF_G j hlt
        · have hge : accG.length ≤ j := Nat.le_of_not_lt hlt
          have hj2 : j - accG.length < tailG.length := by rw [List.length_append] at hj; omega
          rw [List.getElem_append_right hge]
          simpa [show accG.length + (j - accG.length) = 0 + j by omega] using htail (j - accG.length) hj2
      cases g with
      | mul l r =>
          simp only [PlusMulGate.valid, Bool.and_eq_true] at hg_v
          obtain ⟨hdl, hvl, hel⟩ := clearWirePair_spec hinv hg_v.1
          obtain ⟨hdr, hvr, her⟩ := clearWirePair_spec hinv hg_v.2
          let wl := (clearWirePair outMap l).1; let dl := (clearWirePair outMap l).2
          let wr := (clearWirePair outMap r).1; let dr := (clearWirePair outMap r).2
          let b := accG.length; let tailG : List (MonoAlgGate N) := [.mul wl wr]
          have htail_WF : MonoGatesValidFrom accG.length tailG := fun j hj => by
            have hj0 : j = 0 := by simp [tailG] at hj; omega
            subst hj0
            simpa [tailG, wl, wr, MonoAlgGate.valid] using ⟨hvl, hvr⟩
          have hmw_ev : (MonoAlgWire.gate b : MonoAlgWire N).eval (nnratToRatVec x)
              (evalMonoAlgGates (nnratToRatVec x) (accG ++ tailG) []) =
              ((dl * dr : Nat) : ℚ) *
                (((PlusMulGate.mul l r).eval x (evalPlusMulGates x proc []) : NNRat) : ℚ) := by
            change (evalMonoAlgGates (nnratToRatVec x) (accG ++ [.mul wl wr]) []).getD accG.length 0 = _
            rw [evalMonoAlgGates_snoc_getD]
            simp only [MonoAlgGate.eval, PlusMulGate.eval, NNRat.coe_mul]
            have hel' : wl.eval (nnratToRatVec x) (evalMonoAlgGates (nnratToRatVec x) accG []) =
                (dl : ℚ) * ((l.eval x (evalPlusMulGates x proc []) : NNRat) : ℚ) := hel
            have her' : wr.eval (nnratToRatVec x) (evalMonoAlgGates (nnratToRatVec x) accG []) =
                (dr : ℚ) * ((r.eval x (evalPlusMulGates x proc []) : NNRat) : ℚ) := her
            rw [hel', her']; push_cast; ring
          have hinv' := hsnoc_inv tailG (.gate b) (dl * dr) htail_WF (Nat.mul_pos hdl hdr)
            (by simp [MonoAlgWire.valid, tailG, b]) hmw_ev
          have hrec := clearDenomLoop_spec x gs (proc ++ [.mul l r]) (accG ++ tailG)
            (outMap ++ [(.gate b, dl * dr)]) hgs_v (happend_WF tailG htail_WF) hinv'
          have hlen_le : (accG ++ tailG).length + 3 * gs.length ≤
              accG.length + 3 * (PlusMulGate.mul l r :: gs).length := by
            simp [tailG]; omega
          dsimp [clearDenomLoop]
          exact ⟨le_trans hrec.1 hlen_le, hrec.2.1, by simpa [List.append_assoc] using hrec.2.2⟩
      | add l r =>
          simp only [PlusMulGate.valid, Bool.and_eq_true] at hg_v
          obtain ⟨hdl, hvl, hel⟩ := clearWirePair_spec hinv hg_v.1
          obtain ⟨hdr, hvr, her⟩ := clearWirePair_spec hinv hg_v.2
          let wl := (clearWirePair outMap l).1; let dl := (clearWirePair outMap l).2
          let wr := (clearWirePair outMap r).1; let dr := (clearWirePair outMap r).2
          let b := accG.length
          let g0 : MonoAlgGate N := .mul (.const dr) wl
          let g1 : MonoAlgGate N := .mul (.const dl) wr
          let g2 : MonoAlgGate N := .add (.gate b) (.gate (b + 1))
          let tailG : List (MonoAlgGate N) := [g0, g1, g2]
          have htail_WF : MonoGatesValidFrom accG.length tailG := fun j hj => by
            rcases (by simp [tailG] at hj; omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
            · simp only [tailG, List.getElem_cons_zero, g0, MonoAlgGate.valid, Bool.and_eq_true]
              exact ⟨rfl, hvl⟩
            · simp only [tailG, List.getElem_cons_succ, List.getElem_cons_zero, g1, MonoAlgGate.valid,
                Bool.and_eq_true]
              exact ⟨rfl, monoAlgWire_valid_mono (Nat.le_succ _) hvr⟩
            · simp only [tailG, List.getElem_cons_succ, List.getElem_cons_zero, g2, MonoAlgGate.valid,
                MonoAlgWire.valid, Bool.and_eq_true, decide_eq_true_eq, b]
              omega
          have hg0_ev : (evalMonoAlgGates (nnratToRatVec x) (accG ++ [g0]) []).getD b 0 =
              (dr : ℚ) * ((dl : ℚ) * ((l.eval x (evalPlusMulGates x proc []) : NNRat) : ℚ)) := by
            rw [show b = accG.length from rfl, evalMonoAlgGates_snoc_getD]
            simp only [g0, MonoAlgGate.eval, MonoAlgWire.eval]; exact congrArg ((dr : ℚ) * ·) hel
          have hg1_ev : (evalMonoAlgGates (nnratToRatVec x) ((accG ++ [g0]) ++ [g1]) []).getD (b + 1) 0 =
              (dl : ℚ) * ((dr : ℚ) * ((r.eval x (evalPlusMulGates x proc []) : NNRat) : ℚ)) := by
            have hlen1 : (accG ++ [g0]).length = b + 1 := by simp [b]
            rw [← hlen1, evalMonoAlgGates_snoc_getD]
            dsimp only [g1, MonoAlgGate.eval]
            have hvr' : wr.valid accG.length = true := hvr
            rw [monoAlgWire_eval_append (nnratToRatVec x) accG [g0] hvr']
            simp only [MonoAlgWire.eval]
            exact congrArg ((dl : ℚ) * ·) her
          have hmw_ev : (MonoAlgWire.gate (b + 2) : MonoAlgWire N).eval (nnratToRatVec x)
              (evalMonoAlgGates (nnratToRatVec x) (accG ++ tailG) []) =
              ((dl * dr : Nat) : ℚ) *
                (((PlusMulGate.add l r).eval x (evalPlusMulGates x proc []) : NNRat) : ℚ) := by
            have hsplit2 : accG ++ tailG = ((accG ++ [g0]) ++ [g1]) ++ [g2] := by simp [tailG, List.append_assoc]
            have hlen2 : ((accG ++ [g0]) ++ [g1]).length = b + 2 := by simp [b]
            change (evalMonoAlgGates (nnratToRatVec x) (accG ++ tailG) []).getD (b + 2) 0 = _
            rw [hsplit2, ← hlen2, evalMonoAlgGates_snoc_getD]
            simp only [g2, MonoAlgGate.eval, MonoAlgWire.eval]
            have hb0 : (MonoAlgWire.gate b : MonoAlgWire N).valid (accG ++ [g0]).length = true := by
              simp [MonoAlgWire.valid, b]
            have hv0 := monoAlgWire_eval_append (nnratToRatVec x) (accG ++ [g0]) [g1] hb0
            simp only [MonoAlgWire.eval] at hv0
            rw [hv0, hg0_ev, hg1_ev, PlusMulGate.eval, NNRat.coe_add]
            push_cast; ring
          have hinv' := hsnoc_inv tailG (.gate (b + 2)) (dl * dr) htail_WF (Nat.mul_pos hdl hdr)
            (by simp [MonoAlgWire.valid, tailG, b]) hmw_ev
          have hrec := clearDenomLoop_spec x gs (proc ++ [.add l r]) (accG ++ tailG)
            (outMap ++ [(.gate (b + 2), dl * dr)]) hgs_v (happend_WF tailG htail_WF) hinv'
          have hlen_le : (accG ++ tailG).length + 3 * gs.length ≤
              accG.length + 3 * (PlusMulGate.add l r :: gs).length := by
            simp [tailG]; omega
          dsimp [clearDenomLoop]
          exact ⟨le_trans hrec.1 hlen_le, hrec.2.1, by simpa [List.append_assoc] using hrec.2.2⟩

/-- **`[TR20-E4]` Denominator Clearing Theorem (`plusMulCirc_clearDenom`):**
Every well-formed `PlusMulCirc NNRat N` of size `s` clears to a well-formed `Nat`-constant
`MonotoneAlgCirc N` `M` of size `≤ 3 * s` and an integer scaling factor `D_out ≥ 1` such that
`evalMonotone M (nnratToRatVec x) = (D_out : ℚ) * (C.formalPoly.evalNonNeg x : ℚ)` for all `x`. -/
theorem plusMulCirc_clearDenom {N : Nat} (C : PlusMulCirc NNRat N) (hWF : C.WellFormed) :
    ∃ (M : MonotoneAlgCirc N) (D_out : Nat),
      M.WellFormed ∧ M.size ≤ 3 * C.size ∧ 0 < D_out ∧
      ∀ x : Fin N → NNRat,
        evalMonotone M (nnratToRatVec x) = (D_out : ℚ) * (C.formalPoly.evalNonNeg x : ℚ) := by
  let p := clearPlusMulCircDenom C
  have hspec0 : ∀ x : Fin N → NNRat,
      p.1.gates.length ≤ 3 * C.size ∧ MonoGatesValidFrom 0 p.1.gates ∧
      ClearDenomInv x C.gates p.1.gates (clearDenomLoop C.gates [] []).2 := fun x => by
    have h := clearDenomLoop_spec x C.gates [] [] []
      (fun i hi => by simpa using hWF.2 i hi)
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
    simpa [p, clearPlusMulCircDenom, PlusMulCirc.size] using h
  obtain ⟨hlen, hGF, hinv0⟩ := hspec0 (fun _ => 0)
  obtain ⟨hD, hOutV, _⟩ := clearWirePair_spec hinv0 hWF.1
  refine ⟨p.1, p.2, ⟨hOutV, fun i hi => by simpa using hGF i hi⟩, hlen, hD, fun x => ?_⟩
  obtain ⟨_, _, hinv_x⟩ := hspec0 x
  obtain ⟨_, _, hev_x⟩ := clearWirePair_spec hinv_x hWF.1
  rw [← evalPlusMulCirc_eq_formalPoly_evalNonNeg C x]
  dsimp only [p, clearPlusMulCircDenom, evalMonotone, evalPlusMulCirc] at hev_x ⊢
  exact hev_x

/-! ## Section 2: Arithmetic Theorem 1, Corollary 1 (`co-P`), & Proposition 1 (`[TR20-E3]`) -/

/-- **TR20-178 Theorem 1 (`recip_arith_theorem1`, `[TR20-E1, E2, E4]`):**
If a well-formed `(+, ·, x_i⁻¹)` circuit `Φ : RecipCirc NNRat N` of size `s` agrees on all
positive rational inputs `ℚ_{>0}^N` with a non-Laurent polynomial `P : LaurentPoly NNRat N`, then:
1. `Φ.formalPoly = P` identically (hence `Φ.formalPoly.IsNonLaurent`), proved via
   `SchwartzZippelPIT.schwartz_zippel_nonzero_point_exists`;
2. `Φ` admits a well-formed reciprocal-free `(+, ·)` circuit `Ψ : PlusMulCirc NNRat N` computing
   `P` with `Ψ.size ≤ 85 * N * s^2 + 12 * s` (`1 ≤ N → Ψ.size ≤ 85 * N * s^2`, `s = 0 → Ψ.size = 0`);
3. `Φ` clears denominators to a `Nat`-constant `MonotoneAlgCirc N` `M` of size
   `≤ 255 * N * s^2 + 36 * s` (`≤ 255 * N * s^2` for `N ≥ 1`) computing `D_out * P` (`D_out ≥ 1`). -/
theorem recip_arith_theorem1 {N : Nat} (Φ : RecipMonoAlgCirc N) (hWF : Φ.WellFormed)
    (P : LaurentPoly NNRat N) (hP : P.IsNonLaurent)
    (heval : ∀ x : Fin N → NNRat, (∀ i, 0 < (x i : ℚ)) →
      ((evalRecipCirc Φ x (nnratInvVec x) : NNRat) : ℚ) = (P.evalNonNeg x : ℚ)) :
    Φ.formalPoly = P ∧
    (∃ Ψ : PlusMulCirc NNRat N, Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size ∧
      (1 ≤ N → Ψ.size ≤ 85 * N * Φ.size ^ 2) ∧ (Φ.size = 0 → Ψ.size = 0) ∧
      Ψ.formalPoly = P) ∧
    (∃ (M : MonotoneAlgCirc N) (D_out : Nat),
      M.WellFormed ∧ M.size ≤ 255 * N * Φ.size ^ 2 + 36 * Φ.size ∧
      (1 ≤ N → M.size ≤ 255 * N * Φ.size ^ 2) ∧ 0 < D_out ∧
      ∀ x : Fin N → NNRat, evalMonotone M (nnratToRatVec x) = (D_out : ℚ) * (P.evalNonNeg x : ℚ)) := by
  have hP_Phi : Φ.ConstsSatisfy (fun _ => True) := by
    refine ⟨by cases Φ.output <;> trivial, fun g _ => ?_⟩
    cases g with
    | add l r | mul l r => exact ⟨by cases l <;> trivial, by cases r <;> trivial⟩
  obtain ⟨Ψpair, m, _, _, _, hm_nn, _, hOutP⟩ :=
    lemma1_recip_to_pair Φ hWF (fun _ => True) trivial hP_Phi
  let Q_num : LaurentPoly NNRat N := Φ.formalPoly.mul (LaurentPoly.monom NNRat m)
  have hQ_num_nl : Q_num.IsNonLaurent := by
    have hnl : Ψpair.outP.formalPoly (formalPolyPlusMulGates Ψpair.gates []) = Q_num := hOutP
    rw [← hnl]
    exact plusMulWire_isNonLaurent _
      (formalPolyPlusMulGates_isNonLaurent Ψpair.gates [] (fun _ h => by cases h)) Ψpair.outP
  let R_rhs : LaurentPoly NNRat N := P.mul (LaurentPoly.monom NNRat m)
  have hR_rhs_nl : R_rhs.IsNonLaurent :=
    LaurentPoly.isNonLaurent_mul hP (LaurentPoly.isNonLaurent_monom hm_nn)
  let F_mv := laurentToMvPoly Q_num - laurentToMvPoly R_rhs
  let d := max (Q_num.supp.sup nonNegDeg) (R_rhs.supp.sup nonNegDeg)
  have hdeg : F_mv.totalDegree ≤ d := by
    calc F_mv.totalDegree = (laurentToMvPoly Q_num + -(laurentToMvPoly R_rhs)).totalDegree := by
          dsimp [F_mv]; rw [sub_eq_add_neg]
      _ ≤ max (laurentToMvPoly Q_num).totalDegree (-(laurentToMvPoly R_rhs)).totalDegree :=
          MvPolynomial.totalDegree_add _ _
      _ ≤ d := by
          rw [← neg_one_smul ℚ (laurentToMvPoly R_rhs)]
          exact max_le (le_trans (laurentToMvPoly_totalDegree_le Q_num) (le_max_left _ _))
            (le_trans (MvPolynomial.totalDegree_smul_le (-1 : ℚ) _)
              (le_trans (laurentToMvPoly_totalDegree_le R_rhs) (le_max_right _ _)))
  have hzero_grid : ∀ a ∈ gridPoints N (posRatGrid d), MvPolynomial.eval a F_mv = 0 := by
    intro a ha
    have ha_pos : ∀ i : Fin N, 0 < a i := fun i =>
      pos_of_mem_posRatGrid (mem_gridPoints.mp ha i)
    let xNN : Fin N → NNRat := fun i => ⟨a i, le_of_lt (ha_pos i)⟩
    have ha_eq : nnratToRatVec xNN = a := rfl
    have hinv := nnrat_pos_mul_inv (x := xNN) (fun i => ha_pos i)
    have hQ_eval : Q_num.evalNonNeg xNN = P.evalNonNeg xNN * (LaurentPoly.monom NNRat m).evalNonNeg xNN := by
      rw [LaurentPoly.evalNonNeg_eq_eval hQ_num_nl xNN (nnratInvVec xNN)]
      dsimp only [Q_num]
      rw [LaurentPoly.eval_mul _ _ hinv, ← evalRecipCirc_eq_formalPoly_eval Φ hinv]
      have hΦ_P : evalRecipCirc Φ xNN (nnratInvVec xNN) = P.evalNonNeg xNN :=
        NNRat.coe_inj.mp (heval xNN fun i => ha_pos i)
      rw [hΦ_P, ← LaurentPoly.evalNonNeg_eq_eval (LaurentPoly.isNonLaurent_monom hm_nn) xNN (nnratInvVec xNN)]
    have hR_eval : R_rhs.evalNonNeg xNN = P.evalNonNeg xNN * (LaurentPoly.monom NNRat m).evalNonNeg xNN :=
      LaurentPoly.evalNonNeg_mul hP (LaurentPoly.isNonLaurent_monom hm_nn) xNN
    rw [map_sub, ← ha_eq, laurentToMvPoly_eval_nnrat, laurentToMvPoly_eval_nnrat, hQ_eval, hR_eval,
      sub_self]
  have hF_zero : F_mv = 0 := by
    by_contra hnz
    obtain ⟨a, ha, hne⟩ :=
      schwartz_zippel_nonzero_point_exists hnz hdeg (by rw [card_posRatGrid]; exact Nat.lt_succ_self d)
    exact hne (hzero_grid a ha)
  have hmv_eq : laurentToMvPoly Q_num = laurentToMvPoly R_rhs := sub_eq_zero.mp hF_zero
  have hQ_eq_R : Q_num = R_rhs := laurentPoly_eq_of_laurentToMvPoly_eq hQ_num_nl hR_rhs_nl hmv_eq
  have hΦ_eq_P : Φ.formalPoly = P := laurentPoly_mul_monom_right_cancel m hQ_eq_R
  have hNL_Φ : Φ.formalPoly.IsNonLaurent := hΦ_eq_P ▸ hP
  obtain ⟨Ψ, hΨ_WF, hΨ_sz, hΨ_N, hΨ_0, _, hΨ_fp⟩ :=
    lemma3_nonLaurent_elim Φ hWF hNL_Φ (fun _ => True) trivial trivial hP_Phi
  have hΨ_P : Ψ.formalPoly = P := hΨ_fp.trans hΦ_eq_P
  obtain ⟨M, D_out, hM_WF, hM_sz, hD, hM_eval⟩ := plusMulCirc_clearDenom Ψ hΨ_WF
  have hM_sz_255 : M.size ≤ 255 * N * Φ.size ^ 2 + 36 * Φ.size := by
    have : 3 * (85 * N * Φ.size ^ 2 + 12 * Φ.size) = 255 * N * Φ.size ^ 2 + 36 * Φ.size := by ring
    linarith
  have hM_sz_N : 1 ≤ N → M.size ≤ 255 * N * Φ.size ^ 2 := fun hN => by
    have := hΨ_N hN
    have : 3 * (85 * N * Φ.size ^ 2) = 255 * N * Φ.size ^ 2 := by ring
    omega
  refine ⟨hΦ_eq_P, ⟨Ψ, hΨ_WF, hΨ_sz, hΨ_N, hΨ_0, hΨ_P⟩,
    ⟨M, D_out, hM_WF, hM_sz_255, hM_sz_N, hD, fun x => by simpa [hΨ_P] using hM_eval x⟩⟩

/-- Predicate asserting that `P : LaurentPoly S N` is multilinear (`0 ≤ m.exp i ≤ 1` for all `m ∈ supp`). -/
def IsMultilinear {S : Type*} [Zero S] {N : Nat} (P : LaurentPoly S N) : Prop :=
  ∀ m ∈ P.supp, ∀ i : Fin N, 0 ≤ m.exp i ∧ m.exp i ≤ 1

/-- Complement exponent tuple `m^c` with `(m^c).exp i = 1 - m.exp i`. -/
def complMonom (N : Nat) (m : LaurentMonom N) : LaurentMonom N :=
  ⟨fun i => 1 - m.exp i⟩

/-- Applying `complMonom N` twice recovers `m`. -/
@[simp] theorem complMonom_invol (N : Nat) (m : LaurentMonom N) :
    complMonom N (complMonom N m) = m := by
  ext i; simp [complMonom]

/-- Complement monomial adds with `m` to the all-ones monomial `⟨fun _ => 1⟩`. -/
theorem add_complMonom (N : Nat) (m : LaurentMonom N) :
    m + complMonom N m = ⟨fun _ => 1⟩ := by
  ext i; simp [complMonom]

/-- Complement of a multilinear polynomial `co-P(x) = (∏ x_i) * P(1/x₁, …, 1/xₙ)`. -/
def complementPoly {S : Type*} [Zero S] {N : Nat} (P : LaurentPoly S N) : LaurentPoly S N where
  supp := P.supp.image (complMonom N)
  coeff m := P.coeff (complMonom N m)
  mem_supp_iff m := by
    rw [Finset.mem_image, ← P.mem_supp_iff (complMonom N m)]
    exact ⟨fun ⟨a, ha, heq⟩ => by rw [← heq, complMonom_invol]; exact ha,
      fun h => ⟨complMonom N m, h, complMonom_invol N m⟩⟩

/-- Complement of a multilinear polynomial is non-Laurent (`0 ≤ m.exp i ≤ 1`). -/
theorem complementPoly_isMultilinear {S : Type*} [Zero S] {N : Nat}
    {P : LaurentPoly S N} (hml : IsMultilinear P) : IsMultilinear (complementPoly P) := by
  intro m hm i
  rw [complementPoly] at hm
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
  have h1 := hml a ha i
  dsimp [complMonom]; omega

/-- Replace every `PlusMulWire.var i` with `RecipWire.recipVar i`. -/
def swapVarToRecipWire {S : Type*} {N : Nat} : PlusMulWire S N → RecipWire S N
  | .const c => .const c
  | .var i => .recipVar i
  | .gate idx => .gate idx

/-- Replace every variable wire in a `PlusMulGate` with its reciprocal variable. -/
def swapVarToRecipGate {S : Type*} {N : Nat} : PlusMulGate S N → RecipGate S N
  | .add l r => .add (swapVarToRecipWire l) (swapVarToRecipWire r)
  | .mul l r => .mul (swapVarToRecipWire l) (swapVarToRecipWire r)

/-- Build product `∏_{i < k} x_i` as `RecipGate`s starting at index `base`. -/
def prodAllVarsLoop {S : Type*} [One S] {N : Nat} (base : Nat) :
    (k : Nat) → k ≤ N → List (RecipGate S N) × RecipWire S N
  | 0, _ => ([], .const 1)
  | k + 1, hk =>
      match k, hk with
      | 0, hk1 => ([], .var ⟨0, hk1⟩)
      | k' + 1, hk' =>
          let prev := prodAllVarsLoop base (k' + 1) (Nat.le_of_lt hk')
          let idx := base + prev.1.length
          (prev.1 ++ [.mul prev.2 (.var ⟨k' + 1, hk'⟩)], .gate idx)

/-- Size of `prodAllVarsLoop base k hk` is `≤ k`. -/
theorem prodAllVarsLoop_length {S : Type*} [One S] {N : Nat} (base : Nat) :
    ∀ (k : Nat) (hk : k ≤ N), (prodAllVarsLoop (S := S) base k hk).1.length ≤ k
  | 0, _ => by simp [prodAllVarsLoop]
  | k + 1, hk => by
      cases k with
      | zero => simp [prodAllVarsLoop]
      | succ k' =>
          have ih := prodAllVarsLoop_length (S := S) base (k' + 1) (Nat.le_of_lt hk)
          simp only [prodAllVarsLoop, List.length_append, List.length_singleton]; omega

/-- Strict bound `prodAllVarsLoop.1.length ≤ k - 1` when `1 ≤ k`. -/
theorem prodAllVarsLoop_length_lt {S : Type*} [One S] {N : Nat} (base : Nat) :
    ∀ (k : Nat) (hk : k ≤ N), 1 ≤ k →
      (prodAllVarsLoop (S := S) base k hk).1.length ≤ k - 1
  | 0, _, hk1 => absurd hk1 (by omega)
  | 1, _, _ => by simp [prodAllVarsLoop]
  | k' + 2, hk, _ => by
      have h1 := prodAllVarsLoop_length_lt (S := S) base (k' + 1) (Nat.le_of_lt hk) (by omega)
      simp only [prodAllVarsLoop, List.length_append, List.length_singleton]; omega

/-- Invert exponents of a `LaurentPoly`: `(invertVars P).coeff m = P.coeff (-m)`. -/
def invertVarsPoly {S : Type*} [Zero S] {N : Nat} (P : LaurentPoly S N) : LaurentPoly S N where
  supp := P.supp.image Neg.neg
  coeff m := P.coeff (-m)
  mem_supp_iff m := by
    rw [Finset.mem_image, ← P.mem_supp_iff (-m)]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have : -(-a) = a := by ext i; simp [LaurentMonom.neg_exp]
      rw [this]; exact ha
    · intro h
      refine ⟨-m, h, ?_⟩
      ext i; simp [LaurentMonom.neg_exp]

/-- Formal soundness of `swapVarToRecipGate`: yields `invertVarsPoly` of original gate outputs. -/
theorem swapVarToRecip_formalPoly {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} :
    ∀ (gs : List (PlusMulGate S N)) (acc : List (LaurentPoly S N)),
      formalPolyRecipGates (gs.map swapVarToRecipGate) (acc.map invertVarsPoly) =
        (formalPolyPlusMulGates gs acc).map invertVarsPoly
  | [], _ => rfl
  | g :: gs, acc => by
      have hw : ∀ w : PlusMulWire S N,
          (swapVarToRecipWire w).formalPoly (acc.map invertVarsPoly) =
            invertVarsPoly (w.formalPoly acc) := by
        intro w; cases w with
        | const c =>
            ext m
            have hneg_eq : (-m = 0) ↔ (m = 0) :=
              ⟨fun h => by ext i; have := congrArg (fun x => x.exp i) h; simpa using this,
               fun h => by ext i; simp [h]⟩
            simp [swapVarToRecipWire, RecipWire.formalPoly, PlusMulWire.formalPoly,
              invertVarsPoly, hneg_eq]
        | var i =>
            ext m
            have hneg_u : (-m = LaurentMonom.unitMonom i) ↔ (m = LaurentMonom.negUnitMonom i) := by
              constructor <;> intro he <;> ext j <;>
                have hj := congrArg (fun x => x.exp j) he <;>
                simp [LaurentMonom.negUnitMonom, LaurentMonom.unitMonom] at hj ⊢ <;>
                (by_cases hji : j = i <;> simp [hji] at hj ⊢ <;> omega)
            simp [swapVarToRecipWire, RecipWire.formalPoly, PlusMulWire.formalPoly,
              invertVarsPoly, LaurentPoly.recipVarPoly, LaurentPoly.var, LaurentPoly.coeff_monom,
              hneg_u]
        | gate idx =>
            simp only [swapVarToRecipWire, RecipWire.formalPoly, PlusMulWire.formalPoly]
            induction acc generalizing idx with
            | nil =>
                ext m; simp [List.getD, LaurentPoly.zero, invertVarsPoly]
            | cons A As iha =>
                cases idx with
                | zero => simp [List.getD]
                | succ k => simpa [List.getD] using iha k
      have hg : (swapVarToRecipGate g).formalPoly (acc.map invertVarsPoly) =
          invertVarsPoly (g.formalPoly acc) := by
        cases g with
        | add l r =>
            ext m
            simp [swapVarToRecipGate, RecipGate.formalPoly, PlusMulGate.formalPoly, hw,
              invertVarsPoly]
        | mul l r =>
            ext m
            simp only [swapVarToRecipGate, RecipGate.formalPoly, PlusMulGate.formalPoly, hw]
            dsimp [LaurentPoly.mul, invertVarsPoly]
            have hinv : ∀ u : LaurentMonom N, -(-u) = u := fun u => by ext i; simp
            have hbij : (fun (p : LaurentMonom N) => -p) '' (l.formalPoly acc).supp =
                (l.formalPoly acc).supp.image Neg.neg := by ext; simp
            rw [Finset.sum_image (by intro a _ b _ h; rw [← hinv a, ← hinv b, h])]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_image (by intro a _ b _ h; rw [← hinv a, ← hinv b, h])]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hpq : (-p + -q = m) ↔ (p + q = -m) := by
              constructor <;> intro he <;> ext i <;> have hi := congrArg (fun x => x.exp i) he <;>
                simp at hi ⊢ <;> omega
            rw [hinv p, hinv q]
            by_cases h1 : -p + -q = m
            · have h2 : p + q = -m := hpq.mp h1; simp [h1, h2]
            · have h2 : p + q ≠ -m := mt hpq.mpr h1; simp [h1, h2]
      change formalPolyRecipGates (gs.map swapVarToRecipGate)
        (acc.map invertVarsPoly ++ [(swapVarToRecipGate g).formalPoly (acc.map invertVarsPoly)]) = _
      rw [hg, ← List.map_singleton, ← List.map_append]
      exact swapVarToRecip_formalPoly gs (acc ++ [g.formalPoly acc])

/-- Formal correctness and validity of `prodAllVarsLoop`. -/
theorem prodAllVarsLoop_spec {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    [Nontrivial S] {N : Nat} (pre : List (RecipGate S N)) (P : S → Prop) (hP1 : P 1)
    (hpre_WF : ∀ (i : Nat) (hi : i < pre.length), (pre[i]'hi).valid i = true) :
    ∀ (k : Nat) (hk : k ≤ N),
      let res := prodAllVarsLoop (S := S) pre.length k hk
      let preRes := pre ++ res.1
      res.2.valid (pre.length + res.1.length) = true ∧
      res.2.ConstsSatisfy P ∧ (∀ g ∈ res.1, g.ConstsSatisfy P) ∧
      (∀ (i : Nat) (hi : i < preRes.length), (preRes[i]'hi).valid i = true) ∧
      res.2.formalPoly (formalPolyRecipGates (pre ++ res.1) []) =
        LaurentPoly.monom S ⟨fun j => if j.val < k then 1 else 0⟩ := by
  intro k hk
  induction k with
  | zero =>
      dsimp only
      refine ⟨rfl, hP1, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · simpa [prodAllVarsLoop] using hpre_WF
      · apply LaurentPoly.ext; intro m
        simp [prodAllVarsLoop, RecipWire.formalPoly, LaurentPoly.const, LaurentPoly.monom,
          one_ne_zero]
        rfl
  | succ k ih =>
      cases k with
      | zero =>
          dsimp only
          refine ⟨rfl, trivial, ?_, ?_, ?_⟩
          · intro _ h; cases h
          · simpa [prodAllVarsLoop] using hpre_WF
          · simp only [prodAllVarsLoop, List.append_nil, RecipWire.formalPoly, LaurentPoly.var]
            congr 1; ext j
            simp only [LaurentMonom.unitMonom, Fin.ext_iff]
            have hj : (j.val < 1) ↔ (j.val = 0) := by omega
            simp [hj]
      | succ k' =>
          obtain ⟨hv_p, hP_p, hgs_P, hWF_p, hfp_p⟩ := ih (Nat.le_of_lt hk)
          let prev := prodAllVarsLoop (S := S) pre.length (k' + 1) (Nat.le_of_lt hk)
          let idx := pre.length + prev.1.length
          let gnew : RecipGate S N := .mul prev.2 (.var ⟨k' + 1, hk⟩)
          have hidx_len : (pre ++ prev.1).length = idx := by simp [idx]
          have hres : prodAllVarsLoop (S := S) pre.length (k' + 2) hk =
              (prev.1 ++ [gnew], .gate idx) := rfl
          dsimp only
          rw [hres]
          let preNew := pre ++ (prev.1 ++ [gnew])
          have hWF_new : ∀ (i : Nat) (hi : i < preNew.length), (preNew[i]'hi).valid i = true := by
            intro i hi
            have heq_get : ∀ (L₁ L₂ : List (RecipGate S N)), L₁ = L₂ →
                ∀ (hi₁ : i < L₁.length) (hi₂ : i < L₂.length), L₁[i]'hi₁ = L₂[i]'hi₂ := by
              rintro _ _ rfl _ _; rfl
            have hi' : i < ((pre ++ prev.1) ++ [gnew]).length := by
              simpa [preNew, List.append_assoc] using hi
            rw [heq_get preNew ((pre ++ prev.1) ++ [gnew]) (List.append_assoc pre prev.1 [gnew]).symm hi hi']
            by_cases hlt : i < (pre ++ prev.1).length
            · rw [List.getElem_append_left hlt]; exact hWF_p i hlt
            · have hieq : i = (pre ++ prev.1).length := by
                rw [List.length_append, List.length_singleton] at hi'; omega
              subst hieq
              simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
                gnew, RecipGate.valid, Bool.and_eq_true]
              exact ⟨by simpa [prev, hidx_len] using hv_p, rfl⟩
          have hfp_new : (RecipWire.gate idx : RecipWire S N).formalPoly
              (formalPolyRecipGates (pre ++ (prev.1 ++ [gnew])) []) =
              LaurentPoly.monom S ⟨fun j => if j.val < k' + 2 then 1 else 0⟩ := by
            rw [← List.append_assoc, RecipWire.formalPoly, ← hidx_len, formalPolyRecipGates_snoc_getD]
            dsimp only [gnew]
            rw [RecipGate.formalPoly, hfp_p]
            simp only [RecipWire.formalPoly, LaurentPoly.var, LaurentPoly.monom_mul_monom]
            congr 1; ext j
            simp only [LaurentMonom.add_exp, LaurentMonom.unitMonom, Fin.ext_iff]
            split_ifs <;> omega
          refine ⟨by simp [RecipWire.valid, idx], trivial, ?_, hWF_new, hfp_new⟩
          intro g hg
          rcases List.mem_append.mp hg with hp | h1
          · exact hgs_P g hp
          · rw [List.mem_singleton.mp h1]; exact ⟨hP_p, trivial⟩

/-- **TR20-178 Corollary 1 (`recip_arith_corollary1_coP`):**
If a multilinear `N`-variable polynomial `P` is computed by a well-formed `(+, ·)` circuit
`C : PlusMulCirc NNRat N` of size `s`, then its complement `co-P = complementPoly C.formalPoly`
is computed by a well-formed `(+, ·)` circuit `Ψ` of size `≤ 85 * N * (s + N)^2 + 12 * (s + N) ≤
170 * N * s^2 + 170 * N^3 + 12 * s + 12 * N` (`O(N s^2 + N^3)`), and clears to a `Nat`-constant
`MonotoneAlgCirc N` of size `≤ 3 * Ψ.size`. -/
theorem recip_arith_corollary1_coP {N : Nat} (C : PlusMulCirc NNRat N) (hWF : C.WellFormed)
    (hml : IsMultilinear C.formalPoly) :
    ∃ Ψ : PlusMulCirc NNRat N,
      Ψ.WellFormed ∧ Ψ.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3 + 12 * C.size + 12 * N ∧
      Ψ.formalPoly = complementPoly C.formalPoly ∧
      ∃ (M : MonotoneAlgCirc N) (D_out : Nat),
        M.WellFormed ∧ M.size ≤ 3 * Ψ.size ∧ 0 < D_out ∧
        ∀ x : Fin N → NNRat,
          evalMonotone M (nnratToRatVec x) = (D_out : ℚ) * ((complementPoly C.formalPoly).evalNonNeg x : ℚ) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hco_eq : complementPoly C.formalPoly = C.formalPoly := by
      apply LaurentPoly.ext; intro m
      simp only [complementPoly]; congr 1; ext i; exact Fin.elim0 i
    obtain ⟨M, D_out, hM_WF, hM_sz, hD, hM_eval⟩ := plusMulCirc_clearDenom C hWF
    refine ⟨C, hWF, by omega, hco_eq.symm, M, D_out, hM_WF, hM_sz, hD, fun x => ?_⟩
    rw [hco_eq]; exact hM_eval x
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  let swapped : List (RecipGate NNRat N) := C.gates.map swapVarToRecipGate
  have hswap_w : ∀ b (w : PlusMulWire NNRat N), (swapVarToRecipWire w).valid b = w.valid b := by
    intro b w; cases w <;> rfl
  have hswap_WF' : ∀ (i : Nat) (hi : i < swapped.length), (swapped[i]'hi).valid i = true := by
    intro i hi
    simp only [swapped, List.length_map] at hi
    rw [List.getElem_map]
    have hgi := hWF.2 i hi
    cases hg : C.gates[i] <;> simp [hg, swapVarToRecipGate, RecipGate.valid, PlusMulGate.valid, hswap_w] at hgi ⊢ <;>
      exact hgi
  let prodRes := prodAllVarsLoop (S := NNRat) swapped.length N (le_refl N)
  have hprod := prodAllVarsLoop_spec swapped (fun _ => True) trivial hswap_WF' N (le_refl N)
  let outSwapped := swapVarToRecipWire C.output
  let outMulIdx := swapped.length + prodRes.1.length
  let Φ : RecipMonoAlgCirc N := ⟨swapped ++ prodRes.1 ++ [.mul outSwapped prodRes.2], .gate outMulIdx⟩
  have houtSw_v : outSwapped.valid swapped.length = true := by
    simpa [outSwapped, hswap_w, swapped] using hWF.1
  have hΦ_WF : Φ.WellFormed := by
    refine ⟨by simp [Φ, RecipWire.valid, outMulIdx, List.length_append], fun i hi => ?_⟩
    have hlen_sp : (swapped ++ prodRes.1).length = swapped.length + prodRes.1.length :=
      List.length_append
    have hlen_phi : Φ.gates.length = (swapped ++ prodRes.1).length + 1 := List.length_append
    by_cases hlt : i < (swapped ++ prodRes.1).length
    · let sp := swapped ++ prodRes.1
      have hget : Φ.gates[i]'hi = sp[i]'hlt := by
        simp only [Φ, sp]; rw [List.getElem_append_left hlt]
      rw [hget]; exact hprod.2.2.2.1 i hlt
    · have hieq : i = (swapped ++ prodRes.1).length := by omega
      subst hieq
      have hvm : ∀ {w : RecipWire NNRat N} {b₁ b₂ : Nat}, b₁ ≤ b₂ → w.valid b₁ = true → w.valid b₂ = true := by
        rintro w b₁ b₂ hle hw; cases w <;> simp_all [RecipWire.valid]; omega
      simp only [Φ, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero, RecipGate.valid, Bool.and_eq_true]
      exact ⟨hvm (by simp [List.length_append]) houtSw_v,
        by simpa [List.length_append] using hprod.1⟩
  have hΦ_fp : Φ.formalPoly = complementPoly C.formalPoly := by
    have h1 : outSwapped.formalPoly (formalPolyRecipGates (swapped ++ prodRes.1) []) =
        invertVarsPoly C.formalPoly := by
      rw [RecipWire.formalPoly_append swapped prodRes.1 houtSw_v]
      have hmap := swapVarToRecip_formalPoly C.gates []
      change outSwapped.formalPoly (formalPolyRecipGates (C.gates.map swapVarToRecipGate) ([].map invertVarsPoly)) = _
      rw [hmap]
      unfold PlusMulCirc.formalPoly outSwapped
      generalize formalPolyPlusMulGates C.gates [] = L
      cases C.output with
      | const c =>
          ext m
          have hneg_eq : (-m = 0) ↔ (m = 0) :=
            ⟨fun h => by ext j; have := congrArg (fun x => x.exp j) h; simpa using this,
             fun h => by ext j; simp [h]⟩
          simp [swapVarToRecipWire, RecipWire.formalPoly, PlusMulWire.formalPoly,
            invertVarsPoly, hneg_eq]
      | var j =>
          ext m
          have hneg_u : (-m = LaurentMonom.unitMonom j) ↔ (m = LaurentMonom.negUnitMonom j) := by
            constructor <;> intro he <;> ext k <;>
              have hk := congrArg (fun x => x.exp k) he <;>
              simp [LaurentMonom.negUnitMonom, LaurentMonom.unitMonom] at hk ⊢ <;>
              (by_cases hkj : k = j <;> simp [hkj] at hk ⊢ <;> omega)
          simp [swapVarToRecipWire, RecipWire.formalPoly, PlusMulWire.formalPoly,
            invertVarsPoly, LaurentPoly.recipVarPoly, LaurentPoly.var, LaurentPoly.coeff_monom,
            hneg_u]
      | gate idx =>
          simp only [swapVarToRecipWire, RecipWire.formalPoly, PlusMulWire.formalPoly]
          induction L generalizing idx with
          | nil => ext m; simp [List.getD, LaurentPoly.zero, invertVarsPoly]
          | cons A As iha => cases idx with | zero => simp | succ k => simpa using iha k
    have h2 : prodRes.2.formalPoly (formalPolyRecipGates (swapped ++ prodRes.1) []) =
        LaurentPoly.monom NNRat ⟨fun _ => 1⟩ := by
      convert hprod.2.2.2.2 using 2; ext j; simp [j.isLt]
    have hsn := formalPolyRecipGates_snoc_getD (swapped ++ prodRes.1) (.mul outSwapped prodRes.2)
    have hlen_p : (swapped ++ prodRes.1).length = outMulIdx := by simp [outMulIdx]
    change (RecipWire.gate outMulIdx : RecipWire NNRat N).formalPoly
      (formalPolyRecipGates ((swapped ++ prodRes.1) ++ [.mul outSwapped prodRes.2]) []) = _
    rw [RecipWire.formalPoly, ← hlen_p, hsn, RecipGate.formalPoly, h1, h2]
    apply LaurentPoly.ext
    intro m
    rw [LaurentPoly.coeff_mul_monom]
    change (invertVarsPoly C.formalPoly).coeff (m - ⟨fun _ => 1⟩) = C.formalPoly.coeff (complMonom N m)
    simp only [invertVarsPoly]
    congr 1; ext j; simp [complMonom]
  have hco_nl : (complementPoly C.formalPoly).IsNonLaurent := fun m hm i =>
    (complementPoly_isMultilinear hml m hm i).1
  have hP_Φ : Φ.ConstsSatisfy (fun _ => True) := by
    refine ⟨by cases Φ.output <;> trivial, fun g _ => ?_⟩
    cases g with
    | add l r | mul l r => exact ⟨by cases l <;> trivial, by cases r <;> trivial⟩
  obtain ⟨Ψ, hΨ_WF, hΨ_sz, _, _, _, hΨ_fp⟩ :=
    lemma3_nonLaurent_elim Φ hΦ_WF (hΦ_fp ▸ hco_nl) (fun _ => True) trivial trivial hP_Φ
  have hΦ_sz : Φ.size ≤ C.size + N + 1 := by
    have hp := prodAllVarsLoop_length (S := NNRat) swapped.length N (le_refl N)
    simp only [Φ, RecipCirc.size, List.length_append, List.length_singleton, swapped, List.length_map]
    exact Nat.add_le_add_right (Nat.add_le_add_left hp C.gates.length) 1
  have hbd : Ψ.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3 + 12 * C.size + 12 * N := by
    have h2ab : 2 * (C.size * N) ≤ C.size ^ 2 + N ^ 2 := by
      rcases le_total C.size N with h | h <;> nlinarith
    have hp_lt : prodRes.1.length ≤ N - 1 :=
      prodAllVarsLoop_length_lt (S := NNRat) swapped.length N (le_refl N) hN1
    have hΦ_tight : Φ.size ≤ C.size + N := by
      have hsz_phi : Φ.size = Φ.gates.length := rfl
      have hsz_c : C.size = C.gates.length := rfl
      rw [hsz_phi, hsz_c]
      simp only [Φ, List.length_append, List.length_singleton, swapped, List.length_map]
      omega
    have hsq_pow : Φ.size ^ 2 ≤ (C.size + N) ^ 2 := Nat.pow_le_pow_left hΦ_tight 2
    have hsq2 : Φ.size ^ 2 ≤ 2 * (C.size ^ 2 + N ^ 2) := by nlinarith [hsq_pow, h2ab]
    calc Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size := hΨ_sz
      _ ≤ 85 * N * (2 * (C.size ^ 2 + N ^ 2)) + 12 * (C.size + N) := by
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hsq2) (Nat.mul_le_mul_left 12 hΦ_tight)
      _ = 170 * N * C.size ^ 2 + 170 * N ^ 3 + 12 * C.size + 12 * N := by ring
  obtain ⟨M, D_out, hM_WF, hM_sz, hD, hM_eval⟩ := plusMulCirc_clearDenom Ψ hΨ_WF
  exact ⟨Ψ, hΨ_WF, hbd, hΨ_fp.trans hΦ_fp,
    ⟨M, D_out, hM_WF, hM_sz, hD, fun x => by simpa [hΨ_fp, hΦ_fp] using hM_eval x⟩⟩

/-! ### Arithmetic Proposition 1: `(+, ·, /)` vs. `(+, ·, ⊕, x_i⁻¹)` & `[TR20-E3]` -/

/-- Harmonic sum operation `x ⊕ y := (x * y) / (x + y)` on `ℚ`. -/
def harmSum (x y : ℚ) : ℚ := (x * y) / (x + y)

/-- Wire in a `(+, ·, /)` monotone division circuit `DivMonoAlgCirc N`. -/
inductive DivWire (N : Nat) where
  | const (c : NNRat) | var (i : Fin N) | gate (idx : Nat)
  deriving DecidableEq

/-- Gate in a `(+, ·, /)` circuit (`add`, `mul`, `div`). -/
inductive DivGate (N : Nat) where
  | add (l r : DivWire N) | mul (l r : DivWire N) | div (l r : DivWire N)
  deriving DecidableEq

/-- Straight-line `(+, ·, /)` monotone division circuit over `N` variables. -/
structure DivMonoAlgCirc (N : Nat) where
  gates : List (DivGate N)
  output : DivWire N
  deriving DecidableEq

/-- Gate count of a `DivMonoAlgCirc`. -/
def DivMonoAlgCirc.size {N : Nat} (C : DivMonoAlgCirc N) : Nat := C.gates.length

/-- Wire validity for `DivWire`. -/
def DivWire.valid {N : Nat} (bound : Nat) : DivWire N → Bool
  | .const _ => true | .var _ => true | .gate idx => decide (idx < bound)

/-- Gate validity for `DivGate`. -/
def DivGate.valid {N : Nat} (bound : Nat) : DivGate N → Bool
  | .add l r | .mul l r | .div l r => l.valid bound && r.valid bound

/-- Well-formedness of a `DivMonoAlgCirc`. -/
def DivMonoAlgCirc.WellFormed {N : Nat} (C : DivMonoAlgCirc N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), (C.gates[i]'hi).valid i = true

/-- Positivity condition on constants of a `DivWire`. -/
def DivWire.PosConsts {N : Nat} : DivWire N → Prop
  | .const c => 0 < (c : ℚ) | .var _ => True | .gate _ => True

/-- Positivity condition on constants of a `DivGate`. -/
def DivGate.PosConsts {N : Nat} : DivGate N → Prop
  | .add l r | .mul l r | .div l r => l.PosConsts ∧ r.PosConsts

/-- Positivity condition on constants of a `DivMonoAlgCirc`. -/
def DivMonoAlgCirc.PosConsts {N : Nat} (C : DivMonoAlgCirc N) : Prop :=
  C.output.PosConsts ∧ ∀ g ∈ C.gates, g.PosConsts

/-- Evaluate a `DivWire` over `ℚ`. -/
def DivWire.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : DivWire N → ℚ
  | .const c => (c : ℚ) | .var i => x i | .gate idx => vals.getD idx 0

/-- Evaluate a `DivGate` over `ℚ`. -/
def DivGate.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : DivGate N → ℚ
  | .add l r => l.eval x vals + r.eval x vals
  | .mul l r => l.eval x vals * r.eval x vals
  | .div l r => l.eval x vals / r.eval x vals

/-- Sequentially evaluate `List (DivGate N)` over `ℚ`. -/
def evalDivGates {N : Nat} (x : Fin N → ℚ) (gs : List (DivGate N)) (acc : List ℚ) : List ℚ :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc

/-- Evaluate a `DivMonoAlgCirc` on `x : Fin N → ℚ`. -/
def evalDivCirc {N : Nat} (C : DivMonoAlgCirc N) (x : Fin N → ℚ) : ℚ :=
  C.output.eval x (evalDivGates x C.gates [])

/-- Wire in a `(+, ·, ⊕, x_i⁻¹)` harmonic-reciprocal circuit `HarmRecipCirc N`. -/
inductive HarmWire (N : Nat) where
  | const (c : NNRat) | var (i : Fin N) | recipVar (i : Fin N) | gate (idx : Nat)
  deriving DecidableEq

/-- Gate in a `(+, ·, ⊕, x_i⁻¹)` circuit (`add`, `mul`, `harm`). -/
inductive HarmGate (N : Nat) where
  | add (l r : HarmWire N) | mul (l r : HarmWire N) | harm (l r : HarmWire N)
  deriving DecidableEq

/-- Straight-line `(+, ·, ⊕, x_i⁻¹)` circuit over `N` variables. -/
structure HarmRecipCirc (N : Nat) where
  gates : List (HarmGate N)
  output : HarmWire N
  deriving DecidableEq

/-- Gate count of a `HarmRecipCirc`. -/
def HarmRecipCirc.size {N : Nat} (C : HarmRecipCirc N) : Nat := C.gates.length

/-- Wire validity for `HarmWire`. -/
def HarmWire.valid {N : Nat} (bound : Nat) : HarmWire N → Bool
  | .const _ | .var _ | .recipVar _ => true | .gate idx => decide (idx < bound)

/-- Gate validity for `HarmGate`. -/
def HarmGate.valid {N : Nat} (bound : Nat) : HarmGate N → Bool
  | .add l r | .mul l r | .harm l r => l.valid bound && r.valid bound

/-- Well-formedness of a `HarmRecipCirc`. -/
def HarmRecipCirc.WellFormed {N : Nat} (C : HarmRecipCirc N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), (C.gates[i]'hi).valid i = true

/-- Predicate asserting a `HarmWire` uses no reciprocal inputs `x_i⁻¹`. -/
def HarmWire.NoRecip {N : Nat} : HarmWire N → Bool
  | .recipVar _ => false | _ => true

/-- Predicate asserting a `HarmRecipCirc` uses no reciprocal inputs `x_i⁻¹`. -/
def HarmRecipCirc.NoRecip {N : Nat} (C : HarmRecipCirc N) : Prop :=
  C.output.NoRecip = true ∧ ∀ g ∈ C.gates, match g with
    | .add l r | .mul l r | .harm l r => l.NoRecip = true ∧ r.NoRecip = true

/-- Evaluate a `HarmWire` on `x : Fin N → ℚ`. -/
def HarmWire.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : HarmWire N → ℚ
  | .const c => (c : ℚ) | .var i => x i | .recipVar i => (x i)⁻¹ | .gate idx => vals.getD idx 0

/-- Evaluate a `HarmGate` on `x : Fin N → ℚ`. -/
def HarmGate.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : HarmGate N → ℚ
  | .add l r => l.eval x vals + r.eval x vals
  | .mul l r => l.eval x vals * r.eval x vals
  | .harm l r => harmSum (l.eval x vals) (r.eval x vals)

/-- Sequentially evaluate `List (HarmGate N)` over `ℚ`. -/
def evalHarmGates {N : Nat} (x : Fin N → ℚ) (gs : List (HarmGate N)) (acc : List ℚ) : List ℚ :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc

/-- Evaluate a `HarmRecipCirc` on `x : Fin N → ℚ`. -/
def evalHarmCirc {N : Nat} (C : HarmRecipCirc N) (x : Fin N → ℚ) : ℚ :=
  C.output.eval x (evalHarmGates x C.gates [])

/-- Resolve a `HarmWire` into `DivWire`, emitting at most 1 `div 1 x_i` gate when needed. -/
def compileHarmWire {N : Nat} (acc : List (DivGate N)) (wMap : List (DivWire N)) :
    HarmWire N → List (DivGate N) × DivWire N
  | .const c => (acc, .const c)
  | .var i => (acc, .var i)
  | .recipVar i => (acc ++ [.div (.const 1) (.var i)], .gate acc.length)
  | .gate idx => (acc, wMap.getD idx (.const 0))

/-- Compile `HarmRecipCirc N` into `DivMonoAlgCirc N` (`≤ 5 * s + 1`, `≤ 3 * s` if `NoRecip`). -/
def compileHarmToDivLoop {N : Nat} :
    List (HarmGate N) → List (DivGate N) → List (DivWire N) → List (DivGate N) × List (DivWire N)
  | [], acc, wMap => (acc, wMap)
  | g :: gs, acc, wMap =>
      let (l, r) := match g with | .add l r | .mul l r | .harm l r => (l, r)
      let (acc1, dl) := compileHarmWire acc wMap l
      let (acc2, dr) := compileHarmWire acc1 wMap r
      let b := acc2.length
      match g with
      | .add _ _ => compileHarmToDivLoop gs (acc2 ++ [.add dl dr]) (wMap ++ [.gate b])
      | .mul _ _ => compileHarmToDivLoop gs (acc2 ++ [.mul dl dr]) (wMap ++ [.gate b])
      | .harm _ _ =>
          let tail := [.mul dl dr, .add dl dr, .div (.gate b) (.gate (b + 1))]
          compileHarmToDivLoop gs (acc2 ++ tail) (wMap ++ [.gate (b + 2)])

/-- Full compiler from `HarmRecipCirc N` to `DivMonoAlgCirc N`. -/
def harmToDivCirc {N : Nat} (C : HarmRecipCirc N) : DivMonoAlgCirc N :=
  let (acc, wMap) := compileHarmToDivLoop C.gates [] []
  let (acc', wOut) := compileHarmWire acc wMap C.output
  ⟨acc', wOut⟩

/-- Validity monotonicity for `DivWire`. -/
theorem DivWire.valid_mono {N : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {w : DivWire N}, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h | .var _, h => h
  | .gate _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)

/-- Prefix stability of `DivWire.eval` under appending gates. -/
theorem divWire_eval_append {N : Nat} (x : Fin N → ℚ) (g₁ g₂ : List (DivGate N))
    {w : DivWire N} (hw : w.valid g₁.length = true) :
    w.eval x (evalDivGates x (g₁ ++ g₂) []) = w.eval x (evalDivGates x g₁ []) := by
  cases w with
  | const _ | var _ => rfl
  | gate idx =>
      have hlen : ∀ (gs : List (DivGate N)) (acc : List ℚ),
          (evalDivGates x gs acc).length = acc.length + gs.length := fun gs => by
        induction gs with
        | nil => intro acc; simp [evalDivGates]
        | cons _ _ ih => intro acc; simp only [evalDivGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
      have hpref : ∀ (gs : List (DivGate N)) (acc : List ℚ) (i : Nat),
          i < acc.length → (evalDivGates x gs acc).getD i 0 = acc.getD i 0 := fun gs => by
        induction gs with
        | nil => intro _ _ _; rfl
        | cons g gs ih =>
            intro acc i hi
            have hi' : i < (acc ++ [g.eval x acc]).length := by rw [List.length_append, List.length_singleton]; omega
            change (evalDivGates x gs (acc ++ [g.eval x acc])).getD i 0 = acc.getD i 0
            rw [ih _ i hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hidx : idx < (evalDivGates x g₁ []).length := by
        rw [hlen g₁ []]; simp only [List.length_nil, Nat.zero_add]; exact of_decide_eq_true hw
      change (evalDivGates x (g₁ ++ g₂) []).getD idx 0 = (evalDivGates x g₁ []).getD idx 0
      rw [evalDivGates, List.foldl_append]
      exact hpref g₂ _ idx hidx

/-- Local gate-index validity for `DivGate` lists starting at `base`. -/
def DivGatesValidFrom {N : Nat} (base : Nat) (gs : List (DivGate N)) : Prop :=
  ∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).valid (base + j) = true

/-- Reading `gs.length` after appending `g` in `evalDivGates` returns `g.eval`. -/
theorem evalDivGates_snoc_getD {N : Nat} (x : Fin N → ℚ) (gs : List (DivGate N)) (g : DivGate N) :
    (evalDivGates x (gs ++ [g]) []).getD gs.length 0 = g.eval x (evalDivGates x gs []) := by
  have hlen : ∀ (L : List (DivGate N)) (acc : List ℚ),
      (evalDivGates x L acc).length = acc.length + L.length := fun L => by
    induction L with
    | nil => intro acc; simp [evalDivGates]
    | cons _ _ ih => intro acc; simp only [evalDivGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
  have hg : (evalDivGates x gs []).length = gs.length := by rw [hlen gs []]; simp
  have happ : evalDivGates x (gs ++ [g]) [] =
      evalDivGates x gs [] ++ [g.eval x (evalDivGates x gs [])] := by
    simp [evalDivGates, List.foldl_append]
  rw [happ, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hg), hg,
    Nat.sub_self]
  rfl

/-- Reading `gs.length` after appending `g` in `evalHarmGates` returns `g.eval`. -/
theorem evalHarmGates_snoc_getD {N : Nat} (x : Fin N → ℚ) (gs : List (HarmGate N)) (g : HarmGate N) :
    (evalHarmGates x (gs ++ [g]) []).getD gs.length 0 = g.eval x (evalHarmGates x gs []) := by
  have hlen : ∀ (L : List (HarmGate N)) (acc : List ℚ),
      (evalHarmGates x L acc).length = acc.length + L.length := fun L => by
    induction L with
    | nil => intro acc; simp [evalHarmGates]
    | cons _ _ ih => intro acc; simp only [evalHarmGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
  have hg : (evalHarmGates x gs []).length = gs.length := by rw [hlen gs []]; simp
  have happ : evalHarmGates x (gs ++ [g]) [] =
      evalHarmGates x gs [] ++ [g.eval x (evalHarmGates x gs [])] := by
    simp [evalHarmGates, List.foldl_append]
  rw [happ, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hg), hg,
    Nat.sub_self]
  rfl

/-- Simulation invariant for `compileHarmToDivLoop`. -/
def HarmToDivInv {N : Nat} (x : Fin N → ℚ) (proc : List (HarmGate N))
    (acc : List (DivGate N)) (wMap : List (DivWire N)) : Prop :=
  wMap.length = proc.length ∧
    ∀ (k : Nat) (hk : k < wMap.length),
      let dw := wMap[k]'hk
      dw.valid acc.length = true ∧
        dw.eval x (evalDivGates x acc []) = (evalHarmGates x proc []).getD k 0

/-- Soundness of `compileHarmWire` under `HarmToDivInv`. -/
theorem compileHarmWire_spec {N : Nat} {x : Fin N → ℚ} {proc : List (HarmGate N)}
    {acc : List (DivGate N)} {wMap : List (DivWire N)} (hinv : HarmToDivInv x proc acc wMap)
    (hWF : DivGatesValidFrom 0 acc) {w : HarmWire N} (hw : w.valid proc.length = true) :
    let (acc', dw) := compileHarmWire acc wMap w
    (∃ tail, acc' = acc ++ tail) ∧ acc'.length ≤ acc.length + 1 ∧
      (w.NoRecip = true → acc' = acc) ∧ DivGatesValidFrom 0 acc' ∧
      dw.valid acc'.length = true ∧
      dw.eval x (evalDivGates x acc' []) = w.eval x (evalHarmGates x proc []) := by
  cases w with
  | const c => exact ⟨⟨[], by simp [compileHarmWire]⟩, by simp [compileHarmWire], fun _ => rfl, hWF, rfl, rfl⟩
  | var i => exact ⟨⟨[], by simp [compileHarmWire]⟩, by simp [compileHarmWire], fun _ => rfl, hWF, rfl, rfl⟩
  | recipVar i =>
      refine ⟨⟨[.div (.const 1) (.var i)], rfl⟩, by simp [compileHarmWire],
        fun h => by simp [HarmWire.NoRecip] at h, ?_, by simp [compileHarmWire, DivWire.valid], ?_⟩
      · intro j hj
        by_cases hlt : j < acc.length
        · rw [List.getElem_append_left hlt]; exact hWF j hlt
        · have hj' : j = acc.length := by rw [List.length_append, List.length_singleton] at hj; omega
          subst hj'
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
            DivGate.valid, DivWire.valid]
          rfl
      · change (evalDivGates x (acc ++ [.div (.const 1) (.var i)]) []).getD acc.length 0 = (x i)⁻¹
        rw [evalDivGates_snoc_getD]; simp [DivGate.eval, DivWire.eval, NNRat.coe_one]
  | gate idx =>
      have hidx : idx < wMap.length := by rw [hinv.1]; exact of_decide_eq_true hw
      obtain ⟨hv, hev⟩ := hinv.2 idx hidx
      exact ⟨⟨[], by simp [compileHarmWire]⟩, by simp [compileHarmWire], fun _ => rfl, hWF,
        by simpa [compileHarmWire, List.getD_eq_getElem?_getD, hidx] using hv,
        by simpa [compileHarmWire, List.getD_eq_getElem?_getD, hidx, HarmWire.eval] using hev⟩

/-- Lifting `HarmToDivInv` across appended gates `acc' = acc ++ tail` and `proc ++ [g]`. -/
theorem harmToDivInv_snoc {N : Nat} {x : Fin N → ℚ} {proc : List (HarmGate N)}
    {acc tail : List (DivGate N)} {wMap : List (DivWire N)}
    (hinv : HarmToDivInv x proc acc wMap) (g : HarmGate N) (dw : DivWire N)
    (hdw_v : dw.valid (acc ++ tail).length = true)
    (hdw_e : dw.eval x (evalDivGates x (acc ++ tail) []) = g.eval x (evalHarmGates x proc [])) :
    HarmToDivInv x (proc ++ [g]) (acc ++ tail) (wMap ++ [dw]) := by
  have hpref : ∀ (gs : List (HarmGate N)) (a : List ℚ) (i : Nat),
      i < a.length → (evalHarmGates x gs a).getD i 0 = a.getD i 0 := fun gs => by
    induction gs with
    | nil => intro _ _ _; rfl
    | cons g' gs' ih =>
        intro a i hi
        have hi' : i < (a ++ [g'.eval x a]).length := by rw [List.length_append, List.length_singleton]; omega
        change (evalHarmGates x gs' (a ++ [g'.eval x a])).getD i 0 = a.getD i 0
        rw [ih _ i hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hlen_p : (evalHarmGates x proc []).length = proc.length := by
    have : ∀ L (a : List ℚ), (evalHarmGates x L a).length = a.length + L.length := fun L => by
      induction L with
      | nil => intro a; simp [evalHarmGates]
      | cons _ _ ih => intro a; simp only [evalHarmGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
    rw [this proc []]; simp
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  let wMap' := wMap ++ [dw]
  change let dw_1 := wMap'[k]'hk
    dw_1.valid (acc ++ tail).length = true ∧
      dw_1.eval x (evalDivGates x (acc ++ tail) []) = (evalHarmGates x (proc ++ [g]) []).getD k 0
  by_cases hlt : k < wMap.length
  · obtain ⟨hv, he⟩ := hinv.2 k hlt
    have hk1 : wMap'[k]'hk = wMap[k]'hlt := List.getElem_append_left hlt
    have hk2 : (evalHarmGates x (proc ++ [g]) []).getD k 0 = (evalHarmGates x proc []).getD k 0 := by
      have hkp : k < (evalHarmGates x proc []).length := by rw [hlen_p, ← hinv.1]; exact hlt
      rw [evalHarmGates, List.foldl_append]
      exact hpref [g] _ k hkp
    rw [hk1, hk2]
    exact ⟨DivWire.valid_mono (by simp : acc.length ≤ (acc ++ tail).length) hv,
      (divWire_eval_append x acc tail hv).trans he⟩
  · have hkeq : k = wMap.length := by rw [List.length_append, List.length_singleton] at hk; omega
    subst hkeq
    simp only [wMap', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    have hsn : (evalHarmGates x (proc ++ [g]) []).getD wMap.length 0 = g.eval x (evalHarmGates x proc []) := by
      rw [hinv.1]; exact evalHarmGates_snoc_getD x proc g
    rw [hsn]; exact ⟨hdw_v, hdw_e⟩

/-- Inductive correctness of `compileHarmToDivLoop`. -/
theorem compileHarmToDivLoop_spec {N : Nat} (x : Fin N → ℚ) :
    ∀ (gs proc : List (HarmGate N)) (acc : List (DivGate N)) (wMap : List (DivWire N)),
      (∀ i (hi : i < gs.length), (gs[i]'hi).valid (proc.length + i) = true) →
      DivGatesValidFrom 0 acc → HarmToDivInv x proc acc wMap →
      let res := compileHarmToDivLoop gs acc wMap
      res.1.length ≤ acc.length + 5 * gs.length ∧
      ((∀ g ∈ gs, match g with | .add l r | .mul l r | .harm l r => l.NoRecip = true ∧ r.NoRecip = true) →
        res.1.length ≤ acc.length + 3 * gs.length) ∧
      DivGatesValidFrom 0 res.1 ∧ HarmToDivInv x (proc ++ gs) res.1 res.2
  | [], proc, acc, wMap, _, hWF, hinv => by
      refine ⟨by simp [compileHarmToDivLoop], fun _ => by simp [compileHarmToDivLoop],
        by simpa [compileHarmToDivLoop] using hWF, by simpa [compileHarmToDivLoop] using hinv⟩
  | g :: gs, proc, acc, wMap, hWF_gs, hWF, hinv => by
      have hg_v : g.valid proc.length = true := by simpa using hWF_gs 0 (Nat.zero_lt_succ _)
      have hgs_v : ∀ i (hi : i < gs.length), (gs[i]'hi).valid ((proc ++ [g]).length + i) = true :=
        fun i hi => by
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 i] using hWF_gs (i + 1) (Nat.succ_lt_succ hi)
      let lr := match g with | .add l r | .mul l r | .harm l r => (l, r)
      have hlr_v : lr.1.valid proc.length = true ∧ lr.2.valid proc.length = true := by
        cases g <;> simp only [HarmGate.valid, Bool.and_eq_true] at hg_v <;> exact hg_v
      obtain ⟨⟨t1, ht1_eq⟩, ht1_len, ht1_nr, hWF1, hv1, hev1⟩ :=
        compileHarmWire_spec hinv hWF hlr_v.1
      have hinv1 : HarmToDivInv x proc (acc ++ t1) wMap :=
        ⟨hinv.1, fun k hk => ⟨DivWire.valid_mono (by simp : acc.length ≤ (acc ++ t1).length) (hinv.2 k hk).1,
          (divWire_eval_append x acc t1 (hinv.2 k hk).1).trans (hinv.2 k hk).2⟩⟩
      let r1 := compileHarmWire acc wMap lr.1
      have hr1_eq : r1.1 = acc ++ t1 := ht1_eq
      have ht1_len' : r1.1.length ≤ acc.length + 1 := ht1_len
      have ht1_nr' : lr.1.NoRecip = true → r1.1 = acc := ht1_nr
      have hv1' : r1.2.valid r1.1.length = true := hv1
      have hev1' : r1.2.eval x (evalDivGates x r1.1 []) = lr.1.eval x (evalHarmGates x proc []) := hev1
      have hinv1' : HarmToDivInv x proc r1.1 wMap := by rw [hr1_eq]; exact hinv1
      obtain ⟨⟨t2, ht2_eq⟩, ht2_len, ht2_nr, hWF2, hv2, hev2⟩ :=
        compileHarmWire_spec hinv1' hWF1 hlr_v.2
      let r2 := compileHarmWire r1.1 wMap lr.2
      have ht2_eq' : r2.1 = r1.1 ++ t2 := ht2_eq
      have ht2_len' : r2.1.length ≤ r1.1.length + 1 := ht2_len
      have ht2_nr' : lr.2.NoRecip = true → r2.1 = r1.1 := ht2_nr
      have hv2' : r2.2.valid r2.1.length = true := hv2
      have hev2' : r2.2.eval x (evalDivGates x r2.1 []) = lr.2.eval x (evalHarmGates x proc []) := hev2
      have hacc_eq : r2.1 = acc ++ (t1 ++ t2) := by rw [ht2_eq', hr1_eq, List.append_assoc]
      have hv1_2 : r1.2.valid r2.1.length = true :=
        DivWire.valid_mono (by rw [ht2_eq', List.length_append]; exact Nat.le_add_right _ _) hv1'
      have hev1_2 : r1.2.eval x (evalDivGates x r2.1 []) = lr.1.eval x (evalHarmGates x proc []) := by
        rw [ht2_eq', divWire_eval_append x r1.1 t2 hv1']; exact hev1'
      have hinv2 : HarmToDivInv x proc r2.1 wMap :=
        ⟨hinv.1, fun k hk => by
          have hk1 := (hinv.2 k hk).1
          exact ⟨DivWire.valid_mono (by rw [hacc_eq, List.length_append]; exact Nat.le_add_right _ _) hk1,
            by rw [hacc_eq, divWire_eval_append x acc (t1 ++ t2) hk1]; exact (hinv.2 k hk).2⟩⟩
      have hstep_nr : (lr.1.NoRecip = true ∧ lr.2.NoRecip = true) → r2.1 = acc := fun hnr => by
        have h1 := ht1_nr' hnr.1; have h2 := ht2_nr' hnr.2
        change r2.1 = acc; exact h2.trans h1
      have extend1 : ∀ (base : List (DivGate N)) (dg : DivGate N),
          DivGatesValidFrom 0 base → dg.valid base.length = true →
          DivGatesValidFrom 0 (base ++ [dg]) := fun base dg h2 hdv j hj => by
        by_cases hlt : j < base.length
        · rw [List.getElem_append_left hlt]; exact h2 j hlt
        · have hjeq : j = base.length := by rw [List.length_append, List.length_singleton] at hj; omega
          subst hjeq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
            Nat.zero_add]
          exact hdv
      cases g with
      | add l r =>
          dsimp only [lr] at r1 r2 hr1_eq hacc_eq hv1_2 hv2' hev1_2 hev2' hstep_nr ht1_len' ht2_len'
          let b := r2.1.length; let tailG : List (DivGate N) := [.add r1.2 r2.2]
          have hWF3 : DivGatesValidFrom 0 (r2.1 ++ tailG) :=
            extend1 r2.1 (.add r1.2 r2.2) hWF2 (by simp [DivGate.valid, hv1_2, hv2'])
          have hinv3 : HarmToDivInv x (proc ++ [.add l r]) (acc ++ ((t1 ++ t2) ++ tailG))
              (wMap ++ [.gate b]) := by
            rw [← List.append_assoc acc, ← hacc_eq]
            refine harmToDivInv_snoc hinv2 (.add l r) (.gate b) (by simp [tailG, DivWire.valid, b]) ?_
            change (evalDivGates x (r2.1 ++ [.add r1.2 r2.2]) []).getD r2.1.length 0 = _
            rw [evalDivGates_snoc_getD]; simp [DivGate.eval, HarmGate.eval, hev1_2, hev2']
          rw [← List.append_assoc, ← hacc_eq] at hinv3
          have hrec := compileHarmToDivLoop_spec x gs (proc ++ [.add l r]) (r2.1 ++ tailG)
            (wMap ++ [.gate b]) hgs_v hWF3 hinv3
          have h5 : (r2.1 ++ tailG).length + 5 * gs.length ≤
              acc.length + 5 * (HarmGate.add l r :: gs).length := by
            have h1 : r1.1.length ≤ acc.length + 1 := ht1_len'
            have h2 : r2.1.length ≤ r1.1.length + 1 := ht2_len'
            simp [tailG]; omega
          refine ⟨le_trans hrec.1 h5, fun hnr => ?_, hrec.2.2.1, ?_⟩
          · have hnr0 : l.NoRecip = true ∧ r.NoRecip = true := hnr (.add l r) List.mem_cons_self
            have hnr_gs : ∀ g' ∈ gs,
                match g' with
                | .add l r | .mul l r | .harm l r => l.NoRecip = true ∧ r.NoRecip = true :=
              fun g' hg' => hnr g' (List.mem_cons_of_mem _ hg')
            have hr2a : r2.1 = acc := hstep_nr hnr0
            have h3 : (r2.1 ++ tailG).length + 3 * gs.length ≤
                acc.length + 3 * (HarmGate.add l r :: gs).length := by
              rw [hr2a]; simp [tailG]; omega
            exact le_trans (hrec.2.1 hnr_gs) h3
          · simpa [compileHarmToDivLoop, r1, r2, b, tailG, List.append_assoc] using hrec.2.2.2
      | mul l r =>
          dsimp only [lr] at r1 r2 hr1_eq hacc_eq hv1_2 hv2' hev1_2 hev2' hstep_nr ht1_len' ht2_len'
          let b := r2.1.length; let tailG : List (DivGate N) := [.mul r1.2 r2.2]
          have hWF3 : DivGatesValidFrom 0 (r2.1 ++ tailG) :=
            extend1 r2.1 (.mul r1.2 r2.2) hWF2 (by simp [DivGate.valid, hv1_2, hv2'])
          have hinv3 : HarmToDivInv x (proc ++ [.mul l r]) (acc ++ ((t1 ++ t2) ++ tailG))
              (wMap ++ [.gate b]) := by
            rw [← List.append_assoc acc, ← hacc_eq]
            refine harmToDivInv_snoc hinv2 (.mul l r) (.gate b) (by simp [tailG, DivWire.valid, b]) ?_
            change (evalDivGates x (r2.1 ++ [.mul r1.2 r2.2]) []).getD r2.1.length 0 = _
            rw [evalDivGates_snoc_getD]; simp [DivGate.eval, HarmGate.eval, hev1_2, hev2']
          rw [← List.append_assoc, ← hacc_eq] at hinv3
          have hrec := compileHarmToDivLoop_spec x gs (proc ++ [.mul l r]) (r2.1 ++ tailG)
            (wMap ++ [.gate b]) hgs_v hWF3 hinv3
          have h5 : (r2.1 ++ tailG).length + 5 * gs.length ≤
              acc.length + 5 * (HarmGate.mul l r :: gs).length := by
            have h1 : r1.1.length ≤ acc.length + 1 := ht1_len'
            have h2 : r2.1.length ≤ r1.1.length + 1 := ht2_len'
            simp [tailG]; omega
          refine ⟨le_trans hrec.1 h5, fun hnr => ?_, hrec.2.2.1, ?_⟩
          · have hnr0 : l.NoRecip = true ∧ r.NoRecip = true := hnr (.mul l r) List.mem_cons_self
            have hnr_gs : ∀ g' ∈ gs,
                match g' with
                | .add l r | .mul l r | .harm l r => l.NoRecip = true ∧ r.NoRecip = true :=
              fun g' hg' => hnr g' (List.mem_cons_of_mem _ hg')
            have hr2a : r2.1 = acc := hstep_nr hnr0
            have h3 : (r2.1 ++ tailG).length + 3 * gs.length ≤
                acc.length + 3 * (HarmGate.mul l r :: gs).length := by
              rw [hr2a]; simp [tailG]; omega
            exact le_trans (hrec.2.1 hnr_gs) h3
          · simpa [compileHarmToDivLoop, r1, r2, b, tailG, List.append_assoc] using hrec.2.2.2
      | harm l r =>
          dsimp only [lr] at r1 r2 hr1_eq hacc_eq hv1_2 hv2' hev1_2 hev2' hstep_nr ht1_len' ht2_len'
          let b := r2.1.length
          let gm : DivGate N := .mul r1.2 r2.2
          let ga : DivGate N := .add r1.2 r2.2
          let gd : DivGate N := .div (.gate b) (.gate (b + 1))
          let tailG : List (DivGate N) := [gm, ga, gd]
          have hWFm : DivGatesValidFrom 0 (r2.1 ++ [gm]) :=
            extend1 r2.1 gm hWF2 (by simp [gm, DivGate.valid, hv1_2, hv2'])
          have hw_1a : r1.2.valid (r2.1 ++ [gm]).length = true := DivWire.valid_mono (by simp) hv1_2
          have hw_2a : r2.2.valid (r2.1 ++ [gm]).length = true := DivWire.valid_mono (by simp) hv2'
          have hWFa : DivGatesValidFrom 0 ((r2.1 ++ [gm]) ++ [ga]) :=
            extend1 (r2.1 ++ [gm]) ga hWFm
              (by simp [ga, DivGate.valid]; exact ⟨by simpa using hw_1a, by simpa using hw_2a⟩)
          have hWF3 : DivGatesValidFrom 0 (r2.1 ++ tailG) := by
            have hd := extend1 ((r2.1 ++ [gm]) ++ [ga]) gd hWFa (by simp [gd, DivGate.valid, DivWire.valid, b])
            simpa [tailG, List.append_assoc] using hd
          have hm_ev : (evalDivGates x (r2.1 ++ [gm]) []).getD b 0 =
              l.eval x (evalHarmGates x proc []) * r.eval x (evalHarmGates x proc []) := by
            rw [show b = r2.1.length from rfl, evalDivGates_snoc_getD]
            simp [gm, DivGate.eval, hev1_2, hev2']
          have ha_ev : (evalDivGates x ((r2.1 ++ [gm]) ++ [ga]) []).getD (b + 1) 0 =
              l.eval x (evalHarmGates x proc []) + r.eval x (evalHarmGates x proc []) := by
            have hl1 : (r2.1 ++ [gm]).length = b + 1 := by simp [b]
            rw [← hl1, evalDivGates_snoc_getD]
            simp only [ga, DivGate.eval]
            rw [divWire_eval_append x r2.1 [gm] hv1_2, divWire_eval_append x r2.1 [gm] hv2',
              hev1_2, hev2']
          have hinv3 : HarmToDivInv x (proc ++ [.harm l r]) (acc ++ ((t1 ++ t2) ++ tailG))
              (wMap ++ [.gate (b + 2)]) := by
            rw [← List.append_assoc acc, ← hacc_eq]
            refine harmToDivInv_snoc hinv2 (.harm l r) (.gate (b + 2))
              (by simp [tailG, DivWire.valid, b]) ?_
            have hl2 : ((r2.1 ++ [gm]) ++ [ga]).length = b + 2 := by simp [b]
            have hsp : r2.1 ++ tailG = ((r2.1 ++ [gm]) ++ [ga]) ++ [gd] := by simp [tailG, List.append_assoc]
            change (evalDivGates x (r2.1 ++ tailG) []).getD (b + 2) 0 = _
            rw [hsp, ← hl2, evalDivGates_snoc_getD]
            simp only [gd, DivGate.eval, DivWire.eval]
            have hb_v : (DivWire.gate b : DivWire N).valid (r2.1 ++ [gm]).length = true := by
              simp [DivWire.valid, b]
            have hmv := divWire_eval_append x (r2.1 ++ [gm]) [ga] hb_v
            simp only [DivWire.eval] at hmv
            rw [hmv, hm_ev, ha_ev]; rfl
          rw [← List.append_assoc, ← hacc_eq] at hinv3
          have hrec := compileHarmToDivLoop_spec x gs (proc ++ [.harm l r]) (r2.1 ++ tailG)
            (wMap ++ [.gate (b + 2)]) hgs_v hWF3 hinv3
          have h5 : (r2.1 ++ tailG).length + 5 * gs.length ≤
              acc.length + 5 * (HarmGate.harm l r :: gs).length := by
            have h1 : r1.1.length ≤ acc.length + 1 := ht1_len'
            have h2 : r2.1.length ≤ r1.1.length + 1 := ht2_len'
            simp [tailG]; omega
          refine ⟨le_trans hrec.1 h5, fun hnr => ?_, hrec.2.2.1, ?_⟩
          · have hnr0 : l.NoRecip = true ∧ r.NoRecip = true := hnr (.harm l r) List.mem_cons_self
            have hnr_gs : ∀ g' ∈ gs,
                match g' with
                | .add l r | .mul l r | .harm l r => l.NoRecip = true ∧ r.NoRecip = true :=
              fun g' hg' => hnr g' (List.mem_cons_of_mem _ hg')
            have hr2a : r2.1 = acc := hstep_nr hnr0
            have h3 : (r2.1 ++ tailG).length + 3 * gs.length ≤
                acc.length + 3 * (HarmGate.harm l r :: gs).length := by
              rw [hr2a]; simp [tailG]; omega
            exact le_trans (hrec.2.1 hnr_gs) h3
          · simpa [compileHarmToDivLoop, r1, r2, b, gm, ga, gd, tailG, List.append_assoc] using hrec.2.2.2

/-- **Proposition 1 (Direction 1: `(+, ·, ⊕, x_i⁻¹) → (+, ·, /)`):**
Every well-formed `(+, ·, ⊕, x_i⁻¹)` circuit `Φ` of size `s` simulates to a well-formed `(+, ·, /)`
circuit `C = harmToDivCirc Φ` agreeing pointwise on `ℚ^N` with `C.size ≤ 5 * s + 1` (and
`C.size ≤ 3 * s` when `Φ.NoRecip`). -/
theorem prop1_harmRecip_to_divCirc {N : Nat} (Φ : HarmRecipCirc N) (hWF : Φ.WellFormed) :
    let C := harmToDivCirc Φ
    C.WellFormed ∧ C.size ≤ 5 * Φ.size + 1 ∧ (Φ.NoRecip → C.size ≤ 3 * Φ.size) ∧
      ∀ x : Fin N → ℚ, evalDivCirc C x = evalHarmCirc Φ x := by
  intro C
  have hspec0 : ∀ x : Fin N → ℚ,
      (compileHarmToDivLoop Φ.gates [] []).1.length ≤ 5 * Φ.size ∧
      (Φ.NoRecip → (compileHarmToDivLoop Φ.gates [] []).1.length ≤ 3 * Φ.size) ∧
      DivGatesValidFrom 0 (compileHarmToDivLoop Φ.gates [] []).1 ∧
      HarmToDivInv x Φ.gates (compileHarmToDivLoop Φ.gates [] []).1
        (compileHarmToDivLoop Φ.gates [] []).2 := fun x => by
    have h := compileHarmToDivLoop_spec x Φ.gates [] [] []
      (fun i hi => by simpa using hWF.2 i hi)
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
    refine ⟨by simpa [HarmRecipCirc.size] using h.1, fun hnr => by
      simpa [HarmRecipCirc.size] using h.2.1 hnr.2, h.2.2.1, by simpa using h.2.2.2⟩
  obtain ⟨hsz5, hsz3, hGF, hinv0⟩ := hspec0 (fun _ => 0)
  obtain ⟨_, hout_len, hout_nr, hGF', hout_v, _⟩ := compileHarmWire_spec hinv0 hGF hWF.1
  have hC_gates : C.gates =
      (compileHarmWire (compileHarmToDivLoop Φ.gates [] []).1
        (compileHarmToDivLoop Φ.gates [] []).2 Φ.output).1 := rfl
  have hC_out : C.output =
      (compileHarmWire (compileHarmToDivLoop Φ.gates [] []).1
        (compileHarmToDivLoop Φ.gates [] []).2 Φ.output).2 := rfl
  have hGF_C : DivGatesValidFrom 0 C.gates := by rw [hC_gates]; exact hGF'
  refine ⟨⟨by rw [hC_out, hC_gates]; exact hout_v,
      fun i hi => by simpa only [Nat.zero_add] using hGF_C i hi⟩,
    by rw [DivMonoAlgCirc.size, hC_gates]; exact Nat.le_trans hout_len (by omega),
    fun hnr => by
      have heq :
          (compileHarmWire (compileHarmToDivLoop Φ.gates [] []).1
            (compileHarmToDivLoop Φ.gates [] []).2 Φ.output).1 =
            (compileHarmToDivLoop Φ.gates [] []).1 := hout_nr hnr.1
      have h3 := hsz3 hnr
      rw [DivMonoAlgCirc.size, hC_gates, heq]; exact h3,
    fun x => ?_⟩
  obtain ⟨_, _, _, _, _, hout_e⟩ := compileHarmWire_spec (hspec0 x).2.2.2 (hspec0 x).2.2.1 hWF.1
  dsimp only [evalDivCirc, evalHarmCirc]
  rw [hC_out, hC_gates]
  exact hout_e

/-- Invert an `NNRat` constant via its rational reciprocal. -/
noncomputable def nnratConstInv (c : NNRat) : NNRat := c⁻¹

/-- Pairing helper `(w, w⁻¹)` compiling `DivWire` into pairs of `HarmWire`s. -/
noncomputable def divToHarmWirePair {N : Nat} (outPairs : List (HarmWire N × HarmWire N)) :
    DivWire N → HarmWire N × HarmWire N
  | .const c => (.const c, .const (nnratConstInv c))
  | .var i => (.var i, .recipVar i)
  | .gate idx => outPairs.getD idx (.const 0, .const 0)

/-- Pair-tracking loop compiling `DivMonoAlgCirc N` into `HarmRecipCirc N` (`≤ 2 * s` gates). -/
noncomputable def compileDivToHarmLoop {N : Nat} :
    List (DivGate N) → List (HarmGate N) → List (HarmWire N × HarmWire N) →
      List (HarmGate N) × List (HarmWire N × HarmWire N)
  | [], acc, outPairs => (acc, outPairs)
  | g :: gs, acc, outPairs =>
      let b := acc.length
      match g with
      | .mul l r =>
          let (wl, wl') := divToHarmWirePair outPairs l
          let (wr, wr') := divToHarmWirePair outPairs r
          compileDivToHarmLoop gs (acc ++ [.mul wl wr, .mul wl' wr'])
            (outPairs ++ [(.gate b, .gate (b + 1))])
      | .add l r =>
          let (wl, wl') := divToHarmWirePair outPairs l
          let (wr, wr') := divToHarmWirePair outPairs r
          compileDivToHarmLoop gs (acc ++ [.add wl wr, .harm wl' wr'])
            (outPairs ++ [(.gate b, .gate (b + 1))])
      | .div l r =>
          let (wl, wl') := divToHarmWirePair outPairs l
          let (wr, wr') := divToHarmWirePair outPairs r
          compileDivToHarmLoop gs (acc ++ [.mul wl wr', .mul wl' wr])
            (outPairs ++ [(.gate b, .gate (b + 1))])

/-- Full compiler from `DivMonoAlgCirc N` to `HarmRecipCirc N`. -/
noncomputable def divToHarmCirc {N : Nat} (C : DivMonoAlgCirc N) : HarmRecipCirc N :=
  let (acc, outPairs) := compileDivToHarmLoop C.gates [] []
  ⟨acc, (divToHarmWirePair outPairs C.output).1⟩

/-- Pair simulation invariant on `ℚ_{>0}^N` with positive constants: tracks `(v, v⁻¹)` and `0 < v`. -/
def DivToHarmInv {N : Nat} (x : Fin N → ℚ) (proc : List (DivGate N))
    (acc : List (HarmGate N)) (outPairs : List (HarmWire N × HarmWire N)) : Prop :=
  outPairs.length = proc.length ∧
    ∀ (k : Nat) (hk : k < outPairs.length),
      let p := outPairs[k]'hk
      let v := (evalDivGates x proc []).getD k 0
      0 < v ∧ p.1.valid acc.length = true ∧ p.2.valid acc.length = true ∧
        p.1.eval x (evalHarmGates x acc []) = v ∧
        p.2.eval x (evalHarmGates x acc []) = v⁻¹

/-- Soundness of `divToHarmWirePair` under `DivToHarmInv`. -/
theorem divToHarmWirePair_spec {N : Nat} {x : Fin N → ℚ} (hx : ∀ i, 0 < x i)
    {proc : List (DivGate N)} {acc : List (HarmGate N)}
    {outPairs : List (HarmWire N × HarmWire N)} (hinv : DivToHarmInv x proc acc outPairs)
    {w : DivWire N} (hw : w.valid proc.length = true) (hpos : w.PosConsts) :
    let p := divToHarmWirePair outPairs w
    let v := w.eval x (evalDivGates x proc [])
    0 < v ∧ p.1.valid acc.length = true ∧ p.2.valid acc.length = true ∧
      p.1.eval x (evalHarmGates x acc []) = v ∧
      p.2.eval x (evalHarmGates x acc []) = v⁻¹ := by
  cases w with
  | const c =>
      refine ⟨hpos, rfl, rfl, rfl, ?_⟩
      simp [divToHarmWirePair, HarmWire.eval, DivWire.eval, nnratConstInv]
  | var i => exact ⟨hx i, rfl, rfl, rfl, rfl⟩
  | gate idx =>
      have hidx : idx < outPairs.length := by rw [hinv.1]; exact of_decide_eq_true hw
      simpa [divToHarmWirePair, List.getD_eq_getElem?_getD, hidx, DivWire.eval] using hinv.2 idx hidx

/-- Validity monotonicity for `HarmWire`. -/
theorem HarmWire.valid_mono {N : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {w : HarmWire N}, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h | .var _, h | .recipVar _, h => h
  | .gate _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)

/-- Prefix stability of `HarmWire.eval` under appending gates. -/
theorem harmWire_eval_append {N : Nat} (x : Fin N → ℚ) (g₁ g₂ : List (HarmGate N))
    {w : HarmWire N} (hw : w.valid g₁.length = true) :
    w.eval x (evalHarmGates x (g₁ ++ g₂) []) = w.eval x (evalHarmGates x g₁ []) := by
  cases w with
  | const _ | var _ | recipVar _ => rfl
  | gate idx =>
      have hlen : ∀ (gs : List (HarmGate N)) (acc : List ℚ),
          (evalHarmGates x gs acc).length = acc.length + gs.length := fun gs => by
        induction gs with
        | nil => intro acc; simp [evalHarmGates]
        | cons _ _ ih => intro acc; simp only [evalHarmGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
      have hpref : ∀ (gs : List (HarmGate N)) (acc : List ℚ) (i : Nat),
          i < acc.length → (evalHarmGates x gs acc).getD i 0 = acc.getD i 0 := fun gs => by
        induction gs with
        | nil => intro _ _ _; rfl
        | cons g gs ih =>
            intro acc i hi
            have hi' : i < (acc ++ [g.eval x acc]).length := by rw [List.length_append, List.length_singleton]; omega
            change (evalHarmGates x gs (acc ++ [g.eval x acc])).getD i 0 = acc.getD i 0
            rw [ih _ i hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hidx : idx < (evalHarmGates x g₁ []).length := by
        rw [hlen g₁ []]; simp only [List.length_nil, Nat.zero_add]; exact of_decide_eq_true hw
      change (evalHarmGates x (g₁ ++ g₂) []).getD idx 0 = (evalHarmGates x g₁ []).getD idx 0
      rw [evalHarmGates, List.foldl_append]
      exact hpref g₂ _ idx hidx

/-- Inductive correctness of `compileDivToHarmLoop` on `ℚ_{>0}^N`. -/
theorem compileDivToHarmLoop_spec {N : Nat} {x : Fin N → ℚ} (hx : ∀ i, 0 < x i) :
    ∀ (gs proc : List (DivGate N)) (acc : List (HarmGate N)) (outPairs : List (HarmWire N × HarmWire N)),
      (∀ i (hi : i < gs.length), (gs[i]'hi).valid (proc.length + i) = true) →
      (∀ g ∈ gs, g.PosConsts) →
      (∀ i (hi : i < acc.length), (acc[i]'hi).valid i = true) →
      DivToHarmInv x proc acc outPairs →
      let res := compileDivToHarmLoop gs acc outPairs
      res.1.length ≤ acc.length + 2 * gs.length ∧
      (∀ i (hi : i < res.1.length), (res.1[i]'hi).valid i = true) ∧
      DivToHarmInv x (proc ++ gs) res.1 res.2
  | [], proc, acc, outPairs, _, _, hWF, hinv => by
      refine ⟨by simp [compileDivToHarmLoop], by simpa [compileDivToHarmLoop] using hWF,
        by simpa [compileDivToHarmLoop] using hinv⟩
  | g :: gs, proc, acc, outPairs, hWF_gs, hP_gs, hWF, hinv => by
      have hg_v : g.valid proc.length = true := by simpa using hWF_gs 0 (Nat.zero_lt_succ _)
      have hgs_v : ∀ i (hi : i < gs.length), (gs[i]'hi).valid ((proc ++ [g]).length + i) = true :=
        fun i hi => by
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 i] using hWF_gs (i + 1) (Nat.succ_lt_succ hi)
      have hg_P := hP_gs g List.mem_cons_self
      have hgs_P : ∀ g' ∈ gs, g'.PosConsts := fun g' hg' => hP_gs g' (List.mem_cons_of_mem _ hg')
      have hlen_p : (evalDivGates x proc []).length = proc.length := by
        have : ∀ L (a : List ℚ), (evalDivGates x L a).length = a.length + L.length := fun L => by
          induction L with
          | nil => intro a; simp [evalDivGates]
          | cons _ _ ih => intro a; simp only [evalDivGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
        rw [this proc []]; simp
      have hpref_d : ∀ (ds : List (DivGate N)) (a : List ℚ) (i : Nat),
          i < a.length → (evalDivGates x ds a).getD i 0 = a.getD i 0 := fun ds => by
        induction ds with
        | nil => intro _ _ _; rfl
        | cons d' ds' ih =>
            intro a i hi
            have hi' : i < (a ++ [d'.eval x a]).length := by rw [List.length_append, List.length_singleton]; omega
            change (evalDivGates x ds' (a ++ [d'.eval x a])).getD i 0 = a.getD i 0
            rw [ih _ i hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have mk_step : ∀ (g0 g1 : HarmGate N),
          g0.valid acc.length = true → g1.valid acc.length = true →
          0 < g.eval x (evalDivGates x proc []) →
          g0.eval x (evalHarmGates x acc []) = g.eval x (evalDivGates x proc []) →
          g1.eval x (evalHarmGates x acc []) = (g.eval x (evalDivGates x proc []))⁻¹ →
          let acc' := acc ++ [g0, g1]
          let b := acc.length
          (∀ i (hi : i < acc'.length), (acc'[i]'hi).valid i = true) ∧
          DivToHarmInv x (proc ++ [g]) acc' (outPairs ++ [(.gate b, .gate (b + 1))]) := by
        intro g0 g1 hv0 hv1 hpos0 he0 he1
        let acc1 := acc ++ [g0, g1]
        have hWF' : ∀ i (hi : i < acc1.length), (acc1[i]'hi).valid i = true := by
          intro i hi
          dsimp only [acc1] at hi ⊢
          by_cases hlt : i < acc.length
          · rw [List.getElem_append_left hlt]; exact hWF i hlt
          · have hge : acc.length ≤ i := Nat.le_of_not_lt hlt
            rw [List.getElem_append_right hge]
            have h01 : i - acc.length = 0 ∨ i - acc.length = 1 := by
              rw [List.length_append] at hi; simp only [List.length_cons, List.length_nil] at hi; omega
            rcases h01 with hd | hd
            · simp only [hd, List.getElem_cons_zero]
              simpa [show acc.length = i by omega] using hv0
            · simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero]
              have : acc.length ≤ i := by omega
              have hmono : ∀ h : HarmGate N, h.valid acc.length = true → h.valid i = true := fun h => by
                cases h <;> simp [HarmGate.valid] <;> exact fun ha hb =>
                  ⟨HarmWire.valid_mono (by omega) ha, HarmWire.valid_mono (by omega) hb⟩
              exact hmono g1 hv1
        let outPairs1 := outPairs ++ [(.gate acc.length, .gate (acc.length + 1))]
        have hinv' : DivToHarmInv x (proc ++ [g]) (acc ++ [g0, g1]) outPairs1 := by
          refine ⟨by simp [outPairs1, hinv.1], fun k hk => ?_⟩
          by_cases hlt : k < outPairs.length
          · obtain ⟨hk_p, hk_v1, hk_v2, hk_e1, hk_e2⟩ := hinv.2 k hlt
            have hk1 : outPairs1[k]'hk = outPairs[k]'hlt := List.getElem_append_left hlt
            have hk2 : (evalDivGates x (proc ++ [g]) []).getD k 0 = (evalDivGates x proc []).getD k 0 := by
              have hkp : k < (evalDivGates x proc []).length := by rw [hlen_p, ← hinv.1]; exact hlt
              rw [evalDivGates, List.foldl_append]
              exact hpref_d [g] _ k hkp
            rw [hk1, hk2]
            exact ⟨hk_p, HarmWire.valid_mono (by simp : acc.length ≤ (acc ++ [g0, g1]).length) hk_v1,
              HarmWire.valid_mono (by simp : acc.length ≤ (acc ++ [g0, g1]).length) hk_v2,
              (harmWire_eval_append x acc [g0, g1] hk_v1).trans hk_e1,
              (harmWire_eval_append x acc [g0, g1] hk_v2).trans hk_e2⟩
          · have hkeq : k = outPairs.length := by rw [List.length_append, List.length_singleton] at hk; omega
            subst hkeq
            simp only [outPairs1, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
            have hsn : (evalDivGates x (proc ++ [g]) []).getD outPairs.length 0 =
                g.eval x (evalDivGates x proc []) := by
              rw [hinv.1]; exact evalDivGates_snoc_getD x proc g
            rw [hsn]
            have hsp : acc ++ [g0, g1] = (acc ++ [g0]) ++ [g1] := by simp
            have hlen1 : (acc ++ [g0]).length = acc.length + 1 := by simp
            have hg0v : (HarmWire.gate acc.length : HarmWire N).valid (acc ++ [g0]).length = true := by
              simp [HarmWire.valid]
            have ev0 : (evalHarmGates x (acc ++ [g0, g1]) []).getD acc.length 0 =
                g0.eval x (evalHarmGates x acc []) := by
              rw [hsp]
              have hap := harmWire_eval_append x (acc ++ [g0]) [g1] hg0v
              simp only [HarmWire.eval] at hap; rw [hap, evalHarmGates_snoc_getD]
            have ev1 : (evalHarmGates x (acc ++ [g0, g1]) []).getD (acc.length + 1) 0 =
                g1.eval x (evalHarmGates x acc []) := by
              rw [hsp, ← hlen1, evalHarmGates_snoc_getD]
              cases g1 with
              | add u v =>
                  have hu := hv1; simp only [HarmGate.valid, Bool.and_eq_true] at hu
                  simp only [HarmGate.eval]
                  rw [harmWire_eval_append x acc [g0] hu.1, harmWire_eval_append x acc [g0] hu.2]
              | mul u v =>
                  have hu := hv1; simp only [HarmGate.valid, Bool.and_eq_true] at hu
                  simp only [HarmGate.eval]
                  rw [harmWire_eval_append x acc [g0] hu.1, harmWire_eval_append x acc [g0] hu.2]
              | harm u v =>
                  have hu := hv1; simp only [HarmGate.valid, Bool.and_eq_true] at hu
                  simp only [HarmGate.eval]
                  rw [harmWire_eval_append x acc [g0] hu.1, harmWire_eval_append x acc [g0] hu.2]
            refine ⟨hpos0, by simp [HarmWire.valid], by simp [HarmWire.valid], ?_, ?_⟩
            · simp only [HarmWire.eval]; rw [ev0, he0]
            · simp only [HarmWire.eval]; rw [ev1, he1]
        exact ⟨hWF', hinv'⟩
      cases g with
      | mul l r =>
          simp only [DivGate.valid, Bool.and_eq_true] at hg_v
          simp only [DivGate.PosConsts] at hg_P
          obtain ⟨hpl, hvl1, hvl2, hel1, hel2⟩ := divToHarmWirePair_spec hx hinv hg_v.1 hg_P.1
          obtain ⟨hpr, hvr1, hvr2, her1, her2⟩ := divToHarmWirePair_spec hx hinv hg_v.2 hg_P.2
          let pL := divToHarmWirePair outPairs l; let pR := divToHarmWirePair outPairs r
          have ⟨hWF', hinv'⟩ := mk_step (.mul pL.1 pR.1) (.mul pL.2 pR.2)
            (by simp [HarmGate.valid, pL, pR, hvl1, hvr1]) (by simp [HarmGate.valid, pL, pR, hvl2, hvr2])
            (mul_pos hpl hpr) (by simp [HarmGate.eval, DivGate.eval, pL, pR, hel1, her1])
            (by simp [HarmGate.eval, DivGate.eval, pL, pR, hel2, her2, mul_inv, mul_comm])
          have hrec := compileDivToHarmLoop_spec hx gs (proc ++ [.mul l r]) (acc ++ [.mul pL.1 pR.1, .mul pL.2 pR.2])
            (outPairs ++ [(.gate acc.length, .gate (acc.length + 1))]) hgs_v hgs_P hWF' hinv'
          have hsz : (acc ++ [HarmGate.mul pL.1 pR.1, .mul pL.2 pR.2]).length + 2 * gs.length ≤
              acc.length + 2 * (DivGate.mul l r :: gs).length := by simp; omega
          dsimp [compileDivToHarmLoop]
          exact ⟨le_trans hrec.1 hsz, hrec.2.1, by simpa [List.append_assoc] using hrec.2.2⟩
      | add l r =>
          simp only [DivGate.valid, Bool.and_eq_true] at hg_v
          simp only [DivGate.PosConsts] at hg_P
          obtain ⟨hpl, hvl1, hvl2, hel1, hel2⟩ := divToHarmWirePair_spec hx hinv hg_v.1 hg_P.1
          obtain ⟨hpr, hvr1, hvr2, her1, her2⟩ := divToHarmWirePair_spec hx hinv hg_v.2 hg_P.2
          let pL := divToHarmWirePair outPairs l; let pR := divToHarmWirePair outPairs r
          have hinv_add : harmSum (l.eval x (evalDivGates x proc []))⁻¹ (r.eval x (evalDivGates x proc []))⁻¹ =
              (l.eval x (evalDivGates x proc []) + r.eval x (evalDivGates x proc []))⁻¹ := by
            let a := l.eval x (evalDivGates x proc [])
            let b := r.eval x (evalDivGates x proc [])
            have ha0 : a ≠ 0 := ne_of_gt hpl
            have hb0 : b ≠ 0 := ne_of_gt hpr
            have hab : a⁻¹ + b⁻¹ ≠ 0 := ne_of_gt (add_pos (inv_pos.mpr hpl) (inv_pos.mpr hpr))
            have hmul : (a + b) * (a⁻¹ * b⁻¹) = a⁻¹ + b⁻¹ := calc
              (a + b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * b⁻¹ + a⁻¹ * (b * b⁻¹) := by ring
              _ = b⁻¹ + a⁻¹ := by rw [mul_inv_cancel₀ ha0, mul_inv_cancel₀ hb0, one_mul, mul_one]
              _ = a⁻¹ + b⁻¹ := add_comm _ _
            change (a⁻¹ * b⁻¹) / (a⁻¹ + b⁻¹) = (a + b)⁻¹
            rw [div_eq_iff hab, ← hmul, ← mul_assoc,
              inv_mul_cancel₀ (ne_of_gt (add_pos hpl hpr)), one_mul]
          have ⟨hWF', hinv'⟩ := mk_step (.add pL.1 pR.1) (.harm pL.2 pR.2)
            (by simp [HarmGate.valid, pL, pR, hvl1, hvr1]) (by simp [HarmGate.valid, pL, pR, hvl2, hvr2])
            (add_pos hpl hpr) (by simp [HarmGate.eval, DivGate.eval, pL, pR, hel1, her1])
            (by simp [HarmGate.eval, DivGate.eval, pL, pR, hel2, her2, hinv_add])
          have hrec := compileDivToHarmLoop_spec hx gs (proc ++ [.add l r]) (acc ++ [.add pL.1 pR.1, .harm pL.2 pR.2])
            (outPairs ++ [(.gate acc.length, .gate (acc.length + 1))]) hgs_v hgs_P hWF' hinv'
          have hsz : (acc ++ [HarmGate.add pL.1 pR.1, .harm pL.2 pR.2]).length + 2 * gs.length ≤
              acc.length + 2 * (DivGate.add l r :: gs).length := by simp; omega
          dsimp [compileDivToHarmLoop]
          exact ⟨le_trans hrec.1 hsz, hrec.2.1, by simpa [List.append_assoc] using hrec.2.2⟩
      | div l r =>
          simp only [DivGate.valid, Bool.and_eq_true] at hg_v
          simp only [DivGate.PosConsts] at hg_P
          obtain ⟨hpl, hvl1, hvl2, hel1, hel2⟩ := divToHarmWirePair_spec hx hinv hg_v.1 hg_P.1
          obtain ⟨hpr, hvr1, hvr2, her1, her2⟩ := divToHarmWirePair_spec hx hinv hg_v.2 hg_P.2
          let pL := divToHarmWirePair outPairs l; let pR := divToHarmWirePair outPairs r
          have ⟨hWF', hinv'⟩ := mk_step (.mul pL.1 pR.2) (.mul pL.2 pR.1)
            (by simp [HarmGate.valid, pL, pR, hvl1, hvr2]) (by simp [HarmGate.valid, pL, pR, hvl2, hvr1])
            (div_pos hpl hpr)
            (by simp [HarmGate.eval, DivGate.eval, pL, pR, hel1, her2, div_eq_mul_inv])
            (by simp only [HarmGate.eval, DivGate.eval, pL, pR, hel2, her1, div_eq_mul_inv, mul_inv,
              inv_inv, mul_comm])
          have hrec := compileDivToHarmLoop_spec hx gs (proc ++ [.div l r]) (acc ++ [.mul pL.1 pR.2, .mul pL.2 pR.1])
            (outPairs ++ [(.gate acc.length, .gate (acc.length + 1))]) hgs_v hgs_P hWF' hinv'
          have hsz : (acc ++ [HarmGate.mul pL.1 pR.2, .mul pL.2 pR.1]).length + 2 * gs.length ≤
              acc.length + 2 * (DivGate.div l r :: gs).length := by simp; omega
          dsimp [compileDivToHarmLoop]
          exact ⟨le_trans hrec.1 hsz, hrec.2.1, by simpa [List.append_assoc] using hrec.2.2⟩

/-- **Proposition 1 (Direction 2: `(+, ·, /) → (+, ·, ⊕, x_i⁻¹)`):**
Every well-formed positive-constant `(+, ·, /)` circuit `C` of size `s` simulates on `ℚ_{>0}^N`
to a well-formed `(+, ·, ⊕, x_i⁻¹)` circuit `Φ = divToHarmCirc C` of size `≤ 2 * s`. -/
theorem prop1_divCirc_to_harmCirc {N : Nat} (C : DivMonoAlgCirc N) (hWF : C.WellFormed)
    (hPos : C.PosConsts) :
    let Φ := divToHarmCirc C
    Φ.WellFormed ∧ Φ.size ≤ 2 * C.size ∧
      ∀ x : Fin N → ℚ, (∀ i, 0 < x i) → evalHarmCirc Φ x = evalDivCirc C x := by
  intro Φ
  have hspec : ∀ x : Fin N → ℚ, (∀ i, 0 < x i) →
      Φ.gates.length ≤ 2 * C.size ∧
      (∀ i (hi : i < Φ.gates.length), (Φ.gates[i]'hi).valid i = true) ∧
      DivToHarmInv x C.gates (compileDivToHarmLoop C.gates [] []).1
        (compileDivToHarmLoop C.gates [] []).2 := fun x hx => by
    have h := compileDivToHarmLoop_spec hx C.gates [] [] []
      (fun i hi => by simpa using hWF.2 i hi) hPos.2
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
    simpa [Φ, divToHarmCirc, DivMonoAlgCirc.size] using h
  obtain ⟨hsz, hGF, hinv0⟩ := hspec (fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨_, hv_out, _, _, _⟩ := divToHarmWirePair_spec (fun _ => zero_lt_one) hinv0 hWF.1 hPos.1
  refine ⟨⟨hv_out, hGF⟩, hsz, fun x hx => ?_⟩
  obtain ⟨_, _, hinv_x⟩ := hspec x hx
  obtain ⟨_, _, _, he_x, _⟩ := divToHarmWirePair_spec hx hinv_x hWF.1 hPos.1
  simpa [Φ, divToHarmCirc, evalHarmCirc, evalDivCirc] using he_x

/-- **`[TR20-E3]` Arithmetic Boundary Witness at `x₀ = 0`:**
Under Lean's totalized `0⁻¹ = 0` semantics, identities valid on `ℚ_{>0}` fail at `x₀ = 0`:
`x * x⁻¹ = 1` holds on `ℚ_{>0}` yet yields `0 ≠ 1` at `x = 0`, and `(a + b)⁻¹ = harmSum a⁻¹ b⁻¹`
holds for `a, b > 0` yet yields `(0 + 1)⁻¹ = 1 ≠ 0 = harmSum 0⁻¹ 1⁻¹` at `a = 0, b = 1`. -/
theorem boundary_x0_recip_failure_witness :
    (∀ x : ℚ, 0 < x → x * x⁻¹ = 1) ∧ ((0 : ℚ) * (0 : ℚ)⁻¹ ≠ 1) ∧
    (∀ a b : ℚ, 0 < a → 0 < b → (a + b)⁻¹ = harmSum a⁻¹ b⁻¹) ∧
    ((0 + 1 : ℚ)⁻¹ ≠ harmSum (0 : ℚ)⁻¹ (1 : ℚ)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun x hx => mul_inv_cancel₀ (ne_of_gt hx)
  · norm_num
  · intro a b ha hb
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hab : a⁻¹ + b⁻¹ ≠ 0 := ne_of_gt (add_pos (inv_pos.mpr ha) (inv_pos.mpr hb))
    have hmul : (a + b) * (a⁻¹ * b⁻¹) = a⁻¹ + b⁻¹ := calc
      (a + b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * b⁻¹ + a⁻¹ * (b * b⁻¹) := by ring
      _ = b⁻¹ + a⁻¹ := by rw [mul_inv_cancel₀ ha0, mul_inv_cancel₀ hb0, one_mul, mul_one]
      _ = a⁻¹ + b⁻¹ := add_comm _ _
    unfold harmSum
    rw [eq_comm, div_eq_iff hab, ← hmul, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt (add_pos ha hb)), one_mul]
  · unfold harmSum; norm_num

/-! ## Section 3: Exponential `(+, ·, x_i⁻¹)` Lower Bounds & Separations -/

/-- Lift a monotone `PolyFamily` at index `n` into `LaurentPoly NNRat (F.numVars n)`. -/
def laurentPolyOfPolyFamily (F : PolyFamily) (hmono : F.IsMonotone) (n : Nat) :
    LaurentPoly NNRat (F.numVars n) where
  supp := (F.supp n).image LaurentMonom.ofMonomial
  coeff m := if ∀ i : Fin (F.numVars n), 0 ≤ m.exp i then ((F.coeff n m.toNonNegMonomial).toNat : NNRat) else 0
  mem_supp_iff m := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hnn : ∀ i : Fin (F.numVars n), 0 ≤ (LaurentMonom.ofMonomial a).exp i :=
        LaurentMonom.isNonNegMonom_ofMonomial a
      split_ifs
      rw [LaurentMonom.toNonNegMonomial_ofMonomial]
      have hnz : F.coeff n a ≠ 0 := (F.mem_supp_iff n a).mp ha
      have hge := hmono n a
      intro hc
      have hnat : (F.coeff n a).toNat = 0 := by exact_mod_cast hc
      omega
    · intro hne
      split_ifs at hne with hnn
      · have hpos : 0 < (F.coeff n m.toNonNegMonomial).toNat := by
          by_contra h0
          have h0' : (F.coeff n m.toNonNegMonomial).toNat = 0 := by omega
          exact hne (by simp [h0'])
        have hnz : F.coeff n m.toNonNegMonomial ≠ 0 := by omega
        exact ⟨m.toNonNegMonomial, (F.mem_supp_iff n _).mpr hnz,
          LaurentMonom.ofMonomial_toNonNegMonomial hnn⟩
      · exact False.elim (hne rfl)

/-- `laurentPolyOfPolyFamily F hmono n` is non-Laurent and matches `F.eval n` on `ℚ`. -/
theorem laurentPolyOfPolyFamily_spec {F : PolyFamily} (hmono : F.IsMonotone) (n : Nat) :
    (laurentPolyOfPolyFamily F hmono n).IsNonLaurent ∧
      ∀ x : Fin (F.numVars n) → NNRat,
        ((laurentPolyOfPolyFamily F hmono n).evalNonNeg x : ℚ) = F.eval n (nnratToRatVec x) := by
  refine ⟨fun m hm => ?_, fun x => ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
    exact LaurentMonom.isNonNegMonom_ofMonomial a
  · unfold LaurentPoly.evalNonNeg laurentPolyOfPolyFamily PolyFamily.eval
    dsimp only
    change NNRat.coeHom _ = _
    rw [map_sum, Finset.sum_image (fun a _ b _ h => by
      simpa [LaurentMonom.toNonNegMonomial_ofMonomial] using congrArg LaurentMonom.toNonNegMonomial h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hnn : ∀ i : Fin (F.numVars n), 0 ≤ (LaurentMonom.ofMonomial m).exp i :=
      LaurentMonom.isNonNegMonom_ofMonomial m
    split_ifs
    rw [LaurentMonom.toNonNegMonomial_ofMonomial, map_mul]
    congr 1
    · have hge := hmono n m
      change (((F.coeff n m).toNat : Nat) : ℚ) = ↑(F.coeff n m)
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hge]
    · change NNRat.coeHom (LaurentPoly.evalNonNegMonom x (LaurentMonom.ofMonomial m)) = _
      unfold LaurentPoly.evalNonNegMonom Monomial.eval
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [LaurentMonom.ofMonomial, nnratToRatVec]

/-- Bridge: any `MonotoneAlgCirc` computing `(D : ℚ) * F.eval n` (`0 < D`) on `NNRat^N`
has exact monomial support equal to `F.supp n`! -/
theorem monomialSupport_eq_of_scaled_nnrat_eval {F : PolyFamily} (hmono : F.IsMonotone) (n : Nat)
    (M : MonotoneAlgCirc (F.numVars n)) {D : Nat} (hD : 0 < D)
    (heval : ∀ x : Fin (F.numVars n) → NNRat,
      evalMonotone M (nnratToRatVec x) = (D : ℚ) * F.eval n (nnratToRatVec x)) :
    monomialSupport M = F.supp n := by
  let P_tgt : MonoFormalPoly (F.numVars n) :=
    ⟨F.supp n, fun m => D * (F.toMonoFormalPoly n).coeff m⟩
  obtain ⟨hF_v, hF_ev⟩ := F.toMonoFormalPoly_valid hmono n
  have hP_v : P_tgt.Valid := fun m => by
    simp only [P_tgt, Nat.mul_pos_iff_of_pos_left hD]
    exact hF_v m
  have hP_ev : ∀ a : Fin (F.numVars n) → Nat, P_tgt.eval a = D * (F.toMonoFormalPoly n).eval a := by
    intro a; unfold P_tgt MonoFormalPoly.eval; dsimp only
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Nat.cast_id, Nat.mul_assoc]
  have hM_v : M.formalPoly.Valid := fun m => mem_monomialSupport_iff_coeff_pos M m
  let Fm := monoFormalToMvPoly M.formalPoly - monoFormalToMvPoly P_tgt
  let d := max (M.formalPoly.supp.sup Monomial.degree) (P_tgt.supp.sup Monomial.degree)
  have hdeg : Fm.totalDegree ≤ d := by
    calc Fm.totalDegree = (monoFormalToMvPoly M.formalPoly + -(monoFormalToMvPoly P_tgt)).totalDegree := by
          dsimp [Fm]; rw [sub_eq_add_neg]
      _ ≤ max (monoFormalToMvPoly M.formalPoly).totalDegree (-(monoFormalToMvPoly P_tgt)).totalDegree :=
          MvPolynomial.totalDegree_add _ _
      _ ≤ d := by
          rw [← neg_one_smul ℚ (monoFormalToMvPoly P_tgt)]
          exact max_le (le_trans (monoFormalToMvPoly_totalDegree_le M.formalPoly) (le_max_left _ _))
            (le_trans (MvPolynomial.totalDegree_smul_le (-1 : ℚ) _)
              (le_trans (monoFormalToMvPoly_totalDegree_le P_tgt) (le_max_right _ _)))
  have hzero : ∀ a ∈ gridPoints (F.numVars n) (posRatGrid d), MvPolynomial.eval a Fm = 0 := by
    intro a ha
    have ha_nat : ∃ f : Fin (F.numVars n) → Nat, ∀ i, a i = (f i : ℚ) := by
      have hex : ∀ i, ∃ k : Nat, a i = ((k + 1 : Nat) : ℚ) := fun i => by
        obtain ⟨k, _, hk⟩ := mem_posRatGrid_iff.mp (mem_gridPoints.mp ha i); exact ⟨k, hk⟩
      choose k hk using hex
      exact ⟨fun i => k i + 1, hk⟩
    obtain ⟨f, hf⟩ := ha_nat
    let xNN : Fin (F.numVars n) → NNRat := fun i => (f i : NNRat)
    have hx_eq : nnratToRatVec xNN = fun i => (f i : ℚ) := funext fun i => NNRat.coe_natCast _
    have ha_eq : a = fun i => (f i : ℚ) := funext hf
    have h1 : evalMonotone M (fun i => (f i : ℚ)) = ((M.formalPoly.eval f : Nat) : ℚ) := by
      rw [evalMonotone_natCast_rat]
      exact congrArg Nat.cast (evalMonotone_eq_sum_support M f)
    have h2 : ((P_tgt.eval f : Nat) : ℚ) = (D : ℚ) * F.eval n (fun i => (f i : ℚ)) := by
      rw [hP_ev f, Nat.cast_mul]
      congr 1
      have hcastP : (((F.toMonoFormalPoly n).eval (S := Nat) f : Nat) : ℚ) =
          (((F.toMonoFormalPoly n).eval (S := Int) (fun i => (f i : Int)) : Int) : ℚ) := by
        unfold MonoFormalPoly.eval
        simp only [Nat.cast_sum, Nat.cast_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1; simp [Monomial.eval]
      have hcastF : ((F.eval n (R := Int) (fun i => (f i : Int)) : Int) : ℚ) =
          F.eval n (fun i => (f i : ℚ)) := by
        unfold PolyFamily.eval; push_cast; simp [Monomial.eval]
      have hfe : (((F.toMonoFormalPoly n).eval (S := Int) (fun i => (f i : Int)) : Int) : ℚ) =
          ((F.eval n (R := Int) (fun i => (f i : Int)) : Int) : ℚ) :=
        congrArg (Int.cast (R := ℚ)) (hF_ev (fun i => (f i : Int)))
      rw [hcastP, hfe, hcastF]
    have hEv := heval xNN
    rw [hx_eq] at hEv
    rw [map_sub, ha_eq, monoFormalToMvPoly_eval_nat, monoFormalToMvPoly_eval_nat, ← h1, hEv, h2, sub_self]
  have hFm0 : Fm = 0 := by
    by_contra hnz
    obtain ⟨a, ha, hne⟩ :=
      schwartz_zippel_nonzero_point_exists hnz hdeg (by rw [card_posRatGrid]; exact Nat.lt_succ_self d)
    exact hne (hzero a ha)
  have heq_mv : monoFormalToMvPoly M.formalPoly = monoFormalToMvPoly P_tgt := sub_eq_zero.mp hFm0
  exact (monoFormalPoly_eq_of_mvPoly_eq hM_v hP_v heq_mv).2

/-- Elementary binomial inequality `2^k ≤ n.choose k` for `2 * k ≤ n`. -/
theorem two_pow_le_choose_half {n k : Nat} (hk : 2 * k ≤ n) : 2 ^ k ≤ n.choose k := by
  have hfact : ∀ (j m : Nat), 2 ^ j * j.factorial * (m + j).factorial ≤ (m + 2 * j).factorial := by
    intro j; induction j with
    | zero => intro m; simp
    | succ j ih =>
        intro m
        have hprev := ih m
        have h1 : m + 2 * (j + 1) = (m + 2 * j + 1) + 1 := by omega
        have h2 : m + (j + 1) = (m + j) + 1 := by omega
        rw [pow_succ', Nat.factorial_succ j, h2, Nat.factorial_succ (m + j),
          h1, Nat.factorial_succ (m + 2 * j + 1), Nat.factorial_succ (m + 2 * j)]
        have hf : (2 * (j + 1)) * (m + j + 1) ≤ (m + 2 * j + 2) * (m + 2 * j + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        calc 2 * 2 ^ j * ((j + 1) * j.factorial) * ((m + j + 1) * (m + j).factorial)
            = ((2 * (j + 1)) * (m + j + 1)) * (2 ^ j * j.factorial * (m + j).factorial) := by ring
          _ ≤ ((m + 2 * j + 2) * (m + 2 * j + 1)) * (m + 2 * j).factorial := Nat.mul_le_mul hf hprev
          _ = (m + 2 * j + 1 + 1) * ((m + 2 * j + 1) * (m + 2 * j).factorial) := by ring
  let m := n - 2 * k
  have hm_eq : m + 2 * k = n := by omega
  have hmk_eq : m + k = n - k := by omega
  have hmain := hfact k m; rw [hm_eq, hmk_eq] at hmain
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  have hpos : 0 < k.factorial * (n - k).factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 ^ k * (k.factorial * (n - k).factorial) = 2 ^ k * k.factorial * (n - k).factorial := by ring
    _ ≤ n.factorial := hmain
    _ = n.choose k * (k.factorial * (n - k).factorial) := by rw [← hch]; ring

/-- Symmetry & monotonicity of `k! * (n - k)!` on balanced intervals. -/
theorem factorial_prod_symm_le {n a k : Nat} (ha_lo : a ≤ k) (ha_hi : k ≤ n - a) :
    k.factorial * (n - k).factorial ≤ a.factorial * (n - a).factorial := by
  have hmono : ∀ (d a n : Nat), 2 * (a + d) ≤ n →
      (a + d).factorial * (n - (a + d)).factorial ≤ a.factorial * (n - a).factorial := by
    intro d; induction d with
    | zero => intro _ _ _; simp
    | succ d ih =>
        intro a n h2
        have hstep : (a + d + 1).factorial * (n - (a + d + 1)).factorial ≤
            (a + d).factorial * (n - (a + d)).factorial := by
          have hsub : n - (a + d) = (n - (a + d + 1)) + 1 := by omega
          rw [Nat.factorial_succ (a + d), hsub, Nat.factorial_succ (n - (a + d + 1))]
          have hle : a + d + 1 ≤ n - (a + d + 1) + 1 := by omega
          calc ((a + d + 1) * (a + d).factorial) * (n - (a + d + 1)).factorial
              = (a + d + 1) * ((a + d).factorial * (n - (a + d + 1)).factorial) := by ring
            _ ≤ (n - (a + d + 1) + 1) * ((a + d).factorial * (n - (a + d + 1)).factorial) :=
                Nat.mul_le_mul_right _ hle
            _ = (a + d).factorial * ((n - (a + d + 1) + 1) * (n - (a + d + 1)).factorial) := by ring
        exact Nat.le_trans hstep (ih a n (by omega))
  by_cases hhalf : 2 * k ≤ n
  · rw [show k = a + (k - a) by omega]; exact hmono (k - a) a n (by omega)
  · let k' := n - k
    have hbound := hmono (k' - a) a n (by omega)
    rw [show a + (k' - a) = n - k by omega, show n - (n - k) = k by omega, mul_comm] at hbound
    exact hbound

/-- **Permanent `(+, ·, x_i⁻¹)` Lower Bound (`perm_recip_mono_exp_lower_bound`):**
Every well-formed `(+, ·, x_i⁻¹)` circuit `Φ` of size `s` computing `permFamily` (`n ≥ 2`) on
`ℚ_{>0}^{n^2}` satisfies `2^((n+2)/3) ≤ 510 * n^3 * s^2`. -/
theorem perm_recip_mono_exp_lower_bound {n : Nat} (hn : 2 ≤ n) (Φ : RecipMonoAlgCirc (n * n))
    (hWF : Φ.WellFormed)
    (heval : ∀ x : Fin (n * n) → NNRat, (∀ i, 0 < (x i : ℚ)) →
      ((evalRecipCirc Φ x (nnratInvVec x) : NNRat) : ℚ) = permFamily.eval n (nnratToRatVec x)) :
    2 ^ ((n + 2) / 3) ≤ 510 * n ^ 3 * Φ.size ^ 2 := by
  let P := laurentPolyOfPolyFamily permFamily permFamily_isMonotone n
  have ⟨hP_nl, hP_ev⟩ := laurentPolyOfPolyFamily_spec permFamily_isMonotone n
  have h1 : ∀ x : Fin (n * n) → NNRat, (∀ i, 0 < (x i : ℚ)) →
      ((evalRecipCirc Φ x (nnratInvVec x) : NNRat) : ℚ) = (P.evalNonNeg x : ℚ) := fun x hx =>
    (heval x hx).trans (hP_ev x).symm
  obtain ⟨_, _, M, D_out, hM_WF, _, hM_N, hD, hM_ev⟩ := recip_arith_theorem1 Φ hWF P hP_nl h1
  have hM_nn : M.size ≤ 255 * (n * n) * Φ.size ^ 2 := hM_N (Nat.mul_pos (by omega) (by omega))
  have hM_perm : ∀ x : Fin (n * n) → NNRat,
      evalMonotone M (nnratToRatVec x) = (D_out : ℚ) * permFamily.eval n (nnratToRatVec x) :=
    fun x => (hM_ev x).trans (congrArg ((D_out : ℚ) * ·) (hP_ev x))
  have hsupp : monomialSupport M = permSupport n :=
    monomialSupport_eq_of_scaled_nnrat_eval permFamily_isMonotone n M hD hM_perm
  have hhomog : homogSlice (monomialSupport M) n = permSupport n := by
    rw [hsupp]
    exact homogSlice_eq_self_of_homog fun m hm => by
      obtain ⟨σ, rfl⟩ := mem_permSupport.mp hm; exact permMonomial_degree σ
  let lo := (n + 2) / 3; let hi := (2 * n) / 3
  have hcap : ∀ R : Finset (Monomial (n * n)) × Finset (Monomial (n * n)),
      IsBalancedRect n R → minkowskiSum R.1 R.2 ⊆ permSupport n →
        1 * (minkowskiSum R.1 R.2).card ≤ lo.factorial * hi.factorial := by
    rintro ⟨A, B⟩ ⟨hA_ne, hB_ne, k, hk_lo, hk_hi, hA_deg, _⟩ hsub
    rw [Nat.one_mul, show hi = n - lo by omega]
    exact Nat.le_trans (perm_rect_card_le hA_ne hB_ne hA_deg hsub) (factorial_prod_symm_le hk_lo (by omega))
  have hmaster := monotone_size_lower_bound_of_rect_cap M hM_WF hn (permSupport n) hhomog
    1 (lo.factorial * hi.factorial) hcap
  rw [Nat.one_mul, card_permSupport, show hi = n - lo by omega] at hmaster
  have hpos : 0 < lo.factorial * (n - lo).factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hch_le : n.choose lo ≤ 2 * M.size * n := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc n.choose lo * (lo.factorial * (n - lo).factorial) = n.factorial :=
          by rw [← Nat.choose_mul_factorial_mul_factorial (by omega : lo ≤ n)]; ring
      _ ≤ (2 * M.size * n) * (lo.factorial * (n - lo).factorial) := hmaster
  have htwo : 2 ^ lo ≤ 2 * M.size * n := le_trans (two_pow_le_choose_half (by omega)) hch_le
  calc 2 ^ ((n + 2) / 3) ≤ 2 * M.size * n := htwo
    _ ≤ 2 * (255 * (n * n) * Φ.size ^ 2) * n := by
        exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hM_nn)
    _ = 510 * n ^ 3 * Φ.size ^ 2 := by ring

/-- Arithmetic helper `2^(n/3) * 7^n ≤ 9^n` for `arborescenceFamily` lower bound. -/
theorem two_pow_div3_mul_seven_le_nine (n : Nat) : 2 ^ (n / 3) * 7 ^ n ≤ 9 ^ n := by
  have h3 : ∀ q : Nat, 2 ^ q * 7 ^ (3 * q) ≤ 9 ^ (3 * q) := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
        rw [show 3 * (q + 1) = 3 + 3 * q by omega, pow_succ', pow_add]
        calc (2 * 2 ^ q) * (7 ^ 3 * 7 ^ (3 * q)) = (2 * 7 ^ 3) * (2 ^ q * 7 ^ (3 * q)) := by ring
          _ ≤ 9 ^ 3 * 9 ^ (3 * q) := Nat.mul_le_mul (by decide : 2 * 7 ^ 3 ≤ 9 ^ 3) ih
          _ = 9 ^ (3 + 3 * q) := (pow_add 9 3 (3 * q)).symm
  let q := n / 3; let r := n % 3
  have hn : n = 3 * q + r := (Nat.div_add_mod n 3).symm
  calc 2 ^ (n / 3) * 7 ^ n = (2 ^ q * 7 ^ (3 * q)) * 7 ^ r := by
        conv_lhs => rhs; rw [hn, pow_add]
        ring
    _ ≤ 9 ^ (3 * q) * 9 ^ r := Nat.mul_le_mul (h3 q) (Nat.pow_le_pow_left (by omega) _)
    _ = 9 ^ n := by rw [← pow_add, ← hn]

/-- **Arborescence `(+, ·, x_i⁻¹)` Lower Bound (`arborescence_recip_mono_exp_lower_bound`):**
Every well-formed `(+, ·, x_i⁻¹)` circuit `Φ` of size `s` computing `arborescenceFamily` (`n ≥ 2`) on
`ℚ_{>0}^{n(n+1)}` satisfies `2^(n/3) ≤ 1020 * n^4 * s^2`, exponentially separating `(+, ·, x_i⁻¹)`
from general `(+, -, ·)` circuits (`arborescenceGenCirc` of size `≤ 8 * (n + 1)^4`). -/
theorem arborescence_recip_mono_exp_lower_bound {n : Nat} (hn : 2 ≤ n)
    (Φ : RecipMonoAlgCirc (n * (n + 1))) (hWF : Φ.WellFormed)
    (heval : ∀ x : Fin (n * (n + 1)) → NNRat, (∀ i, 0 < (x i : ℚ)) →
      ((evalRecipCirc Φ x (nnratInvVec x) : NNRat) : ℚ) = arborescenceFamily.eval n (nnratToRatVec x)) :
    2 ^ (n / 3) ≤ 1020 * n ^ 4 * Φ.size ^ 2 := by
  let P := laurentPolyOfPolyFamily arborescenceFamily arborescenceFamily_isMonotone n
  have ⟨hP_nl, hP_ev⟩ := laurentPolyOfPolyFamily_spec arborescenceFamily_isMonotone n
  have h1 : ∀ x : Fin (n * (n + 1)) → NNRat, (∀ i, 0 < (x i : ℚ)) →
      ((evalRecipCirc Φ x (nnratInvVec x) : NNRat) : ℚ) = (P.evalNonNeg x : ℚ) := fun x hx =>
    (heval x hx).trans (hP_ev x).symm
  obtain ⟨_, _, M, D_out, hM_WF, _, hM_N, hD, hM_ev⟩ := recip_arith_theorem1 Φ hWF P hP_nl h1
  have hM_nn : M.size ≤ 255 * (n * (n + 1)) * Φ.size ^ 2 := hM_N (Nat.mul_pos (by omega) (by omega))
  have hM_arb : ∀ x : Fin (n * (n + 1)) → NNRat,
      evalMonotone M (nnratToRatVec x) = (D_out : ℚ) * arborescenceFamily.eval n (nnratToRatVec x) :=
    fun x => (hM_ev x).trans (congrArg ((D_out : ℚ) * ·) (hP_ev x))
  have hsupp : monomialSupport M = arborescenceSupport n :=
    monomialSupport_eq_of_scaled_nnrat_eval arborescenceFamily_isMonotone n M hD hM_arb
  have hhomog : homogSlice (monomialSupport M) n = arborescenceSupport n := by
    rw [hsupp]
    exact homogSlice_eq_self_of_homog fun m hm => by
      obtain ⟨f, _, rfl⟩ := mem_arborescenceSupport.mp hm; exact arbMonomial_degree f
  let lo := (n + 2) / 3; let hi := (2 * n) / 3
  have hcap : ∀ R : Finset (Monomial (n * (n + 1))) × Finset (Monomial (n * (n + 1))),
      IsBalancedRect n R → minkowskiSum R.1 R.2 ⊆ arborescenceSupport n →
        n ^ n * (minkowskiSum R.1 R.2).card ≤ (n ^ 2 - lo * hi) ^ n := by
    rintro ⟨A, B⟩ ⟨hA_ne, hB_ne, k, hk_lo, hk_hi, hA_deg, _⟩ hsub
    have hrect := arb_rect_card_bound (by omega : 1 ≤ k) (by omega : k < n) hA_ne hB_ne hA_deg hsub
    have hprod_ge : lo * hi ≤ k * (n - k) := by
      let A := k - lo; let B := hi - k
      have h1 : k = lo + A := by omega
      have h2 : n - k = lo + B := by omega
      have h3 : hi = lo + A + B := by omega
      have halg : (lo + A) * (lo + B) = lo * (lo + A + B) + A * B := by ring
      calc k * (n - k) = (lo + A) * (lo + B) := by rw [← h1, ← h2]
        _ = lo * hi + A * B := by rw [halg, ← h3]
        _ ≥ lo * hi := Nat.le_add_right _ _
    exact Nat.le_trans hrect (Nat.pow_le_pow_left (Nat.sub_le_sub_left hprod_ge _) n)
  have hmaster := monotone_size_lower_bound_of_rect_cap M hM_WF hn (arborescenceSupport n) hhomog
    (n ^ n) ((n ^ 2 - lo * hi) ^ n) hcap
  rw [card_arborescenceSupport (by omega : 1 ≤ n)] at hmaster
  have h29 : 2 * n ^ 2 ≤ 9 * lo * hi := by
    let q := n / 3; let r := n % 3
    have hdiv : n = 3 * q + r := (Nat.div_add_mod n 3).symm
    rcases (by have := Nat.mod_lt n (by omega : 0 < 3); omega : r = 0 ∨ r = 1 ∨ r = 2) with hr | hr | hr
    · have : n = 3 * q := by omega
      rw [show lo = q by dsimp [lo]; omega, show hi = 2 * q by dsimp [hi]; omega, this]
      have : 9 * q * (2 * q) = 2 * (3 * q) ^ 2 := by ring
      omega
    · have hq : 1 ≤ q := by omega
      have : n = 3 * q + 1 := by omega
      rw [show lo = q + 1 by dsimp [lo]; omega, show hi = 2 * q by dsimp [hi]; omega, this]
      have : 9 * (q + 1) * (2 * q) + 2 = 2 * (3 * q + 1) ^ 2 + 6 * q := by ring
      omega
    · have : n = 3 * q + 2 := by omega
      rw [show lo = q + 1 by dsimp [lo]; omega, show hi = 2 * q + 1 by dsimp [hi]; omega, this]
      have : 9 * (q + 1) * (2 * q + 1) = 2 * (3 * q + 2) ^ 2 + (3 * q + 1) := by ring
      omega
  have hlohi : lo * hi ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul (by omega : lo ≤ n) (by omega : hi ≤ n)
  have h9sub : 9 * (n ^ 2 - lo * hi) ≤ 7 * n ^ 2 := by
    have hadd := Nat.sub_add_cancel hlohi
    have hmul : 9 * (n ^ 2 - lo * hi) + 9 * (lo * hi) = 7 * n ^ 2 + 2 * n ^ 2 := by
      calc 9 * (n ^ 2 - lo * hi) + 9 * (lo * hi) = 9 * ((n ^ 2 - lo * hi) + lo * hi) := by ring
        _ = 9 * n ^ 2 := by rw [hadd]
        _ = 7 * n ^ 2 + 2 * n ^ 2 := by ring
    have : 9 * (lo * hi) = 9 * lo * hi := by ring
    omega
  have hpow97 : 9 ^ n * (n ^ 2 - lo * hi) ^ n ≤ 7 ^ n * n ^ (2 * n) := by
    calc 9 ^ n * (n ^ 2 - lo * hi) ^ n = (9 * (n ^ 2 - lo * hi)) ^ n := (mul_pow 9 _ n).symm
      _ ≤ (7 * n ^ 2) ^ n := Nat.pow_le_pow_left h9sub n
      _ = 7 ^ n * (n ^ 2) ^ n := mul_pow 7 _ n
      _ = 7 ^ n * n ^ (2 * n) := by rw [← pow_mul]
  have hM_bound : 2 ^ (n / 3) ≤ 2 * n ^ 2 * M.size := by
    have hdenom : 0 < 7 ^ n * n ^ (2 * n - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    refine Nat.le_of_mul_le_mul_right ?_ hdenom
    calc 2 ^ (n / 3) * (7 ^ n * n ^ (2 * n - 1)) = (2 ^ (n / 3) * 7 ^ n) * n ^ (2 * n - 1) := by ring
      _ ≤ 9 ^ n * n ^ (2 * n - 1) := Nat.mul_le_mul_right _ (two_pow_div3_mul_seven_le_nine n)
      _ ≤ 9 ^ n * (n ^ n * (n + 1) ^ (n - 1)) := Nat.mul_le_mul_left _ (by
          rw [show 2 * n - 1 = n + (n - 1) by omega, pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ ≤ 9 ^ n * ((2 * M.size * n) * (n ^ 2 - lo * hi) ^ n) := Nat.mul_le_mul_left _ hmaster
      _ = (2 * M.size * n) * (9 ^ n * (n ^ 2 - lo * hi) ^ n) := by ring
      _ ≤ (2 * M.size * n) * (7 ^ n * n ^ (2 * n)) := Nat.mul_le_mul_left _ hpow97
      _ = (2 * n ^ 2 * M.size) * (7 ^ n * n ^ (2 * n - 1)) := by
          conv_lhs => rw [show 2 * n = 1 + (2 * n - 1) by omega, pow_add, pow_one]
          ring
  have hn1 : n + 1 ≤ 2 * n := by omega
  calc 2 ^ (n / 3) ≤ 2 * n ^ 2 * M.size := hM_bound
    _ ≤ 2 * n ^ 2 * (255 * (n * (n + 1)) * Φ.size ^ 2) := Nat.mul_le_mul_left _ hM_nn
    _ ≤ 2 * n ^ 2 * (255 * (n * (2 * n)) * Φ.size ^ 2) := by
        gcongr
    _ = 1020 * n ^ 4 * Φ.size ^ 2 := by ring

/-- Monotone reciprocal polynomial complexity class `InRecipMVP`: `p`-bounded `(+, ·, x_i⁻¹)`
circuits over `ℚ_{>0}^N`. -/
def InRecipMVP (F : PolyFamily) : Prop :=
  IsPolyBounded F.numVars ∧ IsPolyBounded F.degree ∧
    ∃ C : (n : Nat) → RecipMonoAlgCirc (F.numVars n),
      (∀ n, (C n).WellFormed) ∧ IsPolyBounded (fun n => (C n).size) ∧
      ∀ (n : Nat) (x : Fin (F.numVars n) → NNRat), (∀ i, 0 < (x i : ℚ)) →
        ((evalRecipCirc (C n) x (nnratInvVec x) : NNRat) : ℚ) = F.eval n (nnratToRatVec x)

/-- Arithmetic helper: `∃ m, A * (m + 1)^D < 2^m`. -/
theorem exists_two_pow_gt_poly (A D : Nat) : ∃ m : Nat, 2 ≤ m ∧ A * (m + 1) ^ D < 2 ^ m := by
  let K := A + D + 1; let k := 2 * K + 4
  have hpow : ∀ t : Nat, (t + 1) * (2 * t + 5) < 16 * 4 ^ t := fun t => by
    induction t with
    | zero => omega
    | succ t ih =>
        have hlt : t < 4 ^ t := Nat.lt_pow_self (by omega : 1 < 4)
        have h4 : 16 * 4 ^ (t + 1) = 4 * (16 * 4 ^ t) := by ring
        have hmul : (t + 1 + 1) * (2 * (t + 1) + 5) = (t + 1) * (2 * t + 5) + 4 * t + 9 := by ring
        omega
  have hk_pow : 2 ^ k = 16 * 4 ^ K := by
    dsimp [k]; rw [pow_add, show (2 : Nat) ^ 4 = 16 by decide, mul_comm, pow_mul, show (2 : Nat) ^ 2 = 4 by decide]
  have hk_lt : K * (k + 1) < 2 ^ k := by
    have hp := hpow K
    have hk_eq : k + 1 = 2 * K + 5 := by dsimp [k]
    have hle : K * (2 * K + 5) ≤ (K + 1) * (2 * K + 5) := Nat.mul_le_mul_right _ (by omega)
    rw [hk_eq]; linarith [hp, hle, hk_pow]
  let m := 2 ^ k - 1
  have hm1 : m + 1 = 2 ^ k := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have hm2 : 2 ≤ m := by
    have h4 : 4 ≤ 2 ^ k := by calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  refine ⟨m, hm2, ?_⟩
  rw [hm1, ← pow_mul]
  have hA : A ≤ 2 ^ k := by have : K ≤ K * (k + 1) := Nat.le_mul_of_pos_right K (by omega); omega
  calc A * 2 ^ (k * D) ≤ 2 ^ k * 2 ^ (k * D) := Nat.mul_le_mul_right _ hA
    _ = 2 ^ (k + k * D) := (pow_add 2 k (k * D)).symm
    _ < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by
        have hDK : D + 1 ≤ K := by omega
        have hlin : k + k * D + 1 ≤ K * (k + 1) := by
          calc k + k * D + 1 = (D + 1) * k + 1 := by ring
            _ ≤ K * k + K := Nat.add_le_add (Nat.mul_le_mul_right k hDK) (by omega)
            _ = K * (k + 1) := by ring
        omega)

/-- `permFamily ∉ InRecipMVP`: even reciprocal inputs cannot compute the Permanent polynomially. -/
theorem permFamily_not_inRecipMVP : ¬ InRecipMVP permFamily := by
  rintro ⟨_, _, C, hWF, ⟨c, k, hsz⟩, hev⟩
  let A := 510 * 3 ^ 3 * c ^ 2 * 4 ^ (2 * k) + 1
  let D := 3 + 2 * k
  obtain ⟨m, hm2, hm_lt⟩ := exists_two_pow_gt_poly A D
  let n := 3 * (m + 1)
  have hlb := perm_recip_mono_exp_lower_bound (by omega : 2 ≤ n) (C n) (hWF n) (hev n)
  have h2m : 2 ^ m ≤ 2 ^ ((n + 2) / 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp [n]; omega)
  have hsz_le := hsz n
  have hn1 : n + 1 ≤ 4 * (m + 1) := by dsimp [n]; omega
  have hprod : 510 * n ^ 3 * (C n).size ^ 2 ≤ A * (m + 1) ^ D := by
    have hpowD : (m + 1) ^ D = (m + 1) ^ 3 * ((m + 1) ^ k) ^ 2 := by
      dsimp [D]; rw [pow_add, ← pow_mul, mul_comm k 2]
    calc 510 * n ^ 3 * (C n).size ^ 2
        ≤ 510 * (3 * (m + 1)) ^ 3 * (c * (n + 1) ^ k) ^ 2 := by gcongr
      _ ≤ 510 * (3 * (m + 1)) ^ 3 * (c * (4 * (m + 1)) ^ k) ^ 2 := by gcongr
      _ = 510 * 3 ^ 3 * c ^ 2 * (m + 1) ^ 3 * ((4 * (m + 1)) ^ k) ^ 2 := by ring
      _ = 510 * 3 ^ 3 * c ^ 2 * (m + 1) ^ 3 * (((4 ^ k) ^ 2) * ((m + 1) ^ k) ^ 2) := by
          rw [mul_pow, mul_pow]
      _ = 510 * 3 ^ 3 * c ^ 2 * (m + 1) ^ 3 * (4 ^ (2 * k) * ((m + 1) ^ k) ^ 2) := by
          rw [← pow_mul 4 k 2, Nat.mul_comm k 2]
      _ = (510 * 3 ^ 3 * c ^ 2 * 4 ^ (2 * k)) * (m + 1) ^ D := by rw [hpowD]; ring
      _ ≤ A * (m + 1) ^ D := Nat.mul_le_mul_right _ (by dsimp [A]; omega)
  have hcontra : 2 ^ m < 2 ^ m := calc
    2 ^ m ≤ 2 ^ ((n + 2) / 3) := h2m
    _ ≤ 510 * n ^ 3 * (C n).size ^ 2 := hlb
    _ ≤ A * (m + 1) ^ D := hprod
    _ < 2 ^ m := hm_lt
  exact Nat.lt_irrefl _ hcontra

/-- `arborescenceFamily ∉ InRecipMVP`: even reciprocal inputs cannot compute directed spanning
trees polynomially, separating `InRecipMVP ⊊ InVP` unconditionally (`arborescenceFamily ∈ VP`). -/
theorem arborescenceFamily_not_inRecipMVP : ¬ InRecipMVP arborescenceFamily := by
  rintro ⟨_, _, C, hWF, ⟨c, k, hsz⟩, hev⟩
  let A := 1020 * 3 ^ 4 * c ^ 2 * 4 ^ (2 * k) + 1
  let D := 4 + 2 * k
  obtain ⟨m, hm2, hm_lt⟩ := exists_two_pow_gt_poly A D
  let n := 3 * (m + 1)
  have hlb := arborescence_recip_mono_exp_lower_bound (by omega : 2 ≤ n) (C n) (hWF n) (hev n)
  have h2m : 2 ^ m ≤ 2 ^ (n / 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp [n]; omega)
  have hsz_le := hsz n
  have hn1 : n + 1 ≤ 4 * (m + 1) := by dsimp [n]; omega
  have hprod : 1020 * n ^ 4 * (C n).size ^ 2 ≤ A * (m + 1) ^ D := by
    have hpowD : (m + 1) ^ D = (m + 1) ^ 4 * ((m + 1) ^ k) ^ 2 := by
      dsimp [D]; rw [pow_add, ← pow_mul, mul_comm k 2]
    calc 1020 * n ^ 4 * (C n).size ^ 2
        ≤ 1020 * (3 * (m + 1)) ^ 4 * (c * (n + 1) ^ k) ^ 2 := by gcongr
      _ ≤ 1020 * (3 * (m + 1)) ^ 4 * (c * (4 * (m + 1)) ^ k) ^ 2 := by gcongr
      _ = 1020 * 3 ^ 4 * c ^ 2 * (m + 1) ^ 4 * ((4 * (m + 1)) ^ k) ^ 2 := by ring
      _ = 1020 * 3 ^ 4 * c ^ 2 * (m + 1) ^ 4 * (((4 ^ k) ^ 2) * ((m + 1) ^ k) ^ 2) := by
          rw [mul_pow, mul_pow]
      _ = 1020 * 3 ^ 4 * c ^ 2 * (m + 1) ^ 4 * (4 ^ (2 * k) * ((m + 1) ^ k) ^ 2) := by
          rw [← pow_mul 4 k 2, Nat.mul_comm k 2]
      _ = (1020 * 3 ^ 4 * c ^ 2 * 4 ^ (2 * k)) * (m + 1) ^ D := by rw [hpowD]; ring
      _ ≤ A * (m + 1) ^ D := Nat.mul_le_mul_right _ (by dsimp [A]; omega)
  have hcontra : 2 ^ m < 2 ^ m := calc
    2 ^ m ≤ 2 ^ (n / 3) := h2m
    _ ≤ 1020 * n ^ 4 * (C n).size ^ 2 := hlb
    _ ≤ A * (m + 1) ^ D := hprod
    _ < 2 ^ m := hm_lt
  exact Nat.lt_irrefl _ hcontra

/-- Combined arithmetic reciprocal-elimination & exponential separation theorem (`TR20-178 §1, §2.2, §5`). -/
theorem recip_arith_synthesis :
    (∀ {N : Nat} (Φ : RecipMonoAlgCirc N), Φ.WellFormed →
      ∀ (P : LaurentPoly NNRat N), P.IsNonLaurent →
      (∀ x : Fin N → NNRat, (∀ i, 0 < (x i : ℚ)) →
        ((evalRecipCirc Φ x (nnratInvVec x) : NNRat) : ℚ) = (P.evalNonNeg x : ℚ)) →
      ∃ Ψ : PlusMulCirc NNRat N, Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size ∧
        Ψ.formalPoly = P) ∧
    (∀ {N : Nat} (C : PlusMulCirc NNRat N), C.WellFormed → IsMultilinear C.formalPoly →
      ∃ Ψ : PlusMulCirc NNRat N, Ψ.WellFormed ∧
        Ψ.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3 + 12 * C.size + 12 * N ∧
        Ψ.formalPoly = complementPoly C.formalPoly) ∧
    (∀ {N : Nat} (C : DivMonoAlgCirc N), C.WellFormed → C.PosConsts →
      (divToHarmCirc C).WellFormed ∧ (divToHarmCirc C).size ≤ 2 * C.size ∧
        ∀ x : Fin N → ℚ, (∀ i, 0 < x i) → evalHarmCirc (divToHarmCirc C) x = evalDivCirc C x) ∧
    (¬ InRecipMVP permFamily ∧ InMVNP permFamily) ∧
    (¬ InRecipMVP arborescenceFamily ∧ InVP arborescenceFamily) := by
  refine ⟨fun Φ hWF P hP hev => ?_, fun C hWF hml => ?_,
    fun C hWF hPos => prop1_divCirc_to_harmCirc C hWF hPos,
    ⟨permFamily_not_inRecipMVP, permFamily_inMVNP⟩,
    ⟨arborescenceFamily_not_inRecipMVP, arborescenceFamily_inVP⟩⟩
  · obtain ⟨_, ⟨Ψ, h1, h2, _, _, h6⟩, _⟩ := recip_arith_theorem1 Φ hWF P hP hev
    exact ⟨Ψ, h1, h2, h6⟩
  · obtain ⟨Ψ, h1, h2, h3, _⟩ := recip_arith_corollary1_coP C hWF hml
    exact ⟨Ψ, h1, h2, h3⟩

end PNP.MonotoneArithReciprocalTheorem
