/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KSSRegularFormulaSuperpolyLB
import PNP.ShiftedPartialDerivativesAtlas
import PNP.UnrestrictedHomogDepth4Atlas
import PNP.HomogeneousFormulaComplexityAtlas

/-!
# Atlas: Regular Arithmetic Formulas (Kayal–Saha–Saptharishi)

This atlas collects the regular-formula development built on Neeraj Kayal, Chandan Saha and
Ramprasad Saptharishi, *A super-polynomial lower bound for regular arithmetic formulas*
(*STOC 2014*, pp. 146–153, `doi:10.1145/2591796.2591847`), adds a matching divide-and-conquer
upper bound, and relates the results to the depth-4 and homogeneous-formula atlases of the
library.

1. **A matching upper bound (Section 1).** For `d = 2^K`, the recursive splitting
   `IMM[off, off + 2^{k+1}) = IMM[off, off + 2^k) · IMM[off + 2^k, off + 2^{k+1})`, with each
   matrix entry expanded as a sum of `n` binary products, is a regular formula
   (`immFormula`, profile `immProfile n K` with sum fan-in `n` and product fan-in `2` in every
   block). It computes `IMM_{n,2^K}` (`immFormula_eval`) and has exactly `(2n)^K` leaves
   (`imm_regular_formula_ub`). Together with `kss_regular_imm_lb`, the minimum size of a regular
   formula for `IMM_{n,2^K}` lies between `n^{(K - log₂ 24)/96}` and `(2n)^K`, so it is
   `n^{Θ(log d)}` for `n ≥ 2^104` (`imm_regular_size_two_sided`).
2. **Regular formulas versus `VP` (Section 2).** `IMM_{n,n}` has a layered algebraic branching
   program of size `n³` (`imm_in_vp_abp`), yet every regular formula for it has at least `n^c`
   leaves once `n ≥ max(2^104, 24 · 2^{96c})` (`regular_formulas_vs_vp`).
3. **Suites and grand atlas (Section 3).** `kss_structural_suite` (exact semantics, degree, size,
   restriction closure, and the cut into `ΣΠΣΠ`), `kss_lower_bound_suite` (shifted-PD upper
   bound and the super-polynomial lower bounds), `kss_upper_bound_suite`, and
   `published_regular_formula_context`. The last restates the master theorems of
   `PNP.ShiftedPartialDerivativesAtlas`, `PNP.UnrestrictedHomogDepth4Atlas` and
   `PNP.HomogeneousFormulaComplexityAtlas` through `type_of%`. They are combined in
   `regular_arithmetic_formulas_kss_grand_atlas`.

## How the pieces relate

The bottom-degree-bounded depth-4 lower bounds of `PNP.ShiftedPartialDerivativesAtlas` and
`PNP.FLMSShiftedPDIMMLowerBound` apply to a single `ΣΠ^{[a]}ΣΠ^{[t]}` circuit. A regular
formula yields such a circuit at **every** block boundary (`exists_cut_depth4`). The lower bound
of `PNP.KSSRegularFormulaSuperpolyLB` uses all of these cuts at once through a telescoping
identity, which turns `n^{Ω(d/t)}` per cut into `n^{Ω(log d)}` overall. The unrestricted
homogeneous depth-4 bounds of `PNP.UnrestrictedHomogDepth4Atlas` (Kumar–Saraf) need no bottom
degree bound but are for depth four only. The homogeneous-formula atlas covers general
homogeneous formulas, for which no super-polynomial lower bound is known.

## Scope

The lower bound is proved for `IMM_{n,d}` (in `VP`) rather than for the KSS Nisan–Wigderson
design polynomial (in `VNP`); see `PNP.KSSRegularFormulaSuperpolyLB` for details. The upper bound
of Section 1 is stated for `d` a power of two.
-/

namespace PNP.RegularArithmeticFormulasKSSAtlas

open scoped BigOperators
open PNP.ShiftedPartialDerivativesCore
open PNP.KSSRegularArithmeticFormulaCore
open PNP.KSSRegularArithmeticFormulaCore.AFormula
open PNP.KSSFormulaToDepth4ReductionCore
open PNP.KSSRegularFormulaSuperpolyLB
open PNP.IteratedMatrixMultCore

/-! ## Section 1: A divide-and-conquer regular formula for `IMM_{n, 2^K}` -/

/-- The generic matrix of layer `q`, extended by the identity matrix for `q ≥ d`. -/
noncomputable def layerMat (F : Type) [CommSemiring F] (n d q : Nat) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (d * (n * n))) F) :=
  if h : q < d then genMat F n d ⟨q, h⟩ else 1

/-- The ordered product of the layer matrices `off, off + 1, …, off + len - 1`. -/
noncomputable def segProd (F : Type) [CommSemiring F] (n d off len : Nat) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (d * (n * n))) F) :=
  ((List.range len).map fun q => layerMat F n d (off + q)).prod

/-- Segment products split at any point: `segProd off (a + b) = segProd off a · segProd (off + a) b`.
-/
theorem segProd_add (F : Type) [CommSemiring F] (n d off a b : Nat) :
    segProd F n d off (a + b) = segProd F n d off a * segProd F n d (off + a) b := by
  unfold segProd
  rw [List.range_add, List.map_append, List.prod_append, List.map_map]
  congr 3
  funext q
  simp [add_assoc]

/-- A segment of length `1` is a single layer matrix. -/
theorem segProd_one (F : Type) [CommSemiring F] (n d off : Nat) :
    segProd F n d off 1 = layerMat F n d off := by
  simp [segProd]

/-- `IMM_{n,d}` is the `(0, 0)` entry of the full segment product. -/
theorem immPoly_eq_segProd (F : Type) [CommSemiring F] (n d : Nat) [NeZero n] :
    immPoly F n d = segProd F n d 0 d 0 0 := by
  have hl : List.ofFn (genMat F n d) = (List.range d).map fun q => layerMat F n d (0 + q) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < d := by simpa using h1
    simp [layerMat, hi]
  unfold immPoly segProd
  rw [hl]

/-- The leaf for entry `(i, j)` of layer `q`: the variable `x^{(q)}_{i,j}` for `q < d`, and the
constant identity-matrix entry otherwise. -/
noncomputable def leafFormula (F : Type) [CommSemiring F] (n d q : Nat) (i j : Fin n) :
    AFormula F (d * (n * n)) :=
  if h : q < d then .var (immVar ⟨q, h⟩ i j) else .const (if i = j then 1 else 0)

/-- `leafFormula` is a leaf. -/
theorem leafFormula_isLeaf (F : Type) [CommSemiring F] (n d q : Nat) (i j : Fin n) :
    (leafFormula F n d q i j).IsLeaf := by
  unfold leafFormula
  split_ifs <;> trivial

/-- `leafFormula` computes entry `(i, j)` of `layerMat q`. -/
theorem leafFormula_eval (F : Type) [CommSemiring F] (n d q : Nat) (i j : Fin n) :
    (leafFormula F n d q i j).eval = layerMat F n d q i j := by
  unfold leafFormula layerMat
  by_cases hq : q < d
  · simp [hq, genMat]
  · by_cases hij : i = j <;> simp [hq, hij, Matrix.one_apply]

/-- The divide-and-conquer formula for entry `(i, j)` of `segProd off (2^k)`. -/
noncomputable def immFormula (F : Type) [CommSemiring F] (n d : Nat) :
    Nat → Nat → Fin n → Fin n → AFormula F (d * (n * n))
  | 0, off, i, j => .sum 1 (fun _ => 1) fun _ => leafFormula F n d off i j
  | k + 1, off, i, j => .sum n (fun _ => 1) fun l =>
      .prod 2 ![immFormula F n d k off i l, immFormula F n d k (off + 2 ^ k) l j]

/-- **Semantics of the divide-and-conquer formula:**
`eval (immFormula k off i j) = segProd off (2^k) i j`. -/
theorem immFormula_eval (F : Type) [CommSemiring F] (n d : Nat) :
    ∀ (k off : Nat) (i j : Fin n),
      (immFormula F n d k off i j).eval = segProd F n d off (2 ^ k) i j
  | 0, off, i, j => by
      simp [immFormula, leafFormula_eval, segProd_one]
  | k + 1, off, i, j => by
      rw [pow_succ, mul_two, segProd_add, Matrix.mul_apply]
      simp only [immFormula, eval_sum, eval_prod, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_one, one_mul, immFormula_eval F n d k]

/-- The layer profile of the divide-and-conquer formula: `K` blocks of sum fan-in `n` and
product fan-in `2`, over bottom sums of fan-in `1`. -/
def immProfile (n K : Nat) : RegProfile := ⟨K, fun _ => n, fun _ => 2, 1⟩

/-- `immFormula k` conforms to `immProfile n K` from block `K - k`. -/
theorem immFormula_conforms (F : Type) [CommSemiring F] (n d K : Nat) :
    ∀ (k off : Nat) (i j : Fin n), k ≤ K →
      Conforms (immProfile n K) (K - k) (immFormula F n d k off i j)
  | 0, off, i, j, _ => by
      rw [Nat.sub_zero]
      exact Conforms.bottom (P := immProfile n K) (fun _ => 1)
        (fun _ => leafFormula F n d off i j) fun _ => leafFormula_isLeaf F n d off i j
  | k + 1, off, i, j, hk => by
      have hj : K - (k + 1) < (immProfile n K).depth := by
        show K - (k + 1) < K
        omega
      have hidx : K - (k + 1) + 1 = K - k := by omega
      refine Conforms.block (P := immProfile n K) (K - (k + 1)) hj (fun _ => 1)
        (fun l => ![immFormula F n d k off i l, immFormula F n d k (off + 2 ^ k) l j]) ?_
      intro l
      show ∀ r : Fin 2, _
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [Matrix.cons_val_zero]
        rw [hidx]
        exact immFormula_conforms F n d K k off i l (by omega)
      · simp only [Matrix.cons_val_one]
        rw [hidx]
        exact immFormula_conforms F n d K k (off + 2 ^ k) l j (by omega)

/-- The formal degree of `immProfile n K` is `2^K`. -/
theorem immProfile_profDeg (n K : Nat) : (immProfile n K).profDeg 0 = 2 ^ K := by
  simp [RegProfile.profDeg, immProfile]

/-- The number of leaves of `immProfile n K` is `(2n)^K`. -/
theorem immProfile_profLeaves (n K : Nat) : (immProfile n K).profLeaves 0 = (2 * n) ^ K := by
  simp [RegProfile.profLeaves, immProfile, mul_comm]

/-- **Divide-and-conquer upper bound (`imm_regular_formula_ub`).** Over every field, `IMM_{n,2^K}`
is computed by a regular formula with exactly `(2n)^K` leaves. -/
theorem imm_regular_formula_ub (F : Type) [Field F] (n K : Nat) [NeZero n] :
    ∃ (P : RegProfile) (Φ : AFormula F (2 ^ K * (n * n))),
      IsRegular P Φ ∧ Φ.eval = immPoly F n (2 ^ K) ∧ Φ.leafCount = (2 * n) ^ K := by
  have hconf := immFormula_conforms F n (2 ^ K) K K 0 0 0 le_rfl
  rw [Nat.sub_self] at hconf
  have heval : (immFormula F n (2 ^ K) K 0 0 0).eval = immPoly F n (2 ^ K) := by
    rw [immFormula_eval, immPoly_eq_segProd]
  refine ⟨immProfile n K, immFormula F n (2 ^ K) K 0 0 0, ⟨hconf, ?_⟩, heval, ?_⟩
  · rw [heval, immPoly_totalDegree, immProfile_profDeg]
    omega
  · rw [hconf.leafCount_eq, immProfile_profLeaves]

/-- **Two-sided bound for `IMM_{n,2^K}` (`imm_regular_size_two_sided`).** For `n ≥ 2^104`, some
regular formula for `IMM_{n,2^K}` has `(2n)^K` leaves, and every regular formula `Φ` for it
satisfies `n^Q ≤ (leafCount Φ)^96` for some `Q` with `2^K ≤ 24 · 2^Q`. -/
theorem imm_regular_size_two_sided (F : Type) [Field F] (n K : Nat) [NeZero n]
    (hn : 2 ^ 104 ≤ n) :
    (∃ (P : RegProfile) (Φ : AFormula F (2 ^ K * (n * n))),
      IsRegular P Φ ∧ Φ.eval = immPoly F n (2 ^ K) ∧ Φ.leafCount = (2 * n) ^ K) ∧
    (∀ (P : RegProfile) (Φ : AFormula F (2 ^ K * (n * n))), IsRegular P Φ →
      Φ.eval = immPoly F n (2 ^ K) → ∃ Q : Nat, 2 ^ K ≤ 24 * 2 ^ Q ∧ n ^ Q ≤ Φ.leafCount ^ 96) :=
  ⟨imm_regular_formula_ub F n K, fun _ _ hreg heval =>
    kss_regular_imm_lb hn Nat.one_le_two_pow hreg heval⟩

/-! ## Section 2: Regular formulas versus `VP` -/

/-- **Regular formulas versus `VP` (`regular_formulas_vs_vp`).** For every exponent `c` and every
`n ≥ max(2^104, 24 · 2^{96c})`, the polynomial `IMM_{n,n}` has a layered algebraic branching
program of size `n³` and degree `n`, but every regular formula computing it has at least `n^c`
leaves. -/
theorem regular_formulas_vs_vp (F : Type) [Field F] (c n : Nat) [NeZero n] (hn : 2 ^ 104 ≤ n)
    (hnc : 24 * 2 ^ (96 * c) ≤ n) :
    (∃ A : LayeredABP F (n * (n * n)) n n,
      A.eval 0 0 = immPoly F n n ∧ A.size = n * (n * n) ∧ (immPoly F n n).totalDegree = n) ∧
    (∀ (P : RegProfile) (Φ : AFormula F (n * (n * n))), IsRegular P Φ →
      Φ.eval = immPoly F n n → n ^ c ≤ Φ.leafCount) :=
  ⟨imm_in_vp_abp F n n, fun _ _ hreg heval =>
    kss_regular_imm_square_superpoly c hn hnc hreg heval⟩

/-! ## Section 3: Suites and grand atlas -/

/-- **Structural suite (`kss_structural_suite`):** degree and exact size of conforming formulas,
closure under leaf restrictions, and the exact cut of a conforming formula into a
`ΣΠ^{[W(j,c)]}ΣΠ^{[profDeg P c]}` circuit with top fan-in at most `cutSize P j c`. -/
theorem kss_structural_suite :
    (∀ (F : Type) [CommSemiring F] (N : Nat) (P : RegProfile) (j : Nat) (Φ : AFormula F N),
      Conforms P j Φ → Φ.eval.totalDegree ≤ P.profDeg j ∧ Φ.leafCount = P.profLeaves j) ∧
    (∀ (F : Type) (N M : Nat) (P : RegProfile) (j : Nat) (ρ : Fin N → AFormula F M)
      (Φ : AFormula F N), (∀ i, (ρ i).IsLeaf) → Conforms P j Φ →
        Conforms P j (Φ.substLeaves ρ)) ∧
    (∀ (F : Type) [CommSemiring F] (N : Nat) (P : RegProfile) (j : Nat) (Φ : AFormula F N),
      Conforms P j Φ → ∀ c, j ≤ c → c ≤ P.depth →
        ∃ C : SigmaPiSigmaPi F N, C.eval = Φ.eval ∧ C.size ≤ cutSize P j c ∧
          C.HasBounds (cutFanin P j c) (P.profDeg c) ∧
          C.HasDegSumBounds (P.profDeg j) (P.profDeg c)) :=
  ⟨fun _ _ _ _ _ _ h => ⟨h.totalDegree_eval_le_profDeg, h.leafCount_eq⟩,
    fun _ _ _ _ _ ρ _ hρ h => h.substLeaves ρ hρ,
    fun _ _ _ _ _ _ h _ hjc hc => exists_cut_depth4_degSum h hjc hc⟩

/-- **Lower-bound suite (`kss_lower_bound_suite`):** the shifted-PD upper bound for conforming
formulas, the `n^{Ω(log d)}` lower bound for regular formulas computing `IMM_{n,d}`, and its
explicit super-polynomial form. -/
theorem kss_lower_bound_suite :
    (∀ (F : Type) [Field F] (N : Nat) (P : RegProfile) (Φ : AFormula F N), Conforms P 0 Φ →
      ∀ c, c ≤ P.depth → ∀ k, k ≤ cutFanin P 0 c → ∀ ℓ,
        spdDim F k ℓ Φ.eval ≤ cutSize P 0 c *
          (Nat.choose (cutFanin P 0 c) k * Nat.choose (N + ℓ + k * (P.profDeg c - 1)) N)) ∧
    (∀ (F : Type) [Field F] (n d : Nat) [NeZero n], 2 ^ 104 ≤ n → 1 ≤ d →
      ∀ (P : RegProfile) (Φ : AFormula F (d * (n * n))), IsRegular P Φ →
        Φ.eval = immPoly F n d → ∃ Q : Nat, d ≤ 24 * 2 ^ Q ∧ n ^ Q ≤ Φ.leafCount ^ 96) ∧
    (∀ (F : Type) [Field F] (n d : Nat) [NeZero n] (c : Nat), 2 ^ 104 ≤ n →
      24 * 2 ^ (96 * c) ≤ d → ∀ (P : RegProfile) (Φ : AFormula F (d * (n * n))),
        IsRegular P Φ → Φ.eval = immPoly F n d → n ^ c ≤ Φ.leafCount) :=
  ⟨fun _ _ _ _ _ h _ hc _ hk ℓ => spdDim_regular_le h hc hk ℓ,
    fun _ _ _ _ _ hn hd _ _ hreg heval => kss_regular_imm_lb hn hd hreg heval,
    fun _ _ _ _ _ c hn hd _ _ hreg heval => kss_regular_imm_superpoly c hn hd hreg heval⟩

/-- **Upper-bound suite (`kss_upper_bound_suite`):** the divide-and-conquer regular formula for
`IMM_{n,2^K}` with `(2n)^K` leaves, and the separation of regular formulas from algebraic
branching programs. -/
theorem kss_upper_bound_suite :
    type_of% @imm_regular_formula_ub ∧ type_of% @regular_formulas_vs_vp :=
  ⟨imm_regular_formula_ub, regular_formulas_vs_vp⟩

/-- **Published context (`published_regular_formula_context`):** the master statements of
`PNP.ShiftedPartialDerivativesAtlas`, `PNP.UnrestrictedHomogDepth4Atlas`, and
`PNP.HomogeneousFormulaComplexityAtlas`, restated through `type_of%`. -/
theorem published_regular_formula_context :
    type_of% @PNP.ShiftedPartialDerivativesAtlas.shifted_partial_derivatives_grand_atlas ∧
    type_of% @PNP.UnrestrictedHomogDepth4Atlas.unrestricted_homog_depth4_grand_atlas ∧
    type_of% @PNP.HomogeneousFormulaComplexityAtlas.homogeneous_formula_complexity_grand_atlas :=
  ⟨PNP.ShiftedPartialDerivativesAtlas.shifted_partial_derivatives_grand_atlas,
    PNP.UnrestrictedHomogDepth4Atlas.unrestricted_homog_depth4_grand_atlas,
    PNP.HomogeneousFormulaComplexityAtlas.homogeneous_formula_complexity_grand_atlas⟩

/-- **Grand atlas (`regular_arithmetic_formulas_kss_grand_atlas`):** the conjunction of
`kss_structural_suite`, `kss_lower_bound_suite`, `kss_upper_bound_suite`, and
`published_regular_formula_context`. -/
theorem regular_arithmetic_formulas_kss_grand_atlas :
    type_of% @kss_structural_suite ∧ type_of% @kss_lower_bound_suite ∧
    type_of% @kss_upper_bound_suite ∧ type_of% @published_regular_formula_context :=
  ⟨kss_structural_suite, kss_lower_bound_suite, kss_upper_bound_suite,
    published_regular_formula_context⟩

end PNP.RegularArithmeticFormulasKSSAtlas
