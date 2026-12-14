/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SigmaPiSigmaIsotropicCore
import PNP.SigmaPiSigmaComplexLB

/-!
# Exact Depth-3 (`ΣΠΣ`) Circuit Complexity Atlas for `S^2_n` over Ordered and Complex Fields

Unified synthesis of the ordered-field and complex / characteristic-`≠ 2` depth-3 arithmetic
circuit complexity of the second elementary symmetric polynomial `S^2_n(X) = ∑_{i < j} X_i X_j`
from Jaikumar Radhakrishnan, Pranab Sen, and Sundar Vishwanathan, *"Depth-3 Arithmetic Circuits
for `S^2_n(X)` and Extensions of the Graham–Pollak Theorem"* (*FSTTCS 2000*, LNCS 1974,
`https://doi.org/10.1007/3-540-44450-5_14`, `https://arxiv.org/abs/cs/0110031`), strictly anchored
on `PNP.AlgebraicNaturalProofsCore`, `PNP.Depth3HomogeneousCircuitAndPDCore`, and
`PNP.ShpilkaWigdersonDepth3CircuitCore`:

1. **Formal Affine Substitution, Repaired Equations `(15)–(19)`, Isotropic Subspaces, & Ordered
   Fields (`SigmaPiSigmaIsotropicCore`):**
   - Formal `MvPolynomial` affine substitution (`Lemma 8`) extracts both a coordinate-free
     `IsSym2Isotropic` subspace `W ≤ F^n` of dimension `finrank F W ≥ n - C.size` and an explicit
     coordinate-eliminated substitution matrix `L : Matrix (Fin r) (Fin (n - r)) F` satisfying
     `S^2_n(X_1, ..., X_{n - r}, ℓ_1, ..., ℓ_r) = 0`.
   - Extracts Equations `(15)–(18)` (and `(19)` in characteristic `≠ 2`) across the full index
     range `j : Fin (n - r)` (`1 ≤ j ≤ n - r`), with an explicit `n = 5, r = 2` rational witness
     refuting the printed `1 ≤ j ≤ r` range typo in Equation `(15)`.
   - Proves the universal dot-product inclusion `W ≤ (W ∩ ker s)^⊥` and exact orthogonality
     `finrank F U + finrank F (dotOrth U) = n` over every field `F`, yielding `finrank F W ≤ 1`
     over ordered fields and establishing `Theorem 8` (`n - 1 ≤ C.size` over arbitrary ordered
     fields, `ℝ`, and `ℚ`), matched by the `(n - 1)`-gate homogeneous circuit
     `starESym2HomogCircuit` over every commutative semiring.
2. **Complex & Square-Root-Closed Characteristic-`≠ 2` Exact Bounds (`SigmaPiSigmaComplexLB`):**
   - Constructs `Lemma 6` (`k + 1` homogeneous gates for `n = 2k + 1` given `i^2 = -1`) and
     `Lemma 7` (`k` homogeneous gates for `n = 2k`, including the explicit `w = i / 2` branch when
     `2k = 0`, verified concretely over `F9 = GF(9)` at `k = 3, n = 6`), establishing `Theorem 5`
     (`⌈n/2⌉ = (n + 1) / 2` homogeneous gates over `ℂ`, algebraically closed `char ≠ 2` fields,
     and square-root-closed `char ≠ 2` fields).
   - Proves exact rank-1 perturbation determinants `det (J_m - I_m) = (-1)^{m-1} (m - 1)` and
     `det (I_m + J_m) = m + 1`, partial-derivative dimension `pdDimEq F 1 (esym F (k + 1) 2) = k + 1`,
     `Lemmas 10–13`, and `Theorem 7` (`(n + 1) / 2 ≤ C.size` strictly guarded by `2 ≤ n`) with
     the `n = 1` empty-circuit negative control (`0 < (1 + 1) / 2`) and the `ZMod 5, n = 11`
     sharpness witness for `(2 * k : F) ≠ 0`.
   - Establishes the exact `ℂ` vs `ℝ`/`ℚ` separation `(n + 1) / 2 < n - 1` for all `n ≥ 4`,
     together with strict gate-count improvements over the `(n + 1)`-gate Newton circuit
     `newtonESym2Circuit`.
-/

set_option autoImplicit false

namespace PNP.SigmaPiSigmaRankAtlas

open scoped BigOperators Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.SigmaPiSigmaIsotropicCore
open PNP.SigmaPiSigmaComplexLB

/-- **Unified Exact Depth-3 (`ΣΠΣ`) Complexity Package for `S^2_n` over Ordered and Complex
Fields (`Theorems 5, 7, 8`, `Lemmas 6–8`, `Lemmas 10–13`, and All Formal Negative Controls):**
Bundles every upper bound, unrestricted lower bound, isotropic-subspace theorem, exact matrix
determinant identity, partial-derivative dimension link, Newton-circuit comparison, and negative
control / sharpness witness with zero custom axioms. -/
structure SigmaPiSigmaSym2Dichotomy : Prop where
  -- Coordinate-free and coordinate-eliminated formal `MvPolynomial` affine substitution (`Lemma 8`)
  -- over every field `F`.
  lemma8_formal_substitution :
    ∀ {F : Type} [Field F] {n : Nat} (C : SigmaPiSigma F n),
      C.toMvPoly = esym F n 2 →
      (∃ W : Submodule F (Fin n → F), n - C.size ≤ Module.finrank F W ∧ IsSym2Isotropic W) ∧
      (∀ hr : C.size ≤ n,
        ∃ L : Matrix (Fin C.size) (Fin (n - C.size)) F,
          esym2SubstBlock (Nat.sub_add_cancel hr) L = 0)
  -- Repaired Equations `(15)–(18)` across the full range `j : Fin (n - r)` (`m + r = n`) and
  -- Equation `(19)`.
  eq15_to_eq19_characterization :
    ∀ {F : Type} [CommRing F] {n m r : Nat} (hmr : m + r = n) (L : Matrix (Fin r) (Fin m) F),
      (esym2SubstBlock hmr L = 0 ↔
        (∀ j : Fin m,
          dotProduct (allOnesVec F r) (matCol L j) +
            dotProduct (matCol L j) ((upperTriMat F r).mulVec (matCol L j)) = 0) ∧
        (∀ i j : Fin m, i < j →
          1 + dotProduct (allOnesVec F r) (matCol L i) +
            dotProduct (allOnesVec F r) (matCol L j) +
            dotProduct (matCol L i)
              (((allOnesMat F r) - (1 : Matrix (Fin r) (Fin r) F)).mulVec (matCol L j)) = 0)) ∧
      (esym2SubstBlock hmr L = 0 → ∀ j : Fin m,
        2 * dotProduct (allOnesVec F r) (matCol L j) +
          dotProduct (matCol L j)
            (((allOnesMat F r) - (1 : Matrix (Fin r) (Fin r) F)).mulVec (matCol L j)) = 0)
  -- Universal dot-product inclusion `W ≤ (W ∩ ker s)^⊥`, exact orthogonality
  -- `finrank U + finrank (dotOrth U) = n`, and universal dimension bound `2 * finrank W ≤ n + 1`.
  isotropic_orth_and_dim :
    (∀ {F : Type} [Field F] {n : Nat} (U : Submodule F (Fin n → F)),
      Module.finrank F U + Module.finrank F (dotOrth U) = n) ∧
    (∀ {F : Type} [Field F] {n : Nat} {W : Submodule F (Fin n → F)},
      IsSym2Isotropic W →
        W ≤ dotOrth (W ⊓ LinearMap.ker (coordSumLin F n)) ∧
        2 * Module.finrank F W ≤ n + 1)
  -- `Theorem 8` (Ordered Fields) and matching `(n - 1)`-gate homogeneous circuit over every
  -- commutative semiring, plus explicit specializations to `ℝ` and `ℚ`.
  theorem8_ordered_exact :
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (n : Nat),
      (∃ C : HomogSigmaPiSigma F n 2,
        C.toSigmaPiSigma.toMvPoly = esym F n 2 ∧ C.size = n - 1) ∧
      (∀ C : SigmaPiSigma F n, C.toMvPoly = esym F n 2 → n - 1 ≤ C.size)) ∧
    (∀ {n : Nat} (C : SigmaPiSigma ℝ n), C.toMvPoly = esym ℝ n 2 → n - 1 ≤ C.size) ∧
    (∀ {n : Nat} (C : SigmaPiSigma ℚ n), C.toMvPoly = esym ℚ n 2 → n - 1 ≤ C.size)
  -- `Lemma 6` (`2k + 1` in `k + 1` gates) and `Lemma 7` (`2k` in `k` gates, with both the generic
  -- `2k ≠ 0` square-root branch and the explicit `2k = 0`, `w = i / 2` degenerate branch).
  lemmas6_and_7_upper_bounds :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (i : F), i ^ 2 = -1 → ∀ (k : Nat),
      (lemma6OddCircuit F i k).toSigmaPiSigma.toMvPoly = esym F (2 * k + 1) 2 ∧
      (lemma6OddCircuit F i k).size = k + 1) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (k : Nat),
      (∃ i : F, i ^ 2 = -1) → (∃ r2 : F, r2 ^ 2 = 2) →
      ((2 * k : F) = 0 ∨ ∃ s : F, s ^ 2 = (2 * k : F) - 1) →
      ∃ C : HomogSigmaPiSigma F (2 * k) 2,
        C.toSigmaPiSigma.toMvPoly = esym F (2 * k) 2 ∧ C.size = k)
  -- `Theorem 5` (`(n + 1) / 2` homogeneous multiplication gates) over square-root-closed fields of
  -- characteristic `≠ 2`, algebraically closed fields of characteristic `≠ 2`, and `ℂ`.
  theorem5_upper_bounds :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → IsSquareRootClosed F → ∀ (n : Nat),
      ∃ C : HomogSigmaPiSigma F n 2,
        C.toSigmaPiSigma.toMvPoly = esym F n 2 ∧ C.size = (n + 1) / 2) ∧
    (∀ (F : Type) [Field F] [IsAlgClosed F], (2 : F) ≠ 0 → ∀ (n : Nat),
      ∃ C : HomogSigmaPiSigma F n 2,
        C.toSigmaPiSigma.toMvPoly = esym F n 2 ∧ C.size = (n + 1) / 2) ∧
    (∀ n : Nat,
      ∃ C : HomogSigmaPiSigma ℂ n 2,
        C.toSigmaPiSigma.toMvPoly = esym ℂ n 2 ∧ C.size = (n + 1) / 2)
  -- Exact determinants `det (J_m - I_m)` and `det (I_m + J_m)`, `pdDimEq` link, and `Lemmas 10–13`.
  determinants_and_lemmas10_to_13 :
    (∀ {F : Type} [CommRing F] {m : Nat}, 1 ≤ m →
      (allOnesMat F m - (1 : Matrix (Fin m) (Fin m) F)).det =
        (-1 : F) ^ (m - 1) * ((m : F) - 1)) ∧
    (∀ {F : Type} [CommRing F] (m : Nat),
      ((1 : Matrix (Fin m) (Fin m) F) + allOnesMat F m).det = (m : F) + 1) ∧
    (∀ {F : Type} [Field F] {k : Nat}, (k : F) ≠ 0 →
      pdDimEq F 1 (esym F (k + 1) 2) = k + 1) ∧
    (∀ {F : Type} [Field F] {k : Nat} (hk : 1 ≤ k) (L : Matrix (Fin (k - 1)) (Fin (k + 1)) F),
      esym2SubstBlock (n := 2 * k) (by omega) L ≠ 0) ∧
    (∀ {F : Type} [Field F] {k : Nat}, (2 * k : F) ≠ 0 →
      ∀ (L : Matrix (Fin k) (Fin (k + 1)) F),
        esym2SubstBlock (n := 2 * k + 1) (by omega) L ≠ 0)
  -- `Theorem 7` (strictly guarded by `2 ≤ n`): unrestricted `(n + 1) / 2` lower bound over
  -- characteristic-`≠ 2` fields (with parity / `2 * (n / 2) ≠ 0` guard), all characteristic-zero
  -- fields, and `ℂ`.
  theorem7_lower_bounds :
    (∀ {F : Type} [Field F], (2 : F) ≠ 0 →
      ∀ {n : Nat}, 2 ≤ n → (Even n ∨ ((2 * (n / 2) : Nat) : F) ≠ 0) →
        ∀ (C : SigmaPiSigma F n), C.toMvPoly = esym F n 2 → (n + 1) / 2 ≤ C.size) ∧
    (∀ {F : Type} [Field F] [CharZero F] {n : Nat}, 2 ≤ n →
      ∀ (C : SigmaPiSigma F n), C.toMvPoly = esym F n 2 → (n + 1) / 2 ≤ C.size) ∧
    (∀ {n : Nat}, 2 ≤ n →
      ∀ (C : SigmaPiSigma ℂ n), C.toMvPoly = esym ℂ n 2 → (n + 1) / 2 ≤ C.size)
  -- Exact complex / algebraically-closed char-0 complexity for `n ≥ 2` and strict separation
  -- `(n + 1) / 2 < n - 1` between `ℂ` and ordered fields (`ℝ`/`ℚ`) for all `n ≥ 4`.
  exact_complex_and_separation :
    (∀ {n : Nat}, 2 ≤ n →
      (∃ C : HomogSigmaPiSigma ℂ n 2,
        C.toSigmaPiSigma.toMvPoly = esym ℂ n 2 ∧ C.size = (n + 1) / 2) ∧
      (∀ C : SigmaPiSigma ℂ n, C.toMvPoly = esym ℂ n 2 → (n + 1) / 2 ≤ C.size)) ∧
    (∀ {n : Nat}, 4 ≤ n →
      (n + 1) / 2 < n - 1 ∧
      (∃ C : HomogSigmaPiSigma ℂ n 2,
        C.toSigmaPiSigma.toMvPoly = esym ℂ n 2 ∧ C.size = (n + 1) / 2) ∧
      (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
        (C : SigmaPiSigma F n), C.toMvPoly = esym F n 2 → n - 1 ≤ C.size))
  -- Direct gate-count improvement over the `(n + 1)`-gate `newtonESym2Circuit` from
  -- `ShpilkaWigdersonDepth3CircuitCore`.
  improvement_over_newton :
    ∀ (n : Nat),
      (newtonESym2Circuit ℂ n).toMvPoly = esym ℂ n 2 ∧
      (starESym2HomogCircuit ℂ n).size < (newtonESym2Circuit ℂ n).size ∧
      ∃ C : HomogSigmaPiSigma ℂ n 2,
        C.toSigmaPiSigma.toMvPoly = esym ℂ n 2 ∧ C.size < (newtonESym2Circuit ℂ n).size
  -- Four formal negative controls and sharpness witnesses:
  -- (1) `n = 5, r = 2` Equation `(15)` printed-range refutation (`1 ≤ j ≤ r` vs `1 ≤ j ≤ n - r`),
  -- (2) `F9` (`GF(9)`) `k = 3, n = 6` verification of the `2 * k = 0` (`w = i / 2`) branch,
  -- (3) `n = 1` empty-circuit negative control showing `2 ≤ n` is strictly necessary in `Theorem 7`,
  -- (4) `ZMod 5, n = 11` `6`-dimensional isotropic subspace witnessing sharpness of `(2 * k : F) ≠ 0`.
  negative_controls :
    ((∀ j : Fin 2,
        dotProduct (allOnesVec ℚ 2) (matCol eq15RangeWitnessMat ⟨j.val, by omega⟩) +
          dotProduct (matCol eq15RangeWitnessMat ⟨j.val, by omega⟩)
            ((upperTriMat ℚ 2).mulVec (matCol eq15RangeWitnessMat ⟨j.val, by omega⟩)) = 0) ∧
      (dotProduct (allOnesVec ℚ 2) (matCol eq15RangeWitnessMat 2) +
        dotProduct (matCol eq15RangeWitnessMat 2)
          ((upperTriMat ℚ 2).mulVec (matCol eq15RangeWitnessMat 2)) = 1) ∧
      esym2SubstBlock (n := 5) (m := 3) (r := 2) (by decide) eq15RangeWitnessMat ≠ 0) ∧
    ((2 : F9) ≠ 0 ∧ f9I ^ 2 = -1 ∧ f9I ^ 2 = 2 ∧ (2 * (3 : Nat) : F9) = 0 ∧
      lemma7QuadEq 3 f9I (f9I * (2 : F9)⁻¹) ∧
      lemma7F9K3Circuit.toSigmaPiSigma.toMvPoly = esym F9 6 2 ∧
      lemma7F9K3Circuit.size = 3) ∧
    (esym ℂ 1 2 = 0 ∧
      (⟨[]⟩ : SigmaPiSigma ℂ 1).toMvPoly = esym ℂ 1 2 ∧
      (⟨[]⟩ : SigmaPiSigma ℂ 1).size < (1 + 1) / 2) ∧
    ((2 * (5 : Nat) : ZMod 5) = 0 ∧
      ∃ W : Submodule (ZMod 5) (Fin 11 → ZMod 5),
        IsSym2Isotropic W ∧ Module.finrank (ZMod 5) W = 6)

/-- **Main Atlas Theorem (`sigmaPiSigmaSym2Dichotomy_holds`):**
The complete ordered-field and complex / characteristic-`≠ 2` exact `ΣΠΣ` complexity atlas for
`esym F n 2` holds unconditionally with zero custom axioms. -/
theorem sigmaPiSigmaSym2Dichotomy_holds : SigmaPiSigmaSym2Dichotomy where
  lemma8_formal_substitution := fun C hC =>
    ⟨exists_sym2Isotropic_of_sigmaPiSigma C hC, fun hr => lemma8_exists_subst_matrix C hC hr⟩
  eq15_to_eq19_characterization := fun hmr L =>
    ⟨esym2SubstBlock_eq_zero_iff hmr L, fun h0 j => eq19_of_esym2SubstBlock_eq_zero hmr L h0 j⟩
  isotropic_orth_and_dim :=
    ⟨fun U => finrank_add_finrank_dotOrth U,
     fun hW => ⟨sym2Isotropic_le_dotOrth_ker hW, two_mul_finrank_le_succ_of_sym2Isotropic hW⟩⟩
  theorem8_ordered_exact :=
    ⟨fun F _ _ _ n => ordered_field_exact_sym2_size F n,
     fun C hC => theorem8_real_lower_bound C hC,
     fun C hC => theorem8_rat_lower_bound C hC⟩
  lemmas6_and_7_upper_bounds :=
    ⟨fun F _ h2 i hi k =>
       ⟨by rw [HomogSigmaPiSigma.toSigmaPiSigma_toMvPoly, lemma6OddCircuit_eval F h2 i hi k],
        lemma6OddCircuit_size F i k⟩,
     fun F _ h2 k hi hr2 hbr => lemma7_even_upper_bound F h2 k hi hr2 hbr⟩
  theorem5_upper_bounds :=
    ⟨fun F _ h2 hsq n => theorem5_squareRootClosed_upper_bound F h2 hsq n,
     fun F _ _ h2 n => theorem5_isAlgClosed_upper_bound F h2 n,
     fun n => theorem5_complex_upper_bound n⟩
  determinants_and_lemmas10_to_13 :=
    ⟨fun hm => det_allOnes_sub_one hm,
     fun m => det_one_add_allOnes m,
     fun hk => esym2_pderiv_dim_eq hk,
     fun hk L => even_subst_ne_zero hk L,
     fun h2k L => lemma13_odd_subst_ne_zero h2k L⟩
  theorem7_lower_bounds :=
    ⟨@theorem7_charNe2_lower_bound,
     @theorem7_charZero_lower_bound,
     @theorem7_complex_lower_bound⟩
  exact_complex_and_separation :=
    ⟨fun hn => complex_exact_sym2_size hn,
     fun hn => complex_vs_ordered_exact_separation hn⟩
  improvement_over_newton := fun n => by
    have hnew_eval : (newtonESym2Circuit ℂ n).toMvPoly = esym ℂ n 2 :=
      newtonESym2Circuit_toMvPoly ℂ n
    have hnew_sz : (newtonESym2Circuit ℂ n).size = n + 1 := by
      simp [newtonESym2Circuit, Depth3SPS.size]
    obtain ⟨C, hCeval, hCsz⟩ := theorem5_complex_upper_bound n
    refine ⟨hnew_eval, ?_, C, hCeval, ?_⟩
    · rw [starESym2HomogCircuit_size, hnew_sz]; omega
    · rw [hCsz, hnew_sz]; omega
  negative_controls :=
    ⟨eq15_printed_range_refutation_n5_r2,
     lemma7_f9_k3_degenerate_branch_witness,
     theorem7_n1_complex_negative_control,
     zmod5_n11_isotropic_dim6_witness⟩

/-- **Headline Exact Real-vs-Complex Dichotomy (`sym2_depth3_real_complex_dichotomy`):**
For every `2 ≤ n`:
- Over `ℝ` and `ℚ` (and every ordered field), the exact minimum number of multiplication gates in
  an unrestricted (or homogeneous) `ΣΠΣ` circuit computing `S^2_n` is `n - 1`.
- Over `ℂ` (and every square-root-closed characteristic-zero field), the exact minimum number of
  multiplication gates is `(n + 1) / 2` (`⌈n/2⌉`).
- For every `4 ≤ n`, `(n + 1) / 2 < n - 1`. -/
theorem sym2_depth3_real_complex_dichotomy {n : Nat} (hn : 2 ≤ n) :
    (∃ C : HomogSigmaPiSigma ℝ n 2,
      C.toSigmaPiSigma.toMvPoly = esym ℝ n 2 ∧ C.size = n - 1) ∧
    (∀ C : SigmaPiSigma ℝ n, C.toMvPoly = esym ℝ n 2 → n - 1 ≤ C.size) ∧
    (∃ C : HomogSigmaPiSigma ℂ n 2,
      C.toSigmaPiSigma.toMvPoly = esym ℂ n 2 ∧ C.size = (n + 1) / 2) ∧
    (∀ C : SigmaPiSigma ℂ n, C.toMvPoly = esym ℂ n 2 → (n + 1) / 2 ≤ C.size) ∧
    (4 ≤ n → (n + 1) / 2 < n - 1) :=
  ⟨(ordered_field_exact_sym2_size ℝ n).1,
   (ordered_field_exact_sym2_size ℝ n).2,
   (complex_exact_sym2_size hn).1,
   (complex_exact_sym2_size hn).2,
   fun h4 => by omega⟩

end PNP.SigmaPiSigmaRankAtlas
