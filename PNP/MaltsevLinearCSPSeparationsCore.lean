/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedWidthCSPResolutionAndSA
import PNP.ExpanderCNFProofComplexityAtlas
import PNP.AC02FregeWRPBarrierCore

/-!
# Affine / Maltsev `CSP(LIN_2)` & `CSP(LIN_3)` Core: `SoS`, `SA`, `DAGRes`, & Unbounded Width

This core module develops the combinatorial and semidefinite lower-bound foundations for the
affine/Maltsev tier of the Atserias–Ochremiak (*LICS 2018* / *ACM Trans. Comput. Logic* 20(1),
2019) proof-complexity classification of finite-domain `CSP(Γ)`:

1. **Master `SoS`-to-Combinatorial Lower-Bound Engine (`Section 0`):**
   - Proves `sosPseudo_implies_unboundedWidth_dagRes_sa_sos_exp_lb`, converting any linear-degree
     `SoSPseudoExpectation` on `cspToCNF I` into simultaneous unbounded relational consistency
     `CSPKConsistency`, `2^{Ω(n)}` `DAGRes` (`BSW`), `2^{Ω(n)}` `SA`, and `2^{Ω(n)}` `SoS`
     (`Atserias–Hakoniemi`) lower bounds.

2. **Expander `CSP(LIN_2)` & `CSP(LIN_3)`, `QOmega` `Mod_3` `SoS`, & Unbounded Width (`Section 1`):**
   - Embeds the explicit `(n / 604, 2)`-boundary-expander linear systems `explicitExpanderMat n`
     over `𝔽₂` (`expanderMod2CSP n : CSPInstance (linTemplate 2 8) n`) and `𝔽₃`
     (`expanderMod3CSP n : CSPInstance (linTemplate 3 8) n`), proving exact unsatisfiability.
   - Constructs a general degree-preserving `QMLPoly` Boolean pullback `pullbackSoSPseudoExpectation`,
     lifting `explicitExpander_sos_pseudoExpectation` to `cspToCNF (expanderMod2CSP n)`, and builds
     a pure-rational `ℚ(ω)` cyclotomic Fourier Grigoriev–Schoenebeck `SoSPseudoExpectation` directly
     on `cspToCNF (expanderMod3CSP n)`.
   - Proves `linTemplate_unbounded_width`: both `linTemplate 2 8` and `linTemplate 3 8` admit no
     majority (or `m`-near-unanimity) polymorphism and admit arbitrarily large `CSPKConsistency`
     families on unsatisfiable expander instances.

## Prior Art & Attribution

- Albert Atserias and Joanna Ochremiak (2019), *Proof complexity meets algebra*, ACM Trans. Comput.
  Logic 20(1):Article 1 (*LICS 2018*).
- Dima Grigoriev (2001), *Linear lower bound on degrees of Positivstellensatz calculus proofs for
  the parity*, Theor. Comput. Sci. 259(1–2):613–622; Grant Schoenebeck (2008), *FOCS 2008*;
  Albert Atserias and Tuomas Hakoniemi (2021), SIAM J. Comput. 50(2):708–739.
- Constructively complements `cslib-community/cslib-frontier` (`Logics/Polymorphism.lean`,
  `Logics/Polymorphism/BooleanClone.lean`,
  `Logics/Propositional/CSP/PrimitivePositive/Polymorphism.lean`) and builds directly on
  `PNP.CSPProofComplexityCore`, `PNP.BoundedWidthCSPResolutionAndSA`,
  `PNP.ExpanderCNFProofComplexityAtlas`, and `PNP.AC02FregeWRPBarrierCore`.
-/

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MaltsevLinearCSPSeparationsCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF f2LinearSystemCNF_eval_iff
  f2LinearSystem_resXor_refutation)
open PNP.ABSRWGenerator (explicitExpanderMat explicitExpanderMat_boundary_expander
  explicitExpanderMat_rowWeight_le_8 IsBoundaryExpander HasBoundedRowWeight uniqueNeighbors
  uniqueNeighbor_unique_row)
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BerkholzResolutionWidthHardness
open PNP.SheraliAdamsCore hiding litPoly clausePoly
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ExpanderSoSLowerBounds
open PNP.AlgebraicProofCore (polySize polyDeg polySize_add_le polySize_mul_le polySize_smul_le
  polySize_neg polySize_C_le polySize_X_le polySize_sum_le polyDeg_X_le polyDeg_neg polyDeg_sum_le
  polyDeg_bind₁_le litPoly clausePoly boolAssign eval_litPoly eval_clausePoly polyDeg_litPoly_le
  polyDeg_clausePoly_le polySize_clausePoly_le eval_boolAxiom AlgNSRefutation PCStep pcEvalStep
  pcLinesAux pcLines PCProof PCRProof pcr_to_pc pcrCNFSystem pcCNFSystem algNSCNFSystem)
open PNP.BoundaryExpanderKCNFCore
open PNP.BSWWidthSizeAndExpanderRes
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.AlekhnovichRazborovExpanderPC
open PNP.ExpanderCNFProofComplexityAtlas
open PNP.CSPProofComplexityCore
open PNP.BoundedWidthCSPResolutionAndSA

/-! ## Section 0: Shared Asymptotic Div-Square & `SoS`-to-All-Combinatorial Lower-Bound Engine -/

/-- Clean arithmetic helper: for `1 ≤ A`, `1 ≤ B`, and `2 * A * A * B ≤ n`, we have
`n / (2 * A * A * B) ≤ (n / A) ^ 2 / (B * n)`. -/
theorem div_sq_over_linear_ge_two {n A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hn : 2 * A * A * B ≤ n) :
    n / (2 * A * A * B) ≤ (n / A) ^ 2 / (B * n) := by
  let q := n / A
  have hq_lb : 2 * A * B ≤ q := by
    dsimp only [q]
    refine (Nat.le_div_iff_mul_le hA).mpr ?_
    calc (2 * A * B) * A = 2 * A * A * B := by ring
      _ ≤ n := hn
  have hq_pos : 1 ≤ q := by
    have h1 : 1 ≤ 2 * A * B := Nat.mul_pos (Nat.mul_pos (by decide) hA) hB
    omega
  have hn_ub : B * n ≤ (2 * A * B) * q := by
    have hdm := Nat.div_add_mod n A
    have hmod := Nat.mod_lt n hA
    have hq_def : n / A = q := rfl
    rw [hq_def] at hdm
    have h1 : n ≤ A * q + A := by omega
    have hA_le : A ≤ A * q := Nat.le_mul_of_pos_right A hq_pos
    have h2 : n ≤ 2 * A * q := by
      calc n ≤ A * q + A := h1
        _ ≤ A * q + A * q := Nat.add_le_add_left hA_le _
        _ = 2 * A * q := by ring
    calc B * n ≤ B * (2 * A * q) := Nat.mul_le_mul_left B h2
      _ = (2 * A * B) * q := by ring
  have hdiv_eq : n / (2 * A * A * B) = q / (2 * A * B) := by
    dsimp only [q]
    rw [Nat.div_div_eq_div_mul]
    congr 1; ring
  have hBn_pos : 0 < B * n := Nat.mul_pos hB (by
    have h1 : 1 ≤ 2 * A * A * B := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA) hA) hB
    omega)
  refine (Nat.le_div_iff_mul_le hBn_pos).mpr ?_
  calc (n / (2 * A * A * B)) * (B * n)
      ≤ (q / (2 * A * B)) * ((2 * A * B) * q) := by
        rw [hdiv_eq]; exact Nat.mul_le_mul_left _ hn_ub
    _ = ((q / (2 * A * B)) * (2 * A * B)) * q := by ring
    _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q (2 * A * B))
    _ = (n / A) ^ 2 := by rw [Nat.pow_two]

/-- **Master `SoS`-to-Combinatorial Lower-Bound Engine (`sosPseudo_implies_unboundedWidth_dagRes_sa_sos_exp_lb`):**
Given any `I : CSPInstance Γ n` (`0 < d`) whose CNF encoding `cspToCNF I` (width `≤ W`, variables
`N := n * d ≤ B * n`) admits a linear-degree `SoSPseudoExpectation D (cspToCNF I)` with
`n / A + (2 * W + 16) ≤ D` and `D ≤ n`, simultaneously derives:
1. unbounded relational consistency `Nonempty (CSPKConsistency I p)` for every `1 ≤ p` with
   `p * d + W + 2 ≤ D / 2`,
2. `DAGRes` width `> n / C` and exponential size `≥ 2 ^ (n / C)`,
3. `SA` degree `> n / C` and exponential `termCount` / `size` `≥ 2 ^ (n / C)`,
4. `SoS` degree `> n / C` and exponential `monomialSize` / `size` `≥ 2 ^ (n / C)`,
for the explicit uniform constant `C := 128 * A * A * (B + 1)`. -/
theorem sosPseudo_implies_unboundedWidth_dagRes_sa_sos_exp_lb
    {d n D A B W : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n)
    (hd : 0 < d) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hW_ge : max d (max 2 Γ.maxArity) ≤ W)
    (hN_le : n * d ≤ B * n)
    (hD_lb : n / A + (2 * W + 16) ≤ D)
    (hD_ub : D ≤ n)
    (hn_big : 128 * A * A * (B + 1) ≤ n)
    (E : SoSPseudoExpectation D (cspToCNF I)) :
    let C := 128 * A * A * (B + 1)
    (∀ p : Nat, 1 ≤ p → p * d + W + 2 ≤ D / 2 → Nonempty (CSPKConsistency I p)) ∧
    (∀ π : DAGResProof (cspToCNF I), n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∀ π : SAProof (cspToCNF I),
      n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∀ π : SoSProof (cspToCNF I),
      n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) := by
  intro C
  have hn_pos : 1 ≤ n := by
    have h1 : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA) hA) (Nat.succ_pos B)
    omega
  have hN_pos : 1 ≤ n * d := Nat.mul_pos hn_pos hd
  have hcw : cnfWidth (cspToCNF I) ≤ W := Nat.le_trans (cspToCNF_width_le I) hW_ge
  let dSA := D / 2
  have hdSA2 : 2 * dSA ≤ D := by dsimp only [dSA]; omega
  let E_sa := sosPseudo_to_saPseudo E hdSA2
  have h4A : 1 ≤ 4 * A := by omega
  have h8B1 : 1 ≤ 8 * (B + 1) := by omega
  have hC_eq : C = 2 * (4 * A) * (4 * A) * (4 * (B + 1)) := by dsimp only [C]; ring
  have hdiv_base : n / C ≤ (n / (4 * A)) ^ 2 / ((4 * (B + 1)) * n) := by
    rw [hC_eq]
    exact div_sq_over_linear_ge_two h4A (by omega) (by rw [← hC_eq]; exact hn_big)
  have hq2_div : n / C ≤ (n / (2 * A)) ^ 2 / ((8 * (B + 1)) * n) := by
    have hle : 2 * (2 * A) * (2 * A) * (8 * (B + 1)) ≤ C := by dsimp only [C]; ring_nf; omega
    have h1 := Nat.div_le_div_left (a := n) hle
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega : 1 ≤ 2 * A)) (by omega)) h8B1)
    exact Nat.le_trans h1 (div_sq_over_linear_ge_two (by omega : 1 ≤ 2 * A) h8B1 (Nat.le_trans hle hn_big))
  have hn_div_2A : n / (2 * A) = (n / A) / 2 := by
    rw [Nat.mul_comm 2 A, ← Nat.div_div_eq_div_mul]
  have hn_div_4A : n / (4 * A) = (n / A) / 4 := by
    rw [Nat.mul_comm 4 A, ← Nat.div_div_eq_div_mul]
  have hC_ge_4A : 4 * A ≤ C := by
    have hA2 : A ≤ A * A := Nat.le_mul_of_pos_right A hA
    have hB1 : 1 ≤ B + 1 := Nat.succ_pos B
    have h1 : 4 * A ≤ 128 * (A * A) := by omega
    calc 4 * A ≤ 128 * (A * A) := h1
      _ = 128 * A * A := by ring
      _ ≤ 128 * A * A * (B + 1) := Nat.le_mul_of_pos_right _ hB1
  have hnC_le_4A : n / C ≤ n / (4 * A) := Nat.div_le_div_left hC_ge_4A h4A
  have h4A_pos : 1 ≤ n / (4 * A) := (Nat.le_div_iff_mul_le h4A).mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Unbounded `CSPKConsistency I p`
    intro p hp1 hpD
    by_contra hno
    have hempty : IsEmpty (CSPKConsistency I p) := ⟨fun H => hno ⟨H⟩⟩
    obtain ⟨_, _, _, ⟨σ, _, hdeg, _⟩⟩ := (csp_kConsistency_duality hd I).2 p hp1 hempty
    have hdeg_le : σ.degree ≤ dSA := by
      have hmax : max (p * d - 1) (max d (max 2 Γ.maxArity)) ≤ p * d + W := by
        exact Nat.max_le.mpr ⟨by omega, Nat.le_trans hW_ge (Nat.le_add_left _ _)⟩
      dsimp only [dSA] at hpD ⊢
      omega
    exact sa_pseudoExpectation_blocks_sa_refutation E_sa σ hdeg_le
  · -- 2. `DAGRes` width & size LB via `SA` simulation + `BSW`
    have hmin_w : ∀ π' : DAGResProof (cspToCNF I), dSA ≤ π'.width := by
      intro π'
      by_contra hlt
      have hle : π'.width + 1 ≤ dSA := by omega
      have hdeg := (sa_simulates_dagRes_size_and_width π').2.1
      exact sa_pseudoExpectation_blocks_sa_refutation E_sa (dagResToSA π') (Nat.le_trans hdeg hle)
    intro π
    have hpw := hmin_w π
    have hbsw := (bsw_general_width_size_tradeoff (cspToCNF I)).2.2.2 dSA hmin_w π
    have hsub_ge : n / (2 * A) ≤ dSA - cnfWidth (cspToCNF I) := by
      dsimp only [dSA]; rw [hn_div_2A]; omega
    have hden_le : 8 * (n * d) ≤ (8 * (B + 1)) * n := by
      calc 8 * (n * d) ≤ 8 * (B * n) := Nat.mul_le_mul_left 8 hN_le
        _ ≤ 8 * ((B + 1) * n) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right n (Nat.le_succ B))
        _ = (8 * (B + 1)) * n := by ring
    have hexp_le : n / C ≤ (dSA - cnfWidth (cspToCNF I)) ^ 2 / (8 * (n * d)) :=
      Nat.le_trans hq2_div
        (Nat.le_trans (Nat.div_le_div_left hden_le (Nat.mul_pos (by decide) hN_pos))
          (Nat.div_le_div_right (Nat.pow_le_pow_left hsub_ge 2)))
    have hw_gt : n / C < dSA := by
      dsimp only [dSA]
      have h1 : n / (4 * A) < (n / A) / 2 + 8 := by rw [hn_div_4A]; omega
      omega
    exact ⟨Nat.lt_of_lt_of_le hw_gt hpw,
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp_le) hbsw⟩
  · -- 3. `SA` degree & size LB via `Atserias–Hakoniemi`
    intro π
    have hdeg_gt : dSA < π.degree := by
      by_contra hle
      exact sa_pseudoExpectation_blocks_sa_refutation E_sa π (Nat.le_of_not_lt hle)
    let k := (dSA - 1) / 2
    have hk : k + 1 ≤ dSA := by dsimp only [k, dSA]; omega
    have htc := sa_degree_to_size_lb hN_pos E_sa hk π
    have hsz := sa_degree_to_saSize_lb hN_pos E_sa hk π
    have hq_k : n / (4 * A) ≤ k := by dsimp only [k, dSA]; rw [hn_div_4A]; omega
    have hd_lb : k ≤ dSA - k - 1 := by dsimp only [k, dSA]; omega
    have hden_num : 2 * (n * d) + k ≤ (4 * (B + 1)) * n := by
      have hk_le_n : k ≤ n := by dsimp only [k, dSA]; omega
      calc 2 * (n * d) + k ≤ 2 * (B * n) + n := Nat.add_le_add (Nat.mul_le_mul_left 2 hN_le) hk_le_n
        _ ≤ 4 * (B * n) + 4 * n := by omega
        _ = (4 * (B + 1)) * n := by ring
    have hr_ub : (2 * (n * d) + k) / (k + 1) ≤ ((4 * (B + 1)) * n) / k := by
      calc (2 * (n * d) + k) / (k + 1)
          ≤ (2 * (n * d) + k) / k := Nat.div_le_div_left (Nat.le_succ k) (by omega)
        _ ≤ ((4 * (B + 1)) * n) / k := Nat.div_le_div_right hden_num
    have hq_pos1 : 0 < (2 * (n * d) + k) / (k + 1) := by
      have hkn : k + 1 ≤ 2 * (n * d) + k := by omega
      exact Nat.div_pos hkn (Nat.succ_pos k)
    have h1 : k / (((4 * (B + 1)) * n) / k) ≤ (dSA - k - 1) / ((2 * (n * d) + k) / (k + 1)) :=
      Nat.le_trans (Nat.div_le_div_left hr_ub hq_pos1) (Nat.div_le_div_right hd_lb)
    have hq_pos2 : 0 < ((4 * (B + 1)) * n) / k := by
      have hkn : k ≤ (4 * (B + 1)) * n := by omega
      exact Nat.div_pos hkn (by omega)
    have h2 : (k * k) / ((4 * (B + 1)) * n) ≤ k / (((4 * (B + 1)) * n) / k) := by
      have hkm : (((4 * (B + 1)) * n) / k) * k ≤ (4 * (B + 1)) * n := Nat.div_mul_le_self _ _
      calc (k * k) / ((4 * (B + 1)) * n)
          ≤ (k * k) / ((((4 * (B + 1)) * n) / k) * k) :=
            Nat.div_le_div_left hkm (Nat.mul_pos hq_pos2 (by omega))
        _ = k / (((4 * (B + 1)) * n) / k) := by
            rw [Nat.mul_comm (((4 * (B + 1)) * n) / k) k, Nat.mul_div_mul_left _ _ (by omega)]
    have h3 : (n / (4 * A)) ^ 2 / ((4 * (B + 1)) * n) ≤ (k * k) / ((4 * (B + 1)) * n) := by
      rw [Nat.pow_two]; exact Nat.div_le_div_right (Nat.mul_le_mul hq_k hq_k)
    have hpow_le : n / C ≤ (dSA - k - 1) / ((2 * (n * d) + k) / (k + 1)) :=
      Nat.le_trans hdiv_base (Nat.le_trans h3 (Nat.le_trans h2 h1))
    have hdeg_C : n / C < π.degree := by
      have hle : n / C ≤ dSA := by dsimp only [dSA]; rw [hn_div_4A] at hnC_le_4A; omega
      exact Nat.lt_of_le_of_lt hle hdeg_gt
    exact ⟨hdeg_C,
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hpow_le) htc,
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hpow_le) hsz⟩
  · -- 4. `SoS` degree & size LB via `Atserias–Hakoniemi`
    intro π
    have hdeg_gt : D < π.degree := by
      by_contra hle
      exact sos_sound_via_pseudoExpectation E π (Nat.le_of_not_lt hle)
    have hquad := sos_degree_to_monomial_size_lb_quad (n := n * d) (D := D)
      hN_pos (by omega) E π
    have hq_D : n / (4 * A) ≤ (D - 2) / 4 := by rw [hn_div_4A]; omega
    have hden_le : 2 * (n * d + D) ≤ (4 * (B + 1)) * n := by
      calc 2 * (n * d + D) ≤ 2 * (B * n + n) := Nat.mul_le_mul_left 2 (Nat.add_le_add hN_le hD_ub)
        _ ≤ 4 * (B * n + n) := by omega
        _ = (4 * (B + 1)) * n := by ring
    have hpow_le : n / C ≤ ((D - 2) / 4) ^ 2 / (2 * (n * d + D)) :=
      Nat.le_trans hdiv_base
        (Nat.le_trans (Nat.div_le_div_left hden_le (by omega))
          (Nat.div_le_div_right (Nat.pow_le_pow_left hq_D 2)))
    have hmono : 2 ^ (n / C) ≤ π.monomialSize :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hpow_le) hquad
    have hdeg_C : n / C < π.degree := by
      have hle : n / C ≤ D := by rw [hn_div_4A] at hnC_le_4A; omega
      exact Nat.lt_of_le_of_lt hle hdeg_gt
    exact ⟨hdeg_C, hmono, Nat.le_trans hmono (SoSProof.monomialSize_le_size π)⟩

/-! ## Section 1: Expander `CSP(LIN_2)` & `CSP(LIN_3)`, `QOmega` `Mod_3` `SoS`, & Unbounded Width -/

private theorem rowSupport_explicitExpander_le_8 (n : Nat) (i : Fin (2 * n)) :
    (rowSupport (explicitExpanderMat n) i).length ≤ 8 := by
  by_cases hn8 : 8 ≤ n
  · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
  · have hle := List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
    have h1 : (rowSupport (explicitExpanderMat n) i).length ≤ n := by simpa [rowSupport] using hle
    omega

/-- Explicit `CSP(linTemplate 2 8)` instance encoding `explicitExpanderMat n · x = expanderMod2RHS n`
over `𝔽₂` (for `n ≥ 1`, using the `2 * n` rows of `explicitExpanderMat n`; for `n = 0`, a single
contradictory arity-`0` constraint `0 = 1`). -/
def expanderMod2CSP (n : Nat) : CSPInstance (linTemplate 2 8) n :=
  if _hn : n = 0 then
    { constraints :=
        [{ rel := linRel 2 0 ⟨1, by decide⟩
           rel_mem := linRel_mem_linTemplate (by decide) ⟨1, by decide⟩
           scope := Fin.elim0 }] }
  else
    { constraints :=
        (List.finRange (2 * n)).map fun i =>
          let S := rowSupport (explicitExpanderMat n) i
          let rhs : Fin 2 := if expanderMod2RHS n i then ⟨1, by decide⟩ else ⟨0, by decide⟩
          { rel := linRel 2 S.length rhs
            rel_mem := linRel_mem_linTemplate (rowSupport_explicitExpander_le_8 n i) rhs
            scope := fun t => S[t.val] } }

private theorem finSumNat_getElem {n p : Nat} (φ : Fin n → Fin p) :
    ∀ S : List (Fin n),
      finSumNat (fun t : Fin S.length => φ S[t.val]) = (S.map fun j => (φ j).val).sum
  | [] => rfl
  | x :: xs => by
      have ih : (List.map (fun t : Fin xs.length => (φ (xs.get t)).val)
          (List.finRange xs.length)).sum = (List.map (fun j => (φ j).val) xs).sum :=
        finSumNat_getElem φ xs
      dsimp only [finSumNat]
      let hd : Nat := (φ x).val
      have hmap : (List.finRange (x :: xs).length).map
            (fun t : Fin (x :: xs).length => (φ ((x :: xs).get t)).val) =
          hd :: (List.finRange xs.length).map (fun t : Fin xs.length => (φ (xs.get t)).val) := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          cases k with
          | zero => simp [hd]
          | succ m => simp
      change ((List.finRange (x :: xs).length).map
        (fun t : Fin (x :: xs).length => (φ ((x :: xs).get t)).val)).sum = _
      rw [hmap, List.sum_cons, ih, List.map_cons, List.sum_cons]

/-- Exact evaluation equivalence between `expanderMod2CSP n` and `expanderMod2CNF n`. -/
theorem expanderMod2CSP_eval_iff (n : Nat) (φ : Fin n → Fin 2) :
    (expanderMod2CSP n).eval φ = (expanderMod2CNF n).eval (fun j => decide ((φ j).val = 1)) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [expanderMod2CSP, expanderMod2CNF, CSPInstance.eval, CSPConstraint.satisfiedBy,
      linRel, finSumNat, CNF.eval, Clause.eval]
  · have hiff : ((expanderMod2CSP n).eval φ = true) ↔
        ((expanderMod2CNF n).eval (fun j => decide ((φ j).val = 1)) = true) := by
      simp only [expanderMod2CSP, expanderMod2CNF, hn0, ↓reduceDIte, ↓reduceIte]
      rw [CSPInstance.eval_eq_true_iff, f2LinearSystemCNF_eval_iff]
      have hrow_eq : ∀ (i : Fin (2 * n)),
          let S := rowSupport (explicitExpanderMat n) i
          finSumNat (fun t : Fin S.length => φ S[t.val]) % 2 =
            (if f2MatVec (explicitExpanderMat n) (fun j => decide ((φ j).val = 1)) i then 1 else 0) := by
        intro i S
        have hxor : xorList (fun j => decide ((φ j).val = 1)) S =
            f2MatVec (explicitExpanderMat n) (fun j => decide ((φ j).val = 1)) i := by
          -- `xorList` over `rowSupport` equals `f2Dot` of row `i`
          dsimp only [f2MatVec, f2Dot, S, rowSupport]
          have hgo : ∀ (l : List (Fin n)) (init : Bool),
              xor init (xorList (fun j => decide ((φ j).val = 1))
                (l.filter fun j => explicitExpanderMat n i j)) =
              l.foldl (fun acc j => xor acc (explicitExpanderMat n i j && decide ((φ j).val = 1))) init := by
            intro l
            induction l with
            | nil => intro init; simp [xorList]
            | cons j js ih =>
                intro init
                rw [List.filter_cons, List.foldl_cons]
                cases hM : explicitExpanderMat n i j with
                | false => simp [hM, ih init]
                | true =>
                    simp only [↓reduceIte, Bool.true_and, xorList]
                    rw [← ih (xor init (decide ((φ j).val = 1)))]
                    cases init <;> cases decide ((φ j).val = 1) <;>
                      cases xorList (fun j => decide ((φ j).val = 1))
                        (js.filter fun j => explicitExpanderMat n i j) <;> rfl
          simpa only [Bool.false_xor] using hgo (List.finRange n) false
        change (finSumNat (fun t : Fin S.length => φ S[t.val])) % 2 = _
        rw [← hxor]
        have hgen : ∀ (l : List (Fin n)),
            (l.map fun j => (φ j).val).sum % 2 =
              if xorList (fun j => decide ((φ j).val = 1)) l then 1 else 0 := by
          intro l
          induction l with
          | nil => simp [xorList]
          | cons j js ih =>
              simp only [List.map_cons, List.sum_cons, xorList]
              have hlt : (φ j).val < 2 := (φ j).isLt
              have hmod : ((φ j).val + (js.map fun j => (φ j).val).sum) % 2 =
                  ((φ j).val % 2 + (js.map fun j => (φ j).val).sum % 2) % 2 := Nat.add_mod _ _ 2
              rw [hmod, ih]
              have hj01 : (φ j).val = 0 ∨ (φ j).val = 1 := by omega
              rcases hj01 with hval | hval
              · have hm : (φ j).val % 2 = 0 := by rw [hval]
                have hd : decide ((φ j).val = 1) = false := by rw [hval]; decide
                simp only [hm, hd]; cases xorList (fun j => decide ((φ j).val = 1)) js <;> decide
              · have hm : (φ j).val % 2 = 1 := by rw [hval]
                have hd : decide ((φ j).val = 1) = true := by rw [hval]; decide
                simp only [hm, hd]; cases xorList (fun j => decide ((φ j).val = 1)) js <;> decide
        rw [finSumNat_getElem φ S, hgen S]
      constructor
      · intro h
        funext i
        have hi := h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        dsimp only [CSPConstraint.satisfiedBy, linRel] at hi
        rw [decide_eq_true_eq, hrow_eq i] at hi
        cases hL : f2MatVec (explicitExpanderMat n) (fun j => decide ((φ j).val = 1)) i <;>
          cases hR : expanderMod2RHS n i <;> simp [hL, hR] at hi ⊢
      · intro h c hc
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [CSPConstraint.satisfiedBy, linRel]
        rw [decide_eq_true_eq, hrow_eq i, congrFun h i]
        cases expanderMod2RHS n i <;> rfl
    exact Bool.eq_iff_iff.mpr hiff

/-- `expanderMod2CSP n` is unsatisfiable for every `n : Nat`. -/
theorem expanderMod2CSP_unsat (n : Nat) : CSPUnsat (expanderMod2CSP n) := by
  intro φ
  rw [expanderMod2CSP_eval_iff]
  exact expanderMod2CNF_unsat n _

/-- Explicit `CSP(linTemplate 3 8)` instance encoding `explicitExpanderMat n · y = expanderMod3RHS n`
over `𝔽₃` (with a contradictory arity-`0` constraint `0 = 1` at `n = 0`). -/
def expanderMod3CSP (n : Nat) : CSPInstance (linTemplate 3 8) n :=
  if _hn : n = 0 then
    { constraints :=
        [{ rel := linRel 3 0 ⟨1, by decide⟩
           rel_mem := linRel_mem_linTemplate (by decide) ⟨1, by decide⟩
           scope := Fin.elim0 }] }
  else
    { constraints :=
        (List.finRange (2 * n)).map fun i =>
          let S := rowSupport (explicitExpanderMat n) i
          let rhs : Fin 3 := ⟨(expanderMod3RHS n i).val, ZMod.val_lt _⟩
          { rel := linRel 3 S.length rhs
            rel_mem := linRel_mem_linTemplate (rowSupport_explicitExpander_le_8 n i) rhs
            scope := fun t => S[t.val] } }

/-- `expanderMod3CSP n` is unsatisfiable for every `n : Nat`. -/
theorem expanderMod3CSP_unsat (n : Nat) : CSPUnsat (expanderMod3CSP n) := by
  intro φ
  by_cases hn0 : n = 0
  · subst hn0
    simp [expanderMod3CSP, CSPInstance.eval, CSPConstraint.satisfiedBy, linRel, finSumNat]
  · cases hev : (expanderMod3CSP n).eval φ with
    | false => rfl
    | true =>
        exfalso
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        obtain ⟨hker, hrhs⟩ := expanderMod3Dual_spec hn1
        let x : Fin n → ZMod 3 := fun j => ((φ j).val : ZMod 3)
        have hmat : zmodRowEval (explicitExpanderMat n) x = expanderMod3RHS n := by
          funext i
          have hc := (CSPInstance.eval_eq_true_iff _ φ).mp hev
            _ (by simp only [expanderMod3CSP, hn0, ↓reduceDIte];
                  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
          dsimp only [CSPConstraint.satisfiedBy, linRel] at hc
          have hmod := of_decide_eq_true hc
          let S := rowSupport (explicitExpanderMat n) i
          have hfin_eq := finSumNat_getElem φ S
          have hz_sum : ∀ l : List (Fin n),
              (l.map fun j => ((φ j).val : ZMod 3)).sum = ((l.map fun j => (φ j).val).sum : ZMod 3) := by
            intro l; induction l with
            | nil => simp
            | cons j js ih => simp [ih]
          dsimp only [zmodRowEval, x]
          rw [hz_sum S, ← hfin_eq]
          apply ZMod.val_injective 3
          rw [ZMod.val_natCast, hmod]
        have h1 := zmodInner_rowEval_eq_colEval (explicitExpanderMat n) (expanderMod3Dual n) x
        rw [hmat, hrhs] at h1
        have h0 : zmodInner (zmodColEval (explicitExpanderMat n) (expanderMod3Dual n)) x = 0 := by
          dsimp only [zmodInner]
          rw [List.sum_eq_zero]
          intro v hv
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
          rw [hker j, zero_mul]
        rw [h0] at h1
        exact absurd h1 (by decide)

/-! ### Generic `QMLPoly` Boolean Substitution & Pushing `SoSPseudoExpectation` -/

/-- Substitute a Boolean-valued polynomial family `P : Fin N → QMLPoly M` into a monomial `m : Monomial N`. -/
def substMonoQML {M N : Nat} (P : Fin N → QMLPoly M) (m : Monomial N) : QMLPoly M :=
  m.vars.foldr (fun v acc => (P v).mul acc) (QMLPoly.one M)

/-- Substitute `P : Fin N → QMLPoly M` into a rational multilinear polynomial `q : QMLPoly N`. -/
def substQML {M N : Nat} (P : Fin N → QMLPoly M) (q : QMLPoly N) : QMLPoly M :=
  q.terms.foldr (fun mc acc => ((substMonoQML P mc.1).scale mc.2).add acc) (QMLPoly.zero M)

private theorem substMonoQML_maxDeg_le {M N B : Nat} (P : Fin N → QMLPoly M)
    (hB : ∀ v, (P v).maxDeg ≤ B) (m : Monomial N) :
    (substMonoQML P m).maxDeg ≤ B * m.deg := by
  dsimp only [substMonoQML, Monomial.deg]
  induction m.vars with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldr_cons, List.length_cons]
      have hmul := QMLPoly.maxDeg_mul_le (P v) (vs.foldr (fun v acc => (P v).mul acc) (QMLPoly.one M))
      have hv := hB v
      have hmul_eq : B * (vs.length + 1) = B * vs.length + B := by ring
      omega

/-- Degree bound for `substQML P q` under a degree-`≤ B` substitution `P`. -/
theorem substQML_maxDeg_le {M N B : Nat} (P : Fin N → QMLPoly M)
    (hB : ∀ v, (P v).maxDeg ≤ B) (q : QMLPoly N) :
    (substQML P q).maxDeg ≤ B * q.maxDeg := by
  dsimp only [substQML]
  have hgen : ∀ (ts : List (Monomial N × ℚ)) (D : Nat),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg ≤ D) →
      (ts.foldr (fun mc acc => ((substMonoQML P mc.1).scale mc.2).add acc) (QMLPoly.zero M)).maxDeg ≤
        B * D := by
    intro ts D hD
    induction ts with
    | nil =>
        rw [List.foldr_nil]
        simp only [QMLPoly.zero, QMLPoly.maxDeg, List.foldl_nil, Nat.zero_le]
    | cons mc rest ih =>
        simp only [List.foldr_cons]
        have hadd := QMLPoly.maxDeg_add_le ((substMonoQML P mc.1).scale mc.2)
          (rest.foldr (fun mc acc => ((substMonoQML P mc.1).scale mc.2).add acc) (QMLPoly.zero M))
        have hrest := ih (fun x hx => hD x (List.mem_cons_of_mem _ hx))
        have hhd : ((substMonoQML P mc.1).scale mc.2).maxDeg ≤ B * D := by
          by_cases hc : mc.2 = 0
          · rw [QMLPoly.maxDeg_le_iff]; intro x hx hnz
            simp only [QMLPoly.scale, hc, ↓reduceIte] at hx
            cases hx
          · exact Nat.le_trans (QMLPoly.maxDeg_scale_le mc.2 _)
              (Nat.le_trans (substMonoQML_maxDeg_le P hB mc.1)
                (Nat.mul_le_mul_left B (hD mc List.mem_cons_self hc)))
        omega
  exact hgen q.terms q.maxDeg fun mc hm hnz => QMLPoly.deg_le_maxDeg_of_mem hm hnz

/-- Semantic evaluation of `substQML P q` on `a : Assignment M` when `P` is `{0, 1}`-valued. -/
theorem evalQ_substQML {M N : Nat} (P : Fin N → QMLPoly M)
    (hbool : ∀ v a, (P v).evalQ a = 0 ∨ (P v).evalQ a = 1)
    (q : QMLPoly N) (a : Assignment M) :
    (substQML P q).evalQ a = q.evalQ (fun v => decide ((P v).evalQ a = 1)) := by
  let φ : Assignment N := fun v => decide ((P v).evalQ a = 1)
  have hmono : ∀ m : Monomial N, (substMonoQML P m).evalQ a = monoEvalQ m φ := by
    intro m
    dsimp only [substMonoQML, monoEvalQ, Monomial.eval]
    suffices hgen : ∀ vs : List (Fin N),
        (vs.foldr (fun v acc => (P v).mul acc) (QMLPoly.one M)).evalQ a =
          if vs.all φ then 1 else 0 from hgen m.vars
    intro vs
    induction vs with
    | nil => simp
    | cons v vs ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_mul, ih, List.all_cons]
        rcases hbool v a with h0 | h1
        · have hf : φ v = false := by dsimp only [φ]; rw [h0]; decide
          simp [h0, hf]
        · have ht : φ v = true := by dsimp only [φ]; rw [h1]; decide
          simp [h1, ht]
  dsimp only [substQML]
  rw [QMLPoly.evalQ_eq_evalLinearQ]
  have hgen : ∀ ts : List (Monomial N × ℚ),
      (ts.foldr (fun mc acc => ((substMonoQML P mc.1).scale mc.2).add acc) (QMLPoly.zero M)).evalQ a =
        ratSum ts (fun mc => mc.2 * monoEvalQ mc.1 φ) := by
    intro ts
    induction ts with
    | nil => simp [QMLPoly.evalQ_zero, ratSum_nil]
    | cons mc rest ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, hmono, ih, ratSum_cons]
  exact hgen q.terms

private theorem evalLinearQ_substQML_eq {M N : Nat} (μ : Monomial M → ℚ)
    (P : Fin N → QMLPoly M) (q : QMLPoly N) :
    evalLinearQ (fun m => evalLinearQ μ (substMonoQML P m)) q =
      evalLinearQ μ (substQML P q) := by
  dsimp only [evalLinearQ, substQML]
  suffices hgen : ∀ ts : List (Monomial N × ℚ),
      ratSum ts (fun mc => mc.2 * evalLinearQ μ (substMonoQML P mc.1)) =
        evalLinearQ μ (ts.foldr (fun mc acc => ((substMonoQML P mc.1).scale mc.2).add acc)
          (QMLPoly.zero M)) from hgen q.terms
  intro ts
  induction ts with
  | nil => simp [ratSum_nil, evalLinearQ_zero]
  | cons mc rest ih =>
      simp only [ratSum_cons, List.foldr_cons, evalLinearQ_add, evalLinearQ_scale, ih]

private theorem substQML_mul_equiv {M N : Nat} (P : Fin N → QMLPoly M)
    (hbool : ∀ v a, (P v).evalQ a = 0 ∨ (P v).evalQ a = 1) (p q : QMLPoly N) :
    (substQML P (p.mul q)).Equiv ((substQML P p).mul (substQML P q)) := by
  apply qmlPoly_equiv_of_evalQ_eq
  intro a
  simp only [QMLPoly.evalQ_mul, evalQ_substQML P hbool]

/-- **General `SoSPseudoExpectation` Pullback (`pullbackSoSPseudoExpectation`):**
Given `E : SoSPseudoExpectation D F_base` and a `{0, 1}`-valued degree-`≤ B` substitution
`P : Fin N → QMLPoly M` (`1 ≤ B`) such that for every `c ∈ F_big` and every `r` with
`2 * r.maxDeg + c.length ≤ D / B`, `0 ≤ evalLinearQ E.mono (((substQML P r).mul (substQML P r)).mul
(substQML P (QMLPoly.ofClause c)))`, yields `SoSPseudoExpectation (D / B) F_big`. -/
noncomputable def pullbackSoSPseudoExpectation {M N D B : Nat} {F_base : CNF M} {F_big : CNF N}
    (E : SoSPseudoExpectation D F_base) (P : Fin N → QMLPoly M)
    (hB : ∀ v, (P v).maxDeg ≤ B)
    (hbool : ∀ v a, (P v).evalQ a = 0 ∨ (P v).evalQ a = 1)
    (hax : ∀ c ∈ F_big, ∀ r : QMLPoly N, 2 * r.maxDeg + clauseAxDeg c ≤ D / B →
      0 ≤ evalLinearQ E.mono (((substQML P r).mul (substQML P r)).mul
        (substQML P (QMLPoly.ofClause c)))) :
    SoSPseudoExpectation (D / B) F_big where
  mono := fun m => evalLinearQ E.mono (substMonoQML P m)
  norm_one := by
    have h1 : substMonoQML P (Monomial.one N) = QMLPoly.one M := rfl
    rw [evalLinearQ_one, h1]
    exact E.norm_one
  sq_nonneg q hq := by
    rw [evalLinearQ_substQML_eq, evalLinearQ_eq_of_equiv _ (substQML_mul_equiv P hbool q q)]
    refine E.sq_nonneg (substQML P q) ?_
    have h1 := substQML_maxDeg_le P hB q
    have hmul : 2 * (B * q.maxDeg) ≤ D := by
      have hdiv : B * (D / B) ≤ D := Nat.mul_div_le D B
      calc 2 * (B * q.maxDeg) = B * (2 * q.maxDeg) := by ring
        _ ≤ B * (D / B) := Nat.mul_le_mul_left B hq
        _ ≤ D := hdiv
    omega
  axiom_nonneg c hc r hr := by
    rw [evalLinearQ_substQML_eq]
    have heq : (substQML P ((r.mul r).mul (QMLPoly.ofClause c))).Equiv
        (((substQML P r).mul (substQML P r)).mul (substQML P (QMLPoly.ofClause c))) := by
      apply qmlPoly_equiv_of_evalQ_eq
      intro a
      simp only [QMLPoly.evalQ_mul, evalQ_substQML P hbool]
    rw [evalLinearQ_eq_of_equiv _ heq]
    exact hax c hc r hr

private theorem map_finRange_lit_zipWith {n : Nat} :
    ∀ (vs : List (Fin n)) (g : Fin vs.length → Bool),
      (List.finRange vs.length).map (fun k => (⟨vs[k.val], g k⟩ : Lit n)) =
        List.zipWith Lit.mk vs ((List.finRange vs.length).map g) := by
  intro vs g
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp

/-- Concrete `SoSPseudoExpectation` for `cspToCNF (expanderMod2CSP n)` (`n ≥ 12080`) of degree
`2 * ((n / 604 - 1) / 2) - 16`, pulled back from `explicitExpander_sos_pseudoExpectation` via the
degree-`1` encoding `x_{j, 0} ↦ 1 - y_j, x_{j, 1} ↦ y_j`. -/
noncomputable def expanderMod2CSP_sos_pseudoExpectation (n : Nat) (hn : 12080 ≤ n) :
    SoSPseudoExpectation (2 * ((n / 604 - 1) / 2) - 16) (cspToCNF (expanderMod2CSP n)) := by
  let E := explicitExpander_sos_pseudoExpectation n hn (expanderMod2RHS n)
  let P : Fin (n * 2) → QMLPoly n := fun w =>
    let jv := decodeHomVar (by decide : 0 < 2) w
    if jv.2.val = 0 then QMLPoly.ofLit ⟨jv.1, false⟩ else QMLPoly.ofLit ⟨jv.1, true⟩
  have hP1 : ∀ w, (P w).maxDeg ≤ 1 := fun w => by
    dsimp only [P]; split_ifs <;> exact QMLPoly.maxDeg_ofLit_le _
  have hPbool : ∀ w a, (P w).evalQ a = 0 ∨ (P w).evalQ a = 1 := fun w a => by
    dsimp only [P]
    split_ifs <;>
    · rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.litPoly_eval]
      cases Lit.eval _ a <;> simp
  have hD_eq : (2 * ((n / 604 - 1) / 2) - 16) / 1 = 2 * ((n / 604 - 1) / 2) - 16 := Nat.div_one _
  rw [← hD_eq]
  refine pullbackSoSPseudoExpectation E P hP1 hPbool ?_
  intro c hc r hr
  rw [hD_eq] at hr
  have hzero_case : (∀ a : Assignment n, (substQML P (QMLPoly.ofClause c)).evalQ a = 0) →
      0 ≤ evalLinearQ E.mono (((substQML P r).mul (substQML P r)).mul
        (substQML P (QMLPoly.ofClause c))) := by
    intro h0
    have heq : (((substQML P r).mul (substQML P r)).mul (substQML P (QMLPoly.ofClause c))).Equiv
        (QMLPoly.zero n) := by
      apply qmlPoly_equiv_of_evalQ_eq
      intro a; rw [QMLPoly.evalQ_mul, h0 a, mul_zero, QMLPoly.evalQ_zero]
    rw [evalLinearQ_eq_of_equiv _ heq, evalLinearQ_zero]
  have hdec_val : ∀ (j : Fin n) (a : Assignment n),
      (P (cspVar j ⟨0, by decide⟩)).evalQ a = (if a j then 0 else 1) ∧
      (P (cspVar j ⟨1, by decide⟩)).evalQ a = (if a j then 1 else 0) := by
    intro j a
    have h0 : decodeHomVar (by decide : 0 < 2) (cspVar j ⟨0, by decide⟩) = (j, ⟨0, by decide⟩) :=
      decodeHomVar_cspVar (by decide) j ⟨0, by decide⟩
    have h1 : decodeHomVar (by decide : 0 < 2) (cspVar j ⟨1, by decide⟩) = (j, ⟨1, by decide⟩) :=
      decodeHomVar_cspVar (by decide) j ⟨1, by decide⟩
    dsimp only [P]
    rw [h0, h1]
    simp only [↓reduceIte, show ((1 : Nat) = 0) ↔ False by decide,
      QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.litPoly_eval, Lit.eval]
    by_cases ha : a j = true <;> simp [ha]
  have hphi_eq : ∀ (a : Assignment n) (j : Fin n) (b : Fin 2),
      decide ((P (homVar j b)).evalQ a = 1) = decide (b.val = if a j then 1 else 0) := by
    intro a j b
    have hdv := hdec_val j a
    fin_cases b
    · rw [show homVar j ⟨0, by decide⟩ = cspVar j ⟨0, by decide⟩ from rfl, hdv.1]
      cases a j <;> decide
    · rw [show homVar j ⟨1, by decide⟩ = cspVar j ⟨1, by decide⟩ from rfl, hdv.2]
      cases a j <;> decide
  dsimp only [cspToCNF, homCNF] at hc
  rcases List.mem_append.mp hc with hdom_uniq | hforb
  · rcases List.mem_append.mp hdom_uniq with hdom | huniq
    · -- Domain clause `[+x_{j, 0}, +x_{j, 1}]` evaluates to `0` everywhere!
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hdom
      apply hzero_case
      intro a
      rw [evalQ_substQML P hPbool]
      have hfr2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
      rw [hfr2]
      dsimp only [QMLPoly.ofClause]
      rw [QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.clausePoly_eval_eq]
      have h0 := hphi_eq a j ⟨0, by decide⟩
      have h1 := hphi_eq a j ⟨1, by decide⟩
      simp only [List.map_cons, List.map_nil, ThresholdAndNaturalProofsFrontier.intSum,
        List.foldl_cons, List.foldl_nil, Lit.eval, beq_iff_eq, h0, h1]
      cases a j <;> norm_num
    · -- Uniqueness clause `[¬x_{j, a₀}, ¬x_{j, b₀}]` (`a₀ ≠ b₀` in `Fin 2`) evaluates to `0`!
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp huniq
      obtain ⟨a₀, _, ha₀⟩ := List.mem_flatMap.mp hj
      obtain ⟨b₀, hb₀_f, rfl⟩ := List.mem_map.mp ha₀
      have hne : a₀ ≠ b₀ := of_decide_eq_true (List.mem_filter.mp hb₀_f).2
      apply hzero_case
      intro a
      rw [evalQ_substQML P hPbool]
      have h0 := hphi_eq a j ⟨0, by decide⟩
      have h1 := hphi_eq a j ⟨1, by decide⟩
      dsimp only [QMLPoly.ofClause]
      rw [QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.clausePoly_eval_eq]
      fin_cases a₀ <;> fin_cases b₀
      · exact absurd rfl hne
      · simp only [ThresholdAndNaturalProofsFrontier.intSum, List.foldl_cons, List.foldl_nil,
          Lit.eval, beq_iff_eq, h0, h1]
        cases a j <;> norm_num
      · simp only [ThresholdAndNaturalProofsFrontier.intSum, List.foldl_cons, List.foldl_nil,
          Lit.eval, beq_iff_eq, h0, h1]
        cases a j <;> norm_num
      · exact absurd rfl hne
  · -- Forbidden-tuple clause of row `i`: equals `QMLPoly.ofClause c'` for a clause `c'` of `f2LinearSystemCNF`!
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hforb
    dsimp only [cspToRelHom] at ht
    obtain ⟨con, hcon, ht_con⟩ := List.mem_flatMap.mp ht
    have hn0 : n ≠ 0 := by omega
    simp only [expanderMod2CSP, hn0, ↓reduceDIte] at hcon
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcon
    obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
    let S := rowSupport (explicitExpanderMat n) i
    let cl : Clause (n * 2) := (((List.finRange S.length).map fun i_1 => (S[i_1.val], τ i_1)).map
      fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 2)))
    let c' : Clause n := (List.finRange S.length).map fun k =>
      ⟨S[k.val], decide ((τ k).val = 0)⟩
    have hτ_false : (linRel 2 S.length (if expanderMod2RHS n i then ⟨1, by decide⟩ else ⟨0, by decide⟩)).holds τ =
        false := by
      have hb := (List.mem_filter.mp hτ_f).2
      cases hr' : (linRel 2 S.length _).holds τ with
      | false => rfl
      | true => rw [hr'] at hb; cases hb
    have hc'_in : c' ∈ f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
      rw [f2LinearSystemCNF, List.mem_flatMap]
      refine ⟨i, List.mem_finRange i, ?_⟩
      -- Every parity clause of length `S.length` with wrong parity belongs to `parityClausesAux S (b i)`!
      have hmem_aux : ∀ (vs : List (Fin n)) (signs : List Bool) (tgt : Bool),
          vs.length = signs.length →
          (signs.count false % 2 == if tgt then 1 else 0) = false →
          List.zipWith Lit.mk vs signs ∈ parityClausesAux vs tgt := by
        intro vs
        induction vs with
        | nil =>
            intro signs tgt hlen hpar
            cases signs with
            | nil =>
                cases tgt <;> simp [parityClausesAux] at hpar ⊢
            | cons _ _ => simp at hlen
        | cons v rest ih =>
            intro signs tgt hlen hpar
            cases signs with
            | nil => simp at hlen
            | cons s ss =>
                dsimp only [List.zipWith, parityClausesAux]
                rw [List.mem_append, List.mem_map, List.mem_map]
                cases s with
                | false =>
                    left
                    refine ⟨List.zipWith Lit.mk rest ss, ih ss (!tgt) (by simpa using hlen) ?_, rfl⟩
                    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hpar
                    cases tgt <;> simp at hpar ⊢ <;> omega
                | true =>
                    right
                    refine ⟨List.zipWith Lit.mk rest ss, ih ss tgt (by simpa using hlen) ?_, rfl⟩
                    simp only [List.count_cons, show (true == false) = false by decide,
                      Bool.false_eq_true, ↓reduceIte] at hpar
                    exact hpar
      let signs : List Bool := (List.finRange S.length).map fun k => decide ((τ k).val = 0)
      have hc'_zip : c' = List.zipWith Lit.mk S signs :=
        map_finRange_lit_zipWith S (fun k => decide ((τ k).val = 0))
      rw [hc'_zip]
      refine hmem_aux S signs (expanderMod2RHS n i) ?_ ?_
      · dsimp only [signs]; exact ((List.length_map _).trans List.length_finRange).symm
      have hcnt : signs.count false = finSumNat τ := by
        dsimp only [signs, finSumNat]
        have hgen : ∀ l : List (Fin S.length),
            (l.map fun k => decide ((τ k).val = 0)).count false = (l.map fun k => (τ k).val).sum := by
          intro l
          induction l with
          | nil => rfl
          | cons x ks ih =>
              dsimp only [List.map]
              simp only [List.count_cons, List.sum_cons, ih]
              have hlt : (τ x).val < 2 := (τ x).isLt
              have h01 : (τ x).val = 0 ∨ (τ x).val = 1 := by omega
              rcases h01 with h0 | h1
              · have h0' : (τ x : Nat) = 0 := h0
                simp [h0']
              · have h1' : (τ x : Nat) = 1 := h1
                simp [h1']; omega
        exact hgen (List.finRange S.length)
      rw [hcnt]
      dsimp only [linRel] at hτ_false
      rw [decide_eq_false_iff_not] at hτ_false
      by_cases hbi : expanderMod2RHS n i = true
      · simp only [hbi, ↓reduceIte] at hτ_false ⊢
        rw [beq_eq_false_iff_ne]
        exact hτ_false
      · have hbf : expanderMod2RHS n i = false := Bool.eq_false_iff.mpr hbi
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hτ_false ⊢
        rw [beq_eq_false_iff_ne]
        exact hτ_false
    have heq_cl : (substQML P (QMLPoly.ofClause cl)).Equiv (QMLPoly.ofClause c') := by
      apply qmlPoly_equiv_of_evalQ_eq
      intro a
      rw [evalQ_substQML P hPbool]
      dsimp only [QMLPoly.ofClause]
      rw [QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.clausePoly_eval_eq,
        SheraliAdamsCore.clausePoly_eval_eq]
      congr 1; congr 1
      have hc_lits : cl = (List.finRange S.length).map fun k =>
          (⟨homVar S[k.val] (τ k), false⟩ : Lit (n * 2)) :=
        List.map_map.trans (List.map_congr_left fun _ _ => rfl)
      rw [hc_lits]
      dsimp only [c', ThresholdAndNaturalProofsFrontier.intSum]
      have hfold : ∀ (l : List (Fin S.length)) (init : Int),
          (l.map fun k => (⟨homVar S[k.val] (τ k), false⟩ : Lit (n * 2))).foldl
            (fun acc l₀ => acc + if l₀.eval (fun v => decide ((P v).evalQ a = 1)) = true
              then 1 else 0) init =
          (l.map fun k => (⟨S[k.val], decide ((τ k).val = 0)⟩ : Lit n)).foldl
            (fun acc l₀ => acc + if l₀.eval a = true then 1 else 0) init := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons x ks ih =>
            intro init
            have hlt_eq : (⟨homVar S[x.val] (τ x), false⟩ : Lit (n * 2)).eval
                (fun v => decide ((P v).evalQ a = 1)) =
                (⟨S[x.val], decide ((τ x).val = 0)⟩ : Lit n).eval a := by
              have hpk := hphi_eq a S[x.val] (τ x)
              simp only [Lit.eval, beq_iff_eq, hpk]
              have hlt : (τ x).val < 2 := (τ x).isLt
              have h01 : (τ x).val = 0 ∨ (τ x).val = 1 := by omega
              rcases h01 with h0 | h1
              · rw [h0]; cases ha : a S[x.val] <;> decide
              · rw [h1]; cases ha : a S[x.val] <;> decide
            dsimp only [List.map, List.foldl]
            rw [hlt_eq]
            exact ih _
      exact hfold (List.finRange S.length) 0
    have heq_prod : (((substQML P r).mul (substQML P r)).mul
        (substQML P (QMLPoly.ofClause cl))).Equiv
        (((substQML P r).mul (substQML P r)).mul (QMLPoly.ofClause c')) := by
      apply qmlPoly_equiv_of_evalQ_eq
      intro a
      simp only [QMLPoly.evalQ_mul, QMLPoly.evalQ_eq_of_equiv heq_cl a]
    change 0 ≤ evalLinearQ E.mono (((substQML P r).mul (substQML P r)).mul (substQML P (QMLPoly.ofClause cl)))
    rw [evalLinearQ_eq_of_equiv _ heq_prod]
    refine E.axiom_nonneg c' hc'_in (substQML P r) ?_
    have hr1 := substQML_maxDeg_le P hP1 r
    have hcl_eq : c'.length = cl.length := by
      have h1 : c'.length = S.length := (List.length_map _).trans List.length_finRange
      have h2 : cl.length = S.length :=
        (List.length_map _).trans ((List.length_map _).trans List.length_finRange)
      exact h1.trans h2.symm
    have hax_eq : clauseAxDeg c' = clauseAxDeg cl := by
      dsimp only [clauseAxDeg]
      by_cases hc0 : c' = []
      · have h2 : cl = [] := by
          rw [← List.length_eq_zero_iff, ← hcl_eq, List.length_eq_zero_iff]; exact hc0
        simp [hc0, h2]
      · have h2 : cl ≠ [] := by
          intro hnil
          apply hc0
          rw [← List.length_eq_zero_iff, hcl_eq, hnil]; rfl
        simp [hc0, h2]
    have hr_deg : 2 * r.maxDeg + clauseAxDeg cl ≤ 2 * ((n / 604 - 1) / 2) - 16 := by assumption
    rw [hax_eq]
    omega

/-! ### Pure-`ℚ` Cyclotomic `ℚ(ω)` Grigoriev–Schoenebeck `SoSPseudoExpectation` for `expanderMod3CSP n` -/

/-- Exact rational representation `a + b ω` of the Eisenstein cyclotomic field `ℚ(ω)` (`ω² = -1 - ω`,
`ω³ = 1`), keeping all `Mod_3` Fourier SoS calculations purely over `ℚ` with zero complex analysis. -/
@[ext]
structure QOmega where
  -- Rational constant term `a` of `a + b ω`.
  re : ℚ
  -- Rational `ω`-coefficient `b` of `a + b ω`.
  im : ℚ
  deriving DecidableEq

private def QOmega.zero : QOmega := ⟨0, 0⟩
private def QOmega.one : QOmega := ⟨1, 0⟩
private def QOmega.ofQ (q : ℚ) : QOmega := ⟨q, 0⟩
private def QOmega.add (x y : QOmega) : QOmega := ⟨x.re + y.re, x.im + y.im⟩
private def QOmega.neg (x : QOmega) : QOmega := ⟨-x.re, -x.im⟩
private def QOmega.mul (x y : QOmega) : QOmega :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩
private def QOmega.conj (x : QOmega) : QOmega := ⟨x.re - x.im, -x.im⟩
private def QOmega.normQ (x : QOmega) : ℚ := x.re * x.re - x.re * x.im + x.im * x.im

private instance : CommRing QOmega where
  zero := QOmega.zero
  one := QOmega.one
  add := QOmega.add
  neg := QOmega.neg
  sub x y := QOmega.add x (QOmega.neg y)
  mul := QOmega.mul
  add_assoc a b c := by
    cases a; cases b; cases c; change QOmega.add (QOmega.add _ _) _ = QOmega.add _ (QOmega.add _ _)
    ext <;> dsimp [QOmega.add] <;> ring
  zero_add a := by
    cases a; change QOmega.add QOmega.zero _ = _
    ext <;> dsimp [QOmega.add, QOmega.zero] <;> ring
  add_zero a := by
    cases a; change QOmega.add _ QOmega.zero = _
    ext <;> dsimp [QOmega.add, QOmega.zero] <;> ring
  add_comm a b := by
    cases a; cases b; change QOmega.add _ _ = QOmega.add _ _
    ext <;> dsimp [QOmega.add] <;> ring
  neg_add_cancel a := by
    cases a; change QOmega.add (QOmega.neg _) _ = QOmega.zero
    ext <;> dsimp [QOmega.add, QOmega.neg, QOmega.zero] <;> ring
  sub_eq_add_neg _ _ := rfl
  nsmul := fun n x => ⟨(n : ℚ) * x.re, (n : ℚ) * x.im⟩
  nsmul_zero := by intro x; ext <;> change ((0 : Nat) : ℚ) * _ = (0 : ℚ) <;> simp
  nsmul_succ := by
    intro n x; ext <;> change ((n + 1 : Nat) : ℚ) * _ = ((n : Nat) : ℚ) * _ + _ <;>
      simp only [Nat.cast_add, Nat.cast_one] <;> ring
  zsmul := fun n x => ⟨(n : ℚ) * x.re, (n : ℚ) * x.im⟩
  zsmul_zero' := by intro x; ext <;> change ((0 : Int) : ℚ) * _ = (0 : ℚ) <;> simp
  zsmul_succ' := by
    intro n x; ext <;>
      change ((Int.ofNat n.succ : Int) : ℚ) * _ = ((Int.ofNat n : Int) : ℚ) * _ + _ <;>
      simp only [Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one, Int.cast_natCast] <;> ring
  zsmul_neg' := by
    intro n x; ext <;> change ((Int.negSucc n : ℚ) * _) = -(((n.succ : Nat) : ℚ) * _) <;>
      push_cast <;> ring
  mul_assoc a b c := by
    cases a; cases b; cases c; change QOmega.mul (QOmega.mul _ _) _ = QOmega.mul _ (QOmega.mul _ _)
    ext <;> dsimp [QOmega.mul] <;> ring
  one_mul a := by
    cases a; change QOmega.mul QOmega.one _ = _
    ext <;> dsimp [QOmega.mul, QOmega.one] <;> ring
  mul_one a := by
    cases a; change QOmega.mul _ QOmega.one = _
    ext <;> dsimp [QOmega.mul, QOmega.one] <;> ring
  mul_comm a b := by
    cases a; cases b; change QOmega.mul _ _ = QOmega.mul _ _
    ext <;> dsimp [QOmega.mul] <;> ring
  left_distrib a b c := by
    cases a; cases b; cases c; change QOmega.mul _ (QOmega.add _ _) = QOmega.add (QOmega.mul _ _) (QOmega.mul _ _)
    ext <;> dsimp [QOmega.mul, QOmega.add] <;> ring
  right_distrib a b c := by
    cases a; cases b; cases c; change QOmega.mul (QOmega.add _ _) _ = QOmega.add (QOmega.mul _ _) (QOmega.mul _ _)
    ext <;> dsimp [QOmega.mul, QOmega.add] <;> ring
  zero_mul a := by
    cases a; change QOmega.mul QOmega.zero _ = QOmega.zero
    ext <;> dsimp [QOmega.mul, QOmega.zero] <;> ring
  mul_zero a := by
    cases a; change QOmega.mul _ QOmega.zero = QOmega.zero
    ext <;> dsimp [QOmega.mul, QOmega.zero] <;> ring

@[simp] private theorem qomega_zero_re : (0 : QOmega).re = 0 := rfl
@[simp] private theorem qomega_zero_im : (0 : QOmega).im = 0 := rfl
@[simp] private theorem qomega_one_re : (1 : QOmega).re = 1 := rfl
@[simp] private theorem qomega_one_im : (1 : QOmega).im = 0 := rfl
@[simp] private theorem qomega_ofQ_re (q : ℚ) : (QOmega.ofQ q).re = q := rfl
@[simp] private theorem qomega_ofQ_im (q : ℚ) : (QOmega.ofQ q).im = 0 := rfl
@[simp] private theorem qomega_add_re (x y : QOmega) : (x + y).re = x.re + y.re := rfl
@[simp] private theorem qomega_add_im (x y : QOmega) : (x + y).im = x.im + y.im := rfl
@[simp] private theorem qomega_neg_re (x : QOmega) : (-x).re = -x.re := rfl
@[simp] private theorem qomega_neg_im (x : QOmega) : (-x).im = -x.im := rfl
@[simp] private theorem qomega_sub_re (x y : QOmega) : (x - y).re = x.re - y.re := by
  change x.re + -y.re = x.re - y.re; ring
@[simp] private theorem qomega_sub_im (x y : QOmega) : (x - y).im = x.im - y.im := by
  change x.im + -y.im = x.im - y.im; ring
@[simp] private theorem qomega_mul_re (x y : QOmega) :
    (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private theorem qomega_mul_im (x y : QOmega) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] private theorem qomega_conj_re (x : QOmega) : x.conj.re = x.re - x.im := rfl
@[simp] private theorem qomega_conj_im (x : QOmega) : x.conj.im = -x.im := rfl

private theorem qomega_normQ_nonneg (x : QOmega) : 0 ≤ x.normQ := by
  dsimp only [QOmega.normQ]
  have h : x.re * x.re - x.re * x.im + x.im * x.im =
      (2 * x.re - x.im) ^ 2 / 4 + 3 * x.im ^ 2 / 4 := by ring
  rw [h]
  positivity

private theorem qomega_mul_conj_re (x : QOmega) : (x * x.conj).re = x.normQ := by
  simp only [qomega_mul_re, qomega_conj_re, qomega_conj_im, QOmega.normQ]; ring

private theorem qomega_conj_add (x y : QOmega) : (x + y).conj = x.conj + y.conj := by
  ext <;> simp <;> ring

private theorem qomega_conj_mul (x y : QOmega) : (x * y).conj = x.conj * y.conj := by
  ext <;> simp <;> ring

private theorem qomega_conj_sum {ι : Type*} (s : Finset ι) (f : ι → QOmega) :
    (∑ i ∈ s, f i).conj = ∑ i ∈ s, (f i).conj := by
  induction s using Finset.induction with
  | empty => ext <;> change _ = (0 : ℚ) <;> simp [QOmega.conj, Zero.zero, QOmega.zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qomega_conj_add, ih]

private theorem qomega_re_sum {ι : Type*} (s : Finset ι) (f : ι → QOmega) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction with
  | empty => rfl
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

private theorem qomega_ofQ_mul (q : ℚ) (x : QOmega) :
    (QOmega.ofQ q * x).re = q * x.re ∧ (QOmega.ofQ q * x).im = q * x.im := by
  cases x
  constructor
  · change (QOmega.mul (QOmega.ofQ q) _).re = _; dsimp only [QOmega.mul, QOmega.ofQ]; ring
  · change (QOmega.mul (QOmega.ofQ q) _).im = _; dsimp only [QOmega.mul, QOmega.ofQ]; ring

private def omegaPow (k : ZMod 3) : QOmega :=
  match k.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

private theorem zmod3_cases_m3 (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hv : x.val < 3 := ZMod.val_lt x
  have h3 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · exact Or.inl (ZMod.val_injective 3 h0)
  · exact Or.inr (Or.inl (ZMod.val_injective 3 h1))
  · exact Or.inr (Or.inr (ZMod.val_injective 3 h2))

private theorem omegaPow_zero : omegaPow 0 = 1 := rfl

private theorem omegaPow_add (a b : ZMod 3) : omegaPow (a + b) = omegaPow a * omegaPow b := by
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  rcases zmod3_cases_m3 a with rfl | rfl | rfl <;>
    rcases zmod3_cases_m3 b with rfl | rfl | rfl <;>
    · ext <;>
        simp only [omegaPow, qomega_mul_re, qomega_mul_im,
          show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) + 2 = 0 by decide,
          show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide,
          add_zero, zero_add, hv0, hv1, hv2] <;>
        norm_num

private theorem omegaPow_conj (a : ZMod 3) : (omegaPow a).conj = omegaPow (-a) := by
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  rcases zmod3_cases_m3 a with rfl | rfl | rfl <;>
    · ext <;>
        simp only [omegaPow, qomega_conj_re, qomega_conj_im,
          neg_zero, show -(1 : ZMod 3) = 2 by decide, show -(2 : ZMod 3) = 1 by decide,
          hv0, hv1, hv2] <;>
        norm_num

private theorem sum_omegaPow_mul (c : ZMod 3) :
    (∑ a : ZMod 3, omegaPow (c * a)) = if c = 0 then QOmega.ofQ 3 else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have h12 : Finset.sum ({0, 1, 2} : Finset (ZMod 3)) (fun a => omegaPow (c * a)) =
      omegaPow (c * 0) + (omegaPow (c * 1) + omegaPow (c * 2)) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [huniv, h12]
  rcases zmod3_cases_m3 c with rfl | rfl | rfl
  · simp only [↓reduceIte, zero_mul, omegaPow, hv0]
    ext
    · simp; norm_num
    · simp
  · have hne : (1 : ZMod 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, one_mul, mul_zero, omegaPow, hv0, hv1, hv2]
    ext <;> simp
  · have hne : (2 : ZMod 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, mul_zero, show (2 : ZMod 3) * 1 = 2 by decide,
      show (2 : ZMod 3) * 2 = 1 by decide, omegaPow, hv0, hv1, hv2]
    ext <;> simp

private def vecWt3 {k : Nat} (v : Fin k → ZMod 3) : Nat :=
  (Finset.univ.filter fun i : Fin k => v i ≠ 0).card

private theorem vecWt3_zero {k : Nat} : vecWt3 (fun _ : Fin k => (0 : ZMod 3)) = 0 := by
  simp [vecWt3]

private theorem vecWt3_neg {k : Nat} (v : Fin k → ZMod 3) : vecWt3 (fun i => -v i) = vecWt3 v := by
  dsimp only [vecWt3]; congr 1; ext i; simp

private theorem vecWt3_add_le {k : Nat} (u v : Fin k → ZMod 3) :
    vecWt3 (fun i => u i + v i) ≤ vecWt3 u + vecWt3 v := by
  dsimp only [vecWt3]
  have hsub : (Finset.univ.filter fun i : Fin k => u i + v i ≠ 0) ⊆
      (Finset.univ.filter fun i : Fin k => u i ≠ 0) ∪
      (Finset.univ.filter fun i : Fin k => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi ⊢
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, add_zero])
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem vecWt3_sub_le {k : Nat} (u v : Fin k → ZMod 3) :
    vecWt3 (fun i => u i - v i) ≤ vecWt3 u + vecWt3 v := by
  have heq : (fun i => u i - v i) = (fun i => u i + (-v i)) := funext fun i => sub_eq_add_neg _ _
  rw [heq, ← vecWt3_neg v]
  exact vecWt3_add_le u (fun i => -v i)

private def zmod3Dot {k : Nat} (u v : Fin k → ZMod 3) : ZMod 3 :=
  ∑ i : Fin k, u i * v i

private def zmod3ColSum {m n : Nat} (M : F2Matrix m n) (lam : Fin m → ZMod 3) : Fin n → ZMod 3 :=
  fun j => ∑ i : Fin m, if M i j then lam i else 0

private theorem zmod3ColSum_zero {m n : Nat} (M : F2Matrix m n) :
    zmod3ColSum M (fun _ => 0) = fun _ => 0 := by
  funext j; simp [zmod3ColSum]

private theorem zmod3ColSum_add {m n : Nat} (M : F2Matrix m n) (u v : Fin m → ZMod 3) :
    zmod3ColSum M (fun i => u i + v i) = fun j => zmod3ColSum M u j + zmod3ColSum M v j := by
  funext j; dsimp only [zmod3ColSum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by cases M i j <;> simp

private theorem zmod3ColSum_sub {m n : Nat} (M : F2Matrix m n) (u v : Fin m → ZMod 3) :
    zmod3ColSum M (fun i => u i - v i) = fun j => zmod3ColSum M u j - zmod3ColSum M v j := by
  funext j; dsimp only [zmod3ColSum]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by cases M i j <;> simp

private theorem zmod3ColSum_neg {m n : Nat} (M : F2Matrix m n) (u : Fin m → ZMod 3) :
    zmod3ColSum M (fun i => -u i) = fun j => -zmod3ColSum M u j := by
  funext j; dsimp only [zmod3ColSum]; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by cases M i j <;> simp

private theorem zmod3ColSum_single {m n : Nat} (M : F2Matrix m n) (i₀ : Fin m) (c : ZMod 3) :
    zmod3ColSum M (fun i => if i = i₀ then c else 0) = fun j => if M i₀ j then c else 0 := by
  funext j; dsimp only [zmod3ColSum]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private theorem boundary_zmod3ColSum_wt_lb {m n r c : Nat} {M : F2Matrix m n}
    (hbe : IsBoundaryExpander M r c) {lam : Fin m → ZMod 3} (hwt : vecWt3 lam ≤ r) :
    c * vecWt3 lam ≤ vecWt3 (zmod3ColSum M lam) := by
  let I : List (Fin m) := (List.finRange m).filter fun i => decide (lam i ≠ 0)
  have hI_nd : I.Nodup := (List.nodup_finRange m).filter _
  have hI_len : I.length = vecWt3 lam := by
    dsimp only [I, vecWt3]
    rw [← List.toFinset_card_of_nodup hI_nd]
    congr 1; ext i; simp [I, ne_eq]
  have hexp := hbe I hI_nd (by omega)
  have huniq_nd : (uniqueNeighbors M I).Nodup := (List.nodup_finRange n).filter _
  have hsub : (uniqueNeighbors M I).toFinset ⊆
      Finset.univ.filter (fun j : Fin n => zmod3ColSum M lam j ≠ 0) := by
    intro j hj
    rw [List.mem_toFinset] at hj
    obtain ⟨i₀, hi₀_I, hMi₀, hother, _⟩ := uniqueNeighbor_unique_row M hj
    have hlam0 : lam i₀ ≠ 0 := of_decide_eq_true (List.mem_filter.mp hi₀_I).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    have hval : zmod3ColSum M lam j = lam i₀ := by
      dsimp only [zmod3ColSum]
      rw [Finset.sum_eq_single i₀]
      · simp [hMi₀]
      · intro i _ hne
        by_cases hli : lam i = 0
        · simp [hli]
        · have hiI : i ∈ I := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hli⟩
          simp [hother i hiI hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hval]; exact hlam0
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup huniq_nd] at hcard
  exact le_trans (by rw [← hI_len]; exact hexp) hcard

private def enc3 {n : Nat} (a : Fin n → ZMod 3) : Assignment (n * 3) :=
  encodeCSPAssign (d := 3) (fun j => ⟨(a j).val, ZMod.val_lt (a j)⟩)

private def chi3 {n : Nat} (V a : Fin n → ZMod 3) : QOmega :=
  omegaPow (zmod3Dot V a)

private theorem chi3_add_left {n : Nat} (U V a : Fin n → ZMod 3) :
    chi3 (fun j => U j + V j) a = chi3 U a * chi3 V a := by
  dsimp only [chi3, zmod3Dot]
  rw [← omegaPow_add]; congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => add_mul _ _ _

private theorem chi3_neg_left {n : Nat} (V a : Fin n → ZMod 3) :
    chi3 (fun j => -V j) a = (chi3 V a).conj := by
  dsimp only [chi3, zmod3Dot]
  rw [omegaPow_conj]; congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => neg_mul _ _

private theorem sum_chi3_ortho {n : Nat} (V : Fin n → ZMod 3) :
    (∑ a : Fin n → ZMod 3, chi3 V a) =
      if V = fun _ => 0 then QOmega.ofQ ((3 : ℚ) ^ n) else 0 := by
  induction n with
  | zero =>
      have hV : V = fun _ => 0 := funext fun j => Fin.elim0 j
      subst hV
      simp [chi3, zmod3Dot, omegaPow, QOmega.ofQ, One.one, QOmega.one]
  | succ n ih =>
      let e : (ZMod 3 × (Fin n → ZMod 3)) ≃ (Fin (n + 1) → ZMod 3) :=
        { toFun := fun ⟨x, f⟩ => Fin.cons x f
          invFun := fun g => (g 0, Fin.tail g)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun g => funext fun i => by cases i using Fin.cases <;> rfl }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hfactor : ∀ x : ZMod 3,
          (∑ f : Fin n → ZMod 3, chi3 V (Fin.cons x f)) =
            omegaPow (V 0 * x) * ∑ f : Fin n → ZMod 3, chi3 (Fin.tail V) f := fun x => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp only [chi3, zmod3Dot]
        rw [Fin.sum_univ_succ, omegaPow_add]; rfl
      simp_rw [e, Equiv.coe_fn_mk, hfactor]
      rw [← Finset.sum_mul, sum_omegaPow_mul (V 0), ih (Fin.tail V)]
      by_cases hV : V = fun _ => 0
      · subst hV
        simp only [↓reduceIte, show (Fin.tail fun _ : Fin (n + 1) => (0 : ZMod 3)) = fun _ => 0 from rfl]
        ext
        · simp [pow_succ]; ring
        · simp
      · simp only [hV, ↓reduceIte]
        by_cases h0 : V 0 = 0
        · have htl : Fin.tail V ≠ fun _ => 0 := by
            intro ht; apply hV; funext i
            cases i using Fin.cases with
            | zero => exact h0
            | succ j => exact congrFun ht j
          simp [h0, htl]
        · simp [h0]

@[simp] private theorem qmlPoly_evalQ_ofMono {n : Nat} (m : Monomial n) (c : ℚ) (a : Assignment n) :
    (QMLPoly.ofMono m c).evalQ a = c * monoEvalQ m a := by
  rw [QMLPoly.evalQ_eq_evalLinearQ, evalLinearQ_ofMono]

private def qHat3 {n : Nat} (f : QMLPoly (n * 3)) (V : Fin n → ZMod 3) : QOmega :=
  QOmega.ofQ (1 / (3 : ℚ) ^ n) *
    ∑ a : Fin n → ZMod 3, QOmega.ofQ (f.evalQ (enc3 a)) * chi3 (fun j => -V j) a

private theorem qHat3_eq_of_eval3 {n : Nat} {f g : QMLPoly (n * 3)}
    (h : ∀ a : Fin n → ZMod 3, f.evalQ (enc3 a) = g.evalQ (enc3 a)) (V : Fin n → ZMod 3) :
    qHat3 f V = qHat3 g V := by
  dsimp only [qHat3]; congr 1; refine Finset.sum_congr rfl fun a _ => by rw [h a]

private theorem qHat3_conj {n : Nat} (f : QMLPoly (n * 3)) (V : Fin n → ZMod 3) :
    qHat3 f (fun j => -V j) = (qHat3 f V).conj := by
  dsimp only [qHat3]
  rw [qomega_conj_mul, qomega_conj_sum]
  have hcQ : ∀ q : ℚ, (QOmega.ofQ q).conj = QOmega.ofQ q := fun q => by
    ext <;> simp
  rw [hcQ]
  congr 1; refine Finset.sum_congr rfl fun a _ => ?_
  rw [qomega_conj_mul, hcQ, ← chi3_neg_left]

private theorem qHat3_add {n : Nat} (f g : QMLPoly (n * 3)) (V : Fin n → ZMod 3) :
    qHat3 (f.add g) V = qHat3 f V + qHat3 g V := by
  dsimp only [qHat3]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun a _ => ?_
  have hof : ∀ x y : ℚ, QOmega.ofQ (x + y) = QOmega.ofQ x + QOmega.ofQ y := fun x y => by
    ext <;> simp
  rw [QMLPoly.evalQ_add, hof, add_mul]

private theorem qHat3_scale {n : Nat} (c : ℚ) (f : QMLPoly (n * 3)) (V : Fin n → ZMod 3) :
    qHat3 (f.scale c) V = QOmega.ofQ c * qHat3 f V := by
  dsimp only [qHat3]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [QMLPoly.evalQ_scale]
  have hcm : QOmega.ofQ (c * f.evalQ (enc3 a)) = QOmega.ofQ c * QOmega.ofQ (f.evalQ (enc3 a)) := by
    ext <;> simp
  rw [hcm]; ring

private theorem qHat3_one {n : Nat} (V : Fin n → ZMod 3) :
    qHat3 (QMLPoly.one (n * 3)) V = if V = fun _ => 0 then 1 else 0 := by
  dsimp only [qHat3]
  simp only [QMLPoly.evalQ_one]
  have h1 : QOmega.ofQ 1 = 1 := rfl
  simp_rw [h1, one_mul]
  rw [sum_chi3_ortho]
  by_cases hV : V = fun _ => 0
  · subst hV
    have hn0 : (fun _ : Fin n => -(0 : ZMod 3)) = fun _ => 0 := funext fun _ => neg_zero
    simp only [hn0, ↓reduceIte]
    ext <;> simp
  · have hne : (fun j : Fin n => -V j) ≠ fun _ => 0 := fun h => hV (funext fun j => neg_eq_zero.mp (congrFun h j))
    simp [hV, hne]

private theorem fourier3_inv {n : Nat} (f : QMLPoly (n * 3)) (a : Fin n → ZMod 3) :
    (∑ V : Fin n → ZMod 3, qHat3 f V * chi3 V a) = QOmega.ofQ (f.evalQ (enc3 a)) := by
  dsimp only [qHat3]
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]
  have hinner : ∀ b : Fin n → ZMod 3,
      (∑ V : Fin n → ZMod 3, QOmega.ofQ (1 / (3 : ℚ) ^ n) *
        (QOmega.ofQ (f.evalQ (enc3 b)) * (chi3 (fun j => -V j) b * chi3 V a))) =
      if b = a then QOmega.ofQ (f.evalQ (enc3 b)) else 0 := fun b => by
    have hfactor : (∑ V : Fin n → ZMod 3, QOmega.ofQ (1 / (3 : ℚ) ^ n) *
        (QOmega.ofQ (f.evalQ (enc3 b)) * (chi3 (fun j => -V j) b * chi3 V a))) =
        QOmega.ofQ (1 / (3 : ℚ) ^ n) * QOmega.ofQ (f.evalQ (enc3 b)) *
          ∑ V : Fin n → ZMod 3, chi3 (fun j => a j - b j) V := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      have hchi : chi3 (fun j => -V j) b * chi3 V a = chi3 (fun j => a j - b j) V := by
        dsimp only [chi3, zmod3Dot]
        rw [← omegaPow_add]; congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hchi]; ring
    rw [hfactor, sum_chi3_ortho]
    by_cases hba : b = a
    · subst hba
      have h0 : (fun j : Fin n => b j - b j) = fun _ => 0 := funext fun j => sub_self _
      simp only [h0, ↓reduceIte]
      ext <;> simp
      field_simp
    · have hne : (fun j : Fin n => a j - b j) ≠ fun _ => 0 := fun h =>
        hba (funext fun j => (sub_eq_zero.mp (congrFun h j)).symm)
      simp only [hba, hne, ↓reduceIte, mul_zero]
  have hsum : (∑ b : Fin n → ZMod 3, ∑ V : Fin n → ZMod 3,
      QOmega.ofQ (1 / (3 : ℚ) ^ n) *
        (QOmega.ofQ (f.evalQ (enc3 b)) * (chi3 (fun j => -V j) b * chi3 V a))) =
      ∑ b : Fin n → ZMod 3, if b = a then QOmega.ofQ (f.evalQ (enc3 b)) else 0 :=
    Finset.sum_congr rfl fun b _ => hinner b
  rw [hsum, Finset.sum_eq_single a]
  · split_ifs with h; rfl; exact absurd rfl h
  · intro b _ hba; split_ifs with h; exact absurd h hba; rfl
  · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem qHat3_mul {n : Nat} (f g : QMLPoly (n * 3)) (W : Fin n → ZMod 3) :
    qHat3 (f.mul g) W = ∑ U : Fin n → ZMod 3, qHat3 f U * qHat3 g (fun j => W j - U j) := by
  have hev : ∀ a : Fin n → ZMod 3,
      QOmega.ofQ ((f.mul g).evalQ (enc3 a)) =
        (∑ U, qHat3 f U * chi3 U a) * (∑ V, qHat3 g V * chi3 V a) := fun a => by
    rw [QMLPoly.evalQ_mul, fourier3_inv, fourier3_inv]
    change QOmega.ofQ _ = QOmega.mul (QOmega.ofQ _) (QOmega.ofQ _)
    ext
    · dsimp [QOmega.mul, QOmega.ofQ]; ring
    · dsimp [QOmega.mul, QOmega.ofQ]; ring
  have hlhs : qHat3 (f.mul g) W = ∑ U : Fin n → ZMod 3, ∑ V : Fin n → ZMod 3,
      ∑ a : Fin n → ZMod 3, QOmega.ofQ (1 / (3 : ℚ) ^ n) *
        (qHat3 f U * chi3 U a * (qHat3 g V * chi3 V a) * chi3 (fun j => -W j) a) := by
    change QOmega.ofQ (1 / (3 : ℚ) ^ n) *
        ∑ a : Fin n → ZMod 3, QOmega.ofQ ((f.mul g).evalQ (enc3 a)) * chi3 (fun j => -W j) a =
      ∑ U : Fin n → ZMod 3, ∑ V : Fin n → ZMod 3,
        ∑ a : Fin n → ZMod 3, QOmega.ofQ (1 / (3 : ℚ) ^ n) *
          (qHat3 f U * chi3 U a * (qHat3 g V * chi3 V a) * chi3 (fun j => -W j) a)
    simp_rw [hev, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlhs]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hinner : ∀ V : Fin n → ZMod 3,
      (∑ a : Fin n → ZMod 3, QOmega.ofQ (1 / (3 : ℚ) ^ n) *
        (qHat3 f U * chi3 U a * (qHat3 g V * chi3 V a) * chi3 (fun j => -W j) a)) =
      if V = fun j => W j - U j then qHat3 f U * qHat3 g V else 0 := fun V => by
    have hfactor : (∑ a : Fin n → ZMod 3, QOmega.ofQ (1 / (3 : ℚ) ^ n) *
        (qHat3 f U * chi3 U a * (qHat3 g V * chi3 V a) * chi3 (fun j => -W j) a)) =
        QOmega.ofQ (1 / (3 : ℚ) ^ n) * (qHat3 f U * qHat3 g V) *
          ∑ a : Fin n → ZMod 3, chi3 (fun j => U j + V j - W j) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hchi : chi3 U a * chi3 V a * chi3 (fun j => -W j) a =
          chi3 (fun j => U j + V j - W j) a := by
        dsimp only [chi3, zmod3Dot]
        rw [← omegaPow_add, ← omegaPow_add]; congr 1
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      calc QOmega.ofQ (1 / (3 : ℚ) ^ n) * (qHat3 f U * chi3 U a * (qHat3 g V * chi3 V a) *
              chi3 (fun j => -W j) a)
          = QOmega.ofQ (1 / (3 : ℚ) ^ n) * (qHat3 f U * qHat3 g V) *
              (chi3 U a * chi3 V a * chi3 (fun j => -W j) a) := by ring
        _ = QOmega.ofQ (1 / (3 : ℚ) ^ n) * (qHat3 f U * qHat3 g V) *
              chi3 (fun j => U j + V j - W j) a := by rw [hchi]
    rw [hfactor, sum_chi3_ortho]
    by_cases hV : V = fun j => W j - U j
    · subst hV
      have h0 : (fun j : Fin n => U j + (W j - U j) - W j) = fun _ => 0 := funext fun j => by ring
      simp only [h0, ↓reduceIte]
      have hprod1 : QOmega.ofQ (1 / (3 : ℚ) ^ n) * (qHat3 f U * qHat3 g (fun j => W j - U j)) *
          QOmega.ofQ ((3 : ℚ) ^ n) =
          (QOmega.ofQ (1 / (3 : ℚ) ^ n) * QOmega.ofQ ((3 : ℚ) ^ n)) *
            (qHat3 f U * qHat3 g (fun j => W j - U j)) := by ring
      rw [hprod1]
      have hinv : QOmega.ofQ (1 / (3 : ℚ) ^ n) * QOmega.ofQ ((3 : ℚ) ^ n) = 1 := by
        change QOmega.mul (QOmega.ofQ (1 / (3 : ℚ) ^ n)) (QOmega.ofQ ((3 : ℚ) ^ n)) = QOmega.one
        ext
        · dsimp [QOmega.mul, QOmega.ofQ, QOmega.one]; field_simp; ring
        · dsimp [QOmega.mul, QOmega.ofQ, QOmega.one]; ring
      rw [hinv, one_mul]
    · have hne : (fun j : Fin n => U j + V j - W j) ≠ fun _ => 0 := fun h => by
        apply hV; funext j
        have hj := congrFun h j
        have h1 : V j = W j - U j := by
          calc V j = (U j + V j - W j) + (W j - U j) := by ring
            _ = 0 + (W j - U j) := by rw [hj]
            _ = W j - U j := zero_add _
        exact h1
      simp [hV, hne]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (fun j => W j - U j)]
  · split_ifs with h; rfl; exact absurd rfl h
  · intro V _ hV; split_ifs with h; exact absurd h hV; rfl
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem qHat3_eq_zero_of_maxDeg_lt {n : Nat} (f : QMLPoly (n * 3)) {V : Fin n → ZMod 3}
    (hlt : f.maxDeg < vecWt3 V) : qHat3 f V = 0 := by
  have hmono : ∀ m : Monomial (n * 3), m.deg < vecWt3 V → qHat3 (QMLPoly.ofMono m 1) V = 0 := by
    intro m hm
    let touched : Finset (Fin n) := (m.vars.map fun w => (decodeHomVar (by decide : 0 < 3) w).1).toFinset
    have hcard : touched.card ≤ m.deg :=
      le_trans (List.toFinset_card_le _) (by rw [List.length_map]; exact le_refl _)
    have hex : ∃ j₀ : Fin n, V j₀ ≠ 0 ∧ j₀ ∉ touched := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.filter (fun j : Fin n => V j ≠ 0) ⊆ touched := by
        intro j hj; exact hall j (Finset.mem_filter.mp hj).2
      have := le_trans (Finset.card_le_card hsub) hcard
      dsimp only [vecWt3] at hm; omega
    obtain ⟨j₀, hVj₀, hj₀_nin⟩ := hex
    have hindep : ∀ (a : Fin n → ZMod 3) (t : ZMod 3),
        (QMLPoly.ofMono m 1).evalQ (enc3 (fun j => if j = j₀ then t else a j)) =
        (QMLPoly.ofMono m 1).evalQ (enc3 (fun j => if j = j₀ then 0 else a j)) := by
      intro a t
      simp only [qmlPoly_evalQ_ofMono, one_mul, monoEvalQ, Monomial.eval]
      have hall : ∀ ws : List (Fin (n * 3)),
          (∀ w ∈ ws, (decodeHomVar (by decide : 0 < 3) w).1 ≠ j₀) →
          ws.all (enc3 fun j => if j = j₀ then t else a j) =
          ws.all (enc3 fun j => if j = j₀ then 0 else a j) := by
        intro ws hws
        induction ws with
        | nil => rfl
        | cons w rest ih =>
            have hne := hws w List.mem_cons_self
            have hw_eq : w = cspVar (decodeHomVar (by decide : 0 < 3) w).1
                (decodeHomVar (by decide : 0 < 3) w).2 := (cspVar_decodeHomVar (by decide) w).symm
            have hbit : enc3 (fun j => if j = j₀ then t else a j) w =
                enc3 (fun j => if j = j₀ then 0 else a j) w := by
              rw [hw_eq]
              simp [enc3, encodeCSPAssign, decodeHomVar_cspVar, hne]
            simp only [List.all_cons, hbit, ih (fun u hu => hws u (List.mem_cons_of_mem w hu))]
      have heq_all : m.vars.all (enc3 fun j => if j = j₀ then t else a j) =
          m.vars.all (enc3 fun j => if j = j₀ then 0 else a j) :=
        hall m.vars fun w hw h =>
          hj₀_nin (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, h⟩))
      change (if m.vars.all (enc3 fun j => if j = j₀ then t else a j) = true then 1 else 0) =
        (if m.vars.all (enc3 fun j => if j = j₀ then 0 else a j) = true then 1 else 0)
      rw [heq_all]
    -- Re-index `a ↦ (a j₀, a_rest)` and sum `omegaPow (-V j₀ * t) = 0`!
    dsimp only [qHat3]
    have hsum0 : (∑ a : Fin n → ZMod 3,
        QOmega.ofQ ((QMLPoly.ofMono m 1).evalQ (enc3 a)) * chi3 (fun j => -V j) a) = 0 := by
      let swap : (ZMod 3 × (Fin n → ZMod 3)) → (Fin n → ZMod 3) :=
        fun ⟨t, a⟩ j => if j = j₀ then a j + t else a j
      have h3sum : QOmega.ofQ 3 * (∑ a : Fin n → ZMod 3,
          QOmega.ofQ ((QMLPoly.ofMono m 1).evalQ (enc3 a)) * chi3 (fun j => -V j) a) = 0 := by
        have h3eq : QOmega.ofQ 3 * (∑ a : Fin n → ZMod 3,
            QOmega.ofQ ((QMLPoly.ofMono m 1).evalQ (enc3 a)) * chi3 (fun j => -V j) a) =
            ∑ t : ZMod 3, ∑ a : Fin n → ZMod 3,
              QOmega.ofQ ((QMLPoly.ofMono m 1).evalQ (enc3 (swap (t, a)))) *
                chi3 (fun j => -V j) (swap (t, a)) := by
          have hbij : ∀ t : ZMod 3,
              (∑ a : Fin n → ZMod 3,
                QOmega.ofQ ((QMLPoly.ofMono m 1).evalQ (enc3 (swap (t, a)))) *
                  chi3 (fun j => -V j) (swap (t, a))) =
              ∑ a : Fin n → ZMod 3,
                QOmega.ofQ ((QMLPoly.ofMono m 1).evalQ (enc3 a)) * chi3 (fun j => -V j) a := fun t => by
            let e : (Fin n → ZMod 3) ≃ (Fin n → ZMod 3) :=
              { toFun := fun a => swap (t, a)
                invFun := fun a => swap (-t, a)
                left_inv := fun a => funext fun j => by dsimp [swap]; split_ifs <;> ring
                right_inv := fun a => funext fun j => by dsimp [swap]; split_ifs <;> ring }
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
          simp_rw [hbij]
          rw [Finset.sum_const, Finset.card_univ, ZMod.card 3]
          change QOmega.ofQ 3 * _ = (3 : Nat) • _
          rw [nsmul_eq_mul]
          have h3q : ((3 : Nat) : QOmega) = QOmega.ofQ 3 := by
            rw [show (3 : Nat) = 1 + 1 + 1 from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one]
            ext
            · simp; norm_num
            · simp
          rw [h3q]
        rw [h3eq, Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hstep : ∀ t : ZMod 3,
            QOmega.ofQ ((QMLPoly.ofMono m 1).evalQ (enc3 (swap (t, a)))) *
              chi3 (fun j => -V j) (swap (t, a)) =
            (QOmega.ofQ ((QMLPoly.ofMono m 1).evalQ (enc3 a)) * chi3 (fun j => -V j) a) *
              omegaPow ((-V j₀) * t) := fun t => by
          have heval_eq : (QMLPoly.ofMono m 1).evalQ (enc3 (swap (t, a))) =
              (QMLPoly.ofMono m 1).evalQ (enc3 a) := by
            have h1 := hindep a (a j₀ + t)
            have h2 := hindep a (a j₀)
            have h2' : (fun j => if j = j₀ then a j₀ else a j) = a := funext fun j => by
              split_ifs with h; exact h ▸ rfl; rfl
            rw [h2'] at h2
            have h1' : swap (t, a) = fun j => if j = j₀ then a j₀ + t else a j := funext fun j => by
              dsimp [swap]; split_ifs with h; rw [h]; rfl
            rw [h1', h1, ← h2]
          rw [heval_eq]
          have hchi_eq : chi3 (fun j => -V j) (swap (t, a)) =
              chi3 (fun j => -V j) a * omegaPow ((-V j₀) * t) := by
            dsimp only [chi3, zmod3Dot]
            rw [← omegaPow_add]; congr 1
            have hsplit : (∑ j : Fin n, (-V j) * swap (t, a) j) =
                ∑ j : Fin n, ((-V j) * a j + if j = j₀ then (-V j₀) * t else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [swap]; by_cases h : j = j₀
              · subst h; simp; ring
              · simp [h]
            rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀]
            simp
          rw [hchi_eq]; ring
        simp_rw [hstep, ← Finset.mul_sum, sum_omegaPow_mul (-V j₀)]
        have hnz : -V j₀ ≠ 0 := neg_ne_zero.mpr hVj₀
        simp [hnz]
      have h3inv : QOmega.ofQ (1 / 3) * QOmega.ofQ 3 = 1 := by
        ext <;> simp
      calc _ = 1 * _ := (one_mul _).symm
        _ = (QOmega.ofQ (1 / 3) * QOmega.ofQ 3) * _ := by rw [h3inv]
        _ = QOmega.ofQ (1 / 3) * (QOmega.ofQ 3 * _) := mul_assoc _ _ _
        _ = QOmega.ofQ (1 / 3) * 0 := by rw [h3sum]
        _ = 0 := mul_zero _
    rw [hsum0, mul_zero]
  -- Decompose `f` into monomials of degree `≤ f.maxDeg < vecWt3 V`
  have hgen : ∀ (ts : List (Monomial (n * 3) × ℚ)),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg < vecWt3 V) →
      qHat3 ⟨ts⟩ V = 0 := by
    intro ts hts
    induction ts with
    | nil =>
        dsimp only [qHat3]
        have h0 : ∀ a, (⟨[]⟩ : QMLPoly (n * 3)).evalQ a = 0 := fun _ => QMLPoly.evalQ_zero _
        simp_rw [h0]
        have hz : QOmega.ofQ 0 = 0 := rfl
        simp [hz]
    | cons mc rest ih =>
        have hadd : (⟨mc :: rest⟩ : QMLPoly (n * 3)).Equiv
            ((QMLPoly.ofMono mc.1 1).scale mc.2 |>.add ⟨rest⟩) := by
          apply qmlPoly_equiv_of_evalQ_eq
          intro a
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, qmlPoly_evalQ_ofMono, one_mul]
          rfl
        rw [qHat3_eq_of_eval3 (fun a => QMLPoly.evalQ_eq_of_equiv hadd (enc3 a)),
          qHat3_add, qHat3_scale, ih (fun x hx => hts x (List.mem_cons_of_mem _ hx)), add_zero]
        by_cases hc : mc.2 = 0
        · rw [hc]; show QOmega.ofQ 0 * _ = 0; change 0 * _ = 0; exact zero_mul _
        · rw [hmono mc.1 (hts mc List.mem_cons_self hc), mul_zero]
  exact hgen f.terms fun mc hm hnz => Nat.lt_of_le_of_lt (QMLPoly.deg_le_maxDeg_of_mem hm hnz) hlt

private noncomputable def gsChiExp3 {m n : Nat} (M : F2Matrix m n) (b : Fin m → ZMod 3)
    (K : Nat) (V : Fin n → ZMod 3) : QOmega :=
  if h : ∃ lam : Fin m → ZMod 3, vecWt3 lam ≤ K ∧ zmod3ColSum M lam = V then
    omegaPow (zmod3Dot (Classical.choose h) b)
  else 0

private theorem gsChiExp3_of_witness {m n r c K : Nat} {M : F2Matrix m n} (b : Fin m → ZMod 3)
    (hbe : IsBoundaryExpander M r c) (hc : 1 ≤ c) (h2K : 2 * K ≤ r)
    {lam : Fin m → ZMod 3} (hlam : vecWt3 lam ≤ K) :
    gsChiExp3 M b K (zmod3ColSum M lam) = omegaPow (zmod3Dot lam b) := by
  have hex : ∃ lam' : Fin m → ZMod 3, vecWt3 lam' ≤ K ∧ zmod3ColSum M lam' = zmod3ColSum M lam :=
    ⟨lam, hlam, rfl⟩
  dsimp only [gsChiExp3]
  simp only [hex, ↓reduceDIte]
  obtain ⟨hlam', hcol'⟩ := Classical.choose_spec hex
  have hdiff0 : zmod3ColSum M (fun i => Classical.choose hex i - lam i) = fun _ => 0 := by
    rw [zmod3ColSum_sub, hcol']; funext j; exact sub_self _
  have hwt_d : vecWt3 (fun i => Classical.choose hex i - lam i) ≤ r :=
    Nat.le_trans (vecWt3_sub_le _ _) (by omega)
  have hbd := boundary_zmod3ColSum_wt_lb hbe hwt_d
  rw [hdiff0, vecWt3_zero] at hbd
  have h0 : vecWt3 (fun i => Classical.choose hex i - lam i) = 0 := by
    rcases Nat.eq_zero_or_pos (vecWt3 fun i => Classical.choose hex i - lam i) with hz | hpos
    · exact hz
    · exfalso
      have h1 : 1 ≤ c * vecWt3 fun i => Classical.choose hex i - lam i :=
        Nat.mul_le_mul hc hpos
      omega
  have heq : Classical.choose hex = lam := by
    funext i
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j : Fin m => Classical.choose hex j - lam j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, sub_ne_zero.mpr hne⟩
    have hpos : 0 < vecWt3 (fun j => Classical.choose hex j - lam j) :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  rw [heq]

private noncomputable def gsMono3 {m n : Nat} (M : F2Matrix m n) (b : Fin m → ZMod 3)
    (K : Nat) (mo : Monomial (n * 3)) : ℚ :=
  (∑ V : Fin n → ZMod 3, qHat3 (QMLPoly.ofMono mo 1) V * gsChiExp3 M b K V).re

private theorem evalLinearQ_gsMono3 {m n : Nat} (M : F2Matrix m n) (b : Fin m → ZMod 3)
    (K : Nat) (f : QMLPoly (n * 3)) :
    evalLinearQ (gsMono3 M b K) f =
      (∑ V : Fin n → ZMod 3, qHat3 f V * gsChiExp3 M b K V).re := by
  have hgen : ∀ ts : List (Monomial (n * 3) × ℚ),
      evalLinearQ (gsMono3 M b K) ⟨ts⟩ =
        (∑ V : Fin n → ZMod 3, qHat3 ⟨ts⟩ V * gsChiExp3 M b K V).re := by
    intro ts
    induction ts with
    | nil =>
        have h0 : ∀ V, qHat3 (⟨[]⟩ : QMLPoly (n * 3)) V = 0 := fun V => by
          dsimp only [qHat3]
          have he : ∀ a, (⟨[]⟩ : QMLPoly (n * 3)).evalQ a = 0 := fun _ => QMLPoly.evalQ_zero _
          simp_rw [he]; change QOmega.ofQ _ * ∑ _, 0 * _ = 0; simp
        change evalLinearQ (gsMono3 M b K) (QMLPoly.zero (n * 3)) = _
        rw [evalLinearQ_zero]
        simp [h0]
    | cons mc rest ih =>
        have hadd : (⟨mc :: rest⟩ : QMLPoly (n * 3)).Equiv
            (((QMLPoly.ofMono mc.1 1).scale mc.2).add ⟨rest⟩) := by
          apply qmlPoly_equiv_of_evalQ_eq
          intro a
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, qmlPoly_evalQ_ofMono, one_mul]
          rfl
        rw [evalLinearQ_eq_of_equiv _ hadd, evalLinearQ_add, evalLinearQ_scale,
          evalLinearQ_ofMono, ih]
        simp_rw [qHat3_eq_of_eval3 (fun a => QMLPoly.evalQ_eq_of_equiv hadd (enc3 a)),
          qHat3_add, qHat3_scale, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        change mc.2 * (1 * gsMono3 M b K mc.1) + _ =
          ((QOmega.ofQ mc.2 * ∑ V, qHat3 (QMLPoly.ofMono mc.1 1) V * gsChiExp3 M b K V) +
            ∑ V, qHat3 ⟨rest⟩ V * gsChiExp3 M b K V).re
        rw [one_mul, qomega_add_re, (qomega_ofQ_mul _ _).1]
        rfl
  exact hgen f.terms

private theorem gs_sq_nonneg3 {m n r c K : Nat} {M : F2Matrix m n} (b : Fin m → ZMod 3)
    (hbe : IsBoundaryExpander M r c) (hc : 1 ≤ c) (h2K : 2 * K ≤ r)
    (q : QMLPoly (n * 3)) (hdeg : 2 * q.maxDeg ≤ c * K) :
    0 ≤ evalLinearQ (gsMono3 M b K) (q.mul q) := by
  rw [evalLinearQ_gsMono3]
  let Sfilt : Finset (Fin n → ZMod 3) :=
    Finset.univ.filter fun U : Fin n → ZMod 3 => vecWt3 U ≤ q.maxDeg
  let Small := ↥Sfilt
  have hSmall_le : ∀ U : Small, vecWt3 U.1 ≤ q.maxDeg := fun U => (Finset.mem_filter.mp U.2).2
  let s : Setoid Small :=
    { r := fun U V => ∃ lam : Fin m → ZMod 3, vecWt3 lam ≤ K ∧ zmod3ColSum M lam = fun j => U.1 j - V.1 j
      iseqv :=
        { refl := fun U => ⟨fun _ => 0, by rw [vecWt3_zero]; exact Nat.zero_le K,
            by rw [zmod3ColSum_zero]; funext j; exact (sub_self _).symm⟩
          symm := fun ⟨lam, hlam, he⟩ => ⟨fun i => -lam i, by rwa [vecWt3_neg],
            by rw [zmod3ColSum_neg, he]; funext j; ring⟩
          trans := by
            rintro U V W ⟨l1, hl1, he1⟩ ⟨l2, hl2, he2⟩
            refine ⟨fun i => l1 i + l2 i, ?_, ?_⟩
            · have hcol : zmod3ColSum M (fun i => l1 i + l2 i) = fun j => U.1 j - W.1 j := by
                rw [zmod3ColSum_add, he1, he2]; funext j; ring
              have hbd := boundary_zmod3ColSum_wt_lb hbe (Nat.le_trans (vecWt3_add_le l1 l2) (by omega))
              rw [hcol] at hbd
              have hwt_uw : vecWt3 (fun j => U.1 j - W.1 j) ≤ c * K :=
                Nat.le_trans (vecWt3_sub_le U.1 W.1) (by have := hSmall_le U; have := hSmall_le W; omega)
              exact Nat.le_of_mul_le_mul_left (Nat.le_trans hbd hwt_uw) hc
            · rw [zmod3ColSum_add, he1, he2]; funext j; ring } }
  let repLam (U : Small) : Fin m → ZMod 3 := Classical.choose (s.symm (Quotient.mk_out U))
  have hrepLam_spec (U : Small) :
      vecWt3 (repLam U) ≤ K ∧
        zmod3ColSum M (repLam U) = fun j => U.1 j - (Quotient.out (⟦U⟧ : Quotient s)).1 j :=
    Classical.choose_spec (s.symm (Quotient.mk_out U))
  let ph (U : Small) : QOmega := omegaPow (zmod3Dot (repLam U) b)
  have hchi_pair : ∀ U V : Small,
      gsChiExp3 M b K (fun j => U.1 j - V.1 j) =
        if (⟦U⟧ : Quotient s) = ⟦V⟧ then ph U * (ph V).conj else 0 := by
    intro U V
    by_cases hq : (⟦U⟧ : Quotient s) = ⟦V⟧
    · simp only [hq, ↓reduceIte]
      have hU := hrepLam_spec U
      have hV := hrepLam_spec V
      have hout : Quotient.out (⟦U⟧ : Quotient s) = Quotient.out (⟦V⟧ : Quotient s) := by rw [hq]
      let luv : Fin m → ZMod 3 := fun i => repLam U i - repLam V i
      have hcol : zmod3ColSum M luv = fun j => U.1 j - V.1 j := by
        dsimp only [luv]; rw [zmod3ColSum_sub, hU.2, hV.2, hout]; funext j; ring
      have hwt_luv : vecWt3 luv ≤ K := by
        have hbd := boundary_zmod3ColSum_wt_lb hbe
          (Nat.le_trans (vecWt3_sub_le (repLam U) (repLam V)) (by have := hU.1; have := hV.1; omega))
        rw [hcol] at hbd
        have hwt_uv : vecWt3 (fun j => U.1 j - V.1 j) ≤ c * K :=
          Nat.le_trans (vecWt3_sub_le U.1 V.1) (by have := hSmall_le U; have := hSmall_le V; omega)
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans hbd hwt_uv) hc
      rw [← hcol, gsChiExp3_of_witness b hbe hc h2K hwt_luv]
      dsimp only [luv, ph]
      rw [omegaPow_conj, ← omegaPow_add]; congr 1
      dsimp only [zmod3Dot]; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp only [hq, ↓reduceIte]
      dsimp only [gsChiExp3]
      have hno : ¬ ∃ lam : Fin m → ZMod 3, vecWt3 lam ≤ K ∧ zmod3ColSum M lam = fun j => U.1 j - V.1 j :=
        fun h => hq (Quotient.sound h)
      simp only [hno, ↓reduceDIte]
  have hsum_eq : (∑ W : Fin n → ZMod 3, qHat3 (q.mul q) W * gsChiExp3 M b K W) =
      ∑ C : Quotient s,
        (∑ U : Small, if (⟦U⟧ : Quotient s) = C then qHat3 q U.1 * ph U else 0) *
        (∑ U : Small, if (⟦U⟧ : Quotient s) = C then qHat3 q U.1 * ph U else 0).conj := by
    have h1 : (∑ W : Fin n → ZMod 3, qHat3 (q.mul q) W * gsChiExp3 M b K W) =
        ∑ U : Fin n → ZMod 3, ∑ V : Fin n → ZMod 3,
          qHat3 q U * (qHat3 q V).conj * gsChiExp3 M b K (fun j => U j - V j) := by
      simp_rw [qHat3_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      let subU : (Fin n → ZMod 3) ≃ (Fin n → ZMod 3) :=
        { toFun := fun W j => U j - W j
          invFun := fun V j => U j - V j
          left_inv := fun W => funext fun j => by ring
          right_inv := fun V => funext fun j => by ring }
      refine Fintype.sum_equiv subU _ _ fun W => ?_
      dsimp only [subU, Equiv.coe_fn_mk]
      have hneg : (fun j => W j - U j) = fun j => -(U j - W j) := funext fun j => by ring
      have hsub : (fun j => U j - (U j - W j)) = W := funext fun j => by ring
      rw [hneg, qHat3_conj, hsub]
    rw [h1]
    have hsub_sum :
        (∑ U : Fin n → ZMod 3, ∑ V : Fin n → ZMod 3,
          qHat3 q U * (qHat3 q V).conj * gsChiExp3 M b K (fun j => U j - V j)) =
        ∑ U : Small, ∑ V : Small,
          qHat3 q U.1 * (qHat3 q V.1).conj * gsChiExp3 M b K (fun j => U.1 j - V.1 j) := by
      have hfilt : (∑ U : Fin n → ZMod 3, ∑ V : Fin n → ZMod 3,
            qHat3 q U * (qHat3 q V).conj * gsChiExp3 M b K (fun j => U j - V j)) =
          ∑ U ∈ Sfilt, ∑ V ∈ Sfilt,
            qHat3 q U * (qHat3 q V).conj * gsChiExp3 M b K (fun j => U j - V j) := by
        dsimp only [Sfilt]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hU : vecWt3 U ≤ q.maxDeg
        · simp only [hU, ↓reduceIte, Finset.sum_filter]
          refine Finset.sum_congr rfl fun V _ => ?_
          by_cases hV : vecWt3 V ≤ q.maxDeg
          · simp only [hV, ↓reduceIte]
          · simp only [hV, ↓reduceIte, qHat3_eq_zero_of_maxDeg_lt q (Nat.lt_of_not_ge hV)]
            have hz : (0 : QOmega).conj = 0 := by ext <;> simp [QOmega.conj, Zero.zero, QOmega.zero]
            rw [hz]; ring
        · simp only [hU, ↓reduceIte]
          refine Finset.sum_eq_zero fun V _ => ?_
          rw [qHat3_eq_zero_of_maxDeg_lt q (Nat.lt_of_not_ge hU)]; ring
      rw [hfilt, ← Finset.sum_coe_sort Sfilt]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.sum_coe_sort Sfilt]
    rw [hsub_sum]
    simp_rw [hchi_pair]
    have hexp : ∀ C : Quotient s,
        (∑ U : Small, if (⟦U⟧ : Quotient s) = C then qHat3 q U.1 * ph U else 0) *
        (∑ U : Small, if (⟦U⟧ : Quotient s) = C then qHat3 q U.1 * ph U else 0).conj =
        ∑ U : Small, ∑ V : Small,
          if (⟦U⟧ : Quotient s) = C ∧ (⟦V⟧ : Quotient s) = C then
            qHat3 q U.1 * (qHat3 q V.1).conj * (ph U * (ph V).conj)
          else 0 := fun C => by
      rw [qomega_conj_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      have hz : (0 : QOmega).conj = 0 := by ext <;> simp [QOmega.conj, Zero.zero, QOmega.zero]
      by_cases hU : (⟦U⟧ : Quotient s) = C <;> by_cases hV : (⟦V⟧ : Quotient s) = C
      · simp only [hU, hV, and_self, ↓reduceIte, qomega_conj_mul]; ring
      · simp [hU, hV, hz]
      · simp [hU, hV, hz]
      · simp [hU, hV, hz]
    simp_rw [hexp]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    by_cases huv : (⟦U⟧ : Quotient s) = ⟦V⟧
    · have huniq : ∀ C : Quotient s,
          (if (⟦U⟧ : Quotient s) = C ∧ (⟦V⟧ : Quotient s) = C then
            qHat3 q U.1 * (qHat3 q V.1).conj * (ph U * (ph V).conj) else 0) =
          if C = ⟦U⟧ then qHat3 q U.1 * (qHat3 q V.1).conj * (ph U * (ph V).conj) else 0 := fun C => by
        by_cases hC : C = ⟦U⟧
        · subst hC; simp [huv]
        · have hne : (⟦U⟧ : Quotient s) ≠ C := fun h => hC h.symm
          simp [hC, hne]
      simp_rw [huniq]
      simp [huv]
    · have hzeroC : ∀ C : Quotient s,
          ¬ ((⟦U⟧ : Quotient s) = C ∧ (⟦V⟧ : Quotient s) = C) := fun C ⟨h1, h2⟩ => huv (h1.trans h2.symm)
      simp [huv, hzeroC]
  rw [hsum_eq, qomega_re_sum]
  refine Finset.sum_nonneg fun C _ => ?_
  rw [qomega_mul_conj_re]
  exact qomega_normQ_nonneg _

private def indTerm3 {n : Nat} (α : Fin n → ZMod 3) : List (Fin n) → QMLPoly (n * 3)
  | [] => QMLPoly.one (n * 3)
  | j :: js => (QMLPoly.var (cspVar j ⟨(α j).val, ZMod.val_lt (α j)⟩)).mul (indTerm3 α js)

private theorem indTerm3_maxDeg_le {n : Nat} (α : Fin n → ZMod 3) (vs : List (Fin n)) :
    (indTerm3 α vs).maxDeg ≤ vs.length := by
  induction vs with
  | nil => simp [indTerm3]
  | cons j js ih =>
      dsimp only [indTerm3]
      have h1 := QMLPoly.maxDeg_mul_le (QMLPoly.var (cspVar j ⟨(α j).val, ZMod.val_lt (α j)⟩))
        (indTerm3 α js)
      have h2 : (QMLPoly.var (cspVar j ⟨(α j).val, ZMod.val_lt (α j)⟩)).maxDeg ≤ 1 := by
        simp [QMLPoly.var, QMLPoly.maxDeg, Monomial.var, Monomial.deg]
      simp only [List.length_cons]; omega

private theorem indTerm3_evalQ_enc3 {n : Nat} (α : Fin n → ZMod 3) (vs : List (Fin n))
    (a : Fin n → ZMod 3) :
    (indTerm3 α vs).evalQ (enc3 a) = if ∀ j ∈ vs, a j = α j then 1 else 0 := by
  induction vs with
  | nil => simp [indTerm3]
  | cons j js ih =>
      dsimp only [indTerm3]
      rw [QMLPoly.evalQ_mul, ih]
      have hv : (QMLPoly.var (cspVar j ⟨(α j).val, ZMod.val_lt (α j)⟩)).evalQ (enc3 a) =
          if a j = α j then 1 else 0 := by
        simp only [QMLPoly.var, QMLPoly.evalQ, ratSum_cons, ratSum_nil, add_zero, one_mul,
          monoEvalQ, Monomial.eval, Monomial.var, List.all_cons, List.all_nil, Bool.and_true,
          enc3, encodeCSPAssign, decodeHomVar_cspVar]
        by_cases h : a j = α j
        · simp [h]
        · have hne : (⟨(a j).val, ZMod.val_lt (a j)⟩ : Fin 3) ≠ ⟨(α j).val, ZMod.val_lt (α j)⟩ :=
            fun heq => h (ZMod.val_injective 3 (congrArg Fin.val heq))
          simp [h, hne]
      rw [hv]
      by_cases hj : a j = α j <;> by_cases hjs : ∀ k ∈ js, a k = α k
      · simp [hj, hjs]
      · have hna : ¬ ∀ k ∈ j :: js, a k = α k := fun h => hjs (fun k hk => h k (List.mem_cons_of_mem _ hk))
        simp [hj, hjs, hna]
      · have hna : ¬ ∀ k ∈ j :: js, a k = α k := fun h => hj (h j List.mem_cons_self)
        simp [hj, hjs, hna]
      · have hna : ¬ ∀ k ∈ j :: js, a k = α k := fun h => hj (h j List.mem_cons_self)
        simp [hj, hjs, hna]

private def suppAssigns3 {n : Nat} : List (Fin n) → List (Fin n → ZMod 3)
  | [] => [fun _ => 0]
  | j :: js =>
      let prev := suppAssigns3 js
      prev ++ prev.map (fun α k => if k = j then 1 else α k) ++
        prev.map (fun α k => if k = j then 2 else α k)

private def restrictToList3 {n : Nat} (vs : List (Fin n)) (a : Fin n → ZMod 3) : Fin n → ZMod 3 :=
  fun k => if k ∈ vs then a k else 0

private theorem suppAssigns3_partition {n : Nat} (vs : List (Fin n)) (hnd : vs.Nodup)
    (g : (Fin n → ZMod 3) → ℚ) (a : Fin n → ZMod 3) :
    ((suppAssigns3 vs).map fun α => g α * (indTerm3 α vs).evalQ (enc3 a)).sum =
      g (restrictToList3 vs a) := by
  have hzero : ∀ xs : List (Fin n), ∀ α ∈ suppAssigns3 xs, ∀ k ∉ xs, α k = 0 := by
    intro xs; induction xs with
    | nil => intro α hα k _; obtain rfl := List.mem_singleton.mp hα; rfl
    | cons j js ih =>
        intro α hα k hk
        have hkj : k ≠ j := fun h => hk (h ▸ List.mem_cons_self)
        have hkjs : k ∉ js := fun h => hk (List.mem_cons_of_mem j h)
        dsimp only [suppAssigns3] at hα
        rcases List.mem_append.mp hα with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact ih α h1 k hkjs
          · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp h2; simp [hkj, ih β hβ k hkjs]
        · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp h3; simp [hkj, ih β hβ k hkjs]
  induction vs generalizing g with
  | nil =>
      simp only [suppAssigns3, List.map_singleton, List.sum_singleton, indTerm3, QMLPoly.evalQ_one,
        mul_one]
      have hres_nil : restrictToList3 ([] : List (Fin n)) a = fun _ => 0 := by
        funext k; simp [restrictToList3]
      rw [hres_nil]
  | cons j js ih =>
      obtain ⟨hj_nin, hjs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [suppAssigns3]
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_map,
        List.map_map]
      have hterm : ∀ (c : ZMod 3),
          ((suppAssigns3 js).map fun β =>
            g (fun k => if k = j then c else β k) *
              (indTerm3 (fun k => if k = j then c else β k) (j :: js)).evalQ (enc3 a)).sum =
          if a j = c then g (restrictToList3 (j :: js) a) else 0 := fun c => by
        have hcongr : ∀ β ∈ suppAssigns3 js,
            (indTerm3 (fun k => if k = j then c else β k) (j :: js)).evalQ (enc3 a) =
              (if a j = c then 1 else 0) * (indTerm3 β js).evalQ (enc3 a) := fun β _ => by
          rw [indTerm3_evalQ_enc3, indTerm3_evalQ_enc3]
          have heqv : (∀ k ∈ j :: js, a k = if k = j then c else β k) ↔
              (a j = c ∧ ∀ k ∈ js, a k = β k) := by
            constructor
            · intro h
              refine ⟨by simpa using h j List.mem_cons_self, fun k hk => ?_⟩
              have hne : k ≠ j := fun h' => hj_nin (h' ▸ hk)
              simpa [hne] using h k (List.mem_cons_of_mem j hk)
            · rintro ⟨h1, h2⟩ k hk
              rcases List.mem_cons.mp hk with rfl | hmem
              · simp [h1]
              · have hne : k ≠ j := fun h' => hj_nin (h' ▸ hmem)
                simp [hne, h2 k hmem]
          by_cases haj : a j = c <;> by_cases hjs : ∀ k ∈ js, a k = β k
          · have h1 : ∀ k ∈ j :: js, a k = if k = j then c else β k := heqv.mpr ⟨haj, hjs⟩
            split_ifs; ring
          · have h1 : ¬ ∀ k ∈ j :: js, a k = if k = j then c else β k := fun h => hjs (heqv.mp h).2
            split_ifs; ring
          · have h1 : ¬ ∀ k ∈ j :: js, a k = if k = j then c else β k := fun h => haj (heqv.mp h).1
            split_ifs; ring
          · have h1 : ¬ ∀ k ∈ j :: js, a k = if k = j then c else β k := fun h => haj (heqv.mp h).1
            split_ifs; ring
        have hmap_eq : ((suppAssigns3 js).map fun β =>
              g (fun k => if k = j then c else β k) *
                (indTerm3 (fun k => if k = j then c else β k) (j :: js)).evalQ (enc3 a)) =
            ((suppAssigns3 js).map fun β =>
              ((if a j = c then 1 else 0) * g (fun k => if k = j then c else β k)) *
                (indTerm3 β js).evalQ (enc3 a)) :=
          List.map_congr_left fun β hβ => by rw [hcongr β hβ]; ring
        rw [hmap_eq, ih hjs_nd (fun β => (if a j = c then 1 else 0) * g (fun k => if k = j then c else β k))]
        by_cases haj : a j = c
        · simp only [haj, ↓reduceIte, one_mul]
          congr 1; funext k; dsimp only [restrictToList3]
          by_cases hkj : k = j
          · subst hkj; simp [haj]
          · simp [hkj]
        · simp [haj]
      have h0_eq : ((suppAssigns3 js).map fun α =>
            g α * (indTerm3 α (j :: js)).evalQ (enc3 a)) =
          ((suppAssigns3 js).map fun β =>
            g (fun k => if k = j then 0 else β k) *
              (indTerm3 (fun k => if k = j then 0 else β k) (j :: js)).evalQ (enc3 a)) :=
        List.map_congr_left fun β hβ => by
          have heq : (fun k => if k = j then 0 else β k) = β := funext fun k => by
            by_cases hkj : k = j
            · subst hkj; simp [hzero js β hβ k hj_nin]
            · simp [hkj]
          rw [heq]
      rw [h0_eq]
      have hcomp1 : ∀ (c : ZMod 3),
          ((suppAssigns3 js).map ((fun α => g α * (indTerm3 α (j :: js)).evalQ (enc3 a)) ∘
            fun β k => if k = j then c else β k)) =
          ((suppAssigns3 js).map fun β =>
            g (fun k => if k = j then c else β k) *
              (indTerm3 (fun k => if k = j then c else β k) (j :: js)).evalQ (enc3 a)) := fun _ => rfl
      rw [hcomp1 1, hcomp1 2, hterm 0, hterm 1, hterm 2]
      rcases zmod3_cases_m3 (a j) with h | h | h <;> rw [h] <;>
        simp only [↓reduceIte, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
          show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
          show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          add_zero, zero_add]

/-- **Cyclotomic `ℚ(ω)` Grigoriev–Schoenebeck `SoSPseudoExpectation` for `expanderMod3CSP n`
(`expanderMod3CSP_sos_pseudoExpectation`):**
for every `n ≥ 12080`, `cspToCNF (expanderMod3CSP n)` admits a valid `SoSPseudoExpectation` of
linear degree `2 * ((n / 604 - 1) / 2) - 16`. -/
noncomputable def expanderMod3CSP_sos_pseudoExpectation (n : Nat) (hn : 12080 ≤ n) :
    SoSPseudoExpectation (2 * ((n / 604 - 1) / 2) - 16) (cspToCNF (expanderMod3CSP n)) := by
  let M := explicitExpanderMat n
  let b := expanderMod3RHS n
  let r := n / 604
  let K := (r - 1) / 2
  have hbe : IsBoundaryExpander M r 2 := explicitExpanderMat_boundary_expander n (by omega)
  have hwt : HasBoundedRowWeight M 8 := explicitExpanderMat_rowWeight_le_8 n (by omega)
  have h2K : 2 * K ≤ r := by dsimp only [K]; omega
  have hK1 : K + 1 ≤ r := by dsimp only [K, r]; omega
  have hWK : 16 ≤ 2 * K := by dsimp only [K, r]; omega
  refine
    { mono := gsMono3 M b K
      norm_one := by
        rw [evalLinearQ_gsMono3]
        simp_rw [qHat3_one]
        have hz : gsChiExp3 M b K (fun _ => 0) = 1 := by
          have h0 : zmod3ColSum M (fun _ => 0) = fun _ => 0 := zmod3ColSum_zero M
          rw [← h0, gsChiExp3_of_witness b hbe (by omega) h2K (by rw [vecWt3_zero]; exact Nat.zero_le K)]
          simp [zmod3Dot, omegaPow_zero]
        simp [hz, One.one, QOmega.one]
      sq_nonneg := fun q hq => gs_sq_nonneg3 b hbe (by omega) h2K q (by dsimp only [K, r] at hq ⊢; omega)
      axiom_nonneg := ?_ }
  intro c hc rPoly hr
  have hn0 : n ≠ 0 := by omega
  dsimp only [cspToCNF, homCNF] at hc
  rcases List.mem_append.mp hc with hdom_uniq | hforb
  · rcases List.mem_append.mp hdom_uniq with hdom | huniq
    · -- Domain clause `[+x_{j,0}, +x_{j,1}, +x_{j,2}]` evaluates to `0` on every `enc3 a`!
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hdom
      rw [evalLinearQ_gsMono3]
      have h0 : ∀ V, qHat3 ((rPoly.mul rPoly).mul (QMLPoly.ofClause _)) V = 0 := fun V => by
        rw [qHat3_eq_of_eval3 (g := QMLPoly.zero (n * 3))]
        · dsimp only [qHat3]; simp_rw [QMLPoly.evalQ_zero]; change QOmega.ofQ _ * ∑ _, 0 * _ = 0; simp
        · intro a
          rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_zero]
          have hcl0 : (QMLPoly.ofClause ((List.finRange 3).map fun v =>
              (⟨homVar j v, true⟩ : Lit (n * 3)))).evalQ (enc3 a) = 0 := by
            have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
            rw [hfr3]
            dsimp only [QMLPoly.ofClause]
            rw [QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.clausePoly_eval_eq]
            have hdv : ∀ v : Fin 3, enc3 a (homVar j v) =
                decide ((⟨(a j).val, ZMod.val_lt _⟩ : Fin 3) = v) := fun v => by
              dsimp only [enc3, encodeCSPAssign]
              simp only [show (0 : Nat) < 3 by decide, ↓reduceDIte]
              rw [show homVar j v = cspVar j v from rfl, decodeHomVar_cspVar]
            simp only [List.map_cons, List.map_nil, ThresholdAndNaturalProofsFrontier.intSum,
              List.foldl_cons, List.foldl_nil, Lit.eval, beq_iff_eq, hdv]
            set vj : Fin 3 := ⟨(a j).val, ZMod.val_lt (a j)⟩
            have h012 : vj = ⟨0, by decide⟩ ∨ vj = ⟨1, by decide⟩ ∨ vj = ⟨2, by decide⟩ := by
              have hlt := vj.isLt
              rcases Nat.lt_trichotomy vj.val 1 with h0 | h1 | h2
              · exact Or.inl (Fin.ext (by simp only [Fin.val_mk]; omega))
              · exact Or.inr (Or.inl (Fin.ext (by simp only [Fin.val_mk]; exact h1)))
              · exact Or.inr (Or.inr (Fin.ext (by simp only [Fin.val_mk] at hlt ⊢; omega)))
            rcases h012 with hv | hv | hv <;> simp [hv]
          rw [hcl0, mul_zero]
      simp [h0, Zero.zero, QOmega.zero]
    · -- Uniqueness clause `[¬x_{j, a₀}, ¬x_{j, b₀}]` (`a₀ ≠ b₀`) equals `x_{j, c₀}²` on `enc3 a`!
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp huniq
      obtain ⟨a₀, _, ha₀⟩ := List.mem_flatMap.mp hj
      obtain ⟨b₀, hb₀_f, rfl⟩ := List.mem_map.mp ha₀
      have hne : a₀ ≠ b₀ := of_decide_eq_true (List.mem_filter.mp hb₀_f).2
      have hval_ne : a₀.val ≠ b₀.val := fun h => hne (Fin.ext h)
      let c₀ : Fin 3 := ⟨3 - a₀.val - b₀.val, by have := a₀.isLt; have := b₀.isLt; omega⟩
      let q' : QMLPoly (n * 3) := rPoly.mul (QMLPoly.var (cspVar j c₀))
      have hev_eq : ∀ a : Fin n → ZMod 3,
          ((rPoly.mul rPoly).mul (QMLPoly.ofClause
            [⟨homVar j a₀, false⟩, ⟨homVar j b₀, false⟩])).evalQ (enc3 a) =
          (q'.mul q').evalQ (enc3 a) := fun a => by
        simp only [q', QMLPoly.evalQ_mul]
        have hcl_eq : (QMLPoly.ofClause [⟨homVar j a₀, false⟩, ⟨homVar j b₀, false⟩]).evalQ (enc3 a) =
            (QMLPoly.var (cspVar j c₀)).evalQ (enc3 a) * (QMLPoly.var (cspVar j c₀)).evalQ (enc3 a) := by
          dsimp only [QMLPoly.ofClause, QMLPoly.var]
          rw [QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.clausePoly_eval_eq]
          have hdv : ∀ v : Fin 3, enc3 a (homVar j v) =
              decide ((⟨(a j).val, ZMod.val_lt _⟩ : Fin 3) = v) := fun v => by
            dsimp only [enc3, encodeCSPAssign]
            simp only [show (0 : Nat) < 3 by decide, ↓reduceDIte]
            rw [show homVar j v = cspVar j v from rfl, decodeHomVar_cspVar]
          simp only [ThresholdAndNaturalProofsFrontier.intSum, List.foldl_cons, List.foldl_nil,
            Lit.eval, QMLPoly.evalQ, ratSum_cons, ratSum_nil, add_zero, one_mul, monoEvalQ,
            Monomial.eval, Monomial.var, List.all_cons, List.all_nil, Bool.and_true, cspVar, hdv]
          set vj : Fin 3 := ⟨(a j).val, ZMod.val_lt (a j)⟩
          have h012 : vj = ⟨0, by decide⟩ ∨ vj = ⟨1, by decide⟩ ∨ vj = ⟨2, by decide⟩ := by
            have hlt := vj.isLt
            rcases Nat.lt_trichotomy vj.val 1 with h0 | h1 | h2
            · exact Or.inl (Fin.ext (by simp only [Fin.val_mk]; omega))
            · exact Or.inr (Or.inl (Fin.ext (by simp only [Fin.val_mk]; exact h1)))
            · exact Or.inr (Or.inr (Fin.ext (by simp only [Fin.val_mk] at hlt ⊢; omega)))
          fin_cases a₀ <;> fin_cases b₀
          · exact absurd rfl hne
          · rcases h012 with hv | hv | hv <;> simp [c₀, hv, hdv]
          · rcases h012 with hv | hv | hv <;> simp [c₀, hv, hdv]
          · rcases h012 with hv | hv | hv <;> simp [c₀, hv, hdv]
          · exact absurd rfl hne
          · rcases h012 with hv | hv | hv <;> simp [c₀, hv, hdv]
          · rcases h012 with hv | hv | hv <;> simp [c₀, hv, hdv]
          · rcases h012 with hv | hv | hv <;> simp [c₀, hv, hdv]
          · exact absurd rfl hne
        rw [hcl_eq]; ring
      rw [evalLinearQ_gsMono3]
      simp_rw [qHat3_eq_of_eval3 hev_eq]
      rw [← evalLinearQ_gsMono3]
      refine gs_sq_nonneg3 b hbe (by omega) h2K q' ?_
      have h1 := QMLPoly.maxDeg_mul_le rPoly (QMLPoly.var (cspVar j c₀))
      have h2 : (QMLPoly.var (cspVar j c₀)).maxDeg ≤ 1 := by
        simp [QMLPoly.var, QMLPoly.maxDeg, Monomial.var, Monomial.deg]
      have hax_eq : clauseAxDeg [⟨homVar j a₀, false⟩, ⟨homVar j b₀, false⟩] = 1 := rfl
      rw [hax_eq] at hr
      dsimp only [q', K, r] at h1 hr ⊢
      omega
  · -- Forbidden-tuple clause of row `i` (`S := rowSupport M i`, `|S| ≤ 8`)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hforb
    dsimp only [cspToRelHom] at ht
    obtain ⟨con, hcon, ht_con⟩ := List.mem_flatMap.mp ht
    simp only [expanderMod3CSP, hn0, ↓reduceDIte] at hcon
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcon
    obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
    let S := rowSupport M i
    let cl : Clause (n * 3) :=
      ((List.finRange S.length).map fun k => (S[k.val], τ k)).map fun p => ⟨homVar p.1 p.2, false⟩
    let f : QMLPoly (n * 3) := (rPoly.mul rPoly).mul (QMLPoly.ofClause cl)
    let rowV : Fin n → ZMod 3 := fun j => if M i j then 1 else 0
    have hrow_wt : vecWt3 rowV ≤ 8 := by
      have hsub : Finset.univ.filter (fun j : Fin n => rowV j ≠ 0) ⊆ S.toFinset := by
        intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        rw [List.mem_toFinset]
        dsimp only [S, rowSupport]; rw [List.mem_filter]
        refine ⟨List.mem_finRange j, ?_⟩
        cases hM : M i j <;> simp [rowV, hM] at hne ⊢
      exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (hwt i))
    have hf_deg : f.maxDeg + 8 ≤ 2 * K := by
      have h1 := QMLPoly.maxDeg_mul_le (rPoly.mul rPoly) (QMLPoly.ofClause cl)
      have h2 := QMLPoly.maxDeg_mul_le rPoly rPoly
      have h3 := QMLPoly.maxDeg_ofClause_le cl
      have hax1 : clauseAxDeg cl ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> decide
      dsimp only [f] at h1 ⊢
      dsimp only [K, r] at hr ⊢
      omega
    -- Step 1: row-shift invariance `E_QOmega[f * χ_{c·row_i}] = ω^{c · b i} · E_QOmega[f]` for `c ∈ {1, 2}`!
    have hshift_sum : ∀ (c : ZMod 3),
        (∑ V : Fin n → ZMod 3,
          (QOmega.ofQ (1 / (3 : ℚ) ^ n) *
            ∑ a : Fin n → ZMod 3, QOmega.ofQ (f.evalQ (enc3 a)) *
              chi3 (fun j => c * rowV j - V j) a) * gsChiExp3 M b K V) =
        omegaPow (c * b i) * (∑ V : Fin n → ZMod 3, qHat3 f V * gsChiExp3 M b K V) := fun c => by
      have hrew : ∀ V : Fin n → ZMod 3,
          (QOmega.ofQ (1 / (3 : ℚ) ^ n) *
            ∑ a : Fin n → ZMod 3, QOmega.ofQ (f.evalQ (enc3 a)) *
              chi3 (fun j => c * rowV j - V j) a) =
          qHat3 f (fun j => V j - c * rowV j) := fun V => by
        dsimp only [qHat3]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        congr 1; congr 1; funext j; ring
      simp_rw [hrew]
      let sh : (Fin n → ZMod 3) ≃ (Fin n → ZMod 3) :=
        { toFun := fun V j => V j - c * rowV j
          invFun := fun U j => U j + c * rowV j
          left_inv := fun V => funext fun j => by ring
          right_inv := fun U => funext fun j => by ring }
      rw [Fintype.sum_equiv sh _ (fun U => qHat3 f U * gsChiExp3 M b K (fun j => U j + c * rowV j))
        (fun V => by
          dsimp only [sh, Equiv.coe_fn_mk]
          have h : (fun j => V j - c * rowV j + c * rowV j) = V := funext fun j => by ring
          rw [h]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hUdeg : f.maxDeg < vecWt3 U
      · rw [qHat3_eq_zero_of_maxDeg_lt f hUdeg]; ring
      · have hUle : vecWt3 U ≤ f.maxDeg := Nat.le_of_not_lt hUdeg
        have hU2K : vecWt3 U ≤ 2 * K := by omega
        have hcrow_wt : vecWt3 (fun j => c * rowV j) ≤ 8 := by
          have hsub : Finset.univ.filter (fun j : Fin n => c * rowV j ≠ 0) ⊆
              Finset.univ.filter (fun j : Fin n => rowV j ≠ 0) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            intro h0; exact hj (by rw [h0, mul_zero])
          exact le_trans (Finset.card_le_card hsub) hrow_wt
        have hUr2K : vecWt3 (fun j => U j + c * rowV j) ≤ 2 * K :=
          Nat.le_trans (vecWt3_add_le U _) (by omega)
        let ei : Fin (2 * n) → ZMod 3 := fun t => if t = i then c else 0
        have hei_wt : vecWt3 ei ≤ 1 := by
          have hsub : Finset.univ.filter (fun t : Fin (2 * n) => ei t ≠ 0) ⊆ {i} := by
            intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ei] at ht
            rw [Finset.mem_singleton]; by_contra hne; simp [hne] at ht
          exact le_trans (Finset.card_le_card hsub) (by simp)
        have hei_col : zmod3ColSum M ei = fun j => c * rowV j := by
          rw [zmod3ColSum_single]; funext j; dsimp only [rowV]; cases M i j <;> simp
        have hei_dot : zmod3Dot ei b = c * b i := by
          dsimp only [zmod3Dot, ei]
          rw [Finset.sum_eq_single i]
          · simp
          · intro t _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hgs_eq : gsChiExp3 M b K (fun j => U j + c * rowV j) =
            omegaPow (c * b i) * gsChiExp3 M b K U := by
          by_cases hexU : ∃ lam : Fin (2 * n) → ZMod 3, vecWt3 lam ≤ K ∧ zmod3ColSum M lam = U
          · obtain ⟨lam, hlam, hcol⟩ := hexU
            have hcol' : zmod3ColSum M (fun t => lam t + ei t) = fun j => U j + c * rowV j := by
              rw [zmod3ColSum_add, hcol, hei_col]
            have hwt' : vecWt3 (fun t => lam t + ei t) ≤ K := by
              have hbd := boundary_zmod3ColSum_wt_lb hbe (Nat.le_trans (vecWt3_add_le lam ei) (by omega))
              rw [hcol'] at hbd
              exact Nat.le_of_mul_le_mul_left (Nat.le_trans hbd hUr2K) (by decide : 1 ≤ 2)
            have hL := gsChiExp3_of_witness b hbe (by decide) h2K hwt'
            rw [hcol'] at hL
            have hR := gsChiExp3_of_witness b hbe (by decide) h2K hlam
            rw [hcol] at hR
            rw [hL, hR, ← omegaPow_add]; congr 1
            dsimp only [zmod3Dot]; rw [← hei_dot]; dsimp only [zmod3Dot]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
          · by_cases hexUr : ∃ lam : Fin (2 * n) → ZMod 3, vecWt3 lam ≤ K ∧
                zmod3ColSum M lam = fun j => U j + c * rowV j
            · exfalso
              obtain ⟨lam, hlam, hcol⟩ := hexUr
              have hcol' : zmod3ColSum M (fun t => lam t - ei t) = U := by
                rw [zmod3ColSum_sub, hcol, hei_col]; funext j; ring
              have hwt' : vecWt3 (fun t => lam t - ei t) ≤ K := by
                have hbd := boundary_zmod3ColSum_wt_lb hbe (Nat.le_trans (vecWt3_sub_le lam ei) (by omega))
                rw [hcol'] at hbd
                exact Nat.le_of_mul_le_mul_left (Nat.le_trans hbd hU2K) (by decide : 1 ≤ 2)
              exact hexU ⟨fun t => lam t - ei t, hwt', hcol'⟩
            · dsimp only [gsChiExp3]
              simp only [hexU, hexUr, ↓reduceDIte, mul_zero]
        rw [hgs_eq]; ring
    -- Step 2: average `1 + ω^{-b i} χ_{row_i} + ω^{b i} χ_{-row_i} = 3 · 1_{row_i(a) = b i}`!
    let rowSat3 (a : Fin n → ZMod 3) : ℚ :=
      if zmod3Dot rowV a = b i then 1 else 0
    have hsat_id : ∀ a : Fin n → ZMod 3,
        QOmega.ofQ (rowSat3 a) =
          QOmega.ofQ (1 / 3) * (1 + omegaPow (-b i) * chi3 rowV a +
            omegaPow (b i) * chi3 (fun j => -rowV j) a) := fun a => by
      have hdot : zmod3Dot (fun j => -rowV j) a = -zmod3Dot rowV a := by
        dsimp only [zmod3Dot]; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => neg_mul _ _
      dsimp only [chi3]
      rw [hdot, ← omegaPow_add, ← omegaPow_add]
      set diff := zmod3Dot rowV a - b i
      have h1 : -b i + zmod3Dot rowV a = diff := by dsimp only [diff]; ring
      have h2 : b i + -zmod3Dot rowV a = -diff := by dsimp only [diff]; ring
      rw [h1, h2]
      dsimp only [rowSat3]
      by_cases heq : zmod3Dot rowV a = b i
      · have hd0 : diff = 0 := sub_eq_zero.mpr heq
        simp only [heq, ↓reduceIte, hd0, neg_zero, omegaPow_zero]
        ext <;> simp only [qomega_ofQ_re, qomega_ofQ_im, qomega_mul_re, qomega_mul_im,
          qomega_add_re, qomega_add_im, qomega_one_re, qomega_one_im] <;> norm_num
      · have hne : diff ≠ 0 := sub_ne_zero.mpr heq
        simp only [heq, ↓reduceIte]
        rcases zmod3_cases_m3 diff with hd0 | hd1 | hd2
        · exact absurd hd0 hne
        · rw [hd1]
          have h10 : (1 : ZMod 3).val = 1 := rfl
          have h1n : (-1 : ZMod 3).val = 2 := rfl
          ext <;> simp only [omegaPow, qomega_ofQ_re, qomega_ofQ_im, qomega_mul_re, qomega_mul_im,
            qomega_add_re, qomega_add_im, qomega_one_re, qomega_one_im, h10, h1n] <;> norm_num
        · rw [hd2]
          have h20 : (2 : ZMod 3).val = 2 := rfl
          have h2n : (-2 : ZMod 3).val = 1 := rfl
          ext <;> simp only [omegaPow, qomega_ofQ_re, qomega_ofQ_im, qomega_mul_re, qomega_mul_im,
            qomega_add_re, qomega_add_im, qomega_one_re, qomega_one_im, h20, h2n] <;> norm_num
    -- Step 3: `E_QOmega[f * rowSat3] = E_QOmega[f]`!
    have hproj_eq : (∑ V : Fin n → ZMod 3,
          (QOmega.ofQ (1 / (3 : ℚ) ^ n) *
            ∑ a : Fin n → ZMod 3, QOmega.ofQ (f.evalQ (enc3 a) * rowSat3 a) *
              chi3 (fun j => -V j) a) * gsChiExp3 M b K V) =
        ∑ V : Fin n → ZMod 3, qHat3 f V * gsChiExp3 M b K V := by
      have h1 := hshift_sum 1
      have h2 := hshift_sum 2
      have h1' : omegaPow (-b i) * (∑ V, (QOmega.ofQ (1 / (3 : ℚ) ^ n) *
          ∑ a, QOmega.ofQ (f.evalQ (enc3 a)) * chi3 (fun j => 1 * rowV j - V j) a) *
            gsChiExp3 M b K V) = ∑ V, qHat3 f V * gsChiExp3 M b K V := by
        rw [h1, ← mul_assoc, ← omegaPow_add, one_mul, neg_add_cancel, omegaPow_zero, one_mul]
      have h2' : omegaPow (b i) * (∑ V, (QOmega.ofQ (1 / (3 : ℚ) ^ n) *
          ∑ a, QOmega.ofQ (f.evalQ (enc3 a)) * chi3 (fun j => 2 * rowV j - V j) a) *
            gsChiExp3 M b K V) = ∑ V, qHat3 f V * gsChiExp3 M b K V := by
        rw [h2, ← mul_assoc, ← omegaPow_add]
        have h3b : b i + 2 * b i = 0 := by
          have hmul3 : b i + 2 * b i = (3 : ZMod 3) * b i := by ring
          rw [hmul3, show (3 : ZMod 3) = 0 by decide, zero_mul]
        rw [h3b, omegaPow_zero, one_mul]
      have hsum3 : (∑ V : Fin n → ZMod 3,
            (QOmega.ofQ (1 / (3 : ℚ) ^ n) *
              ∑ a : Fin n → ZMod 3, QOmega.ofQ (f.evalQ (enc3 a) * rowSat3 a) *
                chi3 (fun j => -V j) a) * gsChiExp3 M b K V) =
          QOmega.ofQ (1 / 3) * (
            (∑ V, qHat3 f V * gsChiExp3 M b K V) +
            omegaPow (-b i) * (∑ V, (QOmega.ofQ (1 / (3 : ℚ) ^ n) *
              ∑ a, QOmega.ofQ (f.evalQ (enc3 a)) * chi3 (fun j => 1 * rowV j - V j) a) *
                gsChiExp3 M b K V) +
            omegaPow (b i) * (∑ V, (QOmega.ofQ (1 / (3 : ℚ) ^ n) *
              ∑ a, QOmega.ofQ (f.evalQ (enc3 a)) * chi3 (fun j => 2 * rowV j - V j) a) *
                gsChiExp3 M b K V)) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun V _ => ?_
        have hdist : ∀ a : Fin n → ZMod 3,
            QOmega.ofQ (f.evalQ (enc3 a) * rowSat3 a) * chi3 (fun j => -V j) a =
            QOmega.ofQ (1 / 3) * (
              QOmega.ofQ (f.evalQ (enc3 a)) * chi3 (fun j => -V j) a +
              omegaPow (-b i) * (QOmega.ofQ (f.evalQ (enc3 a)) * chi3 (fun j => 1 * rowV j - V j) a) +
              omegaPow (b i) * (QOmega.ofQ (f.evalQ (enc3 a)) * chi3 (fun j => 2 * rowV j - V j) a)) := fun a => by
          have hm : QOmega.ofQ (f.evalQ (enc3 a) * rowSat3 a) =
              QOmega.ofQ (f.evalQ (enc3 a)) * QOmega.ofQ (rowSat3 a) := by
            ext <;> simp only [qomega_ofQ_re, qomega_ofQ_im, qomega_mul_re, qomega_mul_im] <;> ring
          rw [hm, hsat_id a]
          have hc1 : chi3 rowV a * chi3 (fun j => -V j) a = chi3 (fun j => 1 * rowV j - V j) a := by
            rw [← chi3_add_left]; congr 1; funext j; ring
          have hc2 : chi3 (fun j => -rowV j) a * chi3 (fun j => -V j) a =
              chi3 (fun j => 2 * rowV j - V j) a := by
            rw [← chi3_add_left]; congr 1; funext j
            have h2m : (-1 : ZMod 3) = 2 := by decide
            calc -rowV j + -V j = (-1 : ZMod 3) * rowV j - V j := by ring
              _ = 2 * rowV j - V j := by rw [h2m]
          calc QOmega.ofQ (f.evalQ (enc3 a)) *
                (QOmega.ofQ (1 / 3) * (1 + omegaPow (-b i) * chi3 rowV a +
                  omegaPow (b i) * chi3 (fun j => -rowV j) a)) * chi3 (fun j => -V j) a
              = QOmega.ofQ (1 / 3) * (
                  QOmega.ofQ (f.evalQ (enc3 a)) * chi3 (fun j => -V j) a +
                  omegaPow (-b i) * (QOmega.ofQ (f.evalQ (enc3 a)) *
                    (chi3 rowV a * chi3 (fun j => -V j) a)) +
                  omegaPow (b i) * (QOmega.ofQ (f.evalQ (enc3 a)) *
                    (chi3 (fun j => -rowV j) a * chi3 (fun j => -V j) a))) := by
                ring
            _ = _ := by rw [hc1, hc2]
        simp_rw [hdist, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp only [qHat3]
        ring
      rw [hsum3, h1', h2']
      have h3 : QOmega.ofQ (1 / 3) * ((∑ V, qHat3 f V * gsChiExp3 M b K V) +
          (∑ V, qHat3 f V * gsChiExp3 M b K V) + (∑ V, qHat3 f V * gsChiExp3 M b K V)) =
          (QOmega.ofQ (1 / 3) * QOmega.ofQ 3) * (∑ V, qHat3 f V * gsChiExp3 M b K V) := by
        have h3q : QOmega.ofQ 3 = 1 + 1 + 1 := by
          ext
          · simp; norm_num
          · simp
        rw [h3q]; ring
      rw [h3]
      have hinv : QOmega.ofQ (1 / 3) * QOmega.ofQ 3 = 1 := by
        ext
        · simp
        · simp
      rw [hinv, one_mul]
    -- Step 4: partition `f(enc3 a) * rowSat3 a` across `suppAssigns3 S` into nonnegative squares!
    let coeff3 (α : Fin n → ZMod 3) : ℚ := (QMLPoly.ofClause cl).evalQ (enc3 α) * rowSat3 α
    let decomp : QMLPoly (n * 3) := (suppAssigns3 S).foldr
      (fun α acc => (((rPoly.mul (indTerm3 α S)).mul
        (rPoly.mul (indTerm3 α S))).scale (coeff3 α)).add acc)
      (QMLPoly.zero (n * 3))
    have hdecomp_eval : ∀ a : Fin n → ZMod 3,
        decomp.evalQ (enc3 a) = f.evalQ (enc3 a) * rowSat3 a := fun a => by
      have hfold : ∀ xs : List (Fin n → ZMod 3),
          (xs.foldr (fun α acc => (((rPoly.mul (indTerm3 α S)).mul
            (rPoly.mul (indTerm3 α S))).scale (coeff3 α)).add acc)
            (QMLPoly.zero (n * 3))).evalQ (enc3 a) =
          (xs.map fun α => (coeff3 α * rPoly.evalQ (enc3 a) * rPoly.evalQ (enc3 a)) *
            (indTerm3 α S).evalQ (enc3 a)).sum := by
        intro xs; induction xs with
        | nil => simp [QMLPoly.evalQ_zero]
        | cons α rest ihr =>
            simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
              List.map_cons, List.sum_cons, ihr]
            have hsq : (indTerm3 α S).evalQ (enc3 a) * (indTerm3 α S).evalQ (enc3 a) =
                (indTerm3 α S).evalQ (enc3 a) := by
              rw [indTerm3_evalQ_enc3]; split_ifs <;> ring
            have hmul : coeff3 α * ((rPoly.evalQ (enc3 a) * (indTerm3 α S).evalQ (enc3 a)) *
                (rPoly.evalQ (enc3 a) * (indTerm3 α S).evalQ (enc3 a))) =
                coeff3 α * rPoly.evalQ (enc3 a) * rPoly.evalQ (enc3 a) *
                  ((indTerm3 α S).evalQ (enc3 a) * (indTerm3 α S).evalQ (enc3 a)) := by ring
            rw [hmul, hsq]
      rw [hfold (suppAssigns3 S), suppAssigns3_partition S ((List.nodup_finRange n).filter _)
        (fun α => coeff3 α * rPoly.evalQ (enc3 a) * rPoly.evalQ (enc3 a)) a]
      have hcoeff_res : coeff3 (restrictToList3 S a) = coeff3 a := by
        dsimp only [coeff3]
        congr 1
        · dsimp only [QMLPoly.ofClause]
          rw [QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly,
            SheraliAdamsCore.clausePoly_eval_eq, SheraliAdamsCore.clausePoly_eval_eq]
          congr 1; congr 1
          have hfl : ∀ l : List (Lit (n * 3)),
              (∀ lt ∈ l, (decodeHomVar (by decide : 0 < 3) lt.var).1 ∈ S) →
              ThresholdAndNaturalProofsFrontier.intSum l
                (fun lt => if lt.eval (enc3 (restrictToList3 S a)) then (1 : Int) else 0) =
              ThresholdAndNaturalProofsFrontier.intSum l
                (fun lt => if lt.eval (enc3 a) then (1 : Int) else 0) := by
            intro l hl
            refine ThresholdAndNaturalProofsFrontier.intSum_congr fun lt hlt => ?_
            have hltS := hl lt hlt
            have hev_eq : lt.eval (enc3 (restrictToList3 S a)) = lt.eval (enc3 a) := by
              simp only [Lit.eval, enc3, encodeCSPAssign, show (0 : Nat) < 3 by decide, ↓reduceDIte,
                restrictToList3, hltS, ↓reduceIte]
            rw [hev_eq]
          refine hfl cl fun lt hlt => ?_
          dsimp only [cl] at hlt
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hlt
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
          change (decodeHomVar (by decide : 0 < 3) (cspVar S[k.val] (τ k))).1 ∈ S
          rw [decodeHomVar_cspVar]
          exact List.getElem_mem k.isLt
        · dsimp only [rowSat3]
          have hdot_eq : zmod3Dot rowV (restrictToList3 S a) = zmod3Dot rowV a := by
            dsimp only [zmod3Dot]; refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hM : M i j
            · have hjS : j ∈ S := List.mem_filter.mpr ⟨List.mem_finRange j, hM⟩
              simp [rowV, hM, restrictToList3, hjS]
            · simp [rowV, hM]
          rw [hdot_eq]
      rw [hcoeff_res]
      dsimp only [f, coeff3]
      simp only [QMLPoly.evalQ_mul]
      ring
    have heq_main : evalLinearQ (gsMono3 M b K) f = evalLinearQ (gsMono3 M b K) decomp := by
      rw [evalLinearQ_gsMono3, evalLinearQ_gsMono3, ← hproj_eq]
      congr 1; refine Finset.sum_congr rfl fun V _ => ?_
      congr 1; dsimp only [qHat3]; congr 1
      refine Finset.sum_congr rfl fun a _ => by rw [hdecomp_eval a]
    change 0 ≤ evalLinearQ (gsMono3 M b K) f
    rw [heq_main]
    have hnn : ∀ xs : List (Fin n → ZMod 3),
        0 ≤ evalLinearQ (gsMono3 M b K) (xs.foldr
          (fun α acc => (((rPoly.mul (indTerm3 α S)).mul
            (rPoly.mul (indTerm3 α S))).scale (coeff3 α)).add acc) (QMLPoly.zero (n * 3))) := by
      intro xs; induction xs with
      | nil => simp [evalLinearQ_zero]
      | cons α rest ihxs =>
          simp only [List.foldr_cons, evalLinearQ_add, evalLinearQ_scale]
          refine add_nonneg (mul_nonneg ?_
            (gs_sq_nonneg3 b hbe (by decide) h2K (rPoly.mul (indTerm3 α S)) ?_)) ihxs
          · dsimp only [coeff3, rowSat3]
            by_cases hrow : zmod3Dot rowV α = b i
            · simp only [hrow, ↓reduceIte, mul_one]
              refine (QMLPoly.evalQ_ofClause_nonneg cl (enc3 α)).mpr ?_
              -- `α` satisfies row `i`, while `τ` violates row `i`, so `enc3 α` satisfies `cl`!
              have hτ_false : (linRel 3 S.length ⟨(b i).val, ZMod.val_lt _⟩).holds τ = false := by
                have hb := (List.mem_filter.mp hτ_f).2
                cases hr' : (linRel 3 S.length _).holds τ with
                | false => rfl
                | true => rw [hr'] at hb; cases hb
              have hsum_α : finSumNat (fun k : Fin S.length => ⟨(α S[k.val]).val, ZMod.val_lt _⟩) % 3 =
                  (b i).val := by
                have hdot_S : zmod3Dot rowV α = (S.map α).sum := by
                  dsimp only [zmod3Dot, S, rowSupport]
                  have hfilt : ∀ l : List (Fin n),
                      ((l.filter fun j => M i j).map α).sum =
                        (l.map fun j => rowV j * α j).sum := by
                    intro l; induction l with
                    | nil => simp
                    | cons j js ihl =>
                        rw [List.filter_cons, List.map_cons, List.sum_cons]
                        cases hM : M i j <;> simp [rowV, hM, ihl]
                  rw [hfilt (List.finRange n), Fin.sum_univ_def]
                rw [hdot_S] at hrow
                have hfin_eq : finSumNat (fun k : Fin S.length =>
                    (⟨(α S[k.val]).val, ZMod.val_lt _⟩ : Fin 3)) = (S.map fun j => (α j).val).sum :=
                  finSumNat_getElem (fun j => (⟨(α j).val, ZMod.val_lt _⟩ : Fin 3)) S
                have hz_sum : ∀ l : List (Fin n),
                    ((l.map fun j => (α j).val).sum : ZMod 3) = (l.map α).sum := by
                  intro l; induction l with
                  | nil => simp
                  | cons j js ih => simp [ih]
                rw [hfin_eq, ← ZMod.val_natCast (n := 3), hz_sum S, hrow]
              have hex_diff : ∃ k : Fin S.length, (α S[k.val]).val ≠ (τ k).val := by
                by_contra hall
                push Not at hall
                have hfun : (fun k : Fin S.length => (⟨(α S[k.val]).val, ZMod.val_lt _⟩ : Fin 3)) = τ :=
                  funext fun k => Fin.ext (hall k)
                rw [hfun] at hsum_α
                dsimp only [linRel] at hτ_false
                rw [hsum_α] at hτ_false
                simp at hτ_false
              obtain ⟨k, hk_ne⟩ := hex_diff
              dsimp only [Clause.eval]
              rw [List.any_eq_true]
              refine ⟨⟨homVar S[k.val] (τ k), false⟩, ?_, ?_⟩
              · dsimp only [cl]
                exact List.mem_map.mpr ⟨(S[k.val], τ k),
                  List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, rfl⟩
              · have hdv : enc3 α (homVar S[k.val] (τ k)) =
                    decide ((⟨(α S[k.val]).val, ZMod.val_lt _⟩ : Fin 3) = τ k) := by
                  dsimp only [enc3, encodeCSPAssign]
                  simp only [show (0 : Nat) < 3 by decide, ↓reduceDIte]
                  rw [show homVar S[k.val] (τ k) = cspVar S[k.val] (τ k) from rfl, decodeHomVar_cspVar]
                simp only [Lit.eval, hdv]
                change (decide ((⟨(α S[k.val]).val, ZMod.val_lt _⟩ : Fin 3) = τ k) == false) = true
                have hne : (⟨(α S[k.val]).val, ZMod.val_lt _⟩ : Fin 3) ≠ τ k :=
                  fun h => hk_ne (congrArg Fin.val h)
                simp [hne]
            · simp [hrow]
          · have h1 := QMLPoly.maxDeg_mul_le rPoly (indTerm3 α S)
            have h2 := indTerm3_maxDeg_le α S
            have h3 : S.length ≤ 8 := hwt i
            dsimp only [K, r] at hr ⊢
            omega
    exact hnn (suppAssigns3 S)

private theorem list_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_ys : x ∈ ys := hsub x List.mem_cons_self
      have hsub' : ∀ z ∈ xs, z ∈ ys.filter (fun u => decide (u ≠ x)) := fun z hz =>
        List.mem_filter.mpr ⟨hsub z (List.mem_cons_of_mem x hz),
          decide_eq_true (fun h => hx_nin (h ▸ hz))⟩
      have ih := list_nodup_length_le_of_subset hxs_nd hsub'
      have hlen_lt : (ys.filter (fun u => decide (u ≠ x))).length < ys.length := by
        have hgen : ∀ l : List α, x ∈ l → (l.filter (fun u => decide (u ≠ x))).length < l.length := by
          intro l hl; induction l with
          | nil => cases hl
          | cons a as ihl =>
              rw [List.filter_cons]
              by_cases hax : a = x
              · subst hax
                simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons]
                exact Nat.lt_succ_of_le (List.length_filter_le _ _)
              · have hx_as : x ∈ as := (List.mem_cons.mp hl).resolve_left (fun h => hax h.symm)
                simp only [hax, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
                exact Nat.succ_lt_succ (ihl hx_as)
        exact hgen ys hx_ys
      rw [List.length_cons]; omega

private theorem mod3_width_arith (k : Nat) :
    let p := max 1 k
    let n := max 12080 (604 * (12 * p + 120))
    3 * p + 9 ≤ (2 * ((n / 604 - 1) / 2) - 16) / 2 := by
  intro p n; omega

/-- **Unbounded Width of Affine `LIN_2` and `LIN_3` (`linTemplate_unbounded_width`):**
For both `p = 2` and `p = 3`, `linTemplate p 8` admits no majority (or `m`-near-unanimity)
polymorphism and fails bounded width: for every `k : Nat`, there exists `n` and an unsatisfiable
instance `I : CSPInstance (linTemplate p 8) n` admitting a `CSPKConsistency I k` family. -/
theorem linTemplate_unbounded_width :
    (¬ HasMajority (linTemplate 2 8) ∧ ∀ m, ¬ HasNearUnanimity m (linTemplate 2 8)) ∧
    (¬ HasMajority (linTemplate 3 8) ∧ ∀ m, ¬ HasNearUnanimity m (linTemplate 3 8)) ∧
    (∀ k : Nat, ∃ n : Nat,
      CSPUnsat (expanderMod2CSP n) ∧ Nonempty (CSPKConsistency (expanderMod2CSP n) k)) ∧
    (∀ k : Nat, ∃ n : Nat,
      CSPUnsat (expanderMod3CSP n) ∧ Nonempty (CSPKConsistency (expanderMod3CSP n) k)) := by
  refine ⟨⟨linTemplate_no_majority (p := 2) (k := 8) (by decide) (by decide),
      fun m => linTemplate_no_nearUnanimity (p := 2) (k := 8) (by decide) (by decide) m⟩,
    ⟨linTemplate_no_majority (p := 3) (k := 8) (by decide) (by decide),
      fun m => linTemplate_no_nearUnanimity (p := 3) (k := 8) (by decide) (by decide) m⟩,
    ?_, ?_⟩
  · intro k
    let p := max 1 k
    let n := max 12080 (604 * (8 * p + 120))
    refine ⟨n, expanderMod2CSP_unsat n, ?_⟩
    have hE := expanderMod2CSP_sos_pseudoExpectation n (le_max_left _ _)
    have hma : (linTemplate 2 8).maxArity ≤ 8 := by
      have hgen : ∀ (l : List (RelSymbol 2)), (∀ R ∈ l, R.arity ≤ 8) →
          l.foldl (fun acc R => max acc R.arity) 0 ≤ 8 := by
        intro l; suffices ∀ acc, acc ≤ 8 → (∀ R ∈ l, R.arity ≤ 8) →
            l.foldl (fun a R => max a R.arity) acc ≤ 8 from this 0 (by decide)
        induction l with
        | nil => intro acc ha _; exact ha
        | cons R rest ih =>
            intro acc ha hR
            exact ih (max acc R.arity) (Nat.max_le.mpr ⟨ha, hR R List.mem_cons_self⟩)
              (fun S hS => hR S (List.mem_cons_of_mem R hS))
      refine hgen _ fun R hR => ?_
      dsimp only [linTemplate] at hR
      obtain ⟨r, hr, hR'⟩ := List.mem_flatMap.mp hR
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hR'
      exact Nat.lt_succ_iff.mp (List.mem_range.mp hr)
    have hD_lb : n / 1208 + (2 * 8 + 16) ≤ 2 * ((n / 604 - 1) / 2) - 16 := by dsimp only [n]; omega
    -- Direct 4-line contradiction via `csp_kConsistency_duality` + `sosPseudo_to_saPseudo`:
    have hp1 : 1 ≤ p := le_max_left 1 k
    have hne_p : Nonempty (CSPKConsistency (expanderMod2CSP n) p) := by
      by_contra hno
      have hempty : IsEmpty (CSPKConsistency (expanderMod2CSP n) p) := ⟨fun H => hno ⟨H⟩⟩
      obtain ⟨_, _, _, ⟨σ, _, hdeg, _⟩⟩ := (csp_kConsistency_duality (by decide) (expanderMod2CSP n)).2 p hp1 hempty
      let D := 2 * ((n / 604 - 1) / 2) - 16
      let E_sa := sosPseudo_to_saPseudo hE (show 2 * (D / 2) ≤ D by omega)
      have h1 : max (p * 2 - 1) (max 2 (max 2 (linTemplate 2 8).maxArity)) ≤ 2 * p + 8 :=
        Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩⟩
      have hdeg1 : σ.degree ≤ 2 * p + 9 := le_trans hdeg (Nat.add_le_add_right h1 1)
      have hD_le : 2 * p + 9 ≤ D / 2 := by dsimp only [D, n]; omega
      exact sa_pseudoExpectation_blocks_sa_refutation E_sa σ (le_trans hdeg1 hD_le)
    obtain ⟨H⟩ := hne_p
    exact ⟨{ mem := fun f => H.mem f ∧ (relDom f).length ≤ k
             witness := fun _ => none
             witness_mem := ⟨H.empty_mem, by
               have h0 : relDom (fun (_ : Fin n) => (none : Option (Fin 2))) = [] :=
                 List.filter_eq_nil_iff.mpr fun _ _ => by simp
               rw [h0]; exact Nat.zero_le k⟩
             card_le := fun h => h.2
             consistent := fun h => H.consistent h.1
             downward := by
               rintro f' f h hsub
               exact ⟨H.downward h.1 hsub, by
                 have hdom_sub : ∀ v ∈ relDom f', v ∈ relDom f := fun v hv => by
                   dsimp only [relDom] at hv ⊢; rw [List.mem_filter] at hv ⊢
                   refine ⟨hv.1, ?_⟩
                   cases hf' : f' v with
                   | none => rw [hf'] at hv; simp at hv
                   | some a => rw [hsub v a hf']; rfl
                 exact Nat.le_trans
                   (list_nodup_length_le_of_subset ((List.nodup_finRange n).filter _) hdom_sub)
                   h.2⟩
             forth := fun v h hlt => by
               obtain ⟨b, hb⟩ := H.forth v h.1 (by dsimp only [p]; omega)
               exact ⟨b, hb, Nat.le_trans (relDom_relSet_length_le _ v b) hlt⟩ }⟩
  · intro k
    let p := max 1 k
    let n := max 12080 (604 * (12 * p + 120))
    refine ⟨n, expanderMod3CSP_unsat n, ?_⟩
    have hE := expanderMod3CSP_sos_pseudoExpectation n (le_max_left _ _)
    have hma : (linTemplate 3 8).maxArity ≤ 8 := by
      have hgen : ∀ (l : List (RelSymbol 3)), (∀ R ∈ l, R.arity ≤ 8) →
          l.foldl (fun acc R => max acc R.arity) 0 ≤ 8 := by
        intro l; suffices ∀ acc, acc ≤ 8 → (∀ R ∈ l, R.arity ≤ 8) →
            l.foldl (fun a R => max a R.arity) acc ≤ 8 from this 0 (by decide)
        induction l with
        | nil => intro acc ha _; exact ha
        | cons R rest ih =>
            intro acc ha hR
            exact ih (max acc R.arity) (Nat.max_le.mpr ⟨ha, hR R List.mem_cons_self⟩)
              (fun S hS => hR S (List.mem_cons_of_mem R hS))
      refine hgen _ fun R hR => ?_
      dsimp only [linTemplate] at hR
      obtain ⟨r, hr, hR'⟩ := List.mem_flatMap.mp hR
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hR'
      exact Nat.lt_succ_iff.mp (List.mem_range.mp hr)
    have hp1 : 1 ≤ p := le_max_left 1 k
    have hne_p : Nonempty (CSPKConsistency (expanderMod3CSP n) p) := by
      by_contra hno
      have hempty : IsEmpty (CSPKConsistency (expanderMod3CSP n) p) := ⟨fun H => hno ⟨H⟩⟩
      obtain ⟨_, _, _, ⟨σ, _, hdeg, _⟩⟩ := (csp_kConsistency_duality (by decide) (expanderMod3CSP n)).2 p hp1 hempty
      let D := 2 * ((n / 604 - 1) / 2) - 16
      let E_sa := sosPseudo_to_saPseudo hE (show 2 * (D / 2) ≤ D by omega)
      have h1 : max (p * 3 - 1) (max 3 (max 2 (linTemplate 3 8).maxArity)) ≤ 3 * p + 8 :=
        Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩⟩
      have hdeg1 : σ.degree ≤ 3 * p + 9 := le_trans hdeg (Nat.add_le_add_right h1 1)
      exact sa_pseudoExpectation_blocks_sa_refutation E_sa σ
        (le_trans hdeg1 (mod3_width_arith k))
    obtain ⟨H⟩ := hne_p
    exact ⟨{ mem := fun f => H.mem f ∧ (relDom f).length ≤ k
             witness := fun _ => none
             witness_mem := ⟨H.empty_mem, by
               have h0 : relDom (fun (_ : Fin n) => (none : Option (Fin 3))) = [] :=
                 List.filter_eq_nil_iff.mpr fun _ _ => by simp
               rw [h0]; exact Nat.zero_le k⟩
             card_le := fun h => h.2
             consistent := fun h => H.consistent h.1
             downward := by
               rintro f' f h hsub
               exact ⟨H.downward h.1 hsub, by
                 have hdom_sub : ∀ v ∈ relDom f', v ∈ relDom f := fun v hv => by
                   dsimp only [relDom] at hv ⊢; rw [List.mem_filter] at hv ⊢
                   refine ⟨hv.1, ?_⟩
                   cases hf' : f' v with
                   | none => rw [hf'] at hv; simp at hv
                   | some a => rw [hsub v a hf']; rfl
                 exact Nat.le_trans
                   (list_nodup_length_le_of_subset ((List.nodup_finRange n).filter _) hdom_sub)
                   h.2⟩
             forth := fun v h hlt => by
               obtain ⟨b, hb⟩ := H.forth v h.1 (by dsimp only [p]; omega)
               exact ⟨b, hb, Nat.le_trans (relDom_relSet_length_le _ v b) hlt⟩ }⟩


end PNP.MaltsevLinearCSPSeparationsCore
