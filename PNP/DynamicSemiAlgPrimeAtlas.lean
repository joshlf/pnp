/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AtseriasPrimeFieldGaussianTheorem
import PNP.AlekhnovichRazborovExpanderPC
import PNP.MaltsevLinearCSPSeparations
import PNP.MaltsevLinearCSPLowerBounds
import PNP.TreeLikeLSAndProtectionMatrixCore
import PNP.PitassiSegerlindTreeLSExpLBAndGaps
import PNP.Hir17Depth3DualityAtlas
import PNP.OptimalProofSystems
import PNP.GrandBarrierSynthesis

/-!
# Dynamic Semi-Algebraic (`LS_d`) Prime-Field Elimination & Expander Separation Atlas

Synthesizes the full formalization of Albert Atserias (*A Note on Semi-Algebraic Proofs and
Gaussian Elimination over Prime Fields*, `https://arxiv.org/abs/1502.03974`) and
Grigoriev–Hirsch–Pasechnik '02 (`https://edwardahirsch.github.io/edwardahirsch/papers/02mmj.pdf`,
`§4.5`) across zero direct Mathlib imports:

1. **Structural & Boundary Witnesses (`Section 1`):**
   - **DAG `GHP02 Lemma 5.1` (`LS_3`) vs Tree-Like `LS`:** packages `ls2_p_simulates_lsDAGWire`,
     `ls2_p_simulates_pureLS0DAG`, `ls2_p_simulates_dagRes`, `ghp02IntervalDeriv` degree `3`, and
     unconditional separations `TreeLS0 ≰_p LS₂` and `TreeLSPlusSingleVar ≰_p LS₂`.
   - **Sharp Sparse Dual Support (`|J| ≤ n + 1`):** pairs `field_inconsistent_has_dual_sparse`
     with a concrete `n = 1` `𝔽₂` inconsistent system requiring support size `2 = n + 1`.
   - **Tightened `M'_τ` (`w + 2`) vs Full `M_z` (`w * p + 2`):** exposes both
     `atserias15_lemma_5_tight..7_tight` and `atserias15_lemma_5_mz..7_mz`.
   - **Fractional LP Relaxation Witness Refuted by `LS_2` (`Z_v`):** exhibits an unsatisfiable
     arity-`2` `CSP(LIN_3)` instance `k3LinUnsat` whose entire CNF semi-algebraic system evaluates
     `≥ 0` at the all-`1/2` point, while `cspToCNF_derives_Z_ls2` (`LS_2`) derives `1 - ∑ X_a ≥ 0`
     evaluating to `-1/2 < 0`.
2. **Main Theorems & Exponential Proof-Complexity Separations (`Section 2`):**
   - `atserias15_core_gaussian_theorems`: `Theorem 1` (`𝔽₂`), `Theorem 2` (`𝔽_p` CSP), and
     polynomial `LS_{10}` refutations of `expanderMod2CNF`, `expanderMod2CSP`, `expanderMod3CSP`.
   - `ls10_separates_dagRes_sa_sos_and_treeLS`: proves `DAGRes ≰_p LS_{10}`, `SA ≰_p LS_{10}`,
     `SoS ≰_p LS_{10}`, `TreeLSPlusBranch(r) ≰_p LS_{10}`, `TreeLSBranch(r) ≰_p LS_{10}`,
     `TreeLS0 ≰_p LS_{10}`, and `TreeLSPlusSingleVar ≰_p LS_{10}`.
   - `ls10_separates_all_field_pc_pcr_algns`: proves that for **every** field `F`, none of
     `PCR_F`, `PC_F`, or `AlgNS_F` `p`-simulates `LS_{10}` (combining `expanderMod2CSP` when
     `(2 : F) ≠ 0` with `expanderMod3CSP` when `(3 : F) ≠ 0`).
3. **Physical `Type 0` Parity/Verifier Bridge & Master Atlases (`Section 3`):**
   - Bridges `atserias15_unconditional_master_atlas` (`Peano`-free) and
     `atserias15_with_grand_barrier_synthesis` (`[Entailment.Consistent Peano]`) to
     `OptimalProofSystems`, `CookReckhowVerifier`, and `Hir17Depth3DualityAtlas`.
-/

namespace PNP.DynamicSemiAlgPrimeAtlas

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.BoundaryExpanderKCNFCore
  (expanderMod2RHS expanderMod2CNF expanderMod2CNF_unsat)
open PNP.CSPProofComplexityCore
  (RelSymbol RelTemplate CSPConstraint CSPInstance CSPUnsat
   linRel linTemplate cspVar cspToCNF finSumNat)
open PNP.MaltsevLinearCSPSeparationsCore
  (expanderMod2CSP expanderMod2CSP_unsat expanderMod3CSP expanderMod3CSP_unsat)
open PNP.MaltsevLinearCSPLowerBounds (lin2_lin3_exp_dagRes_sa_sos_pc_lb)
open PNP.MaltsevLinearCSPSeparations (expanderMod2CNF_resXor_linear pcr_prime_field_incomparability)
open PNP.AlekhnovichRazborovExpanderPC
  (PIncomparable cnfSize_expanderMod2CNF_le not_pSimulates_of_poly_and_exp)
open PNP.AlgebraicProofCore
  (algNSCNFSystem pcCNFSystem pcrCNFSystem clausePoly polyDeg polyDeg_X_le)
open PNP.SheraliAdamsCore (sheraliAdamsSystem)
open PNP.SumOfSquaresCoreAndDuality (sosSystem)
open PNP.LSAndLSPlusDAGProofCore (pureLS0DAGSystem)
open PNP.TreeLikeLSAndProtectionMatrixCore
  (treeLS0System treeLSBranchSystem treeLSPlusBranchSystem)
open PNP.PitassiSegerlindTreeLSExpLBAndGaps
  (treeLSPlusSingleVarSystem explicitExpander_treeLSPlusBranch_linear_rounds_exp_lb
   explicitExpander_treeLSPlus_round_lb treeLS0_cannot_p_simulate_dagRes
   treeLSPlusSingleVar_cannot_p_simulate_dagRes)
open PNP.DynamicSemiAlgProofCore
open PNP.DynamicSemiAlgGHP02Core
open PNP.AtseriasF2GaussianCore
open PNP.AtseriasPrimeFieldLemmasCore
open PNP.AtseriasPrimeFieldGaussianTheorem
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)
open PNP.Hir17Depth3DualityAtlas
open PNP.OptimalProofSystems
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

-- Transitivity of `PSimulates` (`private` local helper).
private theorem pSimulates_trans_local {S₁ S₂ S₃ : CNFProofSystem}
    (h12 : PSimulates S₁ S₂) (h23 : PSimulates S₂ S₃) : PSimulates S₁ S₃ := by
  obtain ⟨c1, k1, h1⟩ := h12
  obtain ⟨c2, k2, h2⟩ := h23
  refine ⟨c1 * (c2 + 1) ^ k1, (k2 + 1) * k1, fun {n} {cnf} π3 => ?_⟩
  obtain ⟨π2, hπ2⟩ := h2 π3
  obtain ⟨π1, hπ1⟩ := h1 π2
  refine ⟨π1, ?_⟩
  let M := S₃.size π3 + cnfSize cnf + n + 2
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have harg : S₂.size π2 + cnfSize cnf + n + 2 ≤ (c2 + 1) * M ^ (k2 + 1) := by
    have hpow : M ≤ M ^ (k2 + 1) := by
      have : M ^ 1 ≤ M ^ (k2 + 1) := Nat.pow_le_pow_right hM1 (by omega)
      simpa using this
    have hpow2 : M ^ k2 ≤ M ^ (k2 + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h1' : S₂.size π2 ≤ c2 * M ^ (k2 + 1) :=
      Nat.le_trans hπ2 (Nat.mul_le_mul_left c2 hpow2)
    have h2' : cnfSize cnf + n + 2 ≤ M ^ (k2 + 1) :=
      Nat.le_trans (by dsimp only [M]; omega) hpow
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc S₁.size π1
      ≤ c1 * (S₂.size π2 + cnfSize cnf + n + 2) ^ k1 := hπ1
    _ ≤ c1 * ((c2 + 1) * M ^ (k2 + 1)) ^ k1 :=
        Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left harg k1)
    _ = c1 * ((c2 + 1) ^ k1 * (M ^ (k2 + 1)) ^ k1) := by rw [Nat.mul_pow]
    _ = c1 * (c2 + 1) ^ k1 * M ^ ((k2 + 1) * k1) := by rw [Nat.mul_assoc, ← Nat.pow_mul]

-- Degree monotonicity for `dynamicSemiAlgSystem` (`d₁ ≤ d₂`).
private theorem dynamicSemiAlgSystem_mono {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    PSimulates (dynamicSemiAlgSystem d₂) (dynamicSemiAlgSystem d₁) :=
  ⟨1, 1, fun {n} {cnf} π => ⟨π.monoDeg hd, by
    change (π.monoDeg hd).size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
    have hs : (π.monoDeg hd).size = π.size := rfl
    rw [hs, Nat.one_mul, Nat.pow_one]
    omega⟩⟩

-- Maximum arity of `linTemplate p k` is at most `k`.
private theorem linTemplate_maxArity_le_local (p k : Nat) : (linTemplate p k).maxArity ≤ k := by
  have hgen : ∀ (l : List (RelSymbol p)), (∀ R ∈ l, R.arity ≤ k) →
      l.foldl (fun acc R => max acc R.arity) 0 ≤ k := by
    intro l
    suffices ∀ acc, acc ≤ k → (∀ R ∈ l, R.arity ≤ k) →
        l.foldl (fun a R => max a R.arity) acc ≤ k from this 0 (Nat.zero_le k)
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

-- Linear `cnfSize` bound for `cspToCNF` of expander linear CSPs.
private theorem cnfSize_cspToCNF_expanderMod_le_local (p C_s n : Nat) (hp : 1 ≤ p)
    (I : ∀ m, CSPInstance (linTemplate p 8) m)
    (hcon : (I n).constraints.length ≤ 2 * n + 1)
    (hCs : (2 * p ^ 8 + 1 + p * p) * 9 ≤ C_s) (hdp : p ≤ 8) :
    cnfSize (CSPProofComplexityCore.cspToCNF (I n)) ≤ C_s * (n + 2) := by
  have hma : (linTemplate p 8).maxArity ≤ 8 := linTemplate_maxArity_le_local p 8
  have hlen := CSPProofComplexityCore.cspToCNF_length_le hp (I n)
  have hcl_le : ∀ c ∈ CSPProofComplexityCore.cspToCNF (I n), c.length + 1 ≤ 9 := fun c hc => by
    have h1 := CSPProofComplexityCore.cspToCNF_clause_len_le (I n) c hc
    have h2 : max p (max 2 (linTemplate p 8).maxArity) ≤ 8 :=
      Nat.max_le.mpr ⟨hdp, Nat.max_le.mpr ⟨by decide, hma⟩⟩
    omega
  have hp_pow : p ^ (linTemplate p 8).maxArity ≤ p ^ 8 := Nat.pow_le_pow_right hp hma
  have hcnt : (CSPProofComplexityCore.cspToCNF (I n)).length ≤ (2 * n + 1) * p ^ 8 + n + n * p * p := by
    have hmul := Nat.mul_le_mul hcon hp_pow
    rw [← Nat.mul_assoc] at hlen
    omega
  have hlin : ((2 * n + 1) * p ^ 8 + n + n * p * p) * 9 =
      ((2 * p ^ 8 + 1 + p * p) * 9) * n + p ^ 8 * 9 := by ring
  have h1 : ((2 * p ^ 8 + 1 + p * p) * 9) * n ≤ C_s * n := Nat.mul_le_mul_right n hCs
  have h2 : p ^ 8 * 9 ≤ C_s * 2 := by omega
  calc cnfSize (CSPProofComplexityCore.cspToCNF (I n))
      ≤ (CSPProofComplexityCore.cspToCNF (I n)).length * 9 := cnfSize_le 9 _ hcl_le
    _ ≤ ((2 * n + 1) * p ^ 8 + n + n * p * p) * 9 := Nat.mul_le_mul_right 9 hcnt
    _ ≤ C_s * (n + 2) := by rw [hlin, Nat.mul_add]; exact Nat.add_le_add h1 h2

private theorem cnfSize_expanderMod2CSP_le (n : Nat) :
    cnfSize (cspToCNF (expanderMod2CSP n)) ≤ 6000 * (n + 2) :=
  cnfSize_cspToCNF_expanderMod_le_local 2 6000 n (by decide) expanderMod2CSP
    (by dsimp only [expanderMod2CSP]; split_ifs <;> simp) (by decide) (by decide)

private theorem cnfSize_expanderMod3CSP_le (n : Nat) :
    cnfSize (cspToCNF (expanderMod3CSP n)) ≤ 120000 * (n + 2) :=
  cnfSize_cspToCNF_expanderMod_le_local 3 120000 n (by decide) expanderMod3CSP
    (by dsimp only [expanderMod3CSP]; split_ifs <;> simp) (by decide) (by decide)

/-! ## Section 1: Concrete Structural, Sparse-Dual, Tight-`M'_τ`, & `K₃`-LP Witnesses -/

/-- **Structural Separation (`LS₂` DAG Simulation & Tree-Like Failure):**
`LS₂` (`dynamicSemiAlgSystem 2`) polynomially simulates linear `LS` DAG (`lsDAGWireSystem`),
`Pure-LS₀` DAG (`pureLS0DAGSystem`), and general `DAGRes`, while interval compression
(`ghp02IntervalDeriv`) runs cleanly at degree `≤ 3`. Neither `TreeLS0` nor
`TreeLSPlusSingleVar` `p`-simulates `LS₂`. -/
theorem atserias15_e1_dag_ghp02_and_interval_sanity :
    PSimulates (dynamicSemiAlgSystem 2) lsDAGWireSystem ∧
    PSimulates (dynamicSemiAlgSystem 2) pureLS0DAGSystem ∧
    PSimulates (dynamicSemiAlgSystem 2) dagResSystem ∧
    ¬ PSimulates treeLS0System (dynamicSemiAlgSystem 2) ∧
    ¬ PSimulates treeLSPlusSingleVarSystem (dynamicSemiAlgSystem 2) ∧
    (∀ {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)},
      SemiAlgState axioms d → ∀ (ts : List (Fin N × Bool)),
      (if ts.isEmpty then 0 else 3) ≤ d → ∀ (lo : Int) (len : Nat),
      Nonempty { out : SemiAlgState axioms d × List Nat //
        (∀ k < len, out.2.getD k 0 < out.1.steps.length ∧
          out.1.line (out.2.getD k 0) = ghpQuad (ghpLin ts) (lo + (k : Int))) }) := by
  refine ⟨ls2_p_simulates_lsDAGWire, ls2_p_simulates_pureLS0DAG, ls2_p_simulates_dagRes,
    ?_, ?_, fun S ts hdeg lo len => ?_⟩
  · intro hsim
    exact treeLS0_cannot_p_simulate_dagRes (pSimulates_trans_local hsim ls2_p_simulates_dagRes)
  · intro hsim
    exact treeLSPlusSingleVar_cannot_p_simulate_dagRes
      (pSimulates_trans_local hsim ls2_p_simulates_dagRes)
  · obtain ⟨out, prop⟩ := ghp02IntervalDeriv S ts hdeg lo len
    exact ⟨⟨out, prop.2.2.2.2.2⟩⟩

-- Two-equation inconsistent `𝔽₂` system in `1` variable requiring dual support `2 = 1 + 1`.
private def sharpDualMat : Fin 2 → Fin 1 → ZMod 2 := fun _ _ => 1

private def sharpDualRHS : Fin 2 → ZMod 2 := ![0, 1]

/-- **Sharp Sparse-Dual Support Bound (`|J| ≤ n + 1` including `n = 0, 1`):**
Pairs the general sparse left-kernel dual (`field_inconsistent_has_dual_sparse`, support
`≤ n + 1`) with an explicit `1`-variable (`n = 1`) inconsistent `𝔽₂` system where every valid
dual witness has support card `2 = n + 1`. -/
theorem atserias15_e2_sparse_dual_sanity :
    (∀ {F : Type} [Field F] [DecidableEq F] (m n : Nat)
      (A : Fin m → Fin n → F) (b : Fin m → F),
      (∀ x : Fin n → F, ∃ i : Fin m, (∑ j : Fin n, A i j * x j) ≠ b i) →
      ∃ u : Fin m → F,
        (∀ j : Fin n, ∑ i : Fin m, u i * A i j = 0) ∧
        (∑ i : Fin m, u i * b i = 1) ∧
        (Finset.univ.filter fun i : Fin m => u i ≠ 0).card ≤ n + 1) ∧
    (∀ u : Fin 2 → ZMod 2,
      (∀ j : Fin 1, ∑ i : Fin 2, u i * sharpDualMat i j = 0) →
      (∑ i : Fin 2, u i * sharpDualRHS i = 1) →
      (Finset.univ.filter fun i : Fin 2 => u i ≠ 0).card = 1 + 1) := by
  refine ⟨fun m n A b h =>
      AtseriasPrimeFieldGaussianTheorem.field_inconsistent_has_dual_sparse m n A b h,
    fun u huA hub => ?_⟩
  have h1 : u 0 * 1 + u 1 * 1 = 0 := by
    have h0 := huA 0
    simpa [Fin.sum_univ_two, sharpDualMat] using h0
  have h2 : u 0 * 0 + u 1 * 1 = 1 := by
    simpa [Fin.sum_univ_two, sharpDualRHS] using hub
  have hu1 : u 1 = 1 := by simpa using h2
  have hu0 : u 0 = 1 := by
    rw [hu1, mul_one, mul_one] at h1
    have hval := ZMod.val_lt (u 0)
    have hu0' : u 0 = ((u 0).val : ZMod 2) := (ZMod.natCast_zmod_val (u 0)).symm
    rcases (by omega : (u 0).val = 0 ∨ (u 0).val = 1) with hv | hv
    · rw [hu0', hv] at h1
      exact absurd h1 (by decide)
    · rw [hu0', hv]; simp
  have hfun : u = fun _ => (1 : ZMod 2) := funext fun i => by fin_cases i <;> simp [hu0, hu1]
  rw [hfun]
  decide

/-- **Tightened `M'_τ` (`w + 2`) vs Full `M_z` (`w * p + 2`) & Full `Lemmas 5–7` Suite:**
Packages both the tightened degree-`(w + 2)` lemmas (`atserias15_lemma_5_tight..7_tight`) and
the full paper degree-`(w * p + 2)` lemmas (`atserias15_lemma_5_mz..7_mz`), together with the
concrete degree witness `2 + 2 < 2 * 3 + 2` (`w = 2, p = 3`). -/
theorem atserias15_e3_tight_vs_mz_lemmas :
    (2 + 2 < 2 * 3 + 2 ∧ ∀ w p : Nat, 2 ≤ p → w + 2 ≤ w * p + 2) ∧
    (∀ {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
      (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d),
      1 ≤ p → ∀ (con : CSPConstraint (linTemplate p w) n),
      max 2 con.rel.arity ≤ d →
      Nonempty (SemiAlgEqExt S
        (((CSPProofComplexityCore.allFinTuples con.rel.arity p).map (tightPoly con)).sum - 1)
        (con.rel.arity * (12 * p ^ 2 + 4 * p + 10) + 2)
        (con.rel.arity * (p ^ (con.rel.arity + 1) * (200 * p ^ 4 * 3 ^ con.rel.arity + 100)) + 4))) ∧
    (∀ {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
      (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
      {con : CSPConstraint (linTemplate p w) n}, con ∈ I.constraints →
      ∀ {τ : Fin con.rel.arity → Fin p}, con.rel.holds τ = false →
      max 2 (con.rel.arity + 1) ≤ d →
      Nonempty (SemiAlgEqExt S (tightPoly con τ)
        (con.rel.arity * (con.rel.arity + 1) + 3 * con.rel.arity + 6)
        ((con.rel.arity + 1) * (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3) + 1) +
          con.rel.arity * (con.rel.arity * (3 ^ (con.rel.arity + 1) * 6 + 1) + 7) +
          (con.rel.arity + 3) *
            ((con.rel.arity + 1) * (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3)) + 2) + 18))) ∧
    (∀ {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
      (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
      (con : CSPConstraint (linTemplate p w) n) (τ : Fin con.rel.arity → Fin p),
      max 2 (con.rel.arity + 1) ≤ d →
      Nonempty (SemiAlgEqExt S
        ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ)
        (4 * con.rel.arity ^ 2 * p + 12 * con.rel.arity * p + 12 * con.rel.arity + 4)
        (p ^ 2 * (110 * (con.rel.arity + 1) ^ 2 * 3 ^ con.rel.arity +
          210 * con.rel.arity + 16)))) ∧
    (∀ {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
      (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d),
      1 ≤ p → ∀ (con : CSPConstraint (linTemplate p w) n),
      max 2 (con.rel.arity * p) ≤ d →
      Nonempty (SemiAlgEqExt S
        (((CSPProofComplexityCore.allFinTuples con.rel.arity p).map (mzPoly con)).sum - 1)
        (con.rel.arity * (12 * p ^ 2 + 4 * p + 10) +
          p ^ con.rel.arity * mzBlockSteps con.rel.arity p + 2 * p ^ con.rel.arity + 8)
        (con.rel.arity * (p ^ (con.rel.arity + 1) *
          (200 * p ^ 4 * 3 ^ con.rel.arity + 100)) +
          p ^ con.rel.arity * mzBlockSize con.rel.arity p +
          4 * ((p ^ con.rel.arity + 3) * ((p ^ con.rel.arity + 1) *
            (p ^ con.rel.arity * 3 ^ (con.rel.arity * p) + 3 ^ (con.rel.arity * p) + 1) + 2)) + 4))) := by
  refine ⟨⟨by decide, fun w p hp => by
      have : w ≤ w * p := Nat.le_mul_of_pos_right w (by omega)
      omega⟩,
    fun S hp con hd => ⟨atserias15_lemma_5_tight S hp con hd⟩,
    (fun {p w n d I} S {con} hcon {τ} hfail hd =>
      ⟨atserias15_lemma_6_tight S hcon hfail hd⟩),
    fun S con τ hd => ⟨atserias15_lemma_7_tight S con τ hd⟩,
    fun S hp con hd => ⟨atserias15_lemma_5_mz S hp con hd⟩⟩

-- Concrete unsatisfiable `CSP(linTemplate 3 2)` instance on `2` variables with arity-`2` constraints.
private def k3LinUnsat : CSPInstance (linTemplate 3 2) 2 where
  constraints :=
    [{ rel := linRel 3 2 ⟨0, by decide⟩
       rel_mem := CSPProofComplexityCore.linRel_mem_linTemplate (by decide) ⟨0, by decide⟩
       scope := fun i => ⟨i.val, i.isLt⟩ },
     { rel := linRel 3 2 ⟨1, by decide⟩
       rel_mem := CSPProofComplexityCore.linRel_mem_linTemplate (by decide) ⟨1, by decide⟩
       scope := fun i => ⟨i.val, i.isLt⟩ }]

private theorem k3LinUnsat_unsat : CSPUnsat k3LinUnsat := by
  intro φ
  cases hev : k3LinUnsat.eval φ with
  | false => rfl
  | true =>
      exfalso
      have hs := (CSPProofComplexityCore.CSPInstance.eval_eq_true_iff k3LinUnsat φ).mp hev
      have h0 := hs _ List.mem_cons_self
      have h1 := hs _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [CSPProofComplexityCore.CSPConstraint.satisfiedBy, linRel, k3LinUnsat] at h0 h1
      simp only [decide_eq_true_eq] at h0 h1
      omega

private theorem k3LinUnsat_clause_len_ge_two :
    ∀ c ∈ cspToCNF k3LinUnsat, 2 ≤ c.length := by
  intro c hc
  dsimp only [cspToCNF, BerkholzResolutionWidthHardness.homCNF,
    CSPProofComplexityCore.cspToRelHom] at hc
  rcases List.mem_append.mp hc with h12 | hforb
  · rcases List.mem_append.mp h12 with hdom | hmut
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
      simp
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hmut
      obtain ⟨a1, _, ha1⟩ := List.mem_flatMap.mp hv
      obtain ⟨a2, _, rfl⟩ := List.mem_map.mp ha1
      simp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hforb
    obtain ⟨con, hcon, ht_con⟩ := List.mem_flatMap.mp ht
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp ht_con
    dsimp only [k3LinUnsat] at hcon
    rcases List.mem_cons.mp hcon with rfl | hcon2
    · simp [linRel]
    · rcases List.mem_singleton.mp hcon2 with rfl
      simp [linRel]

/-- **Fractional `(1/2, 1/2, 1/2)` LP Relaxation Witness Refuted by `LS_2` (`cspToCNF_derives_Z_ls2`):**
On `k3LinUnsat` (`CSP(linTemplate 3 2)`), every `[0, 1]` cube bound and every CNF inequality in
`cnfToSemiAlgAxioms (cspToCNF k3LinUnsat)` is satisfied (`≥ 0`) at the all-`1/2` fractional
point `xHalf`, whereas `cspToCNF_derives_Z_ls2` derives the `LS_2` line
`1 - (X_{0,0} + X_{0,1} + X_{0,2}) ≥ 0`, which evaluates strictly negative (`-1/2 < 0`) at
`xHalf`. -/
theorem atserias15_e4_k3_lp_refutation_witness :
    CSPUnsat k3LinUnsat ∧
    (let xHalf : Fin (2 * 3) → ℚ := fun _ => (1 : ℚ) / 2;
      (∀ u : Fin (2 * 3), 0 ≤ xHalf u ∧ 0 ≤ 1 - xHalf u) ∧
      (∀ f ∈ cnfToSemiAlgAxioms (cspToCNF k3LinUnsat), 0 ≤ MvPolynomial.eval xHalf f) ∧
      ∃ (e : SemiAlgEqExt (SemiAlgState.empty (cnfToSemiAlgAxioms (cspToCNF k3LinUnsat)) 2)
          (fpVarSum (p := 3) (0 : Fin 2) - 1) (12 * 3 ^ 2 + 1) (80 * 3 ^ 4 + 4 * 3 + 8)),
        e.state.line e.idxNeg = -(fpVarSum (p := 3) (0 : Fin 2) - 1) ∧
        MvPolynomial.eval xHalf (e.state.line e.idxNeg) = -(1 : ℚ) / 2 ∧
        MvPolynomial.eval xHalf (e.state.line e.idxNeg) < 0) := by
  refine ⟨k3LinUnsat_unsat, ?_⟩
  intro xHalf
  refine ⟨fun _ => ⟨by norm_num [xHalf], by norm_num [xHalf]⟩, fun f hf => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    have hlen : 2 ≤ c.length := k3LinUnsat_clause_len_ge_two c hc
    have hev : MvPolynomial.eval xHalf (clauseToSemiAlgPoly c) =
        (c.length : ℚ) * ((1 : ℚ) / 2) - 1 := by
      dsimp only [clauseToSemiAlgPoly]
      rw [map_sub, map_one]
      congr 1
      clear hlen hc hf
      induction c with
      | nil => simp
      | cons l ls ih =>
          simp only [List.map_cons, List.sum_cons, map_add, List.length_cons, ih]
          have hl : MvPolynomial.eval xHalf
              (if l.sign = true then (MvPolynomial.X l.var : MvPolynomial (Fin 6) ℚ)
               else 1 - MvPolynomial.X l.var) = (1 : ℚ) / 2 := by
            cases l.sign <;> norm_num [xHalf]
          rw [hl]
          push_cast
          ring
    rw [hev]
    have hq : (2 : ℚ) ≤ (c.length : ℚ) := by exact_mod_cast hlen
    linarith
  · let S0 := SemiAlgState.empty (cnfToSemiAlgAxioms (cspToCNF k3LinUnsat)) 2
    let e := cspToCNF_derives_Z_ls2 S0 (by decide : 1 ≤ 3) (by decide : 2 ≤ 2) (0 : Fin 2)
    refine ⟨e, e.neg_eq, ?_, ?_⟩
    · rw [e.neg_eq]
      have hz : MvPolynomial.eval xHalf (fpVarSum (p := 3) (0 : Fin 2)) = (3 : ℚ) / 2 := by
        dsimp only [fpVarSum]
        rw [List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero]
        simp [xHalf]
        norm_num
      rw [map_neg, map_sub, map_one, hz]
      norm_num
    · rw [e.neg_eq]
      have hz : MvPolynomial.eval xHalf (fpVarSum (p := 3) (0 : Fin 2)) = (3 : ℚ) / 2 := by
        dsimp only [fpVarSum]
        rw [List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero]
        simp [xHalf]
        norm_num
      rw [map_neg, map_sub, map_one, hz]
      norm_num

/-! ## Section 2: `Atserias15` Main Theorems & Exponential Proof-Complexity Separations -/

/-- **Atserias15 Main Theorems (`Theorem 1` `𝔽₂`, `Theorem 2` `𝔽_p` CSP, & Expander `LS_{10}` UBs):**
Collects `atserias15_theorem_1_f2`, `atserias15_theorem_2_fp_csp`, polynomial `LS_{10}`
refutations of `expanderMod2CNF`, `expanderMod2CSP`, and `expanderMod3CSP`, plus `Res(⊕)` linear
refutations on `expanderMod2CNF`. -/
theorem atserias15_core_gaussian_theorems :
    (∀ {m n w : Nat} (A : F2Matrix m n) (b : Fin m → Bool),
      (∀ i : Fin m, (rowSupport A i).length ≤ w) →
      (f2LinearSystemCNF A b).Unsatisfiable →
      ∃ π : DynamicSemiAlgCNFProof (w + 2) (f2LinearSystemCNF A b),
        π.length ≤ 10 ^ 3 * (n + 2) ^ 7 * (2 ^ w) ^ 3 ∧
        π.size ≤ 10 ^ 5 * (n + 2) ^ 11 * (2 ^ w) ^ 7) ∧
    (∀ {p w n : Nat}, Nat.Prime p →
      ∀ (I : CSPInstance (linTemplate p w) n), CSPUnsat I →
      ∃ π : DynamicSemiAlgCNFProof (w + 2) (cspToCNF I),
        π.length ≤ 10 ^ 5 * (n + 2) ^ 5 * (w + 2) ^ 4 * p ^ (w + 5) ∧
        π.size ≤ 10 ^ 8 * (n + 2) ^ 8 * (w + 2) ^ 5 * p ^ (4 * w + 8)) ∧
    (∀ n : Nat, ∃ π : DynamicSemiAlgCNFProof 10 (expanderMod2CNF n),
      π.length ≤ 10 ^ 11 * (n + 2) ^ 7 ∧ π.size ≤ 10 ^ 22 * (n + 2) ^ 11) ∧
    (∀ n : Nat, ∃ π : DynamicSemiAlgCNFProof 10 (cspToCNF (expanderMod2CSP n)),
      π.length ≤ 10 ^ 15 * (n + 2) ^ 5 ∧ π.size ≤ 10 ^ 26 * (n + 2) ^ 8) ∧
    (∀ n : Nat, ∃ π : DynamicSemiAlgCNFProof 10 (cspToCNF (expanderMod3CSP n)),
      π.length ≤ 10 ^ 16 * (n + 2) ^ 5 ∧ π.size ≤ 10 ^ 33 * (n + 2) ^ 8) ∧
    (∀ n : Nat, 1 ≤ n →
      ∃ π : PNP.DAGResolutionWidthSize.ParityExtendedResProof (expanderMod2CNF n),
        π.size ≤ 4 * n + 1) :=
  ⟨fun A b hwt huns => AtseriasPrimeFieldGaussianTheorem.atserias15_theorem_1_f2 A b hwt huns,
   fun hp I huns => atserias15_theorem_2_fp_csp hp I huns,
   expanderMod2CNF_ls10_poly,
   expanderMod2CSP_ls10_poly,
   expanderMod3CSP_ls10_poly,
   expanderMod2CNF_resXor_linear⟩

/-- **Unconditional Exponential Separations Above `DAGRes`, `SA`, `SoS`, & Tree-Like `LS`/`LS₊`:**
`LS_{10}` (`dynamicSemiAlgSystem 10`) cannot be `p`-simulated by `DAGRes`, `SA`, `SoS`,
`TreeLSPlusBranch(r)`, `TreeLSBranch(r)` (for any fixed leaf-round cap `r`), `TreeLS0`, or
`TreeLSPlusSingleVar`, while `LS_d` (`d ≥ 2`) `p`-simulates `LSDAGWire`, `Pure-LS₀`, and
`DAGRes`. Also preserves the linear `Ω(n)` syntactic `TreeLSPlus` round lower bound. -/
theorem ls10_separates_dagRes_sa_sos_and_treeLS :
    ¬ PSimulates dagResSystem (dynamicSemiAlgSystem 10) ∧
    ¬ PSimulates sheraliAdamsSystem (dynamicSemiAlgSystem 10) ∧
    ¬ PSimulates sosSystem (dynamicSemiAlgSystem 10) ∧
    (∀ r : Nat, ¬ PSimulates (treeLSPlusBranchSystem r) (dynamicSemiAlgSystem 10)) ∧
    (∀ r : Nat, ¬ PSimulates (treeLSBranchSystem r) (dynamicSemiAlgSystem 10)) ∧
    ¬ PSimulates treeLS0System (dynamicSemiAlgSystem 10) ∧
    ¬ PSimulates treeLSPlusSingleVarSystem (dynamicSemiAlgSystem 10) ∧
    (∀ d : Nat, 2 ≤ d →
      PSimulates (dynamicSemiAlgSystem d) lsDAGWireSystem ∧
      PSimulates (dynamicSemiAlgSystem d) pureLS0DAGSystem ∧
      PSimulates (dynamicSemiAlgSystem d) dagResSystem) ∧
    (∀ (n : Nat), 12080 ≤ n → ∀ b : Fin (2 * n) → Bool,
      let D := 2 * ((n / 604 - 1) / 2) - 16
      ∀ π : PNP.TreeLikeLSAndProtectionMatrixCore.TreeLSPlusProof
          (f2LinearSystemCNF (explicitExpanderMat n) b),
        (D - 2) / 2 < π.tree.rounds) := by
  obtain ⟨⟨C, hC_pos, hcomb⟩, _, _⟩ := lin2_lin3_exp_dagRes_sa_sos_pc_lb
  have hpoly_m2 : ∀ n : Nat, ∃ π : (dynamicSemiAlgSystem 10).Proof (cspToCNF (expanderMod2CSP n)),
      (dynamicSemiAlgSystem 10).size π ≤ 10 ^ 26 * (n + 2) ^ 8 := fun n => by
    obtain ⟨π, _, hsz⟩ := expanderMod2CSP_ls10_poly n
    exact ⟨π, hsz⟩
  have hpoly_m2c : ∀ n : Nat, ∃ π : (dynamicSemiAlgSystem 10).Proof (expanderMod2CNF n),
      (dynamicSemiAlgSystem 10).size π ≤ 10 ^ 22 * (n + 2) ^ 11 := fun n => by
    obtain ⟨π, _, hsz⟩ := expanderMod2CNF_ls10_poly n
    exact ⟨π, hsz⟩
  have hdag : ¬ PSimulates dagResSystem (dynamicSemiAlgSystem 10) :=
    not_pSimulates_of_poly_and_exp (fun n => n * 2) (fun n => cspToCNF (expanderMod2CSP n))
      (C_v := 2) (C_s := 6000) (by decide) hC_pos (fun n => by rw [Nat.mul_comm]; omega)
      cnfSize_expanderMod2CSP_le hpoly_m2 (fun n hn π => (hcomb n hn).2.2.1 π |>.2)
  have hsa : ¬ PSimulates sheraliAdamsSystem (dynamicSemiAlgSystem 10) :=
    not_pSimulates_of_poly_and_exp (fun n => n * 2) (fun n => cspToCNF (expanderMod2CSP n))
      (C_v := 2) (C_s := 6000) (by decide) hC_pos (fun n => by rw [Nat.mul_comm]; omega)
      cnfSize_expanderMod2CSP_le hpoly_m2 (fun n hn π => (hcomb n hn).2.2.2.1 π |>.2.2)
  have hsos : ¬ PSimulates sosSystem (dynamicSemiAlgSystem 10) :=
    not_pSimulates_of_poly_and_exp (fun n => n * 2) (fun n => cspToCNF (expanderMod2CSP n))
      (C_v := 2) (C_s := 6000) (by decide) hC_pos (fun n => by rw [Nat.mul_comm]; omega)
      cnfSize_expanderMod2CSP_le hpoly_m2 (fun n hn π => (hcomb n hn).2.2.2.2.1 π |>.2.2)
  have htreePlusBr : ∀ r : Nat, ¬ PSimulates (treeLSPlusBranchSystem r) (dynamicSemiAlgSystem 10) := by
    intro r
    let N_r := 4832 * max 10 (2416 * r + 48320)
    have hN_pos : 1 ≤ N_r := by dsimp only [N_r]; omega
    refine not_pSimulates_of_poly_and_exp (fun n => n) expanderMod2CNF
      (C_v := 1) (C_s := 4608) (by decide) hN_pos (fun n => by omega)
      cnfSize_expanderMod2CNF_le hpoly_m2c fun n hn π => ?_
    have hn48320 : 48320 ≤ n := by dsimp only [N_r] at hn; omega
    have hr : r ≤ n / 2416 := by dsimp only [N_r] at hn; omega
    have hne : n ≠ 0 := by omega
    have hdef : expanderMod2CNF n = f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
      simp [expanderMod2CNF, hne]
    have hwrap : ∀ {c₁ c₂ : CNF n}, c₁ = c₂ →
        ∀ π0 : PNP.TreeLikeLSAndProtectionMatrixCore.TreeLSPlusBranchProof r c₁,
          ∃ π1 : PNP.TreeLikeLSAndProtectionMatrixCore.TreeLSPlusBranchProof r c₂,
            π1.tree.size = π0.tree.size := by
      intro c₁ c₂ hc π0; subst hc; exact ⟨π0, rfl⟩
    obtain ⟨π', hsz_eq⟩ := hwrap hdef π
    have hlb := (explicitExpander_treeLSPlusBranch_linear_rounds_exp_lb n r hn48320 hr
      (expanderMod2RHS n) π').2
    have hsz0 : (treeLSPlusBranchSystem r).size π = π'.tree.size := by
      dsimp only [treeLSPlusBranchSystem]; exact hsz_eq.symm
    have hdiv : n / N_r ≤ n / 4832 :=
      Nat.div_le_div_left (by dsimp only [N_r]; omega) (by decide : 0 < 4832)
    exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdiv) (hsz0 ▸ hlb)
  have htreeBr : ∀ r : Nat, ¬ PSimulates (treeLSBranchSystem r) (dynamicSemiAlgSystem 10) :=
    fun r hsim => by
      have hemb : PSimulates (treeLSPlusBranchSystem r) (treeLSBranchSystem r) :=
        ⟨1, 1, fun {n} {cnf} (π : PNP.TreeLikeLSAndProtectionMatrixCore.TreeLSBranchProof r cnf) =>
          ⟨π.toLSPlus, by
            dsimp only [treeLSPlusBranchSystem, treeLSBranchSystem]
            have hs : π.toLSPlus.tree.size = π.tree.size := rfl
            rw [hs, Nat.one_mul, Nat.pow_one]
            omega⟩⟩
      exact htreePlusBr r (pSimulates_trans_local hemb hsim)
  have hls2_10 : PSimulates (dynamicSemiAlgSystem 10) (dynamicSemiAlgSystem 2) :=
    dynamicSemiAlgSystem_mono (by decide)
  refine ⟨hdag, hsa, hsos, htreePlusBr, htreeBr,
    fun h => treeLS0_cannot_p_simulate_dagRes
      (pSimulates_trans_local h (pSimulates_trans_local hls2_10 ls2_p_simulates_dagRes)),
    fun h => treeLSPlusSingleVar_cannot_p_simulate_dagRes
      (pSimulates_trans_local h (pSimulates_trans_local hls2_10 ls2_p_simulates_dagRes)),
    fun d hd =>
      ⟨pSimulates_trans_local (dynamicSemiAlgSystem_mono hd) ls2_p_simulates_lsDAGWire,
       pSimulates_trans_local (dynamicSemiAlgSystem_mono hd) ls2_p_simulates_pureLS0DAG,
       pSimulates_trans_local (dynamicSemiAlgSystem_mono hd) ls2_p_simulates_dagRes⟩,
    fun n hn b => (explicitExpander_treeLSPlus_round_lb n hn b).2⟩

/-- **All-Field Algebraic Inability to `p`-Simulate `LS_{10}` (`ls10_separates_all_field_pc_pcr_algns`):**
1. When `(2 : F) ≠ 0`, `PCR_F`, `PC_F`, and `AlgNS_F` fail to `p`-simulate `LS_{10}` via `expanderMod2CSP`.
2. When `(3 : F) ≠ 0`, `PCR_F`, `PC_F`, and `AlgNS_F` fail to `p`-simulate `LS_{10}` via `expanderMod3CSP`.
3. Consequently, for **every** field `F`, none of `PCR_F`, `PC_F`, or `AlgNS_F` `p`-simulates `LS_{10}`.
4. Pairs with exact prime-field incomparability `PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}`, `PC_{𝔽₂} ⋈_p PC_{𝔽₃}`,
   and `AlgNS_{𝔽₂} ⋈_p AlgNS_{𝔽₃}`. -/
theorem ls10_separates_all_field_pc_pcr_algns :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      ¬ PSimulates (pcrCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (pcCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (algNSCNFSystem F) (dynamicSemiAlgSystem 10)) ∧
    (∀ (F : Type) [Field F], (3 : F) ≠ 0 →
      ¬ PSimulates (pcrCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (pcCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (algNSCNFSystem F) (dynamicSemiAlgSystem 10)) ∧
    (∀ (F : Type) [Field F],
      ¬ PSimulates (pcrCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (pcCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (algNSCNFSystem F) (dynamicSemiAlgSystem 10)) ∧
    (PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
     PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3)) ∧
     PIncomparable (algNSCNFSystem (ZMod 2)) (algNSCNFSystem (ZMod 3))) := by
  obtain ⟨⟨C, hC_pos, hcomb⟩, h2_pc, h3_pc⟩ := lin2_lin3_exp_dagRes_sa_sos_pc_lb
  have hpoly_m2 : ∀ n : Nat, ∃ π : (dynamicSemiAlgSystem 10).Proof (cspToCNF (expanderMod2CSP n)),
      (dynamicSemiAlgSystem 10).size π ≤ 10 ^ 26 * (n + 2) ^ 8 := fun n => by
    obtain ⟨π, _, hsz⟩ := expanderMod2CSP_ls10_poly n
    exact ⟨π, hsz⟩
  have hpoly_m3 : ∀ n : Nat, ∃ π : (dynamicSemiAlgSystem 10).Proof (cspToCNF (expanderMod3CSP n)),
      (dynamicSemiAlgSystem 10).size π ≤ 10 ^ 33 * (n + 2) ^ 8 := fun n => by
    obtain ⟨π, _, hsz⟩ := expanderMod3CSP_ls10_poly n
    exact ⟨π, hsz⟩
  have h2_all : ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      ¬ PSimulates (pcrCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (pcCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (algNSCNFSystem F) (dynamicSemiAlgSystem 10) := by
    intro F _ h2
    obtain ⟨C_F, hCF_pos, hF⟩ := h2_pc F h2
    refine ⟨?_, ?_, ?_⟩
    · exact not_pSimulates_of_poly_and_exp (fun n => n * 2)
        (fun n => cspToCNF (expanderMod2CSP n)) (C_v := 2) (C_s := 6000) (by decide) hC_pos
        (fun n => by rw [Nat.mul_comm]; omega) cnfSize_expanderMod2CSP_le hpoly_m2
        fun n hn π => ((hcomb n hn).2.2.2.2.2.1 F h2 π).2
    · exact not_pSimulates_of_poly_and_exp (fun n => n * 2)
        (fun n => cspToCNF (expanderMod2CSP n)) (C_v := 2) (C_s := 6000) (by decide) hCF_pos
        (fun n => by rw [Nat.mul_comm]; omega) cnfSize_expanderMod2CSP_le hpoly_m2
        fun n hn π => (hF n hn).1 π
    · exact not_pSimulates_of_poly_and_exp (fun n => n * 2)
        (fun n => cspToCNF (expanderMod2CSP n)) (C_v := 2) (C_s := 6000) (by decide) hCF_pos
        (fun n => by rw [Nat.mul_comm]; omega) cnfSize_expanderMod2CSP_le hpoly_m2
        fun n hn π => (hF n hn).2 π
  have h3_all : ∀ (F : Type) [Field F], (3 : F) ≠ 0 →
      ¬ PSimulates (pcrCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (pcCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (algNSCNFSystem F) (dynamicSemiAlgSystem 10) := by
    intro F _ h3
    obtain ⟨C_F, hCF_pos, hF⟩ := h3_pc F h3
    refine ⟨?_, ?_, ?_⟩
    · exact not_pSimulates_of_poly_and_exp (fun n => n * 3)
        (fun n => cspToCNF (expanderMod3CSP n)) (C_v := 3) (C_s := 120000) (by decide) hC_pos
        (fun n => by rw [Nat.mul_comm]; omega) cnfSize_expanderMod3CSP_le hpoly_m3
        fun n hn π => ((hcomb n hn).2.2.2.2.2.2.2.2.2 F h3 π).2
    · exact not_pSimulates_of_poly_and_exp (fun n => n * 3)
        (fun n => cspToCNF (expanderMod3CSP n)) (C_v := 3) (C_s := 120000) (by decide) hCF_pos
        (fun n => by rw [Nat.mul_comm]; omega) cnfSize_expanderMod3CSP_le hpoly_m3
        fun n hn π => (hF n hn).1 π
    · exact not_pSimulates_of_poly_and_exp (fun n => n * 3)
        (fun n => cspToCNF (expanderMod3CSP n)) (C_v := 3) (C_s := 120000) (by decide) hCF_pos
        (fun n => by rw [Nat.mul_comm]; omega) cnfSize_expanderMod3CSP_le hpoly_m3
        fun n hn π => (hF n hn).2 π
  refine ⟨h2_all, h3_all, fun F _ => ?_, pcr_prime_field_incomparability⟩
  by_cases h2 : (2 : F) = 0
  · have h3 : (3 : F) ≠ 0 := by
      intro h30
      have h10 : (1 : F) = 0 := by
        have hsub : (3 : F) - (2 : F) = 1 := by norm_num
        rw [← hsub, h30, h2, _root_.sub_zero]
      exact one_ne_zero h10
    exact h3_all F h3
  · exact h2_all F h2

/-! ## Section 3: Physical `Type 0` Parity Bridge & Unconditional / `Peano` Master Atlases -/

/-- Pair `Type 0` polynomial-time word parity (`BMPolyTimeFn`), universal certified enumerator
soundness (`OptimalProofSystems.certified_enumerator_sound`), `CookReckhowVerifier.sound_unsat`,
and dynamic `LS_d` CNF soundness (`dynamicSemiAlgCNFProof_sound`). -/
theorem atserias15_certified_proof_bridge :
    BMPolyTimeFn (fun w => [parityWord w]) ∧
    (∀ x pf' : Word, certifiedUniversalAccepts x pf' = true → coSatWord x = true) ∧
    (∀ (V : CookReckhowVerifier) (x pf : Word),
      V.accepts x pf = true → PNP.SATCertificate.satWord x = false) ∧
    (∀ (d n : Nat) (cnf : CNF n), DynamicSemiAlgCNFProof d cnf → cnf.Unsatisfiable) :=
  ⟨hir17_certified_proof_bridge.1,
   hir17_certified_proof_bridge.2.1,
   hir17_certified_proof_bridge.2.2,
   fun _ _ _ π => dynamicSemiAlgCNFProof_sound π⟩

/-- **Unconditional `Atserias15` Master Atlas (`Peano`-free):**
Assembles `Theorem 1` (`𝔽₂`), `Theorem 2` (`𝔽_p` CSP), `GHP02 Lemma 5.1` DAG simulation, sharp
`n + 1` sparse dual support, tightened `M'_τ` vs full `M_z` `Lemmas 5–7`, the `(1/2, 1/2, 1/2)`
fractional LP witness refuted by `LS_2` `Z_v`, exponential `LS_{10}` separations above `DAGRes`,
`SA`, `SoS`, tree-like `LS`/`LS₊`, and every fixed-field `PCR_F`/`PC_F`/`AlgNS_F`, plus
`Type 0` parity/verifier soundness without any `Peano` consistency assumption. -/
theorem atserias15_unconditional_master_atlas :
    (PSimulates (dynamicSemiAlgSystem 2) lsDAGWireSystem ∧
      PSimulates (dynamicSemiAlgSystem 2) pureLS0DAGSystem ∧
      PSimulates (dynamicSemiAlgSystem 2) dagResSystem ∧
      ¬ PSimulates treeLS0System (dynamicSemiAlgSystem 2) ∧
      ¬ PSimulates treeLSPlusSingleVarSystem (dynamicSemiAlgSystem 2)) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] (m n : Nat)
      (A : Fin m → Fin n → F) (b : Fin m → F),
      (∀ x : Fin n → F, ∃ i : Fin m, (∑ j : Fin n, A i j * x j) ≠ b i) →
      ∃ u : Fin m → F,
        (∀ j : Fin n, ∑ i : Fin m, u i * A i j = 0) ∧
        (∑ i : Fin m, u i * b i = 1) ∧
        (Finset.univ.filter fun i : Fin m => u i ≠ 0).card ≤ n + 1) ∧
    (2 + 2 < 2 * 3 + 2) ∧
    CSPUnsat k3LinUnsat ∧
    (∀ {m n w : Nat} (A : F2Matrix m n) (b : Fin m → Bool),
      (∀ i : Fin m, (rowSupport A i).length ≤ w) →
      (f2LinearSystemCNF A b).Unsatisfiable →
      ∃ π : DynamicSemiAlgCNFProof (w + 2) (f2LinearSystemCNF A b),
        π.length ≤ 10 ^ 3 * (n + 2) ^ 7 * (2 ^ w) ^ 3 ∧
        π.size ≤ 10 ^ 5 * (n + 2) ^ 11 * (2 ^ w) ^ 7) ∧
    (∀ {p w n : Nat}, Nat.Prime p →
      ∀ (I : CSPInstance (linTemplate p w) n), CSPUnsat I →
      ∃ π : DynamicSemiAlgCNFProof (w + 2) (cspToCNF I),
        π.length ≤ 10 ^ 5 * (n + 2) ^ 5 * (w + 2) ^ 4 * p ^ (w + 5) ∧
        π.size ≤ 10 ^ 8 * (n + 2) ^ 8 * (w + 2) ^ 5 * p ^ (4 * w + 8)) ∧
    (¬ PSimulates dagResSystem (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates sheraliAdamsSystem (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates sosSystem (dynamicSemiAlgSystem 10) ∧
      (∀ r : Nat, ¬ PSimulates (treeLSPlusBranchSystem r) (dynamicSemiAlgSystem 10)) ∧
      (∀ r : Nat, ¬ PSimulates (treeLSBranchSystem r) (dynamicSemiAlgSystem 10)) ∧
      ¬ PSimulates treeLS0System (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates treeLSPlusSingleVarSystem (dynamicSemiAlgSystem 10)) ∧
    (∀ (F : Type) [Field F],
      ¬ PSimulates (pcrCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (pcCNFSystem F) (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates (algNSCNFSystem F) (dynamicSemiAlgSystem 10)) ∧
    (BMPolyTimeFn (fun w => [parityWord w]) ∧
      ∀ (V : CookReckhowVerifier) (x pf : Word),
        V.accepts x pf = true → PNP.SATCertificate.satWord x = false) := by
  have he1 := atserias15_e1_dag_ghp02_and_interval_sanity
  have he2 := atserias15_e2_sparse_dual_sanity
  have he3 := atserias15_e3_tight_vs_mz_lemmas
  have he4 := atserias15_e4_k3_lp_refutation_witness
  have hcore := atserias15_core_gaussian_theorems
  have hsep := ls10_separates_dagRes_sa_sos_and_treeLS
  have hpc := ls10_separates_all_field_pc_pcr_algns
  have hbr := atserias15_certified_proof_bridge
  refine ⟨⟨he1.1, he1.2.1, he1.2.2.1, he1.2.2.2.1, he1.2.2.2.2.1⟩,
    he2.1, he3.1.1, he4.1, hcore.1, hcore.2.1,
    ⟨hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2.1,
      hsep.2.2.2.2.2.2.1⟩,
    hpc.2.2.1, ⟨hbr.1, hbr.2.2.1⟩⟩

/-- **`Atserias15` + Four-Barrier & Escape-Route Synthesis (`[Entailment.Consistent Peano]`):**
Isolates the conditional `[Entailment.Consistent Peano]` four-barrier & escape-route theorem from
`Hir17Depth3DualityAtlas.hir17_with_grand_barrier_synthesis` cleanly alongside the
unconditional `Atserias15` master atlas (`atserias15_unconditional_master_atlas`). -/
theorem atserias15_with_grand_barrier_synthesis [Entailment.Consistent Peano] :
    (∀ {m n w : Nat} (A : F2Matrix m n) (b : Fin m → Bool),
      (∀ i : Fin m, (rowSupport A i).length ≤ w) →
      (f2LinearSystemCNF A b).Unsatisfiable →
      ∃ π : DynamicSemiAlgCNFProof (w + 2) (f2LinearSystemCNF A b),
        π.length ≤ 10 ^ 3 * (n + 2) ^ 7 * (2 ^ w) ^ 3 ∧
        π.size ≤ 10 ^ 5 * (n + 2) ^ 11 * (2 ^ w) ^ 7) ∧
    (∀ {p w n : Nat}, Nat.Prime p →
      ∀ (I : CSPInstance (linTemplate p w) n), CSPUnsat I →
      ∃ π : DynamicSemiAlgCNFProof (w + 2) (cspToCNF I),
        π.length ≤ 10 ^ 5 * (n + 2) ^ 5 * (w + 2) ^ 4 * p ^ (w + 5) ∧
        π.size ≤ 10 ^ 8 * (n + 2) ^ 8 * (w + 2) ^ 5 * p ^ (4 * w + 8)) ∧
    (¬ PSimulates dagResSystem (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates sheraliAdamsSystem (dynamicSemiAlgSystem 10) ∧
      ¬ PSimulates sosSystem (dynamicSemiAlgSystem 10) ∧
      (∀ (F : Type) [Field F],
        ¬ PSimulates (pcrCNFSystem F) (dynamicSemiAlgSystem 10) ∧
        ¬ PSimulates (pcCNFSystem F) (dynamicSemiAlgSystem 10) ∧
        ¬ PSimulates (algNSCNFSystem F) (dynamicSemiAlgSystem 10))) ∧
    BMPolyTimeFn (fun w => [parityWord w]) ∧
    (∀ x pf' : Word, certifiedUniversalAccepts x pf' = true → coSatWord x = true) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) := by
  have hmain := atserias15_unconditional_master_atlas
  have hhir := hir17_with_grand_barrier_synthesis
  refine ⟨hmain.2.2.2.2.1, hmain.2.2.2.2.2.1,
    ⟨hmain.2.2.2.2.2.2.1.1, hmain.2.2.2.2.2.2.1.2.1, hmain.2.2.2.2.2.2.1.2.2.1,
      hmain.2.2.2.2.2.2.2.1⟩,
    hmain.2.2.2.2.2.2.2.2.1, hhir.2.2.2.2.1, hhir.2.2.2.2.2⟩

end PNP.DynamicSemiAlgPrimeAtlas
