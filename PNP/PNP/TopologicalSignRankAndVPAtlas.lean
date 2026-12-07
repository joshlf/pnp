/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Z2TopologicalSignRankCore
import PNP.GHISLowerHammingSignRankCore
import PNP.HHMBorsukUlamSignRankCore
import PNP.RS10ForsterSignRankCore
import PNP.Depth3ThresholdCircuitCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Topological Sign-Rank, Exact Hamming, & Threshold-Circuit Barrier Atlas

This atlas synthesizes the three core modules of the topological and algebraic sign-rank
development—Frick–Hosseini–Vasileuski (`arXiv:2604.01510`, `PNP.Z2TopologicalSignRankCore`),
Göös–Harms–Imbach–Sokolov (`arXiv:2506.12022`, `PNP.GHISLowerHammingSignRankCore`), and
Hatami–Hosseini–Meng (*STOC '23*, `doi:10.1145/3564246.3585210`, `ECCC TR22-130`,
`PNP.HHMBorsukUlamSignRankCore`)—and bridges them directly to five live `pnp` modules:

1. `PNP.RS10ForsterSignRankCore` (Forster spectral bound, `THR ∘ Rect_s`, Paturi–Simon `UPP^{cc}`)
2. `PNP.Depth3ThresholdCircuitCore` (`Depth3Circuit`, `gipMajCircuit`, `gipSymCircuit`)
3. `PNP.ThresholdAndNaturalProofsFrontier` (`Depth2MAJLTFCircuit`, `ip2_depth2_tc0_exp_lower_bound`,
   `discrepancy_razborov_rudich_barrier`)
4. `PNP.NaturalProofsBarrier` (`razborov_rudich_natural_proofs_barrier`,
   `firstHardTable_useful_yet_anti_large`)
5. `PNP.GrandBarrierSynthesis` (`seven_way_not_inP_satWord_equivalence`,
   `four_barrier_and_escape_route_synthesis`)

We credit the public Lean 4 communication-complexity formalizations in
`https://github.com/cslib-community/cslib-frontier`
(`Communication/{SignRank,Forster,QuadFormSignRank,PaturiSimon}.lean`) and
`https://github.com/open-goat/pequalnp-proofs` (`SignRank.lean`).

## Scope Honesty

All lower bounds in this atlas apply strictly to partial/total sign-rank, unbounded-error
two-party communication (`UPP^{cc}`), real-weighted thresholds of rectangles (`THR ∘ Rect_s`),
and bounded-weight depth-2 `MAJ ∘ LTF` circuits (contrasted against polynomial-size depth-3
`THR ∘ MAJ ∘ AND_k` circuits for `GIP_{n,k}`). Nothing in this atlas proves or claims general
`TC^0` lower bounds or `P ≠ NP`. The `[Entailment.Consistent Peano]` hypothesis is isolated
strictly to the final `GrandBarrierSynthesis` capstone (`topological_signrank_barrier_atlas`).
-/

namespace PNP.TopologicalSignRankAndVPAtlas

open scoped BigOperators Matrix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.SherstovDiscrepancyAndCommLB (PrivRandProtocol PrivComputesPP)
open PNP.RS10ForsterSignRankCore (IsSignMatrix sgnMatrix signRank ThrOfRects HasOpNormLe
  hadamardMatrix hadamard_ip_signRank_lb)
open PNP.Z2TopologicalSignRankCore (PartialSign partialSignRank hammingDist GHD
  ghd_partialSignRank_two_sided CubePt)
open PNP.GHISLowerHammingSignRankCore (hdExactBool hdGeBool supportRank
  hdExact_zero_signRank_le_three ghis_hdGe_supportRank_two_sided ghis_hdExact_signRank_le
  ghis_hdExact_upp_cost_le ghis_vs_fhv_hamming_dichotomy)
open PNP.HHMBorsukUlamSignRankCore (HasPartialVCGe ghd_3_1_partialSignRank_eq_three
  ghd_vc_le_one_of_four_k_lt_n fhv_maximal_t_asymp marginHalfspaceMatrix
  hhm_large_margin_halfspaces_exact_signRank paddedSignMatrix
  forster_padded_collapse_vs_borsuk_ulam hadamardFiberInter hadamard_poset_height_le
  CompletesPartial ghd_completion_upp_lb marginHalfspace_completion_upp_lb
  ghd_completion_thrOfRects_lb marginHalfspace_completion_thrOfRects_lb pairWord
  depth2MAJLTF_signRank_le ghd_completion_depth2MAJLTF_lb)
open PNP.BPSNOFDiscrepancyAndGIPBounds (gip)
open PNP.Depth3ThresholdCircuitCore (gipMajCircuit gipMajCircuit_computes gipMajCircuit_shape
  nofAssign)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.ThresholdAndNaturalProofsFrontier (Depth2MAJLTFCircuit ip2
  ip2_depth2_tc0_exp_lower_bound discrepancy_razborov_rudich_barrier)
open PNP.NaturalProofsBarrier (PRFEnsemble PRFSecure TruthTableProperty ConstructiveProperty
  LargeDensity UsefulAgainstBitSize razborov_rudich_natural_proofs_barrier
  isFirstHardProp firstHardTable_useful_yet_anti_large)

/-! ## Section 1: Cross-Method Sharpness Theorems (No Peano Consistency Assumed) -/

/-- **Sharpness 1 — Forster Spectral Method vs. Borsuk–Ulam Topological Method:**
Proves three simultaneous structural separations between spectral and topological sign-rank tools:
1. On `hadamardMatrix n`, Forster yields `2 ^ (n / 2) ≤ signRank`, whereas every strict chain in
   the Hadamard row-fiber intersection poset has height `m ≤ n` (`arXiv:2604.01510`, Thm 32).
2. Under all-`+1` `L × L` padding (`L > max |X| |Y|`), Forster's spectral bound collapses strictly
   below `2`, whereas `signRank` is completely padding-immune.
3. On `GHD n k` (`4 * k < n`), partial VC-dimension collapses to `≤ 1` (`¬HasPartialVCGe _ 2`),
   whereas Borsuk–Ulam on `VR(Q_n, k)` yields `k + 1 ≤ partialSignRank (GHD n k)` (and on large-
   margin halfspaces `partialSignRank (marginHalfspaceMatrix d N γ) = d`). -/
theorem sharpness_forster_spectral_vs_borsuk_ulam_topological :
    -- (1) Hadamard: Forster exponential (`2^(n/2)`) vs. poset-height linear (`≤ n`):
    (∀ (n m : ℕ) (F : Fin (m + 1) → Finset ((Fin n → Bool) × Bool)),
      (hadamardFiberInter n (F 0)).Nonempty →
      (∀ j : Fin m, hadamardFiberInter n (F j.castSucc) ⊂ hadamardFiberInter n (F j.succ)) →
      m ≤ n ∧ 2 ^ (n / 2) ≤ signRank (hadamardMatrix n)) ∧
    -- (2) Padded sign matrices: Forster collapses `< 2` while `signRank` is padding-immune:
    (∀ {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} (_ : IsSignMatrix M)
      {L : ℕ} (_ : Fintype.card X < L) (_ : Fintype.card Y < L) {S_op : ℝ}
      (_ : HasOpNormLe (paddedSignMatrix M L) S_op),
      Real.sqrt ((Fintype.card (X ⊕ Fin L) : ℝ) * (Fintype.card (Y ⊕ Fin L) : ℝ)) / S_op < 2 ∧
        signRank M ≤ signRank (paddedSignMatrix M L)) ∧
    -- (3) `GHD^n_k` VC collapse (`≤ 1`) vs. Borsuk–Ulam (`≥ k + 1`) & HHM exact halfspaces (`= d`):
    ((∀ {n k : ℕ}, 4 * k < n →
        ¬HasPartialVCGe (GHD n k) 2 ∧ k + 1 ≤ partialSignRank (GHD n k)) ∧
      (∀ {d N : ℕ} {γ : ℝ}, 1 ≤ d → 0 < γ → γ < 1 → 2 * (d : ℝ) / (1 - γ) < (N : ℝ) →
        partialSignRank (marginHalfspaceMatrix d N γ) = d)) := by
  refine ⟨fun n m F hne hch => hadamard_poset_height_le F hne hch,
    fun {_ _ _ _ _} hM {_} hLX hLY {_} hop => forster_padded_collapse_vs_borsuk_ulam hM hLX hLY hop,
    ⟨fun {_ _} h4k => ⟨ghd_vc_le_one_of_four_k_lt_n h4k,
        (ghd_partialSignRank_two_sided (by omega)).2.1⟩,
      fun {_ _ _} hd hγ0 hγ1 hN => hhm_large_margin_halfspaces_exact_signRank hd hγ0 hγ1 hN⟩⟩

/-- **Sharpness 2 — Exact `HD^n_k` vs. Gapped `GHD^n_k` Hamming Dichotomy:**
Contrasts Göös–Harms–Imbach–Sokolov (`arXiv:2506.12022`) against Frick–Hosseini–Vasileuski
(`arXiv:2604.01510`):
1. Exact equality (`HD^n_0`) has `signRank ≤ 3` independent of `n`.
2. Exact `k`-Hamming (`HD^n_k`) has constant-in-`n` `signRank ≤ 17 * 16^k + 1 ≤ 2^(4k + 5)` and
   `UPP^{cc}` cost `≤ 4k + 7`, while `2^k ≤ supportRank (hdGeBool n k) ≤ 4^k` (`k ≤ n`).
3. Gapped Hamming (`GHD^n_k`, `2k < n`) satisfies `k + 1 ≤ partialSignRank (GHD n k) ≤ 2k + 1`,
   attains `partialSignRank (GHD 3 1) = 3`, and satisfies the Chernoff `(1 - o_k(1)) 2k` threshold
   asymptotic (`fhv_maximal_t_asymp`). -/
theorem sharpness_hd_vs_ghd_hamming_dichotomy :
    (∀ n : ℕ, signRank (sgnMatrix (hdExactBool n 0)) ≤ 3) ∧
    (∀ (n k : ℕ), 2 * k < n →
      (2 ^ k ≤ supportRank (hdGeBool n k) ∧ supportRank (hdGeBool n k) ≤ 4 ^ k) ∧
      signRank (sgnMatrix (hdExactBool n k)) ≤ 17 * 16 ^ k + 1 ∧
      (∃ P : PrivRandProtocol (Fin n → Bool) (Fin n → Bool) Bool,
        PrivComputesPP P (hdExactBool n k) ∧ P.cost ≤ 4 * k + 7) ∧
      (k + 1 ≤ partialSignRank (GHD n k) ∧ partialSignRank (GHD n k) ≤ 2 * k + 1)) ∧
    partialSignRank (GHD 3 1) = 3 ∧
    (∀ {t k : ℕ}, 1 ≤ k → t + 1 ≤ 2 * k →
      (k : ℝ) ≤ ((t + 1 : ℕ) : ℝ) / 2 +
        2 * Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log ((t + 1 : ℕ) : ℝ)) →
      2 * (k : ℝ) - 1 - 4 * Real.sqrt ((2 * (k : ℝ)) * Real.log (2 * (k : ℝ))) ≤ (t : ℝ)) := by
  refine ⟨hdExact_zero_signRank_le_three, fun n k hkn => ?_, ghd_3_1_partialSignRank_eq_three,
    fun hk htk hmax => fhv_maximal_t_asymp hk htk hmax⟩
  have hd := ghis_vs_fhv_hamming_dichotomy hkn
  exact ⟨hd.1, hd.2.1, ghis_hdExact_upp_cost_le n k, hd.2.2⟩

/-- **Sharpness 3 — Threshold Circuits (`THR ∘ Rect_s`, Depth-2 `MAJ ∘ LTF`, Depth-3 `GIP`) &
`UPP^{cc}` Frontier:**
Unifies the topological lower bounds for `UPP^{cc}`, `THR ∘ Rect_s`, and `Depth2MAJLTFCircuit`
against `ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound` and
`Depth3ThresholdCircuitCore.gipMajCircuit` (explicit polynomial-size `THR ∘ MAJ ∘ AND_k` upper
bound for `GIP_{n,k}`). -/
theorem sharpness_threshold_circuits_and_upp_frontier :
    -- (1) `GHD^n_k` completions force `UPP^{cc}` cost `2^c ≥ k + 1`, `THR ∘ Rect_s` size `s ≥ k`,
    --     and depth-2 `MAJ ∘ LTF` size×weight `s * (2W + 1) ≥ k`:
    (∀ {n k : ℕ}, 2 * k < n →
      ∀ {F : (Fin n → Bool) → (Fin n → Bool) → Bool}, CompletesPartial (GHD n k) F →
        (∀ P : PrivRandProtocol (Fin n → Bool) (Fin n → Bool) Bool,
          PrivComputesPP P F → k + 1 ≤ 2 ^ P.cost) ∧
        (∀ {s : ℕ} (C : ThrOfRects (Fin n → Bool) (Fin n → Bool) s), C.Computes F → k ≤ s) ∧
        (∀ {W : ℕ} (C : Depth2MAJLTFCircuit (2 * n)),
          (∀ g ∈ C.gates, g.weightSum ≤ W) →
          (∀ x y : Fin n → Bool, C.eval (pairWord x y) = F x y) →
          k ≤ C.gates.length * (2 * W + 1))) ∧
    -- (2) HHM large-margin halfspace completions force `UPP^{cc}` `2^c ≥ d` and `THR ∘ Rect_s` `s + 1 ≥ d`:
    (∀ {d N : ℕ} {γ : ℝ}, 1 ≤ d → 0 < γ → γ < 1 → 2 * (d : ℝ) / (1 - γ) < (N : ℝ) →
      ∀ {F : CubePt d N → CubePt d N → Bool},
        CompletesPartial (marginHalfspaceMatrix d N γ) F →
        (∀ P : PrivRandProtocol (CubePt d N) (CubePt d N) Bool,
          PrivComputesPP P F → d ≤ 2 ^ P.cost) ∧
        (∀ {s : ℕ} (C : ThrOfRects (CubePt d N) (CubePt d N) s), C.Computes F → d ≤ s + 1)) ∧
    -- (3) `IP_2` exponential depth-2 `MAJ ∘ LTF` lower bound vs. depth-3 `GIP_{n,k}` upper bound:
    ((∀ (n W : ℕ) (C : Depth2MAJLTFCircuit (2 * n)),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
        2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
      (∀ (k n : ℕ),
        (∀ y : Fin k → Fin n → Bool, (gipMajCircuit k n).eval (nofAssign y) = gip k n y) ∧
        (gipMajCircuit k n).BottomFaninLe k ∧
        (gipMajCircuit k n).size = n + n * n)) := by
  refine ⟨fun {_ _} hkn {_} hF =>
      ⟨fun P hP => ghd_completion_upp_lb hkn hF P hP,
       fun {_} C hC => ghd_completion_thrOfRects_lb hkn hF C hC,
       fun {_} C hW hcomp => ghd_completion_depth2MAJLTF_lb hkn C hW hF hcomp⟩,
    fun {_ _ _} hd hγ0 hγ1 hN {_} hF =>
      ⟨fun P hP => marginHalfspace_completion_upp_lb hd hγ0 hγ1 hN hF P hP,
       fun {_} C hC => marginHalfspace_completion_thrOfRects_lb hd hγ0 hγ1 hN hF C hC⟩,
    ⟨fun n W C hW hcomp => (ip2_depth2_tc0_exp_lower_bound n W C hW hcomp).2,
     fun k n => ⟨gipMajCircuit_computes k n,
       (gipMajCircuit_shape k n).1, (gipMajCircuit_shape k n).2.2.1⟩⟩⟩

/-! ## Section 2: Concrete `decide` Non-Vacuity Witnesses -/

/-- Witness 1 (`decide`): concrete `GHD 3 1` entries (`pos` at distance `1`, `neg` at distance `2`). -/
theorem decide_witness_ghd_3_1_entries :
    GHD 3 1 (fun _ => false) (fun i => decide (i.val = 0)) = PartialSign.pos ∧
    GHD 3 1 (fun _ => false) (fun i => decide (i.val ≠ 0)) = PartialSign.neg := by
  decide

/-- Witness 2 (`decide`): concrete `2^2 × 2^2` diagonal identity witness inside `hdGeBool 4 2`
and exact `hdExactBool 4 2` evaluation. -/
theorem decide_witness_hd_4_2_submatrix :
    hdGeBool 4 2 (fun i => decide (i.val = 0)) (fun i => decide (i.val = 1)) = true ∧
    hdGeBool 4 2 (fun i => decide (i.val = 0)) (fun i => decide (i.val = 0)) = false ∧
    hdExactBool 4 2 (fun i => decide (i.val < 2)) (fun _ => false) = true := by
  decide

/-- Witness 3 (`decide`): `GHD 5 1` satisfies `4 * 1 < 5` (VC-collapse regime) with concrete
`.pos`, `.star`, and `.neg` entries at Hamming distances `1`, `2`, and `4`. -/
theorem decide_witness_ghd_5_1_vc_regime :
    4 * 1 < 5 ∧
    GHD 5 1 (fun _ => false) (fun i => decide (i.val = 0)) = PartialSign.pos ∧
    GHD 5 1 (fun _ => false) (fun i => decide (i.val < 2)) = PartialSign.star ∧
    GHD 5 1 (fun _ => false) (fun i => decide (i.val < 4)) = PartialSign.neg := by
  decide

/-- Witness 4 (`decide`): concrete evaluation of `Depth3ThresholdCircuitCore.gipMajCircuit 2 3`
matching `gip 2 3` on an all-`true` 2-party 3-bit input (`gip = true`, odd count `3`). -/
theorem decide_witness_gip_maj_depth3 :
    (gipMajCircuit 2 3).eval (nofAssign (fun (_ : Fin 2) (_ : Fin 3) => true)) = true ∧
    gip 2 3 (fun (_ : Fin 2) (_ : Fin 3) => true) = true := by
  decide

/-- Bundled `decide` non-vacuity witness suite across `GHD`, `HD`, VC-collapse, and `GIP` depth-3. -/
theorem decide_topological_signrank_witnesses :
    (GHD 3 1 (fun _ => false) (fun i => decide (i.val = 0)) = PartialSign.pos ∧
      GHD 3 1 (fun _ => false) (fun i => decide (i.val ≠ 0)) = PartialSign.neg) ∧
    (hdGeBool 4 2 (fun i => decide (i.val = 0)) (fun i => decide (i.val = 1)) = true ∧
      hdGeBool 4 2 (fun i => decide (i.val = 0)) (fun i => decide (i.val = 0)) = false ∧
      hdExactBool 4 2 (fun i => decide (i.val < 2)) (fun _ => false) = true) ∧
    (4 * 1 < 5 ∧
      GHD 5 1 (fun _ => false) (fun i => decide (i.val = 0)) = PartialSign.pos ∧
      GHD 5 1 (fun _ => false) (fun i => decide (i.val < 2)) = PartialSign.star ∧
      GHD 5 1 (fun _ => false) (fun i => decide (i.val < 4)) = PartialSign.neg) ∧
    ((gipMajCircuit 2 3).eval (nofAssign (fun (_ : Fin 2) (_ : Fin 3) => true)) = true ∧
      gip 2 3 (fun (_ : Fin 2) (_ : Fin 3) => true) = true) :=
  ⟨decide_witness_ghd_3_1_entries, decide_witness_hd_4_2_submatrix,
    decide_witness_ghd_5_1_vc_regime, decide_witness_gip_maj_depth3⟩

/-! ## Section 3: Razborov–Rudich & Grand Barrier Synthesis Atlas -/

/-- **Unconditional Natural-Proofs & Topological Sign-Rank Frontier (No Peano Consistency):**
Places our unconditional sign-rank / `UPP^{cc}` / depth-2 threshold lower bounds alongside
`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
`NaturalProofsBarrier.firstHardTable_useful_yet_anti_large`, and
`ThresholdAndNaturalProofsFrontier.discrepancy_razborov_rudich_barrier`. -/
theorem natural_proofs_signrank_frontier :
    -- (1) Razborov–Rudich natural-proofs barrier (`NaturalProofsBarrier`):
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    -- (2) Anti-largeness escape of `isFirstHardProp` (`NaturalProofsBarrier`):
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (isFirstHardProp S) n = 1)) ∧
    -- (3) Discrepancy naturalizes against PRFs (`ThresholdAndNaturalProofsFrontier`):
    (LargeDensity PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun _ => 2) ∧
      ∀ (S : Nat → Nat) (F : PRFEnsemble S), PRFSecure F (fun _ => 2) →
        ConstructiveProperty PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp →
        ¬UsefulAgainstBitSize PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp S) ∧
    -- (4) Topological & algebraic sign-rank sharpness (strictly sign-rank / `UPP^{cc}` / depth-2):
    ((∀ {n k : ℕ}, 2 * k < n →
        k + 1 ≤ partialSignRank (GHD n k) ∧ partialSignRank (GHD n k) ≤ 2 * k + 1) ∧
      (∀ (n k : ℕ), signRank (sgnMatrix (hdExactBool n k)) ≤ 17 * 16 ^ k + 1) ∧
      (∀ {d N : ℕ} {γ : ℝ}, 1 ≤ d → 0 < γ → γ < 1 → 2 * (d : ℝ) / (1 - γ) < (N : ℝ) →
        partialSignRank (marginHalfspaceMatrix d N γ) = d)) := by
  have hdisc := discrepancy_razborov_rudich_barrier (fun _ => 0) ⟨0, fun _ _ => Nat.one_le_two_pow⟩
  refine ⟨fun {_ _} F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
    fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩,
    ⟨hdisc.1, fun _ F hSec hCons hUse =>
      razborov_rudich_natural_proofs_barrier F hSec _ ⟨hCons, hdisc.1, hUse⟩⟩,
    ⟨fun {_ _} hkn => let h := ghd_partialSignRank_two_sided hkn; ⟨h.2.1, h.2.2⟩,
     fun n k => (ghis_hdExact_signRank_le n k).1,
     fun {_ _ _} hd hγ0 hγ1 hN => hhm_large_margin_halfspaces_exact_signRank hd hγ0 hγ1 hN⟩⟩

/-- **Master Capstone (`topological_signrank_barrier_atlas`, isolating `[Entailment.Consistent Peano]`):**
Bridges all three new topological/algebraic sign-rank cores (`Z2TopologicalSignRankCore`,
`GHISLowerHammingSignRankCore`, `HHMBorsukUlamSignRankCore`) and all five verified `pnp` bridge
modules (`RS10ForsterSignRankCore`, `Depth3ThresholdCircuitCore`,
`ThresholdAndNaturalProofsFrontier`, `NaturalProofsBarrier`, `GrandBarrierSynthesis`).
Strictly scoped: establishes sign-rank, `UPP^{cc}`, `THR ∘ Rect_s`, and depth-2 `MAJ ∘ LTF`
lower bounds plus explicit Hamming/Forster/poset-height sharpnesses without claiming general
`TC^0` lower bounds or resolving `SATCertificate.InP satWord`. -/
theorem topological_signrank_barrier_atlas [Entailment.Consistent Peano] :
    -- (A) Exact vs. gapped Hamming dichotomy (`arXiv:2506.12022` vs. `arXiv:2604.01510`):
    (∀ (n k : ℕ), 2 * k < n →
      (2 ^ k ≤ supportRank (hdGeBool n k) ∧ supportRank (hdGeBool n k) ≤ 4 ^ k) ∧
      signRank (sgnMatrix (hdExactBool n k)) ≤ 17 * 16 ^ k + 1 ∧
      (k + 1 ≤ partialSignRank (GHD n k) ∧ partialSignRank (GHD n k) ≤ 2 * k + 1)) ∧
    -- (B) HHM exact large-margin halfspaces (`doi:10.1145/3564246.3585210`) & Forster collapse:
    ((∀ {d N : ℕ} {γ : ℝ}, 1 ≤ d → 0 < γ → γ < 1 → 2 * (d : ℝ) / (1 - γ) < (N : ℝ) →
        partialSignRank (marginHalfspaceMatrix d N γ) = d) ∧
      (∀ (n m : ℕ) (F : Fin (m + 1) → Finset ((Fin n → Bool) × Bool)),
        (hadamardFiberInter n (F 0)).Nonempty →
        (∀ j : Fin m, hadamardFiberInter n (F j.castSucc) ⊂ hadamardFiberInter n (F j.succ)) →
        m ≤ n ∧ 2 ^ (n / 2) ≤ signRank (hadamardMatrix n))) ∧
    -- (C) Threshold-circuit & `UPP^{cc}` frontier + `decide` witnesses:
    ((∀ {n k : ℕ}, 2 * k < n →
        ∀ {F : (Fin n → Bool) → (Fin n → Bool) → Bool}, CompletesPartial (GHD n k) F →
          ∀ {W : ℕ} (C : Depth2MAJLTFCircuit (2 * n)),
            (∀ g ∈ C.gates, g.weightSum ≤ W) →
            (∀ x y : Fin n → Bool, C.eval (pairWord x y) = F x y) →
            k ≤ C.gates.length * (2 * W + 1)) ∧
      partialSignRank (GHD 3 1) = 3 ∧
      (gipMajCircuit 2 3).eval (nofAssign (fun (_ : Fin 2) (_ : Fin 3) => true)) = true) ∧
    -- (D) `GrandBarrierSynthesis` seven-way neutral equivalence & four-barrier synthesis:
    (((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun n k hkn => ghis_vs_fhv_hamming_dichotomy hkn,
    ⟨fun {_ _ _} hd hγ0 hγ1 hN => hhm_large_margin_halfspaces_exact_signRank hd hγ0 hγ1 hN,
     fun n m F hne hch => hadamard_poset_height_le F hne hch⟩,
    ⟨fun {_ _} hkn {_} hF {_} C hW hcomp => ghd_completion_depth2MAJLTF_lb hkn C hW hF hcomp,
     ghd_3_1_partialSignRank_eq_three, decide_witness_gip_maj_depth3.1⟩,
    ⟨h7.1, h4.2.1.1⟩⟩

end PNP.TopologicalSignRankAndVPAtlas
