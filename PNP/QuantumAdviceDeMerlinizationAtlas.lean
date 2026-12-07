/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the Apache 2.0 or MIT license; see LICENSE for details.
-/

import PNP.QuantumAdviceGentlePostselCore
import PNP.AaronsonBQPQPolyInPPPolyTheorem
import PNP.AaronsonDruckerMajorityCertQMAPoly
import PNP.BFS09AdviceHierarchyCore
import PNP.FS04ProbabilisticAdviceMachineCore
import PNP.BeigelOraclePNPvPPTheorem
import PNP.CookKrajicekKPTAdviceCollapse
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.OracleSeparationBQPPHAtlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Quantum Advice Simulation & De-Merlinization Grand Atlas

This capstone atlas unifies the three quantum-advice modules
(`PNP.QuantumAdviceGentlePostselCore`, `PNP.AaronsonBQPQPolyInPPPolyTheorem`, and
`PNP.AaronsonDruckerMajorityCertQMAPoly`) with the repository's classical advice hierarchies,
probabilistic amplification and diagonalization barriers, `PP` oracle separations, `KPT`
student-teacher advice protocols, `APTIME = PSPACE` simulations, `BQP^A ⊄ PH^A` oracle separation,
Razborov–Rudich natural proofs barrier, and four-barrier synthesis — using zero direct
`import Mathlib.*` declarations.

## Architecture of the Atlas

1. **Pillar 1 (`quantum_advice_gentle_postselection_pillar`):** Winter's gentle-measurement lemma
   (`doi:10.1109/18.796385`), the Loewner sequential-postselection trace sandwich from the
   maximally mixed state `I_{2^{m'}} / 2^{m'}`, informative-step termination within
   `⌈(m' + 1) / log₂(3/2)⌉`, mandatory weak parallel amplification (`ε ≤ 1 / (256 m'²)` via
   `PNP.FS04ProbabilisticAdviceMachineCore`), the concrete `m' = 4, ε = 10⁻⁴` positive witness,
   and the `10`-step unamplified collapse negative control (`(2/3)^10 = 1024 / 59049 < 1/50`).
2. **Pillar 2 (`bqp_qpoly_postbqp_pp_beigel_bfs09_pillar`):** Aaronson's quantum-advice simulation
   `BQP/qpoly ⊆ PostBQP/poly = PP/poly` (*Theory of Computing* 2005,
   `doi:10.4086/toc.2005.v001a001`; *CCC* 2004, `doi:10.1109/ccc.2004.1313854`), bridged to
   `PNP.BFS09AdviceHierarchyCore` (`bfs09_dtime_advice_hierarchy`,
   `bfs09_exp_not_in_p_poly_advice`) and `PNP.BeigelOraclePNPvPPTheorem`
   (`beigel_oracle_separation`, `no_relativizing_PNP_in_PP`).
3. **Pillar 3 (`quantum_pac_majority_cert_yqpstar_qma_pillar`):** Aaronson's `O(m / γ² log(m / γ²))`
   quantum fat-shattering bound and `O(m log² m / ε²)` PAC quantum-state learning theorem
   (*Proc. R. Soc. A* 2007, `doi:10.1098/rspa.2007.0113`), together with the Aaronson–Drucker
   Majority-Certificates Lemma, Sauer–Shelah / `ABCH` discrete threshold packing,
   `BQP/qpoly ⊆ YQP*+/poly ⊆ QMA+/poly`, and gate-level `YQP*/poly ⊆ QMA/poly ∩ coQMA/poly`
   (*SIAM J. Comput.* 2014, `doi:10.1137/110856939`; *STOC* 2010,
   `doi:10.1145/1806689.1806710`).
4. **Pillar 4 (`qma_qpoly_demerlinization_pspace_cks_pillar`):** Aaronson's `QMA/qpoly`
   de-Merlinization architecture (*CCC* 2006, `doi:10.1109/ccc.2006.36`) — Hilbert–Schmidt
   mixed-to-pure advice purification, Zeno-safe gentle sequential Quantum OR dichotomy,
   entangled-witness parallel amplification soundness, greedy NO-input postselection witness,
   two-qubit mixed-advice symmetry obstruction (`1` vs. `1/2`), matrix-power spectral trace
   thresholding (`QMA/poly ⊆ PSPACE/poly`, `PP/poly ⊆ PSPACE/poly`, `BQP/qpoly ⊆ PSPACE/poly`),
   and `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE`, `qbf_in_dspace`).
5. **Pillar 5 (`quantum_advice_vs_kpt_classical_advice_contrast`):** Structural contrast between
   classical student–teacher `KPT` advice (`PNP.CookKrajicekKPTAdvice.kpt_protocol_implies_advice_proof_system`)
   and quantum advice simulation / de-Merlinization.
6. **Grand Unconditional Atlas (`quantum_advice_demerlinization_grand_atlas`)** and **Single
   Consistency-Scoped Barrier Capstone (`quantum_advice_demerlinization_barrier_capstone`)**:
   isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
   final capstone bridging `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior-Art Attribution

- `https://github.com/google-deepmind/formal-papers` (`ObliviousQMA.lean`) mechanizes the easy
  inclusion `YQP*/poly ⊆ BQP/qpoly`; we credit it and do not duplicate it, closing instead the hard
  Aaronson–Drucker direction `BQP/qpoly ⊆ YQP*+/poly ⊆ QMA+/poly` and gate-level
  `YQP*/poly ⊆ QMA/poly ∩ coQMA/poly`.
- `https://github.com/cslib-community/cslib-frontier` (`Classes/PostBQP.lean`, `QMA/Counting.lean`,
  and commit `948641c5` / `https://github.com/cslib-community/cslib-frontier/pull/11748`)
  mechanizes uniform `PostBQP = PP`, `QMA` counting, and Quantum OR; our formalization develops the
  non-uniform advice simulations `BQP/qpoly ⊆ PostBQP/poly = PP/poly`, `QMA/qpoly` purification,
  and gentle sequential postselection over explicit gate-level circuits.

## Scope Boundary

Every theorem below packages unconditionally verified inclusions, separations, negative controls,
and complexity-barrier syntheses (with Peano consistency isolated strictly to the final capstone);
unrelativized `P vs NP`, `BQP vs PH`, and `BQP/qpoly vs BQP/poly` remain open.
-/

set_option autoImplicit false

namespace PNP.QuantumAdviceDeMerlinizationAtlas

open scoped BigOperators MatrixOrder
open PNP.QuantumAdviceGentlePostselCore
open PNP.AaronsonBQPQPolyInPPPolyTheorem
open PNP.AaronsonDruckerMajorityCertQMAPoly

/-! ## Pillar 1: Gentle Measurement, Postselection, & Weak Parallel Amplification -/

/-- **Pillar 1 (`quantum_advice_gentle_postselection_pillar`):** Unifies Winter's gentle-measurement
lemma (`doi:10.1109/18.796385`), the Loewner sequential-postselection trace sandwich, informative
termination within `postselectionStepCeiling m'`, mandatory weak parallel amplification bridged to
`PNP.FS04ProbabilisticAdviceMachineCore`, the `m' = 4, ε = 10⁻⁴` positive witness, and the
unamplified `10`-step collapse negative control. -/
theorem quantum_advice_gentle_postselection_pillar :
    (∀ {d : ℕ} {E ρ : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ},
      IsPOVMEffect E → IsDensityMatrix ρ → 0 ≤ ε → 1 - ε ≤ effectProb E ρ →
      traceNorm (ρ - CFC.sqrt E * ρ * CFC.sqrt E) ≤ 2 * Real.sqrt ε) ∧
    (∀ {m' : ℕ}, 1 ≤ m' → ∀ {E : ℕ → Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ}
      {ρ : Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ} {ε : ℝ},
      (∀ t, IsPOVMEffect (E t)) → IsDensityMatrix ρ → 0 ≤ ε → ε ≤ 1 / (256 * (m' : ℝ) ^ 2) →
      (∀ t < postselectionStepCeiling m', 1 - ε ≤ effectProb (E t) ρ) →
      ∃ t < postselectionStepCeiling m',
        (2 / 3 : ℝ) * (postselectFromMaxMixed E t).trace.re <
          effectProb (E t) (postselectFromMaxMixed E t)) ∧
    (∀ (M : PNP.FS04ProbabilisticAdviceMachineCore.ProbAdviceMachine)
      (L : PNP.FS04ProbabilisticAdviceMachineCore.BitWord → Bool)
      (α : ℕ → PNP.FS04ProbabilisticAdviceMachineCore.BitWord) {m : ℕ},
      1 ≤ m → PNP.FS04ProbabilisticAdviceMachineCore.DecidesBPP M L α →
      let s := amplifiedRepParam m
      PNP.FS04ProbabilisticAdviceMachineCore.DecidesWithError
        (PNP.FS04ProbabilisticAdviceMachineCore.majorityAmplify M (6 * s)) L α ((1 / 2 : ℚ) ^ s) ∧
      (((1 / 2 : ℚ) ^ s : ℚ) : ℝ) ≤ 1 / (256 * (amplifiedQubits m : ℝ) ^ 2) ∧
      (((1 / 2 : ℚ) ^ s : ℚ) : ℝ) ≤ 1 / (16 * (amplifiedQubits m : ℝ) ^ 2)) ∧
    (((2 : ℝ)⁻¹ ^ (4 : ℕ)) * (1 - (9 : ℝ) * Real.sqrt (1 / 10000)) ^ 2 = 8281 / 160000 ∧
      (2 / 3 : ℝ) ^ (9 : ℕ) < ((2 : ℝ)⁻¹ ^ (4 : ℕ)) * (1 - (9 : ℝ) * Real.sqrt (1 / 10000)) ^ 2) ∧
    (((2 / 3 : ℚ) ^ 10 = 1024 / 59049) ∧ ((2 / 3 : ℝ) ^ (10 : ℕ) < 1 / 50) ∧
      1 - (10 : ℝ) * Real.sqrt (1 / 3) < 0) ∧
    (((8 / 9 : ℚ) ^ 6) ≤ 1 / 2) :=
  ⟨fun hE hρ hε hacc => winter_gentle_measurement hE hρ hε hacc,
   fun hm' _ _ _ hE hρ hε hamp hacc => postselection_terminates_within_bound hm' hE hρ hε hamp hacc,
   fun M L α _ hm h =>
     let hb := fs04_parallel_amplification_bridge M L α hm h
     ⟨hb.1, hb.2.2.1, hb.2.2.2⟩,
   ⟨concrete_amplified_postselection_witness.2.1, concrete_amplified_postselection_witness.2.2⟩,
   unamplified_ten_step_collapse_negative_control,
   PNP.FS04ProbabilisticAdviceMachineCore.eight_ninths_pow_six_le_half⟩

/-! ## Pillar 2: Aaronson '05 `BQP/qpoly ⊆ PostBQP/poly = PP/poly` & Classical Bridges -/

/-- **Pillar 2 (`bqp_qpoly_postbqp_pp_beigel_bfs09_pillar`):** Packages Aaronson's (*ToC* 2005,
`doi:10.4086/toc.2005.v001a001`; *CCC* 2004, `doi:10.1109/ccc.2004.1313854`) weak parallel
amplification, `BQP/qpoly ⊆ PostBQP/poly = PP/poly`, classical `BFS '09` deterministic advice
hierarchy (`bfs09_dtime_advice_hierarchy`, `bfs09_exp_not_in_p_poly_advice`), and Beigel's
relativized `P^NP ⊄ PP` oracle separation (`beigel_oracle_separation`,
`no_relativizing_PNP_in_PP`). -/
theorem bqp_qpoly_postbqp_pp_beigel_bfs09_pillar :
    (∀ L : Word → Bool, InBQPQPoly L → Nonempty (AmplifiedQuantumAdvice L)) ∧
    (∀ L : Word → Bool, InBQPQPoly L → InPostBQPPoly L) ∧
    (∀ L : Word → Bool, InPostBQPPoly L ↔ InPPPoly L) ∧
    (∀ L : Word → Bool, InBQPQPoly L → InPPPoly L) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ L : Word → Bool,
      PNP.BFS09AdviceHierarchyCore.InDTIME (fun n => 2 ^ ((n + 2) ^ (k + 2))) L ∧
      ¬ PNP.BFS09AdviceHierarchyCore.InDTIMEAdvice
          (fun n => 2 ^ ((n + 2) ^ k)) (fun n => (n + 2) ^ k) L) ∧
    (∀ c : ℕ, ∃ L : Word → Bool,
      PNP.BFS09AdviceHierarchyCore.InEXP L ∧
      ¬ PNP.BFS09AdviceHierarchyCore.InPAdvice (fun n => n ^ c) L) ∧
    (∀ Ms : ℕ → PNP.BeigelOraclePNPvPPTheorem.PPOracleMachine,
      ¬ ∀ A : PNP.BeigelOraclePNPvPPTheorem.Orc,
        ∃ e, ∀ n, (Ms e).accepts A n = PNP.BeigelOraclePNPvPPTheorem.lomb A n) :=
  ⟨fun _ h => bqpqpoly_weak_parallel_amplification h,
   fun _ h => bqpQPoly_subset_postBQPPoly h,
   postBQPPoly_eq_ppPoly,
   fun _ h => aaronson_bqp_qpoly_in_pp_poly h,
   PNP.BFS09AdviceHierarchyCore.bfs09_dtime_advice_hierarchy,
   PNP.BFS09AdviceHierarchyCore.bfs09_exp_not_in_p_poly_advice,
   PNP.BeigelOraclePNPvPPTheorem.no_relativizing_PNP_in_PP⟩

/-! ## Pillar 3: Aaronson '07 PAC Learning & Aaronson–Drucker Majority-Certificates -/

/-- **Pillar 3 (`quantum_pac_majority_cert_yqpstar_qma_pillar`):** Unifies Aaronson's
(*Proc. R. Soc. A* 2007, `doi:10.1098/rspa.2007.0113`) quantum fat-shattering dimension bound and
PAC sample-complexity theorem with Aaronson–Drucker's (*SIAM J. Comput.* 2014,
`doi:10.1137/110856939`; *STOC* 2010, `doi:10.1145/1806689.1806710`) Majority-Certificates Lemma,
`ABCH` discrete threshold packing, `BQP/qpoly ⊆ YQP*+/poly ⊆ QMA+/poly`, and gate-level
`YQP*/poly ⊆ QMA/poly ∩ coQMA/poly` (closing the hard inclusion left open by
`https://github.com/google-deepmind/formal-papers` `ObliviousQMA.lean`). -/
theorem quantum_pac_majority_cert_yqpstar_qma_pillar :
    (∀ {m k : ℕ}, 1 ≤ m → ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 →
      ∀ {M : Fin k → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} {α : Fin k → ℝ}
        {ρ : (Fin k → Bool) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ},
      IsQuantumFatShattered m k γ M α ρ →
      (k : ℝ) ≤ (8 * (m : ℝ) / γ ^ 2) * Real.log (16 * (m : ℝ) / γ ^ 2) + 7 * (m : ℝ) + 5) ∧
    (∀ {T N G : ℕ} {α δ : ℝ}, 0 < δ →
      (T : ℝ) * Real.log ((2 * N * G + 1 : ℕ) : ℝ) + Real.log (1 / δ) < α * ((N - T : ℕ) : ℝ) →
      ((2 * N * G + 1 : ℕ) : ℝ) ^ T * Real.exp (-α * ((N - T : ℕ) : ℝ)) < δ) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {G : ℕ} (d : ℕ) (P : Finset (ι → Fin G)),
      (∀ A : Finset ι, A.card = d + 1 → ¬ IsDiscreteThresholdShattered P A) →
      P.card ≤ (Fintype.card ι * G + 1) ^ d) ∧
    (∀ L : Word → Bool, InBQPQPoly L → InYQPStarSuperPoly L ∧ InQMASuperPoly L) ∧
    (∀ L : Word → Bool, InYQPStarPoly L → InQMAPoly L ∧ InQMAPoly (fun x => !L x)) :=
  ⟨fun hm _ hγ0 hγ1 _ _ _ hfat => (quantum_state_fat_shattering_bound hm hγ0 hγ1 hfat).2,
   fun hδ0 hN => aaronson_quantum_state_pac_sample_complexity hδ0 hN,
   fun d P hno => abch_packing_bound d P hno,
   aaronson_drucker_bqpqpoly_yqpstar_qmapoly.1,
   aaronson_drucker_bqpqpoly_yqpstar_qmapoly.2⟩

/-! ## Pillar 4: Aaronson '06 `QMA/qpoly` De-Merlinization & `APTIME = PSPACE` -/

/-- **Pillar 4 (`qma_qpoly_demerlinization_pspace_cks_pillar`):** Packages Aaronson's (*CCC* 2006,
`doi:10.1109/ccc.2006.36`) Hilbert–Schmidt mixed-to-pure advice purification for `QMA/qpoly`,
Zeno-safe gentle sequential Quantum OR dichotomy, entangled-witness parallel amplification
soundness, two-qubit mixed-advice symmetry obstruction (`1` vs. `1/2`), spectral matrix-power
thresholding (`QMA/poly ⊆ PSPACE/poly`, `PP/poly ⊆ PSPACE/poly`, `BQP/qpoly ⊆ PSPACE/poly`),
and `PNP.CKSAPTimeEqPSPACETheorem.{aptime_pspace_simulations, qbf_in_dspace}`. -/
theorem qma_qpoly_demerlinization_pspace_cks_pillar :
    (∀ L : Word → Bool, InQMAQPoly L → ∃ V : QMAQPolyVerifier L, ∀ n, ∃ ψ, V.adviceState n = pureProj ψ) ∧
    (∀ {N d r : ℕ}, 0 < d → ∀ (e : Fin N ≃ (Fin (2 * r + 1) → Fin d))
      {W : Matrix (Fin d) (Fin d) ℂ}, IsPOVMEffect W →
      (∀ ω, IsDensityMatrix ω → effectProb W ω ≤ 1 / 3) →
      ∀ {Ω : Matrix (Fin N) (Fin N) ℂ}, IsDensityMatrix Ω →
      effectProb (majorityTensorEffect e W) Ω ≤ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ r) ∧
    (∀ {w : ℕ} {W : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ}, IsPOVMEffect W →
      ((∃ ω, IsDensityMatrix ω ∧ (2 / 3 : ℝ) ≤ effectProb W ω) →
        (1 / 2 : ℝ) ^ (2 * w + 2) < (W ^ (2 * w + 2)).trace.re) ∧
      ((∀ ω, IsDensityMatrix ω → effectProb W ω ≤ 1 / 3) →
        (W ^ (2 * w + 2)).trace.re < (1 / 2 : ℝ) ^ (2 * w + 2))) ∧
    (let e00 : Fin (2 ^ (1 + 1)) → ℂ := fun k => if k = 0 then 1 else 0
      let e11 : Fin (2 ^ (1 + 1)) → ℂ := fun k => if k = 3 then 1 else 0
      let E : Matrix (Fin (2 ^ (1 + 1))) (Fin (2 ^ (1 + 1))) ℂ := pureProj e00 + pureProj e11
      let ρ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := pureProj (fun i : Fin 2 => if i = 0 then 1 else 0)
      let ρ_mix : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := maxMixedMatrix (2 ^ 1)
      (∃ ω, IsDensityMatrix ω ∧ effectProb E (kronMatrix ρ ω) = 1) ∧
      (∀ ω, IsDensityMatrix ω → effectProb E (kronMatrix ρ_mix ω) = 1 / 2)) ∧
    (∀ L : Word → Bool, InQMAPoly L → InPSPACEPoly L) ∧
    (∀ L : Word → Bool, InPPPoly L → InPSPACEPoly L) ∧
    (∀ L : Word → Bool, InBQPQPoly L → InPSPACEPoly L) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      ∃ (a : ℕ → Word) (S : ℕ → ℕ),
        PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => (a n).length) ∧
        PNP.CKSAPTimeEqPSPACETheorem.PolyBounded S ∧
        PNP.CKSAlternatingTMCore.DSPACE S L ∧ ∀ x : Word, x ++ a x.length = x) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨aaronson06_qma_qpoly_deMerlinization_theorem.1,
   fun hd e _ hW hsound _ hΩ => qmaQPoly_entangled_majority_soundness hd e hW hsound hΩ,
   fun hW => trace_pow_qma_threshold hW,
   ⟨two_qubit_symmetry_obstruction.2.2.2.1, two_qubit_symmetry_obstruction.2.2.2.2⟩,
   fun _ h => qmaPoly_subset_pspacePoly h,
   fun _ h => ppPoly_subset_pspacePoly h,
   fun _ h => bqpQPoly_subset_pspacePoly h,
   aaronson06_qma_qpoly_deMerlinization_theorem.2.2.2.1,
   aaronson06_qma_qpoly_deMerlinization_theorem.2.2.2.2⟩

/-! ## Pillar 5: Classical `KPT` Student–Teacher Advice vs. Quantum Advice Contrast -/

/-- **Pillar 5 (`quantum_advice_vs_kpt_classical_advice_contrast`):** Contrasts classical
student–teacher `KPT` advice (`PNP.CookKrajicekKPTAdvice.kpt_protocol_implies_advice_proof_system`:
every polynomially-bounded-round `KPTCircuitProtocol q` yields classical `⌈log₂ q(n)⌉`-bit advice
deciding `coSatWord` in `NP` plus a polynomially-bounded `AdviceProofSystem`) with quantum advice
simulation (`BQP/qpoly ⊆ PP/poly`, `BQP/qpoly ⊆ YQP*+/poly ⊆ QMA+/poly`, `YQP*/poly ⊆ QMA/poly ∩ coQMA/poly`,
and `QMA/qpoly` pure-advice simulation + `QMA/poly ⊆ PSPACE/poly`). -/
theorem quantum_advice_vs_kpt_classical_advice_contrast :
    (∀ {q : ℕ → ℕ} (P : PNP.CookKrajicekKPTAdvice.KPTCircuitProtocol q) {cR dR : ℕ},
      (∀ n : ℕ, P.roundCount n ≤ cR * (n + 1) ^ dR) →
      PNP.ProofSystemsWithAdvice.InNPWithAdvice (fun n => Nat.clog 2 (q n))
        PNP.OptimalProofSystems.coSatWord ∧
      ∃ S : PNP.ProofSystemsWithAdvice.AdviceProofSystem (fun n => Nat.clog 2 (q n)),
        S.PolyBounded) ∧
    (∀ L : Word → Bool, InBQPQPoly L → InPPPoly L ∧ InYQPStarSuperPoly L ∧ InQMASuperPoly L) ∧
    (∀ L : Word → Bool, InYQPStarPoly L → InQMAPoly L ∧ InQMAPoly (fun x => !L x)) ∧
    (∀ L : Word → Bool, InQMAQPoly L → ∃ V : QMAQPolyVerifier L, ∀ n, ∃ ψ, V.adviceState n = pureProj ψ) ∧
    (∀ L : Word → Bool, InQMAPoly L → InPSPACEPoly L) :=
  ⟨fun P _ _ hpolyR => PNP.CookKrajicekKPTAdvice.kpt_protocol_implies_advice_proof_system P hpolyR,
   fun _ h => ⟨aaronson_bqp_qpoly_in_pp_poly h,
     aaronson_drucker_bqpqpoly_yqpstar_qmapoly.1 _ h⟩,
   aaronson_drucker_bqpqpoly_yqpstar_qmapoly.2,
   fun _ h => qmaQPoly_pure_advice_simulation h,
   fun _ h => qmaPoly_subset_pspacePoly h⟩

/-! ## Grand Unconditional Quantum-Advice & Oracle/Natural-Proofs Atlas -/

/-- **Grand Unconditional Atlas (`quantum_advice_demerlinization_grand_atlas`):** Unifies all five
quantum-advice and de-Merlinization pillars unconditionally with the Raz–Tal oracle separation
`BQP^A ⊄ PH^A` (`PNP.OracleSeparationBQPPHAtlas.oracle_separation_bqp_ph_grand_atlas`) and the
Razborov–Rudich natural-proofs barrier (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
`firstHardTable_useful_yet_anti_large`). -/
theorem quantum_advice_demerlinization_grand_atlas :
    -- (1) Gentle measurement, weak amplification, & negative-control collapse (`QuantumAdviceGentlePostselCore`):
    (((2 / 3 : ℚ) ^ 10 = 1024 / 59049) ∧ ((2 / 3 : ℝ) ^ (10 : ℕ) < 1 / 50) ∧
      (2 / 3 : ℝ) ^ (9 : ℕ) < ((2 : ℝ)⁻¹ ^ (4 : ℕ)) * (1 - (9 : ℝ) * Real.sqrt (1 / 10000)) ^ 2) ∧
    -- (2) Aaronson '05 `BQP/qpoly ⊆ PostBQP/poly = PP/poly` & Beigel `P^NP ⊄ PP` oracle separation:
    ((∀ L : Word → Bool, InBQPQPoly L → InPostBQPPoly L ∧ InPPPoly L) ∧
      (∀ L : Word → Bool, InPostBQPPoly L ↔ InPPPoly L) ∧
      (∀ Ms : ℕ → PNP.BeigelOraclePNPvPPTheorem.PPOracleMachine,
        ¬ ∀ A : PNP.BeigelOraclePNPvPPTheorem.Orc,
          ∃ e, ∀ n, (Ms e).accepts A n = PNP.BeigelOraclePNPvPPTheorem.lomb A n)) ∧
    -- (3) Aaronson–Drucker `BQP/qpoly ⊆ YQP*+/poly ⊆ QMA+/poly` & `YQP*/poly ⊆ QMA/poly ∩ coQMA/poly`:
    ((∀ L : Word → Bool, InBQPQPoly L → InYQPStarSuperPoly L ∧ InQMASuperPoly L) ∧
      (∀ L : Word → Bool, InYQPStarPoly L → InQMAPoly L ∧ InQMAPoly (fun x => !L x))) ∧
    -- (4) Aaronson '06 `QMA/qpoly` purification, `QMA/poly ⊆ PSPACE/poly`, & `BQP/qpoly ⊆ PSPACE/poly`:
    ((∀ L : Word → Bool, InQMAQPoly L → ∃ V : QMAQPolyVerifier L, ∀ n, ∃ ψ, V.adviceState n = pureProj ψ) ∧
      (∀ L : Word → Bool, InQMAPoly L → InPSPACEPoly L) ∧
      (∀ L : Word → Bool, InBQPQPoly L → InPSPACEPoly L)) ∧
    -- (5) Classical `KPT` student–teacher advice contrast (`CookKrajicekKPTAdviceCollapse`):
    (∀ {q : ℕ → ℕ} (P : PNP.CookKrajicekKPTAdvice.KPTCircuitProtocol q) {cR dR : ℕ},
      (∀ n : ℕ, P.roundCount n ≤ cR * (n + 1) ^ dR) →
      PNP.ProofSystemsWithAdvice.InNPWithAdvice (fun n => Nat.clog 2 (q n))
        PNP.OptimalProofSystems.coSatWord ∧
      ∃ S : PNP.ProofSystemsWithAdvice.AdviceProofSystem (fun n => Nat.clog 2 (q n)),
        S.PolyBounded) ∧
    -- (6) Raz–Tal oracle separation `BQP^A ⊄ PH^A` (`OracleSeparationBQPPHAtlas`):
    (∃ (A : Word → Bool) (L : Word → Bool),
      PNP.RazTalOracleSeparationTheorem.InBQPA A L ∧
      ¬ PNP.RazTalOracleSeparationTheorem.InPHA A L ∧
      ¬ PNP.OracleComplexityClasses.InPA A L ∧
      ¬ PNP.OracleComplexityClasses.InNPA A L) ∧
    -- (7) Razborov–Rudich natural proofs barrier vs. `firstHardTable` anti-largeness (`NaturalProofsBarrier`):
    ((∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : ℕ → ℕ), (∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : ℕ, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) :=
  ⟨⟨unamplified_ten_step_collapse_negative_control.1,
    unamplified_ten_step_collapse_negative_control.2.1,
    concrete_amplified_postselection_witness.2.2⟩,
   ⟨fun _ h => ⟨bqpQPoly_subset_postBQPPoly h, aaronson_bqp_qpoly_in_pp_poly h⟩,
    postBQPPoly_eq_ppPoly,
    PNP.BeigelOraclePNPvPPTheorem.no_relativizing_PNP_in_PP⟩,
   aaronson_drucker_bqpqpoly_yqpstar_qmapoly,
   ⟨fun _ h => qmaQPoly_pure_advice_simulation h,
    fun _ h => qmaPoly_subset_pspacePoly h,
    fun _ h => bqpQPoly_subset_pspacePoly h⟩,
   fun P _ _ hpolyR => PNP.CookKrajicekKPTAdvice.kpt_protocol_implies_advice_proof_system P hpolyR,
   PNP.OracleSeparationBQPPHAtlas.oracle_separation_bqp_ph_grand_atlas.1,
   ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    fun S hS =>
      let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
      ⟨h.1, h.2.1⟩⟩⟩

/-! ## Single Final Capstone Theorem Isolating `Consistent Peano` -/

section BarrierCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Single Final Consistency-Scoped Capstone (`quantum_advice_demerlinization_barrier_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final
capstone theorem, uniting the unconditional quantum-advice & de-Merlinization atlas with the
repository's four-barrier and escape-route synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem quantum_advice_demerlinization_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Quantum advice simulation & de-Merlinization chain:
    ((∀ L : Word → Bool, InBQPQPoly L →
        InPostBQPPoly L ∧ InPPPoly L ∧ InYQPStarSuperPoly L ∧ InQMASuperPoly L ∧ InPSPACEPoly L) ∧
      (∀ L : Word → Bool, InYQPStarPoly L → InQMAPoly L ∧ InQMAPoly (fun x => !L x)) ∧
      (∀ L : Word → Bool, InQMAQPoly L →
        ∃ V : QMAQPolyVerifier L, ∀ n, ∃ ψ, V.adviceState n = pureProj ψ) ∧
      (∀ L : Word → Bool, InQMAPoly L → InPSPACEPoly L)) ∧
    -- (2) Relativization (`OracleCounterexample`) & Raz–Tal `BQP^A ⊄ PH^A`:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ (A : Word → Bool) (L : Word → Bool),
        PNP.RazTalOracleSeparationTheorem.InBQPA A L ∧
        ¬ PNP.RazTalOracleSeparationTheorem.InPHA A L)) ∧
    -- (3) Natural proofs vs. anti-large usefulness & Williams `CAPP` frontier (`GrandBarrierSynthesis`):
    ((∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  let hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  let hrt := PNP.OracleSeparationBQPPHAtlas.oracle_separation_bqp_ph_grand_atlas.1
  ⟨⟨fun _ h => ⟨bqpQPoly_subset_postBQPPoly h, aaronson_bqp_qpoly_in_pp_poly h,
      (aaronson_drucker_bqpqpoly_yqpstar_qmapoly.1 _ h).1,
      (aaronson_drucker_bqpqpoly_yqpstar_qmapoly.1 _ h).2,
      bqpQPoly_subset_pspacePoly h⟩,
    aaronson_drucker_bqpqpoly_yqpstar_qmapoly.2,
    fun _ h => qmaQPoly_pure_advice_simulation h,
    fun _ h => qmaPoly_subset_pspacePoly h⟩,
   ⟨⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩,
    let ⟨A, L, hB, hP, _, _⟩ := hrt
    ⟨A, L, hB, hP⟩⟩,
   ⟨hbar.2.1.1, hbar.2.2.2.1⟩⟩

end BarrierCapstone

end PNP.QuantumAdviceDeMerlinizationAtlas
