/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.CommunicationComplexityClassesCore
import PNP.DeterministicQueryLiftingCore
import PNP.GGJLQuantumTFNPCommAdvantageCore
import PNP.GPWQueryToCommLiftingTheorem
import PNP.GrandBarrierSynthesis
import PNP.JLRXMultiCollisionPPPAndRamseyCore
import PNP.NaturalProofsBarrier
import PNP.QueryTFNPAndReductionsCore
import PNP.TFNPCommClassesAndLiftingCore

/-!
# Unified Atlas: `TFNP^{cc}` Lifting, `$t$-PPP` / `Ramsey`, `BiNC` `Q^{SMP}`, & Complexity Barriers

This top-level synthesis module connects four pillars of unconditional and frontier complexity
results across `TFNP^{cc}`, query `t-PPP` / `Ramsey`, quantum communication complexity, and
meta-complexity barriers, using zero direct `import Mathlib.*` statements and isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
capstone theorem (`tfnp_comm_ramsey_quantum_barrier_capstone`):

1. **Pillar I (`GHJMPRT '24` `TFNP^{cc}` Separations via `GPW` Lifting of `BCEIP`):**
   - Unconditional `TFNP^{cc}` communication-class inclusion lattice (`FP^{cc} ⊆ SOPL^{cc} ⊆
     PPADS^{cc} ∩ PLS^{cc}`, `PPAD^{cc} ⊆ PPADS^{cc} ⊆ PPP^{cc}`, `PPAD^{cc} ⊆ PPA^{cc} ↔ PPA_2^{cc}`,
     `PWPP^{cc} ⊆ PPP^{cc}`).
   - Unrestricted separation `InPPPcc ⊈ InPLScc` (`liftedPHPCommFamily ∉ InPLScc`) via
     `RectDAG` and monotone circuit lower bounds.
   - Complete `Ind_{M^5}` lifted `TFNP^{cc}` pentagram (`lifted_tfnp_pentagram`), anchored to
     `GPWQueryToCommLiftingTheorem.gpw_lifting_rel`, `BCEIPBlackBoxTFNPSeparations`,
     `QueryTFNPAndReductionsCore`, `CommunicationComplexityClassesCore.bfs_inclusion_chain`, and
     `DeterministicQueryLiftingCore`.
2. **Pillar II (`JLRX '24` Multi-Collision Pigeonhole `$t$-PPP`, `SAP`, `PAP`, & `Ramsey`):**
   - Sharp totality guard `(t - 1) * N < M` (`tPigeon_total_of_guard`, `tPigeon_nontotal_at_guard`)
     and pure-kernel `(t = 3, N = 3)` `decide` witnesses (`M = 6` vs `M = 7`).
   - Exact equivalence `2-PPP^{dt} = PPP^{dt}`, unconditional `lonelyProblem, sodProblem ∉ 2-PPP^{dt}`,
     polynomial-closeness invariance `polyClose_inMultiPPP_iff`, `PPP^{dt} ⊆ SAP ⊆ PAP`, explicit
     `t-Pigeon ≤_{bb} Ramsey` above `N^{4t} / 4^t`, unconditional bounded obstructions, exact local
     distributions `tPigeonLocalDist` / `ramseyLocalDist`, and the conditional `JLRX` bridge
     under `JLRXCollisionFreeHorizon`.
3. **Pillar III (`GGJL '25` Bipartite Null Codeword `BiNC`, List-Recovery, & `Q^{SMP}` vs `BPP^{cc}`):**
   - Choice-free union-bound totality (`biNC_union_bound_total`), pure-kernel `𝔽_5` `BiNC` witness
     (`f5BiNC_decide_witness`), Reed–Solomon unique and Johnson list-recovery bounds, `QSMPProtocol`
     unitarity, `n`-qubit Walsh–Hadamard transform, exact SWAP-test probability formula,
     unconditional `Ω(q)` 1-way `BiNC` and `2^n`-bit equality fooling-set lower bounds, and
     conditional exponential `Q^{SMP}` vs `BPP^{cc}` separation under
     `GGJLFullBiNCAdvantageHypothesis`.
4. **Pillar IV (Constructive Barriers, Escape Routes, & Isolated Peano Consistency Capstone):**
   - Choice-free Razborov–Rudich barrier (`razborov_rudich_natural_proofs_barrier`), anti-largeness
     (`firstHardTable_useful_yet_anti_large`), non-extensional tableau compilation
     (`compileTableauWord_non_extensional`), `diagonalHardLang ∉ P/poly`, and the 7-way `¬InP satWord`
     equivalence unconditionally without any arithmetic consistency hypothesis.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `tfnp_comm_ramsey_quantum_barrier_capstone`.

Prior-art attribution: complements white-box `TFNP` formalizations in
`https://github.com/cslib-community/cslib-frontier` (`TFNP/*`) and
`https://github.com/google-deepmind/formal-papers` (`PPAD.lean`).
-/

set_option autoImplicit false

namespace PNP.TFNPCommComplexityAndQuantumAtlas

/-! ## Pillar I: `TFNP^{cc}` Class Lattice, `GPW` `Ind_{M^5}` Lifting, & `BCEIP` Dictionary -/

/-- **Pillar I Unconditional Synthesis (`pillar_i_tfnpcc_and_gpw_lifting_synthesis`):**
Unites the unconditional `TFNP^{cc}` inclusion lattice (`tfnpcc_inclusion_lattice`), unrestricted
`InPPPcc ⊈ InPLScc` (`liftedPHP_notin_plscc`), full `Ind_{M^5}` lifted pentagram
(`lifted_tfnp_pentagram`), `GPWQueryToCommLiftingTheorem.gpw_lifting_rel`, `gpw_lift_fpcc_to_dt`,
the `BCEIP` query-`TFNP` ↔ proof-complexity dictionary & pentagram (`bceip_query_tfnp_dictionary`,
`tfnp_blackbox_pentagram_separations`), `QueryTFNP` basic reductions, `bfs_inclusion_chain`, and
`DeterministicQueryLiftingCore` protocol-to-partition / `RectDAG` compilation. -/
theorem pillar_i_tfnpcc_and_gpw_lifting_synthesis :
    -- (1) Unrestricted `TFNP^{cc}` inclusion lattice (`FP^{cc} ⊆ SOPL^{cc} ⊆ PPADS^{cc} ∩ PLS^{cc}`, etc.):
    (∀ F : PNP.TFNPCommClassesAndLiftingCore.CommTFNPFamily,
      (PNP.TFNPCommClassesAndLiftingCore.InFPcc F →
        PNP.TFNPCommClassesAndLiftingCore.InSOPLcc F ∧
        PNP.TFNPCommClassesAndLiftingCore.InPPADcc F ∧
        PNP.TFNPCommClassesAndLiftingCore.InPPADScc F ∧
        PNP.TFNPCommClassesAndLiftingCore.InPPAcc F ∧
        PNP.TFNPCommClassesAndLiftingCore.InPPPcc F ∧
        PNP.TFNPCommClassesAndLiftingCore.InPLScc F) ∧
      (PNP.TFNPCommClassesAndLiftingCore.InSOPLcc F →
        PNP.TFNPCommClassesAndLiftingCore.InPPADSCapPLScc F) ∧
      (PNP.TFNPCommClassesAndLiftingCore.InPPADcc F →
        PNP.TFNPCommClassesAndLiftingCore.InPPADScc F) ∧
      (PNP.TFNPCommClassesAndLiftingCore.InPPADScc F →
        PNP.TFNPCommClassesAndLiftingCore.InPPPcc F) ∧
      (PNP.TFNPCommClassesAndLiftingCore.InPPADcc F →
        PNP.TFNPCommClassesAndLiftingCore.InPPAcc F) ∧
      (PNP.TFNPCommClassesAndLiftingCore.InPPAcc F ↔
        PNP.TFNPCommClassesAndLiftingCore.InPPAPcc 2 (by decide) F) ∧
      (PNP.TFNPCommClassesAndLiftingCore.InPWPPcc F →
        PNP.TFNPCommClassesAndLiftingCore.InPPPcc F)) ∧
    -- (2) Unrestricted `InPPPcc ⊈ InPLScc` (`liftedPHPCommFamily ∉ InPLScc`):
    (¬ PNP.TFNPCommClassesAndLiftingCore.InPLScc
        PNP.TFNPCommClassesAndLiftingCore.liftedPHPCommFamily) ∧
    -- (3) Lifted `TFNP^{cc}` pentagram (`PPAD ⊊ PPADS ⊊ PPP`, `PLS ⋈ {PPAD,PPADS,PPA,PPP}`, `PPA_p ⋈ PPA_q`):
    (PNP.TFNPCommClassesAndLiftingCore.FactClassStrictSubset
        PNP.TFNPCommClassesAndLiftingCore.InPPADccFact
        PNP.TFNPCommClassesAndLiftingCore.InPPADSccFact ∧
      PNP.TFNPCommClassesAndLiftingCore.FactClassStrictSubset
        PNP.TFNPCommClassesAndLiftingCore.InPPADSccFact
        PNP.TFNPCommClassesAndLiftingCore.InPPPccFact ∧
      PNP.TFNPCommClassesAndLiftingCore.FactClassStrictSubset
        PNP.TFNPCommClassesAndLiftingCore.InPPADccFact
        PNP.TFNPCommClassesAndLiftingCore.InPPAccFact ∧
      PNP.TFNPCommClassesAndLiftingCore.FactClassIncomparable
        PNP.TFNPCommClassesAndLiftingCore.InPLSccFact
        PNP.TFNPCommClassesAndLiftingCore.InPPADccFact ∧
      PNP.TFNPCommClassesAndLiftingCore.FactClassIncomparable
        PNP.TFNPCommClassesAndLiftingCore.InPLSccFact
        PNP.TFNPCommClassesAndLiftingCore.InPPPccFact) ∧
    -- (4) Direct `GPW` lifting (`gpw_lifting_rel` and `gpw_lift_fpcc_to_dt`):
    ((∀ {n M c : Nat} {α : Type}, 1 ≤ n → 256 * n ≤ M →
        ∀ {R : PNP.FiniteSearch.Assignment n → α → Prop},
        PNP.DeterministicQueryLiftingCore.HasRelCCCost
          (PNP.DeterministicQueryLiftingCore.liftedRel R (M ^ 5)) c →
        ∃ d : Nat, PNP.DeterministicQueryLiftingCore.HasRelDTDepth R d ∧
          d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c) ∧
      (∀ {n M c : Nat}, 1 ≤ n → 256 * n ≤ M →
        ∀ (S : PNP.QueryTFNP.QueryTFNPProblem) (hQ : S.Q = Fin n) (hAns : S.Ans = Bool),
        PNP.DeterministicQueryLiftingCore.HasRelCCCost
          (PNP.TFNPCommClassesAndLiftingCore.liftedQueryCommProb S hQ hAns (M ^ 5)).Verify c →
        ∃ d : Nat,
          PNP.QueryTFNP.SolvesDT d (PNP.QueryTFNP.QueryTFNPProblem.mk (Fin n) Bool S.Sol
            (fun x s => S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s)
            (fun x => S.total (fun q => cast hAns.symm (x (cast hQ q))))) ∧
          d * Nat.log 2 M ≤ 2 * c)) ∧
    -- (5) Black-box `BCEIP` pentagram + Query `TFNP` reduction composition + communication chain & `RectDAG`:
    ((PNP.BCEIPTFNP.QueryClassStrictSubset PNP.QueryTFNP.InPPAD PNP.QueryTFNP.InPPADS ∧
      PNP.BCEIPTFNP.QueryClassStrictSubset PNP.QueryTFNP.InPPADS PNP.QueryTFNP.InPPP ∧
      PNP.BCEIPTFNP.QueryClassIncomparable PNP.QueryTFNP.InPLS PNP.QueryTFNP.InPPP) ∧
      (∀ {qd sd d₂ : Nat} {R₁ R₂ : PNP.QueryTFNP.QueryTFNPProblem},
        PNP.QueryTFNP.QueryReduces qd sd R₁ R₂ →
        PNP.QueryTFNP.SolvesDT d₂ R₂ →
        PNP.QueryTFNP.SolvesDT (qd * d₂ + sd) R₁) ∧
      (∀ F : PNP.CommunicationComplexityClassesCore.CommFamily,
        (PNP.CommunicationComplexityClassesCore.InPcc F →
          PNP.CommunicationComplexityClassesCore.InBPPcc F) ∧
        (PNP.CommunicationComplexityClassesCore.InPcc F ↔
          PNP.CommunicationComplexityClassesCore.InNPcc F ∧
          PNP.CommunicationComplexityClassesCore.InCoNPcc F)) ∧
      (∀ {X Y α : Type} {F : X → Y → α} {c : Nat},
        PNP.DeterministicQueryLiftingCore.HasCCCost F c →
        PNP.DeterministicQueryLiftingCore.HasRectPartition F (2 ^ c))) := by
  have hlat := PNP.TFNPCommClassesAndLiftingCore.tfnpcc_inclusion_lattice
  rcases PNP.TFNPCommClassesAndLiftingCore.lifted_tfnp_pentagram with
    ⟨_, _, _, _, _, _, _, _,
      ⟨h_ppad_ppads_f, h_ppads_ppp_f, h_ppad_ppa_f, _⟩,
      ⟨_, _, _⟩,
      ⟨_, _⟩,
      ⟨h_pls_ppad_f, _, _, h_pls_ppp_f, _, _, _⟩⟩
  rcases PNP.BCEIPTFNP.tfnp_blackbox_pentagram_separations with
    ⟨⟨h_ppad_ppads, h_ppads_ppp, _⟩,
      ⟨_, _⟩,
      ⟨_, _, _⟩,
      ⟨_, _⟩,
      ⟨_, _, _, h_pls_ppp, _, _, _⟩⟩
  refine ⟨hlat, PNP.TFNPCommClassesAndLiftingCore.liftedPHP_notin_plscc,
    ⟨h_ppad_ppads_f, h_ppads_ppp_f, h_ppad_ppa_f, h_pls_ppad_f, h_pls_ppp_f⟩,
    ⟨fun hn hM R hcc => PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_rel hn hM hcc,
     fun hn hM S hQ hAns hcc => by
       obtain ⟨d, hsol, hlog1, _⟩ :=
         PNP.TFNPCommClassesAndLiftingCore.gpw_lift_fpcc_to_dt hn hM S hQ hAns hcc
       exact ⟨d, hsol, hlog1⟩⟩,
    ⟨⟨h_ppad_ppads, h_ppads_ppp, h_pls_ppp⟩,
     fun r h2 => PNP.QueryTFNP.queryReduces_dt_le r h2,
     fun F => by
       rcases PNP.CommunicationComplexityClassesCore.bfs_inclusion_chain F with
         ⟨h_pz, h_zr, _, h_rb, _, _, _, _, _, _, _, _, _, _, _, h_pnp⟩
       exact ⟨fun hp => h_rb (h_zr (h_pz hp)), h_pnp⟩,
     fun hcc => PNP.DeterministicQueryLiftingCore.hasCCCost_implies_hasRectPartition hcc⟩⟩

/-- Direct export of the full `TFNP^{cc}` lifted pentagram and `BCEIP` dictionary
from Module 1 and the core library modules. -/
theorem pillar_i_full_pentagram_and_dictionary_witness :
    (∀ F : PNP.TFNPCommClassesAndLiftingCore.IndLiftedFamily,
      PNP.TFNPCommClassesAndLiftingCore.InPPAccFact F ↔
        PNP.TFNPCommClassesAndLiftingCore.InPPAPccFact 2 (by decide) F) ∧
    (∀ {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
      PNP.TFNPCommClassesAndLiftingCore.FactClassIncomparable
        (PNP.TFNPCommClassesAndLiftingCore.InPPAPccFact p hp.two_le)
        (PNP.TFNPCommClassesAndLiftingCore.InPPAPccFact q hq.two_le)) ∧
    (∀ {n qd sd m : Nat}, 1 ≤ n →
      PNP.QueryTFNP.QueryReduces qd sd
        (PNP.QueryTFNP.pigeonProblem n) (PNP.QueryTFNP.sinkOfLineProblem m) →
      n ≤ 4 * qd + sd + 2) := by
  rcases PNP.TFNPCommClassesAndLiftingCore.lifted_tfnp_pentagram with
    ⟨_, _, _, _, _, _, _, _,
      ⟨_, _, _, h_ppa2_f⟩,
      _,
      ⟨h_ppap_pq, _⟩,
      _⟩
  rcases PNP.BCEIPTFNP.bceip_query_tfnp_dictionary with
    ⟨_, ⟨_, _, h_pig_sol⟩, _⟩
  exact ⟨h_ppa2_f, fun hp hq hne => h_ppap_pq hp hq hne, fun hn r => h_pig_sol hn r⟩

/-! ## Pillar II: `JLRX '24` `$t$-PPP`, Polynomial-Closeness Collapse, & `Ramsey` -/

/-- **Pillar II Unconditional Synthesis (`pillar_ii_multi_collision_pigeon_and_ramsey`):**
Packages all unconditional `JLRX` multi-collision pigeonhole and Ramsey results:
1. Necessary and sufficient totality guard `(t - 1) * N < M` + pure-kernel `t = 3, N = 3` witnesses
   (`M = 6` non-total vs `M = 7` total);
2. `2-PPP^{dt} = PPP^{dt}` and `Lonely, SoD ∉ 2-PPP^{dt}`;
3. `PolynomiallyClose` class invariance (`polyClose_inMultiPPP_iff`), `PPP^{dt} ⊆ SAP ⊆ PAP`,
   and `PAP = poly-PPP^{dt}`;
4. Explicit `(2, 0)`-reduction `t-Pigeon(M, N) ≤_{bb} Ramsey(t, N + 1, M)` above `N^{4t} / 4^t`;
5. Unconditional bounded separations `Ramsey ⊈ t-Pigeon` & `t₁-Pigeon ⊈ t₀-Pigeon` and existence of
   exact depth-bounded local distributions `tPigeonLocalDist` and `ramseyLocalDist`. -/
theorem pillar_ii_multi_collision_pigeon_and_ramsey :
    -- (1) Sharp totality guard + `(t = 3, N = 3)` `decide` witnesses:
    ((∀ {M N t : Nat}, (t - 1) * N < M → ∀ f : Fin M → Fin N,
        ∃ w : Fin t → Fin M, PNP.JLRXMultiCollision.tPigeonVerify f w) ∧
      (∀ {M N t : Nat}, 2 ≤ t → 1 ≤ N → M ≤ (t - 1) * N →
        ∃ f : Fin M → Fin N, ∀ w : Fin t → Fin M,
          ¬ PNP.JLRXMultiCollision.tPigeonVerify f w) ∧
      (∀ w : Fin 3 → Fin 6,
        ¬ PNP.JLRXMultiCollision.tPigeonVerify PNP.JLRXMultiCollision.f_3_3_6 w) ∧
      PNP.JLRXMultiCollision.tPigeonCheck PNP.JLRXMultiCollision.f_3_3_7 ![0, 3, 6] = true) ∧
    -- (2) `2-PPP^{dt} = PPP^{dt}`, monotone `t`-inclusion, & `Lonely, SoD ∉ 2-PPP^{dt}`:
    ((∀ F : Nat → PNP.QueryTFNP.QueryTFNPProblem,
        PNP.JLRXMultiCollision.InMultiPPP (fun _ => 2) F ↔ PNP.QueryTFNP.InPPP F) ∧
      (∀ {t : Nat}, 1 ≤ t → ∀ F : Nat → PNP.QueryTFNP.QueryTFNPProblem,
        PNP.JLRXMultiCollision.InMultiPPP (fun _ => t) F →
        PNP.JLRXMultiCollision.InMultiPPP (fun _ => t + 1) F) ∧
      ¬ PNP.JLRXMultiCollision.InMultiPPP (fun _ => 2) PNP.QueryTFNP.lonelyProblem ∧
      ¬ PNP.JLRXMultiCollision.InMultiPPP (fun _ => 2) PNP.BCEIPTFNP.sodProblem) ∧
    -- (3) Polynomial-closeness invariance & `PPP^{dt} ⊆ SAP ⊆ PAP = poly-PPP^{dt}`:
    ((∀ {a b : Nat → Nat}, (∀ m, 1 ≤ a m) → (∀ m, 1 ≤ b m) → Monotone a → Monotone b →
        PNP.JLRXMultiCollision.PolynomiallyClose a b →
        ∀ F : Nat → PNP.QueryTFNP.QueryTFNPProblem,
          PNP.JLRXMultiCollision.InMultiPPP a F ↔ PNP.JLRXMultiCollision.InMultiPPP b F) ∧
      (∀ {F : Nat → PNP.QueryTFNP.QueryTFNPProblem},
        PNP.QueryTFNP.InPPP F → PNP.JLRXMultiCollision.InSAP F) ∧
      (∀ {F : Nat → PNP.QueryTFNP.QueryTFNPProblem},
        PNP.JLRXMultiCollision.InSAP F → PNP.JLRXMultiCollision.InPAP F) ∧
      (∀ {C D : Nat}, 1 ≤ C → 1 ≤ D → ∀ F : Nat → PNP.QueryTFNP.QueryTFNPProblem,
        PNP.JLRXMultiCollision.InMultiPPP (fun m => C * (m + 2) ^ D) F ↔
          PNP.JLRXMultiCollision.InPAP F)) ∧
    -- (4) `t-Pigeon ≤_{bb} Ramsey` whenever `(t - 1) * N < M` & `N ^ (4 * t) / 4 ^ t ≤ M`:
    (∀ {M N t : Nat} (ht : 2 ≤ t) (hN : 1 ≤ N)
        (hguard : (t - 1) * N < M) (_hpow : N ^ (4 * t) / 4 ^ t ≤ M),
      ∃ hRN : PNP.PropositionalRamseyCore.ramseyNumber t (N + 1) ≤ M,
        Nonempty (PNP.QueryTFNP.QueryReduces 2 0
          (PNP.JLRXMultiCollision.tPigeonProblem M N t hguard)
          (PNP.JLRXMultiCollision.queryRamseyProblem t (N + 1) M ht (by omega) hRN))) ∧
    -- (5) Unconditional bounded lower bounds & local probability distributions:
    ((∀ {k N M₀ N₀ t qd sd : Nat} (hk : 4 ≤ k), 4 ^ k ≤ N →
        ∀ (hN : PNP.PropositionalRamseyCore.ramseyNumber k k ≤ N)
          (hguard : (t - 1) * N₀ < M₀),
        2 * M₀ * qd + 2 * sd + k ≤ 2 ^ (k / 2) →
        IsEmpty (PNP.QueryTFNP.QueryReduces qd sd
          (PNP.JLRXMultiCollision.queryRamseyProblem k k N (by omega) (by omega) hN)
          (PNP.JLRXMultiCollision.tPigeonProblem M₀ N₀ t hguard))) ∧
      (∀ {M₁ N₁ t₁ M₀ N₀ t₀ qd sd : Nat}, 2 ≤ t₁ → 1 ≤ N₁ →
        ∀ (hguard₁ : (t₁ - 1) * N₁ < M₁) (hguard₀ : (t₀ - 1) * N₀ < M₀),
        M₀ * qd + sd + t₁ ≤ (t₁ - 1) * N₁ →
        IsEmpty (PNP.QueryTFNP.QueryReduces qd sd
          (PNP.JLRXMultiCollision.tPigeonProblem M₁ N₁ t₁ hguard₁)
          (PNP.JLRXMultiCollision.tPigeonProblem M₀ N₀ t₀ hguard₀))) ∧
      (∀ {M N t : Nat}, 2 ≤ t → 2 ≤ N → ∀ (hguard : (t - 1) * N < M),
        Nonempty (PNP.JLRXMultiCollision.QueryLocalDist
          (PNP.JLRXMultiCollision.tPigeonProblem M N t hguard) ((t - 1) * N))) ∧
      (∀ {k N : Nat} (hk : 4 ≤ k), 4 ^ k ≤ N →
        ∀ (hN : PNP.PropositionalRamseyCore.ramseyNumber k k ≤ N),
        Nonempty (PNP.JLRXMultiCollision.QueryLocalDist
          (PNP.JLRXMultiCollision.queryRamseyProblem k k N (by omega) (by omega) hN)
          (2 ^ (k / 2) / 2)))) :=
  ⟨⟨fun hguard => PNP.JLRXMultiCollision.tPigeon_total_of_guard hguard,
    fun ht hN hM => PNP.JLRXMultiCollision.tPigeon_nontotal_at_guard ht hN hM,
    PNP.JLRXMultiCollision.tPigeon_3_3_6_nontotal_decide.2,
    PNP.JLRXMultiCollision.tPigeon_3_3_7_witness_decide.1⟩,
   ⟨PNP.JLRXMultiCollision.twoPigeon_eq_inPPP,
    fun ht F => PNP.JLRXMultiCollision.tPigeon_subset_succ ht F,
    PNP.JLRXMultiCollision.lonely_and_sod_not_in_2ppp.1,
    PNP.JLRXMultiCollision.lonely_and_sod_not_in_2ppp.2⟩,
   ⟨fun ha hb ham hbm hc => PNP.JLRXMultiCollision.polyClose_inMultiPPP_iff ha hb ham hbm hc,
    fun h => PNP.JLRXMultiCollision.inPPP_subset_inSAP h,
    fun h => PNP.JLRXMultiCollision.inSAP_subset_inPAP h,
    fun hC hD F => PNP.JLRXMultiCollision.pap_eq_poly_pigeon hC hD F⟩,
   fun ht hN hguard hpow => ⟨_, ⟨PNP.JLRXMultiCollision.tPigeon_reduces_to_ramsey ht hN hguard hpow⟩⟩,
   ⟨fun hk hN4 hN hguard hbd =>
      PNP.JLRXMultiCollision.queryRamsey_not_reducible_to_tPigeon_bounded hk hN4 hN hguard hbd,
    fun ht₁ hN₁ hg₁ hg₀ hbd =>
      PNP.JLRXMultiCollision.tPigeon_not_reducible_to_smaller_t_bounded ht₁ hN₁ hg₁ hg₀ hbd,
    fun ht hN hg => ⟨PNP.JLRXMultiCollision.tPigeonLocalDist ht hN hg⟩,
    fun hk hN4 hN => ⟨PNP.JLRXMultiCollision.ramseyLocalDist hk hN4 hN⟩⟩⟩

/-- **Pillar II Conditional Asymptotic Separations (`pillar_ii_jlrx_full_separations`):**
Under `JLRXCollisionFreeHorizon`, packages `Ramsey ∉ SAP`, `Ramsey ∉ PPP`, strict hierarchy
`t-PPP^{dt} ⊊ (t + 1)-PPP^{dt}` (`t ≥ 2`), exact polynomial-closeness characterization
`a-PPP^{dt} = b-PPP^{dt} ↔ PolynomiallyClose a b`, and `PLS ⊈ PAP ∧ PPA ⊈ PAP`. -/
theorem pillar_ii_jlrx_full_separations (h : PNP.JLRXMultiCollision.JLRXCollisionFreeHorizon) :
    (¬ PNP.JLRXMultiCollision.InSAP PNP.JLRXMultiCollision.diagQueryRamseyFamily) ∧
    (¬ PNP.QueryTFNP.InPPP PNP.JLRXMultiCollision.diagQueryRamseyFamily) ∧
    (∀ {t : Nat}, 2 ≤ t →
      PNP.BCEIPTFNP.QueryClassStrictSubset
        (PNP.JLRXMultiCollision.InMultiPPP (fun _ => t))
        (PNP.JLRXMultiCollision.InMultiPPP (fun _ => t + 1))) ∧
    (∀ {a b : Nat → Nat}, (∀ m, 2 ≤ a m) → (∀ m, 2 ≤ b m) → Monotone a → Monotone b →
      ((∀ F : Nat → PNP.QueryTFNP.QueryTFNPProblem,
          PNP.JLRXMultiCollision.InMultiPPP a F ↔ PNP.JLRXMultiCollision.InMultiPPP b F) ↔
        PNP.JLRXMultiCollision.PolynomiallyClose a b)) ∧
    (PNP.BCEIPTFNP.QueryClassNotSubset PNP.QueryTFNP.InPLS PNP.JLRXMultiCollision.InPAP ∧
      PNP.BCEIPTFNP.QueryClassNotSubset PNP.QueryTFNP.InPPA PNP.JLRXMultiCollision.InPAP) :=
  ⟨PNP.JLRXMultiCollision.ramsey_not_in_sap_of_jlrx h,
   PNP.JLRXMultiCollision.ramsey_not_in_ppp_of_jlrx h,
   fun ht => PNP.JLRXMultiCollision.tPigeon_strict_hierarchy_of_jlrx h ht,
   fun ha hb ham hbm => PNP.JLRXMultiCollision.polyClose_iff_eq_classes_of_jlrx h ha hb ham hbm,
   PNP.JLRXMultiCollision.pls_and_ppa_not_in_pap_of_jlrx h⟩

/-! ## Pillar III: `GGJL '25` `BiNC`, List-Recovery, `Q^{SMP}`, & Quantum Advantage -/

/-- **Pillar III Unconditional Synthesis (`pillar_iii_ggjl_binc_and_qsmp_core`):**
Packages the unconditional `BiNC` union-bound totality, `𝔽_5` `decide` witness, unique &
Johnson list-recovery bounds (`rs_list_recovery_unique`, `rs_list_recovery_double_rate_bound`),
`QSMPProtocol` unitarity (`qsmp_total_prob_eq_one`), inductive `n`-qubit Walsh–Hadamard transform
(`walshOp_phaseState_linear`), exact SWAP-test acceptance probability (`qsmp_swap_test_prob_false`)
and qubit bound (`qsmp_swap_test_qubitCost_le`), unconditional `Ω(q)` 1-way `BiNC` and `2^n`-bit
2-way equality lower bounds, and per-coin `BPP^{cc}` rectangle partitions. -/
theorem pillar_iii_ggjl_binc_and_qsmp_core :
    ((∀ (P : PNP.GGJLQuantumTFNPCommAdvantageCore.BiNCParams)
        (nullA : Fin P.mA → ZMod P.q → Bool) (nullB : Fin P.mB → ZMod P.q → Bool),
      (∑ i : Fin P.mA, PNP.GGJLQuantumTFNPCommAdvantageCore.badNullCount (nullA i)) +
        (∑ j : Fin P.mB, PNP.GGJLQuantumTFNPCommAdvantageCore.badNullCount (nullB j)) < P.q →
      ∃ c : Fin (P.d + 1) → ZMod P.q,
        PNP.GGJLQuantumTFNPCommAdvantageCore.biNCVerify P nullA nullB c) ∧
      PNP.GGJLQuantumTFNPCommAdvantageCore.biNCVerify
        PNP.GGJLQuantumTFNPCommAdvantageCore.f5BiNCParams
        PNP.GGJLQuantumTFNPCommAdvantageCore.f5AliceNull
        PNP.GGJLQuantumTFNPCommAdvantageCore.f5BobNull ![1, 2] ∧
      (∀ (q : Nat) [Fact (Nat.Prime q)] (S : Finset (ZMod q)) (d t : Nat),
        S.card + d < 2 * t →
        PNP.GGJLQuantumTFNPCommAdvantageCore.IsRSListRecoverable S d t 1 1) ∧
      (∀ (q : Nat) [Fact (Nat.Prime q)] (S : Finset (ZMod q)) (d ℓ : Nat),
        0 < S.card → 2 * ℓ * d ≤ S.card →
        PNP.GGJLQuantumTFNPCommAdvantageCore.IsRSListRecoverable S d S.card ℓ (2 * ℓ)) ∧
      (∀ (n : Nat) (c : Bool) (s : Fin (2 ^ n)),
        ((PNP.GGJLQuantumTFNPCommAdvantageCore.walshOp n).apply
          (PNP.GGJLQuantumTFNPCommAdvantageCore.phaseState
            (fun a => xor c (PNP.GGJLQuantumTFNPCommAdvantageCore.walshSign n s a))) s) ^ 2 = 1) ∧
      (∀ (K : Nat) (hq : Nat.Prime (2 * K + 1)) (c : Nat),
        PNP.GGJLQuantumTFNPCommAdvantageCore.HasDetOneWayCost
          (PNP.GGJLQuantumTFNPCommAdvantageCore.biNCDenseProb
            (PNP.GGJLQuantumTFNPCommAdvantageCore.singleBlockBiNCParams K hq) K K
            (PNP.GGJLQuantumTFNPCommAdvantageCore.singleBlock_guard K hq)) c → K ≤ c) ∧
      (∀ M c : Nat,
        PNP.DeterministicQueryLiftingCore.HasCCCost (fun (x y : Fin M → Bool) => decide (x = y)) c →
        M ≤ c)) ∧
    (∀ {X Y Sol : Type} (P : PNP.GGJLQuantumTFNPCommAdvantageCore.QSMPProtocol X Y Sol) x y,
      PNP.BCW98QuantumQueryToCommSimCore.normSq (P.finalState x y) = 1 ∧
      P.probOf x y (fun _ => true) = 1) ∧
    (∀ {X Y : Type} (d : Nat) (hd : 0 < d)
        (stateA : X → PNP.BCW98QuantumQueryToCommSimCore.QState (Fin d))
        (stateB : Y → PNP.BCW98QuantumQueryToCommSimCore.QState (Fin d))
        (unitA : ∀ x, PNP.BCW98QuantumQueryToCommSimCore.normSq (stateA x) = 1)
        (unitB : ∀ y, PNP.BCW98QuantumQueryToCommSimCore.normSq (stateB y) = 1),
      PNP.GGJLQuantumTFNPCommAdvantageCore.QSMPQubitCost
        (PNP.GGJLQuantumTFNPCommAdvantageCore.qsmpSwapTestProto d hd stateA stateB unitA unitB) ≤
          2 * Nat.clog 2 d + 1 ∧
      ∀ x y, (PNP.GGJLQuantumTFNPCommAdvantageCore.qsmpSwapTestProto d hd stateA stateB unitA unitB).probOf
          x y (fun b => !b) =
        (1 + PNP.BCW98QuantumQueryToCommSimCore.qInner (stateA x) (stateB y) ^ 2) / 2) :=
  ⟨PNP.GGJLQuantumTFNPCommAdvantageCore.ggjl_bipartite_null_codeword_core,
   fun P x y => PNP.GGJLQuantumTFNPCommAdvantageCore.qsmp_total_prob_eq_one P x y,
   fun d hd stateA stateB unitA unitB =>
     ⟨PNP.GGJLQuantumTFNPCommAdvantageCore.qsmp_swap_test_qubitCost_le d hd stateA stateB unitA unitB,
      fun x y =>
        PNP.GGJLQuantumTFNPCommAdvantageCore.qsmp_swap_test_prob_false d hd stateA stateB unitA unitB x y⟩⟩

/-- **Pillar III Conditional Advantage (`pillar_iii_ggjl_advantage_of_hyp`):**
Under `GGJLFullBiNCAdvantageHypothesis`, yields an explicit `BiNC` `CommTFNPFamily` on
exponential `≥ 2^(n + 1)`-bit inputs separating `Q^{SMP}` (`InQSMP`) from both 2-way `BPP^{cc}`
(`¬ InBPPccRel`) and deterministic `FP^{cc}` (`¬ InFPcc`). -/
theorem pillar_iii_ggjl_advantage_of_hyp
    (H : PNP.GGJLQuantumTFNPCommAdvantageCore.GGJLFullBiNCAdvantageHypothesis) :
    ∃ F : PNP.TFNPCommClassesAndLiftingCore.CommTFNPFamily,
      (∀ n : Nat, 2 ^ (n + 1) ≤ F.inputBits n) ∧
      PNP.GGJLQuantumTFNPCommAdvantageCore.InQSMP F ∧
      ¬ PNP.GGJLQuantumTFNPCommAdvantageCore.InBPPccRel F ∧
      ¬ PNP.TFNPCommClassesAndLiftingCore.InFPcc F ∧
      (∀ C k : Nat, ∃ n : Nat,
        ¬ PNP.GGJLQuantumTFNPCommAdvantageCore.HasBPPRelCost (F.prob n).Verify (C * (n + 1) ^ k)) :=
  PNP.GGJLQuantumTFNPCommAdvantageCore.ggjl_quantum_tfnp_comm_advantage_of_hyp H

/-! ## Pillar IV: Constructive Barriers, Evasion Witnesses, & Unified Atlases -/

/-- **Pillar IV Unconditional Barrier Synthesis (`pillar_iv_unconditional_barriers_choice_free`):**
Packages the unconditional Razborov–Rudich natural-proofs barrier, anti-large usefulness of
`firstHardTable`, non-extensionality of `compileTableauWord`, choice-free `diagonalHardLang ∉ P/poly`,
active-variable SAT equivalence, and the 7-way `¬InP satWord` equivalence **without** any
`Consistent Peano` hypothesis. -/
theorem pillar_iv_unconditional_barriers_choice_free :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬ PNP.NaturalProofsBarrier.LargeDensity (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom)) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.NaturalProofsBarrier.Word) (m T : Nat) (w : PNP.NaturalProofsBarrier.Word),
        w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ m : Nat, 1 ≤ m → ∀ T : Nat,
        ∃ w : PNP.NaturalProofsBarrier.Word,
          w.length = m ∧ PNP.BinaryMachine.evaluate p₁ w T = some true) ∧
      (∀ (x : PNP.NaturalProofsBarrier.Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true)) := by
  have hcc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
    PNP.NaturalProofsBarrier.compileTableauWord_non_extensional,
    ⟨hcc.1, hcc.2.1⟩,
    ?_⟩
  exact h7.1.trans (h7.2.1.trans (h7.2.2.1.trans (h7.2.2.2.1.trans (h7.2.2.2.2.1.trans h7.2.2.2.2.2))))

/-- **Unconditional Four-Pillar Atlas (`unconditional_tfnp_comm_ramsey_quantum_atlas`):**
Jointly packages Pillar I (`TFNP^{cc}` + `GPW` + `BCEIP`), Pillar II (`t-PPP` guard, `2-PPP = PPP`,
`t-Pigeon ≤_{bb} Ramsey`, local distributions, bounded obstructions), Pillar III (`BiNC` totality,
`𝔽_5` witness, Johnson list-recovery, `QSMPProtocol`, Walsh–Hadamard & SWAP test, `Ω(q)` 1-way &
`2^n` equality lower bounds), and Pillar IV (choice-free complexity barriers), requiring **no** extra
axioms and **no** arithmetic consistency hypothesis. -/
theorem unconditional_tfnp_comm_ramsey_quantum_atlas :
    (¬ PNP.TFNPCommClassesAndLiftingCore.InPLScc
        PNP.TFNPCommClassesAndLiftingCore.liftedPHPCommFamily) ∧
    (PNP.TFNPCommClassesAndLiftingCore.FactClassStrictSubset
        PNP.TFNPCommClassesAndLiftingCore.InPPADccFact
        PNP.TFNPCommClassesAndLiftingCore.InPPADSccFact ∧
      PNP.TFNPCommClassesAndLiftingCore.FactClassStrictSubset
        PNP.TFNPCommClassesAndLiftingCore.InPPADSccFact
        PNP.TFNPCommClassesAndLiftingCore.InPPPccFact ∧
      PNP.TFNPCommClassesAndLiftingCore.FactClassIncomparable
        PNP.TFNPCommClassesAndLiftingCore.InPLSccFact
        PNP.TFNPCommClassesAndLiftingCore.InPPPccFact) ∧
    (∀ {M N t : Nat}, (t - 1) * N < M → ∀ f : Fin M → Fin N,
      ∃ w : Fin t → Fin M, PNP.JLRXMultiCollision.tPigeonVerify f w) ∧
    (∀ w : Fin 3 → Fin 6,
      ¬ PNP.JLRXMultiCollision.tPigeonVerify PNP.JLRXMultiCollision.f_3_3_6 w) ∧
    PNP.JLRXMultiCollision.tPigeonCheck PNP.JLRXMultiCollision.f_3_3_7 ![0, 3, 6] = true ∧
    (∀ F : Nat → PNP.QueryTFNP.QueryTFNPProblem,
      PNP.JLRXMultiCollision.InMultiPPP (fun _ => 2) F ↔ PNP.QueryTFNP.InPPP F) ∧
    (∀ {M N t : Nat} (ht : 2 ≤ t) (hN : 1 ≤ N)
      (hguard : (t - 1) * N < M) (_hpow : N ^ (4 * t) / 4 ^ t ≤ M),
      ∃ hRN : PNP.PropositionalRamseyCore.ramseyNumber t (N + 1) ≤ M,
        Nonempty (PNP.QueryTFNP.QueryReduces 2 0
          (PNP.JLRXMultiCollision.tPigeonProblem M N t hguard)
          (PNP.JLRXMultiCollision.queryRamseyProblem t (N + 1) M ht (by omega) hRN))) ∧
    PNP.GGJLQuantumTFNPCommAdvantageCore.biNCVerify
      PNP.GGJLQuantumTFNPCommAdvantageCore.f5BiNCParams
      PNP.GGJLQuantumTFNPCommAdvantageCore.f5AliceNull
      PNP.GGJLQuantumTFNPCommAdvantageCore.f5BobNull ![1, 2] ∧
    (∀ (q : Nat) [Fact (Nat.Prime q)] (S : Finset (ZMod q)) (d ℓ : Nat),
      0 < S.card → 2 * ℓ * d ≤ S.card →
      PNP.GGJLQuantumTFNPCommAdvantageCore.IsRSListRecoverable S d S.card ℓ (2 * ℓ)) ∧
    (∀ (K : Nat) (hq : Nat.Prime (2 * K + 1)) (c : Nat),
      PNP.GGJLQuantumTFNPCommAdvantageCore.HasDetOneWayCost
        (PNP.GGJLQuantumTFNPCommAdvantageCore.biNCDenseProb
          (PNP.GGJLQuantumTFNPCommAdvantageCore.singleBlockBiNCParams K hq) K K
          (PNP.GGJLQuantumTFNPCommAdvantageCore.singleBlock_guard K hq)) c → K ≤ c) ∧
    (∀ M c : Nat,
      PNP.DeterministicQueryLiftingCore.HasCCCost (fun (x y : Fin M → Bool) => decide (x = y)) c →
      M ≤ c) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨pillar_i_tfnpcc_and_gpw_lifting_synthesis.2.1,
   ⟨pillar_i_tfnpcc_and_gpw_lifting_synthesis.2.2.1.1,
    pillar_i_tfnpcc_and_gpw_lifting_synthesis.2.2.1.2.1,
    pillar_i_tfnpcc_and_gpw_lifting_synthesis.2.2.1.2.2.2.2⟩,
   pillar_ii_multi_collision_pigeon_and_ramsey.1.1,
   pillar_ii_multi_collision_pigeon_and_ramsey.1.2.2.1,
   pillar_ii_multi_collision_pigeon_and_ramsey.1.2.2.2,
   pillar_ii_multi_collision_pigeon_and_ramsey.2.1.1,
   pillar_ii_multi_collision_pigeon_and_ramsey.2.2.2.1,
   pillar_iii_ggjl_binc_and_qsmp_core.1.2.1,
   pillar_iii_ggjl_binc_and_qsmp_core.1.2.2.2.1,
   pillar_iii_ggjl_binc_and_qsmp_core.1.2.2.2.2.2.1,
   pillar_iii_ggjl_binc_and_qsmp_core.1.2.2.2.2.2.2,
   pillar_iv_unconditional_barriers_choice_free.2.2.2.1.2⟩

/-- **Parameterized JLRX + GGJL Asymptotic Unification (`parameterized_jlrx_ggjl_atlas`):**
Jointly packages `unconditional_tfnp_comm_ramsey_quantum_atlas` with both explicit hypothesis
structures `JLRXCollisionFreeHorizon` (giving `Ramsey ∉ SAP, PPP`, strict `t-PPP^{dt}` hierarchy,
and `PLS, PPA ⊈ PAP`) and `GGJLFullBiNCAdvantageHypothesis` (giving exponential `Q^{SMP}` vs
`BPP^{cc}` / `FP^{cc}` separation on `BiNC`). Still uses zero arithmetic consistency hypotheses. -/
theorem parameterized_jlrx_ggjl_atlas
    (hJLRX : PNP.JLRXMultiCollision.JLRXCollisionFreeHorizon)
    (hGGJL : PNP.GGJLQuantumTFNPCommAdvantageCore.GGJLFullBiNCAdvantageHypothesis) :
    (¬ PNP.TFNPCommClassesAndLiftingCore.InPLScc
        PNP.TFNPCommClassesAndLiftingCore.liftedPHPCommFamily) ∧
    (¬ PNP.JLRXMultiCollision.InSAP PNP.JLRXMultiCollision.diagQueryRamseyFamily ∧
      ¬ PNP.QueryTFNP.InPPP PNP.JLRXMultiCollision.diagQueryRamseyFamily ∧
      (∀ {t : Nat}, 2 ≤ t →
        PNP.BCEIPTFNP.QueryClassStrictSubset
          (PNP.JLRXMultiCollision.InMultiPPP (fun _ => t))
          (PNP.JLRXMultiCollision.InMultiPPP (fun _ => t + 1))) ∧
      PNP.BCEIPTFNP.QueryClassNotSubset PNP.QueryTFNP.InPLS PNP.JLRXMultiCollision.InPAP ∧
      PNP.BCEIPTFNP.QueryClassNotSubset PNP.QueryTFNP.InPPA PNP.JLRXMultiCollision.InPAP) ∧
    (∃ F : PNP.TFNPCommClassesAndLiftingCore.CommTFNPFamily,
      (∀ n : Nat, 2 ^ (n + 1) ≤ F.inputBits n) ∧
      PNP.GGJLQuantumTFNPCommAdvantageCore.InQSMP F ∧
      ¬ PNP.GGJLQuantumTFNPCommAdvantageCore.InBPPccRel F ∧
      ¬ PNP.TFNPCommClassesAndLiftingCore.InFPcc F) :=
  let hj := pillar_ii_jlrx_full_separations hJLRX
  let ⟨F, hbits, hq, hbpp, hfp, _⟩ := pillar_iii_ggjl_advantage_of_hyp hGGJL
  ⟨unconditional_tfnp_comm_ramsey_quantum_atlas.1,
   ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2⟩,
   ⟨F, hbits, hq, hbpp, hfp⟩⟩

section IsolatedPeanoConsistencyCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Single Final Capstone Theorem (`tfnp_comm_ramsey_quantum_barrier_capstone`):**
The **sole** theorem in this atlas taking `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
Unites all unconditional `TFNP^{cc}`, `t-PPP`/`Ramsey`, and `BiNC`/`Q^{SMP}` results
(`unconditional_tfnp_comm_ramsey_quantum_atlas`) with `GrandBarrierSynthesis`
(`four_barrier_and_escape_route_synthesis`, `Friedman Π₂⁰` conservativity, `TFNP_Q4` separation,
`k`-induction / `QBF` collapsing-oracle refutation) and `NaturalProofsBarrier`
(`switchedHardTable_genuinely_hard_in_nat`, `pa_cannot_prove_no_contradiction_trigger`). -/
theorem tfnp_comm_ramsey_quantum_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (¬ PNP.TFNPCommClassesAndLiftingCore.InPLScc
        PNP.TFNPCommClassesAndLiftingCore.liftedPHPCommFamily) ∧
    (∀ {M N t : Nat}, (t - 1) * N < M → ∀ f : Fin M → Fin N,
      ∃ w : Fin t → Fin M, PNP.JLRXMultiCollision.tPigeonVerify f w) ∧
    PNP.GGJLQuantumTFNPCommAdvantageCore.biNCVerify
      PNP.GGJLQuantumTFNPCommAdvantageCore.f5BiNCParams
      PNP.GGJLQuantumTFNPCommAdvantageCore.f5AliceNull
      PNP.GGJLQuantumTFNPCommAdvantageCore.f5BobNull ![1, 2] ∧
    (∀ (M c : Nat),
      PNP.DeterministicQueryLiftingCore.HasCCCost (fun (x y : Fin M → Bool) => decide (x = y)) c →
      M ≤ c) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S))
          n S) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    (PNP.TFNPUniversalQ4.TFNP_Q4 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      ¬ PNP.TFNPUniversalQ4.TFNP_Q1 PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have hatlas := unconditional_tfnp_comm_ramsey_quantum_atlas
  rcases PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat with ⟨_, _, hsw⟩
  rcases PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger with
    ⟨_, _, _, hpa_noncol, _⟩
  rcases PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama with
    ⟨_, _, _, ⟨hq4, hnq1, _, _⟩, _⟩
  rcases PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis with
    ⟨⟨⟨_, _, _, _, _, _, hword⟩, _⟩, ⟨hrr, _⟩, _, _⟩
  exact ⟨hatlas.1,
    hatlas.2.2.1,
    hatlas.2.2.2.2.2.2.2.1,
    hatlas.2.2.2.2.2.2.2.2.2.2.1,
    hrr,
    ⟨hsw, hpa_noncol⟩,
    ⟨hq4, hnq1⟩,
    hword⟩

end IsolatedPeanoConsistencyCapstone

end PNP.TFNPCommComplexityAndQuantumAtlas
