/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RealCommunicationAndDAGProtocolCore
import PNP.DRNVRealCommRoundLifting
import PNP.CuttingPlanesTimeSpaceTradeoffs
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.AlgebraicProofSpaceTradeoffAtlas

/-!
# Grand Real-Communication Lifting, Monotone Real-Circuit Depth & Proof-Space Trade-Off Atlas

This capstone module unifies the complete de Rezende–Nordström–Vinyals (*FOCS 2016*, pp. 295–304;
expanded ECCC TR21-006) real-communication lifting and Cutting Planes size–space trade-off stack
together with the Göös–Pitassi–Watson deterministic lifting atlas
(`DeterministicLiftingAndPartitionAtlas`), the semi-algebraic vs. algebraic blackboard proof-space
atlas (`AlgebraicVsSemiAlgebraicSpaceAtlas`), and the algebraic proof-space trade-off atlas
(`AlgebraicProofSpaceTradeoffAtlas`):

1. **Pillar 1 (`real_comm_and_dag_protocol_foundations_pillar`):**
   Real communication protocols (`RealCommProto`), `r`-round `s`-parallel real protocols
   (`RoundRealProto`), DAG-like real protocols (`DAGRealProto`), Cutting Planes blackboard
   compilations (`cpSpace_to_realComm_game`, `cpSpace_to_dagRealProto`), deterministic embedding
   (`detComm_le_realComm`), and strict `O(1)` vs. `Ω(n)` separation via `EQ_n`
   (`realComm_strictly_stronger_than_detComm`).
2. **Pillar 2 (`drnv_real_communication_lifting_pillar`):**
   Triangular / rectangle-monotone real-comparison chain decomposition
   (`realComparison_chain_decomp`), structured subrectangle partition bounds
   (`realCommProto_rectPartition_bound`), lossless median splitting (`realSplitHalfRat_spec`),
   unconditional query-to-real-communication lifting (`realComm_query_to_comm_lifting`,
   `drnv_realComm_lifting_lb`, `drnv_realComm_lifting_fn`), and `Ω(h · log h)` lifted pyramid
   pebbling hardness (`pebIndCNF_realCommProto_depth_lb`, `pebIndCNF_roundRealProto_lb`).
3. **Pillar 3 (`monotone_real_circuit_depth_and_formula_pillar`):**
   Monotone real-circuit and real-formula Karchmer–Wigderson compilations
   (`monotoneRealCircuit_to_realComm_kw`, `monotoneRealFormula_to_realComm_kw`), general monotone
   real-circuit depth lifting (`drnv_monotone_real_depth_lifting`), and explicit `Ω(h · log h)`
   monotone real-circuit depth and `2 ^ Ω(h · log h)` monotone real-formula leaf-size lower bounds
   (`drnv_monotone_real_depth_lb`, `drnv_monotone_real_formula_size_lb`).
4. **Pillar 4 (`cutting_planes_simultaneous_size_space_tradeoff_pillar`):**
   General `pebDAGIndCNF G m` query-to-CP-space-time lifting (`pebDAGIndCNF_cpSpace_dt_lb`),
   simultaneous Cutting Planes size–space trade-offs on `pebIndCNF h ((256 * tri h)^5)` alongside
   both polynomial-size and `≤ 5` line-space upper bounds (`drnv_cp_size_space_tradeoff`,
   `drnv_cp_superpoly_tradeoff`), and cross-system `CP` vs. `Res` vs. `PCR_F` / `NS_F` contrast
   (`cp_vs_res_and_pcr_space_tradeoff_contrast`).
5. **Master Capstone (`real_communication_lifting_space_grand_atlas`):**
   Unites Pillars 1–4 with `gpw_deterministic_lifting_grand_atlas`,
   `blackboard_proof_space_grand_atlas`, and `algebraic_proof_space_tradeoff_grand_atlas`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RealCommunicationLiftingSpaceAtlas

open PNP
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Clause CNF)
open PNP.BussFregePHP (cnfSize)
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.BoundedDepthFregeAndInterpolation (CPProof)
open PNP.BlackboardProofSpaceCore (CPSpaceProof cpLineSpace cpSpace_sound)
open PNP.PudlakRealMonotoneCore (MonotoneRealCircuit)
open PNP.TreeCPCommunicationCore (RealProtocol)
open PNP.TreeCPDensityCore (tri XDom YDom pebIndCNF)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtSolvesRel HasDTDepth HasRelDTDepth
  DetCommProtocol HasCCCost liftedFn liftedRel)
open PNP.RealCommunicationAndDAGProtocolCore
open PNP.DRNVRealCommRoundLifting
open PNP.CuttingPlanesTimeSpaceTradeoffs
open PNP.DeterministicLiftingAndPartitionAtlas
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.AlgebraicProofSpaceTradeoffAtlas

/-! ## Pillar 1: Real Communication & DAG-Protocol Foundations -/

/-- **Pillar 1 (`real_comm_and_dag_protocol_foundations_pillar`):**
1. Every blackboard Cutting Planes refutation `π : CPSpaceProof cnf` compiles into:
   - a `RoundRealProto` in `≤ Nat.clog 2 π.steps.length` rounds of width `≤ cpLineSpace π`,
   - a `RealCommProto` over `ℚ` of depth `≤ cpLineSpace π * Nat.clog 2 π.steps.length`,
   - an integer-threshold `RealProtocol` of depth `≤ cpLineSpace π * Nat.clog 2 π.steps.length`,
   - and a `DAGRealProto` of size `2 * π.steps.length + 1` and memory width `≤ cpLineSpace π`;
2. Every deterministic communication protocol embeds into a `RealCommProto` of identical depth;
3. Real communication is strictly stronger than deterministic communication (`EQ_n` has depth-`2`
   real communication vs. deterministic communication cost `≥ n`). -/
theorem real_comm_and_dag_protocol_foundations_pillar :
    (∀ {n : Nat} {X Y : Type} {cnf : CNF n}
      (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
      (π : CPSpaceProof cnf),
      let R : X → Y → Clause n → Prop := fun x y c =>
        c ∈ cnf ∧ c.eval (fun v => if isAlice v then encA x v else encB y v) = false
      (∃ P : RoundRealProto X Y (Clause n),
        P.rounds ≤ Nat.clog 2 π.steps.length ∧
        P.maxRoundWidth ≤ cpLineSpace π ∧
        P.SolvesRel R) ∧
      (∃ Q : RealCommProto X Y (Clause n),
        Q.depth ≤ cpLineSpace π * Nat.clog 2 π.steps.length ∧
        Q.SolvesRel R) ∧
      (∃ T : RealProtocol X Y (Clause n),
        T.depth ≤ cpLineSpace π * Nat.clog 2 π.steps.length ∧
        ∀ x y, R x y (T.eval x y)) ∧
      (∃ D : DAGRealProto X Y (Clause n),
        D.size = 2 * π.steps.length + 1 ∧
        D.width ≤ cpLineSpace π ∧
        D.Solves (falsifiedClauseSearch cnf (cpSpace_sound π) isAlice encA encB))) ∧
    (∀ {X Y α : Type} {F : X → Y → α} {c : Nat},
      HasCCCost F c → HasRealCommDepth F c) ∧
    (∀ n : Nat,
      HasRealCommDepth (eqFn n) 2 ∧
      ∀ π : DetCommProtocol (Assignment n) (Assignment n) Bool,
        π.ComputesFn (eqFn n) → n ≤ π.ccCost) := by
  refine ⟨fun isAlice encA encB π => ?_, fun h => detComm_le_realComm h,
    realComm_strictly_stronger_than_detComm.2⟩
  have h1 := cpSpace_to_realComm_game isAlice encA encB π
  have h2 := cpSpace_to_dagRealProto isAlice encA encB π
  exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

/-! ## Pillar 2: dRNV (2016) Round-Restricted Real-Communication Lifting -/

/-- **Pillar 2 (`drnv_real_communication_lifting_pillar`):**
1. Triangular / rectangle-monotone chain decomposition (`realComparison_chain_decomp`) and
   structured subrectangle partition bound (`realCommProto_rectPartition_bound`);
2. Computable lossless median split on `ℚ` (`realSplitHalfRat_spec`);
3. Unconditional query-to-real-communication lifting for arbitrary search relations `R` and
   functions `f` through `Ind_{M^5}` (`realComm_query_to_comm_lifting`,
   `drnv_realComm_lifting_lb`, `drnv_realComm_lifting_fn`);
4. Strengthened `Ω(h · log h)` real-communication lower bound for `pebIndCNF h ((256 * tri h)^5)`
   (`pebIndCNF_roundRealProto_lb`). -/
theorem drnv_real_communication_lifting_pillar :
    (∀ {X Y Ans : Type} (P : RealCommProto X Y Ans) (A : List X) (B : List Y),
      A.Nodup → B.Nodup →
      let parts := realCommRectPartition P A B
      parts.length ≤ (max 1 (2 * A.length)) ^ P.depth ∧
      (∀ r ∈ parts, (∀ x ∈ r.xs, x ∈ A) ∧ (∀ y ∈ r.ys, y ∈ B) ∧
        ∀ x ∈ r.xs, ∀ y ∈ r.ys, P.eval x y = r.val) ∧
      (∀ x ∈ A, ∀ y ∈ B, ∃ r ∈ parts, r.mem x y)) ∧
    (∀ {X Y : Type} (A : List X) (B : List Y),
      A.Nodup → B.Nodup → A ≠ [] → ∀ (a : X → ℚ) (b : Y → ℚ),
      let res := realSplitHalfRat A B a b
      res.2.1.Nodup ∧ res.2.2.Nodup ∧
      (∀ x ∈ res.2.1, x ∈ A) ∧ (∀ y ∈ res.2.2, y ∈ B) ∧
      A.length ≤ 2 * res.2.1.length ∧ B.length ≤ 2 * res.2.2.length ∧
      ∀ x ∈ res.2.1, ∀ y ∈ res.2.2, decide (b y ≤ a x) = res.1) ∧
    (∀ {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      1 ≤ n → 256 * n ≤ M →
      ∀ P : RealCommProto (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut,
        P.SolvesRel (liftedRel R (M ^ 5)) →
        ∃ T : QueryDT n αOut,
          dtSolvesRel T R ∧
          dtDepth T * Nat.log 2 M ≤ 2 * P.depth ∧
          dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * P.depth) ∧
    (∀ {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      1 ≤ n → 256 * n ≤ M →
      ∀ P : RoundRealProto (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut,
        P.SolvesRel (liftedRel R (M ^ 5)) →
        (∃ d : Nat, HasRelDTDepth R d ∧
          d * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
          d * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth)) ∧
        (∀ D : Nat, (∀ T : QueryDT n αOut, dtSolvesRel T R → D ≤ dtDepth T) →
          D * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
          D * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth))) ∧
    (∀ {n M d : Nat} {αOut : Type}, 1 ≤ n → 256 * n ≤ M →
      ∀ {f : Assignment n → αOut}, HasRealCommDepth (liftedFn f (M ^ 5)) d →
        ∃ q : Nat, HasDTDepth f q ∧ q * Nat.log 2 M ≤ 2 * d ∧ q * Nat.log 2 (M ^ 5) ≤ 12 * d) ∧
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      have hm : 1 ≤ m := Nat.pow_pos (by have := PNP.TreeCPDensityCore.tri_pos (show 1 ≤ h by omega); omega)
      ∀ P : RoundRealProto (XDom N m) (YDom N m) (Clause (2 * N * m)),
        (∀ x : XDom N m, ∀ y : YDom N m,
          P.eval x y ∈ pebIndCNF h m (by omega) ∧
          (P.eval x y).eval (PNP.TreeCPVsDAGCP.indCombXY N m hm x y) = false) →
        (h - 1) * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
        (h - 1) * Nat.log 2 m ≤ 12 * (P.rounds * P.maxRoundWidth)) :=
  ⟨fun P A B hA hB => realCommProto_rectPartition_bound P A B hA hB,
   fun A B hA hB hAne a b => realSplitHalfRat_spec A B hA hB hAne a b,
   fun hn hM P hsol => realComm_query_to_comm_lifting hn hM P hsol,
   fun hn hM P hsol => drnv_realComm_lifting_lb hn hM P hsol,
   fun {_ _ _ _} hn hM {_} hrc => drnv_realComm_lifting_fn hn hM hrc,
   pebIndCNF_roundRealProto_lb⟩

/-! ## Pillar 3: Monotone Real-Circuit Depth & Formula-Size Lower Bounds -/

/-- **Pillar 3 (`monotone_real_circuit_depth_and_formula_pillar`):**
1. Compilation of well-formed `MonotoneRealCircuit`s (`monotoneRealCircuit_to_realComm_kw`) and
   `MonotoneRealFormula`s (`monotoneRealFormula_to_realComm_kw`) to `RealCommProto` solving
   `KW_m(U, V)`;
2. Explicit monotone Boolean function `pebIndMonoFn h m` requiring `MonotoneRealCircuit` depth
   `Ω(h · log h)` (`drnv_monotone_real_depth_lb`) and exponential `MonotoneRealFormula` leaf-size
   `2 ^ Ω(h · log h)` (`drnv_monotone_real_formula_size_lb`). -/
theorem monotone_real_circuit_depth_and_formula_pillar :
    (∀ {n : Nat}, 0 < n → ∀ (C : MonotoneRealCircuit n), C.WellFormed →
      ∀ (U V : Assignment n → Prop),
        (∀ x y, U x → V y → C.eval y < C.eval x) →
        ∃ P : RealCommProto (Assignment n) (Assignment n) (Fin n),
          P.depth ≤ mrcDepth C ∧
          ∀ x y, U x → V y → x (P.eval x y) = true ∧ y (P.eval x y) = false) ∧
    (∀ {n : Nat}, 0 < n → ∀ (φ : MonotoneRealFormula n) (U V : Assignment n → Prop),
      (∀ x y, U x → V y → φ.eval y < φ.eval x) →
      ∃ P : RealCommProto (Assignment n) (Assignment n) (Fin n),
        3 ^ P.depth ≤ 3 * 2 ^ P.depth * max 1 (φ.leaves - 2) ∧
        2 ^ (P.depth / 2) ≤ 6 * φ.leaves ∧
        ∀ x y, U x → V y → x (P.eval x y) = true ∧ y (P.eval x y) = false) ∧
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      have hm : 1 ≤ m := Nat.pow_pos (by have := PNP.TreeCPDensityCore.tri_pos (show 1 ≤ h by omega); omega)
      let K := (pebIndCNF h m (by omega)).length
      (∀ s₁ s₂ : Assignment K, (∀ i, s₁ i = true → s₂ i = true) →
        pebIndMonoFn h m (by omega) hm s₁ = true → pebIndMonoFn h m (by omega) hm s₂ = true) ∧
      (∀ (C : MonotoneRealCircuit K), C.WellFormed →
        (∀ u v : Assignment K,
          pebIndMonoFn h m (by omega) hm u = true →
          pebIndMonoFn h m (by omega) hm v = false →
          C.eval v < C.eval u) →
        (h - 1) * Nat.log 2 M ≤ 2 * mrcDepth C ∧
        (h - 1) * Nat.log 2 m ≤ 12 * mrcDepth C)) ∧
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      have hm : 1 ≤ m := Nat.pow_pos (by have := PNP.TreeCPDensityCore.tri_pos (show 1 ≤ h by omega); omega)
      let K := (pebIndCNF h m (by omega)).length
      ∀ φ : MonotoneRealFormula K,
        (∀ u v : Assignment K,
          pebIndMonoFn h m (by omega) hm u = true →
          pebIndMonoFn h m (by omega) hm v = false →
          φ.eval v < φ.eval u) →
        2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ 6 * φ.leaves) :=
  ⟨fun hn C hwf U V hsep => monotoneRealCircuit_to_realComm_kw hn C hwf U V hsep,
   fun hn φ U V hsep => monotoneRealFormula_to_realComm_kw hn φ U V hsep,
   drnv_monotone_real_depth_lb,
   drnv_monotone_real_formula_size_lb⟩

/-! ## Pillar 4: Cutting Planes Simultaneous Size–Space Trade-Offs -/

/-- **Pillar 4 (`cutting_planes_simultaneous_size_space_tradeoff_pillar`):**
1. General `pebDAGIndCNF G m` unsatisfiability, constant `≤ 5` line space, and query-to-CP
   space–time lifting (`pebDAGIndCNF_unsat`, `pebDAGIndCNF_const_space_ub`,
   `pebDAGIndCNF_cpSpace_dt_lb`);
2. Unconditional Cutting Planes simultaneous size–space trade-off on `pebIndCNF h ((256 * tri h)^5)`
   (`drnv_cp_size_space_tradeoff`) and super-polynomial / exponential blowup theorems
   (`drnv_cp_superpoly_tradeoff`). -/
theorem cutting_planes_simultaneous_size_space_tradeoff_pillar :
    (∀ (G : PebDAG) (m : Nat), 1 ≤ m →
      (pebDAGIndCNF G m).Unsatisfiable ∧
      ∃ π : CPSpaceProof (pebDAGIndCNF G m), cpLineSpace π ≤ 5) ∧
    (∀ (G : PebDAG) (D : Nat),
      (∀ T : QueryDT G.numVerts (Fin G.numVerts),
        dtSolvesRel T (pebDAGSearchRel G) → D ≤ dtDepth T) →
      let M := 256 * G.numVerts
      let m := M ^ 5
      ∀ π : CPSpaceProof (pebDAGIndCNF G m),
        D * Nat.log 2 M ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length) ∧
        D * Nat.log 2 m ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length)) ∧
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      let F := pebIndCNF h m (by omega)
      (∃ π_res : DAGResProof F, π_res.size ≤ 10 * (N + 1) * m ^ 3) ∧
      (∃ π_cp : CPProof F, π_cp.size ≤ (12 * N * m + 2) * (10 * (N + 1) * m ^ 3) + 3) ∧
      (∃ π_short : CPSpaceProof F,
        π_short.steps.length ≤ (12 * N * m + 2) * (10 * (N + 1) * m ^ 3) + 3) ∧
      (∃ π_small : CPSpaceProof F, cpLineSpace π_small ≤ 5) ∧
      (∀ π : CPSpaceProof F,
        (h - 1) * Nat.log 2 M ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length) ∧
        (h - 1) * Nat.log 2 m ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length) ∧
        (∀ s : Nat, 1 ≤ s → cpLineSpace π ≤ s →
          2 ^ (((h - 1) * Nat.log 2 M) / (2 * s) - 1) ≤ π.steps.length))) ∧
    ((∀ c k : Nat, ∃ (H₀ : Nat) (_hH0 : 2 ≤ H₀), ∀ (h : Nat) (_hh : H₀ ≤ h),
        let N := tri h
        let M := 256 * N
        let m := M ^ 5
        let F := pebIndCNF h m (by omega)
        (∃ π_short : CPSpaceProof F, π_short.steps.length ≤ 2 ^ 170 * h ^ 44) ∧
        (∃ π_small : CPSpaceProof F, cpLineSpace π_small ≤ 5) ∧
        (∀ π : CPSpaceProof F, cpLineSpace π ≤ h / (200 * (k + 1)) →
          c * (cnfSize F + 2 * N * m + 2) ^ k < π.steps.length)) ∧
      (∀ (S₀ h : Nat) (_hS0 : 1 ≤ S₀) (_hh2 : 2 ≤ h),
        ∀ π : CPSpaceProof (pebIndCNF h ((256 * tri h) ^ 5) (by omega)),
          cpLineSpace π ≤ S₀ →
          2 ^ (((h - 1) * Nat.log 2 (256 * tri h)) / (2 * S₀) - 1) ≤ π.steps.length)) :=
  ⟨fun G m hm => ⟨pebDAGIndCNF_unsat G m hm, pebDAGIndCNF_const_space_ub G m hm⟩,
   pebDAGIndCNF_cpSpace_dt_lb,
   drnv_cp_size_space_tradeoff,
   drnv_cp_superpoly_tradeoff⟩

/-! ## Master Capstone: Real-Communication Lifting & Proof-Space Grand Atlas -/

/-- Bundled capstone package uniting the full dRNV (2016) real-communication lifting, monotone
real-circuit depth/formula-size, and Cutting Planes size–space trade-off theory with the GPW
deterministic lifting atlas, semi-algebraic vs. algebraic blackboard proof-space atlas, and
algebraic proof-space trade-off atlas. -/
structure RealCommLiftingSpaceAtlasPackage : Prop where
  -- Pillar 1: Real communication protocols, DAG protocols, CP-to-real-comm, and EQ_n separation.
  real_comm_foundations :
    (∀ {n : Nat} {X Y : Type} {cnf : CNF n}
      (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
      (π : CPSpaceProof cnf),
      let R : X → Y → Clause n → Prop := fun x y c =>
        c ∈ cnf ∧ c.eval (fun v => if isAlice v then encA x v else encB y v) = false
      (∃ P : RoundRealProto X Y (Clause n),
        P.rounds ≤ Nat.clog 2 π.steps.length ∧
        P.maxRoundWidth ≤ cpLineSpace π ∧
        P.SolvesRel R) ∧
      (∃ Q : RealCommProto X Y (Clause n),
        Q.depth ≤ cpLineSpace π * Nat.clog 2 π.steps.length ∧
        Q.SolvesRel R) ∧
      (∃ T : RealProtocol X Y (Clause n),
        T.depth ≤ cpLineSpace π * Nat.clog 2 π.steps.length ∧
        ∀ x y, R x y (T.eval x y)) ∧
      (∃ D : DAGRealProto X Y (Clause n),
        D.size = 2 * π.steps.length + 1 ∧
        D.width ≤ cpLineSpace π ∧
        D.Solves (falsifiedClauseSearch cnf (cpSpace_sound π) isAlice encA encB))) ∧
    (∀ {X Y α : Type} {F : X → Y → α} {c : Nat}, HasCCCost F c → HasRealCommDepth F c) ∧
    (∀ n : Nat,
      HasRealCommDepth (eqFn n) 2 ∧
      ∀ π : DetCommProtocol (Assignment n) (Assignment n) Bool,
        π.ComputesFn (eqFn n) → n ≤ π.ccCost)
  -- Pillar 2: Chain decomposition, median split, and unconditional real-communication lifting.
  drnv_real_lifting :
    (∀ {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop},
      1 ≤ n → 256 * n ≤ M →
      ∀ P : RoundRealProto (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut,
        P.SolvesRel (liftedRel R (M ^ 5)) →
        (∃ d : Nat, HasRelDTDepth R d ∧
          d * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
          d * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth)) ∧
        (∀ D : Nat, (∀ T : QueryDT n αOut, dtSolvesRel T R → D ≤ dtDepth T) →
          D * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
          D * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth))) ∧
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      have hm : 1 ≤ m := Nat.pow_pos (by have := PNP.TreeCPDensityCore.tri_pos (show 1 ≤ h by omega); omega)
      ∀ P : RoundRealProto (XDom N m) (YDom N m) (Clause (2 * N * m)),
        (∀ x : XDom N m, ∀ y : YDom N m,
          P.eval x y ∈ pebIndCNF h m (by omega) ∧
          (P.eval x y).eval (PNP.TreeCPVsDAGCP.indCombXY N m hm x y) = false) →
        (h - 1) * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
        (h - 1) * Nat.log 2 m ≤ 12 * (P.rounds * P.maxRoundWidth))
  -- Pillar 3: Monotone real-circuit depth & formula-size lower bounds.
  monotone_real_depth_and_formula :
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      have hm : 1 ≤ m := Nat.pow_pos (by have := PNP.TreeCPDensityCore.tri_pos (show 1 ≤ h by omega); omega)
      let K := (pebIndCNF h m (by omega)).length
      (∀ s₁ s₂ : Assignment K, (∀ i, s₁ i = true → s₂ i = true) →
        pebIndMonoFn h m (by omega) hm s₁ = true → pebIndMonoFn h m (by omega) hm s₂ = true) ∧
      (∀ (C : MonotoneRealCircuit K), C.WellFormed →
        (∀ u v : Assignment K,
          pebIndMonoFn h m (by omega) hm u = true →
          pebIndMonoFn h m (by omega) hm v = false →
          C.eval v < C.eval u) →
        (h - 1) * Nat.log 2 M ≤ 2 * mrcDepth C ∧
        (h - 1) * Nat.log 2 m ≤ 12 * mrcDepth C)) ∧
    (∀ (h : Nat) (hh : 2 ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      have hm : 1 ≤ m := Nat.pow_pos (by have := PNP.TreeCPDensityCore.tri_pos (show 1 ≤ h by omega); omega)
      let K := (pebIndCNF h m (by omega)).length
      ∀ φ : MonotoneRealFormula K,
        (∀ u v : Assignment K,
          pebIndMonoFn h m (by omega) hm u = true →
          pebIndMonoFn h m (by omega) hm v = false →
          φ.eval v < φ.eval u) →
        2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ 6 * φ.leaves)
  -- Pillar 4: Cutting Planes simultaneous size-space trade-offs & cross-system contrast.
  cp_size_space_tradeoff :
    (∀ c k : Nat, ∃ (H₀ : Nat) (_hH0 : 2 ≤ H₀), ∀ (h : Nat) (_hh : H₀ ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      let F := pebIndCNF h m (by omega)
      (∃ π_short : CPSpaceProof F, π_short.steps.length ≤ 2 ^ 170 * h ^ 44) ∧
      (∃ π_small : CPSpaceProof F, cpLineSpace π_small ≤ 5) ∧
      (∀ π : CPSpaceProof F, cpLineSpace π ≤ h / (200 * (k + 1)) →
        c * (cnfSize F + 2 * N * m + 2) ^ k < π.steps.length)) ∧
    (∀ (S₀ h : Nat) (_hS0 : 1 ≤ S₀) (_hh2 : 2 ≤ h),
      ∀ π : CPSpaceProof (pebIndCNF h ((256 * tri h) ^ 5) (by omega)),
        cpLineSpace π ≤ S₀ →
        2 ^ (((h - 1) * Nat.log 2 (256 * tri h)) / (2 * S₀) - 1) ≤ π.steps.length)
  -- Pillar 5a: GPW deterministic query-to-communication lifting & partition-number separation atlas.
  gpwAtlas : GPWDeterministicLiftingAtlasPackage
  -- Pillar 5b: Semi-algebraic vs. algebraic blackboard proof-space grand atlas.
  semiAlgebraicSpaceAtlas :
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ 5) ∧
    (∀ (t n : Nat), 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∃ π : CPSpaceProof (MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        cpLineSpace π ≤ 5 ∧
        2 ^ t ≤ π.steps.length + 2 ∧
        (∀ π' : CPSpaceProof
            (MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          2 ^ t - 2 ≤ π'.steps.length))
  -- Pillar 5c: Algebraic proof-space trade-off atlas across PCR_F, NS_F, and Resolution.
  algebraicTradeoffAtlas :
    (∀ (F : Type) [Field F] (h : Nat) (hh : 1 ≤ h) (_hh2 : 2 ≤ h),
      let G := treePebDAG h hh
      PNP.DAGResolutionWidthSize.cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ p_res : DAGResProof (pebXorCNF G), p_res.width ≤ 6) ∧
      (∃ p1 : PNP.BlackboardProofSpaceCore.PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧
        PNP.AlgebraicVsSemiAlgebraicSpaceAtlas.pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∀ π : PNP.BlackboardProofSpaceCore.PCRSpaceProof F (pebXorCNF G),
        h / 2 ≤ 4 * PNP.BlackboardProofSpaceCore.pcrMonomialSpace π + 4) ∧
      (∀ π : PNP.AlgebraicPebblingSpaceCore.NSSpaceProof F (pebXorCNF G),
        h / 2 ≤ 4 * PNP.AlgebraicPebblingSpaceCore.nsMonomialSpace π + 28)) ∧
    (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      let G := csTradeoffDAG k L m hk hL hm
      PNP.DAGResolutionWidthSize.cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ p1 : PNP.ResolutionBlackboardSpaceCore.ResConfigProof (pebXorCNF G),
        p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
      (∃ p2 : PNP.ResolutionBlackboardSpaceCore.ResConfigProof (pebXorCNF G),
        p2.clauseSpace ≤ 34 ∧ p2.maxWidth ≤ 6) ∧
      (∀ (π : PNP.ResolutionBlackboardSpaceCore.ResConfigProof (pebXorCNF G)) (q : Nat),
        q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length))

/-- **Real-Communication Lifting & Proof-Space Grand Atlas
(`real_communication_lifting_space_grand_atlas`):**
Master unification of real-communication lifting, monotone real-circuit depth/formula-size lower
bounds, Cutting Planes simultaneous size–space trade-offs, GPW deterministic lifting, and
cross-system proof-space complexity (`CP`, `Res`, `PCR_F`, `NS_F`). -/
theorem real_communication_lifting_space_grand_atlas : RealCommLiftingSpaceAtlasPackage where
  real_comm_foundations := real_comm_and_dag_protocol_foundations_pillar
  drnv_real_lifting :=
    ⟨drnv_real_communication_lifting_pillar.2.2.2.1,
     drnv_real_communication_lifting_pillar.2.2.2.2.2⟩
  monotone_real_depth_and_formula :=
    ⟨monotone_real_circuit_depth_and_formula_pillar.2.2.1,
     monotone_real_circuit_depth_and_formula_pillar.2.2.2⟩
  cp_size_space_tradeoff := drnv_cp_superpoly_tradeoff
  gpwAtlas := gpw_deterministic_lifting_grand_atlas
  semiAlgebraicSpaceAtlas :=
    ⟨blackboard_proof_space_grand_atlas.2.2.2.2.1,
     blackboard_proof_space_grand_atlas.2.2.2.2.2.1⟩
  algebraicTradeoffAtlas :=
    ⟨algebraic_proof_space_tradeoff_grand_atlas.2.1.2.2,
     algebraic_proof_space_tradeoff_grand_atlas.2.2.2.2.2.2.2.2.2⟩

end PNP.RealCommunicationLiftingSpaceAtlas
