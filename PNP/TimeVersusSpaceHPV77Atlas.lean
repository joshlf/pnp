/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HPV77TimeSpaceSimulationTheorem
import PNP.PebblingSubstitutionTimeSpace
import PNP.NarrowSpaciousPebblingCore
import PNP.PTCOmegaNOverLogNPebblingLB
import PNP.ObliviousTMCircuitPF79Atlas
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import PNP.SqrtSpaceTimeSimulationRW25Atlas

/-!
# Atlas: Hopcroft–Paul–Valiant (1977) Time Versus Space (`DTIME(T) ⊆ DSPACE(T / log T)`)

This capstone atlas unites the three preceding modules formalizing John Hopcroft, Wolfgang Paul,
and Leslie Valiant, *On Time Versus Space*, *Journal of the ACM* **24**(2):332–337 (1977),
`doi:10.1145/322003.322015` (preliminary version *16th Annual Symposium on Foundations of
Computer Science (FOCS 1975)*, pp. 57–64, `doi:10.1109/sfcs.1975.23`), and bridges them to
eight live modules across the repository's proof-complexity, circuit-size, time–space, and
complexity-barrier developments.

## Pillars and Live Structural Bridges

1. **General fan-in-2 `PebDAG` black-pebbling upgrade (`pebDAG_hpv77_blackPebblable`):**
   We construct a faithful functor `pebDAGToBoundedDAG` from live `PNP.PebDAG` into
   `BoundedDAG G.numVerts 2` and a constructive trace compiler `pebTraceToBlackPebTrace` into
   live `PNP.BlackPebTrace`. Instantiating our M2 HPV77 theorem yields an unconditional
   `O(N / log₂ N)` black-pebble upper bound for every live `PNP.PebDAG` (improving the
   general-DAG `O(N log log N / log N)` Valiant-cut bound of `PTCOmegaNOverLogNPebblingLB`).
2. **Tightness at the Paul–Tarjan–Celoni (1977) `Θ(n / log n)` barrier
   (`ptc_hpv77_tight_barrier`):**
   Pairing `pebDAG_hpv77_blackPebblable` on `ptcPebDAG m` with the live Paul–Tarjan–Celoni
   `Ω(m / log₂ m)` lower bound (`ptc_black_pebbling_omega_n_over_log_n`) proves that HPV77's
   `O(n / log n)` black-pebble upper bound is tight up to constant factors, establishing the
   sharp black-pebbling barrier.
3. **Proof-complexity pebbling contrast (`pebbling_proof_complexity_contrast_bridge`):**
   Contrasts HPV77's black-pebble upper bounds for deterministic Turing-machine simulation
   against live resolution time–space and space–width lower bounds on substituted pebbling
   contradictions in `PNP.PebblingSubstitutionTimeSpace` (`pebbling_resolution_time_space_tradeoff`,
   `clauseSpace_strictly_exceeds_width`) and `PNP.NarrowSpaciousPebblingCore`
   (`pebOR2CNF_resSpace_linear_const_width`, `bwPebCost_le_subcfgDeriv_peak`).
4. **Oblivious TM / `O(T log T)` circuit duality & Williams 2025 `O(√(T log T))` comparison
   (`hpv77_vs_pf79_and_williams25_bridge`):**
   We prove an exact step-by-step simulation isomorphism (`blockTMToWilliamsTM_run_eq`) between
   `BlockTM` and live `WilliamsBlockRespectingTMCore.MultiTapeTM`, placing HPV77's
   `DTIME(T) ⊆ DSPACE(T / log T)` side-by-side with Pippenger–Fischer's `O(T log T)` oblivious
   circuit simulation (`PNP.ObliviousTMCircuitPF79Atlas.pippenger_fischer_atlas`) and R. Ryan
   Williams's 2025 `O(√(T log T))` catalytic `TreeEval` simulation
   (`PNP.SqrtSpaceTimeSimulationRW25Atlas.williams_sqrt_space_atlas`).
5. **Time–space lower bounds and barrier landscape (`hpv77_time_space_barrier_landscape`):**
   Situates `DTIME(T) ⊆ DSPACE(T / log T)` as the classic deterministic time-vs.-space baseline
   alongside indirect-diagonalization ceilings (`PNP.SATTimeSpaceTradeoff`), QBF oracle
   non-uniformity (`PNP.SelfReduciblePSPACE`), and the unconditional constructive separation
   panorama (`PNP.GrandBarrierSynthesis`).

## Honest Scope

- **Block-respecting multi-tape machine abstraction and space accounting:** The space bound
  `hpv77TotalSpaceBits k Q Γ T ≤ hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)` is proved
  in an explicit bit-space accounting model summing the four exact storage components of the
  HPV77 simulator (relative head-motion table `2 k B`, active pebbled phase summaries
  `hpvPebbleBudget · summaryBits`, intra-block simulation workspace, and `O((log T)^2)`
  recursive pebbler control stack), rather than compiling the simulator itself into a concrete
  fixed-tape Turing machine transition table.
- **Constant-factor dependence on `(k, |Q|, |Γ|)`:** The leading constant `hpvSpaceConst k Q Γ`
  depends explicitly on the tape count `k` (via `hpvVertexConst (2 * k + 1)` and `2 * k`),
  state count `|Q|`, and alphabet size `|Γ|`.
- **Distinctness from Williams (2025):** Williams's `DTIME(T) ⊆ DSPACE(O(√(T log T)))`
  breakthrough (STOC 2025 / J. ACM 2026), bridged in Section 4, bypasses the `Θ(n / log n)`
  Paul–Tarjan–Celoni black-pebbling barrier via Cook–Mertz catalytic `TreeEval` and is a
  strictly later, distinct theorem beyond Hopcroft–Paul–Valiant (1977).
-/

namespace PNP.TimeVersusSpaceHPV77Atlas

open PNP.HPV77ComputationDAGPebbleCore
open PNP.HPV77SublinearPebbleStrategyCore
open PNP.HPV77TimeSpaceSimulationTheorem
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.PTCOmegaNOverLogNPebblingLB
open PNP.NarrowSpaciousPebblingCore

/-! ## Section 1: Live `PebDAG` Functor, Black-Pebble Compiler, and Paul–Tarjan–Celoni Tightness -/

/-- Translate any live fan-in-2 `PNP.PebDAG` into a `BoundedDAG G.numVerts 2`. -/
def pebDAGToBoundedDAG (G : PNP.PebDAG) : BoundedDAG G.numVerts 2 where
  preds v :=
    match G.parents v with
    | none => ∅
    | some (u, w) => {u, w}
  acyclic v u hu := by
    cases hpar : G.parents v with
    | none =>
      rw [hpar] at hu
      simp at hu
    | some p =>
      rw [hpar] at hu
      rcases p with ⟨a, b⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      have hac := G.acyclic v a b hpar
      rcases hu with rfl | rfl
      · exact hac.1
      · exact hac.2
  indeg_le v := by
    cases G.parents v with
    | none => simp
    | some p =>
      rcases p with ⟨a, b⟩
      calc ({a, b} : Finset (Fin G.numVerts)).card
          ≤ ({b} : Finset (Fin G.numVerts)).card + 1 := Finset.card_insert_le a {b}
        _ = 2 := by simp

/-- Convert a move sequence starting from `S` into the list of canonically sorted `List`
configurations expected by live `PNP.BlackPebTrace`. -/
def movesToConfigLists {n : ℕ} (S : PebbleConfig n) :
    List (PebbleMove n) → List (List (Fin n))
  | [] => [S.sort (· ≤ ·)]
  | m :: ms => S.sort (· ≤ ·) :: movesToConfigLists (applyMove S m) ms

/-- `movesToConfigLists` is always non-empty. -/
theorem movesToConfigLists_ne_nil {n : ℕ} (S : PebbleConfig n) (ms : List (PebbleMove n)) :
    movesToConfigLists S ms ≠ [] := by
  cases ms <;> simp [movesToConfigLists]

/-- The head of `movesToConfigLists S ms` is `S.sort (· ≤ ·)`. -/
theorem movesToConfigLists_head {n : ℕ} (S : PebbleConfig n) (ms : List (PebbleMove n)) :
    (movesToConfigLists S ms).head (movesToConfigLists_ne_nil S ms) = S.sort (· ≤ ·) := by
  cases ms <;> rfl

/-- The last element of `movesToConfigLists S ms` is `(runMoves S ms).sort (· ≤ ·)`. -/
theorem movesToConfigLists_getLast {n : ℕ} (S : PebbleConfig n) (ms : List (PebbleMove n)) :
    (movesToConfigLists S ms).getLast (movesToConfigLists_ne_nil S ms) =
      (runMoves S ms).sort (· ≤ ·) := by
  induction ms generalizing S with
  | nil => rfl
  | cons m ms ih =>
    simp only [movesToConfigLists, runMoves]
    rw [List.getLast_cons (movesToConfigLists_ne_nil (applyMove S m) ms)]
    exact ih (applyMove S m)

/-- Every adjacent transition in `movesToConfigLists S ms` is a live `BlackPebStep G s` whenever
`validMoves (pebDAGToBoundedDAG G) S ms` and `peakPebbles S ms ≤ s`. -/
def movesToConfigLists_steps (G : PNP.PebDAG) (s : ℕ) :
    ∀ (S : PebbleConfig G.numVerts) (ms : List (PebbleMove G.numVerts)),
      validMoves (pebDAGToBoundedDAG G) S ms →
      peakPebbles S ms ≤ s →
      let cs := movesToConfigLists S ms
      ∀ (i : ℕ) (hi : i + 1 < cs.length),
        BlackPebStep G s (cs[i]'(Nat.lt_of_succ_lt hi)) (cs[i + 1]'hi)
  | _, [], _, _, i, hi => by
    simp [movesToConfigLists] at hi
  | S, m :: ms, hval, hpk, 0, hi => by
    let cs := movesToConfigLists S (m :: ms)
    have hnext : cs[1]'hi = (applyMove S m).sort (· ≤ ·) := by
      cases ms <;> rfl
    change BlackPebStep G s (S.sort (· ≤ ·)) (cs[1]'hi)
    rw [hnext]
    cases m with
    | remove v =>
      refine BlackPebStep.del fun x hx => ?_
      rw [Finset.mem_sort] at hx ⊢
      exact (Finset.mem_erase.mp hx).2
    | place v =>
      have hlen : (S.sort (· ≤ ·)).length ≤ s := by
        rw [Finset.length_sort]
        exact le_trans (Nat.le_max_left _ _) hpk
      refine BlackPebStep.place v hlen (fun x hx => ?_) (fun u w hpar => ?_)
      · rw [Finset.mem_sort] at hx ⊢
        exact Finset.mem_insert.mp hx
      · have hsub : (pebDAGToBoundedDAG G).preds v ⊆ S := hval.1
        have hu : u ∈ S := hsub (by simp [pebDAGToBoundedDAG, hpar])
        have hw : w ∈ S := hsub (by simp [pebDAGToBoundedDAG, hpar])
        exact ⟨(Finset.mem_sort (· ≤ ·)).mpr hu, (Finset.mem_sort (· ≤ ·)).mpr hw⟩
  | S, m :: ms, hval, hpk, i + 1, hi =>
    movesToConfigLists_steps G s (applyMove S m) ms hval.2
      (le_trans (Nat.le_max_right _ _) hpk) i (by simpa [movesToConfigLists] using hi)

/-- Constructive compiler from an HPV77 `PebbleTrace (pebDAGToBoundedDAG G) G.sink` to a live
`PNP.BlackPebTrace G tr.maxPebbles`. -/
def pebTraceToBlackPebTrace {G : PNP.PebDAG}
    (tr : PebbleTrace (pebDAGToBoundedDAG G) G.sink) :
    BlackPebTrace G tr.maxPebbles where
  configs := movesToConfigLists ∅ tr.moves
  nonempty := movesToConfigLists_ne_nil ∅ tr.moves
  init_nil := by
    rw [movesToConfigLists_head]
    simp
  sink_final := by
    rw [movesToConfigLists_getLast, tr.final_eq, Finset.mem_sort]
    exact Finset.mem_singleton_self G.sink
  steps_valid := movesToConfigLists_steps G tr.maxPebbles ∅ tr.moves tr.valid le_rfl

/-- **General-DAG HPV77 `O(N / log₂ N)` Black-Pebble Upper Bound for Every Live `PNP.PebDAG`:**
Every fan-in-2 `G : PNP.PebDAG` is `BlackPebblable` in at most
`hpvVertexConst 2 * (G.numVerts / max 1 (Nat.log 2 G.numVerts) + 1)` black pebbles (zero
`log log N` slack!). -/
theorem pebDAG_hpv77_blackPebblable (G : PNP.PebDAG) :
    BlackPebblable G (hpvVertexConst 2 * (G.numVerts / max 1 (Nat.log 2 G.numVerts) + 1)) := by
  obtain ⟨tr, htr⟩ := hpv77_vertex_pebbling_ub (le_rfl : 2 ≤ 2) (pebDAGToBoundedDAG G) G.sink
  exact ⟨relaxTrace (pebTraceToBlackPebTrace tr) htr⟩

/-- **Sharpness at the Paul–Tarjan–Celoni (1977) `Θ(n / log n)` Black-Pebbling Barrier:**
On the linear-size fan-in-2 superconcentrator family `ptcPebDAG m`, our general-DAG HPV77
`O(N / log₂ N)` upper bound matches the live Paul–Tarjan–Celoni `Ω(m / log₂ m)` lower bound
up to constant factors. -/
theorem ptc_hpv77_tight_barrier (m : ℕ) :
    m ≤ (ptcPebDAG m).numVerts ∧
    (ptcPebDAG m).numVerts ≤ 205002 * (m + 1) ∧
    BlackPebblable (ptcPebDAG m)
      (hpvVertexConst 2 * ((ptcPebDAG m).numVerts / max 1 (Nat.log 2 (ptcPebDAG m).numVerts) + 1)) ∧
    (∀ s : ℕ, BlackPebblable (ptcPebDAG m) s → m ≤ 2 * (s + 1) * (Nat.log 2 m + 1)) :=
  ⟨ptcPebDAG_numVerts_ge m,
   ptcPebDAG_numVerts_le m,
   pebDAG_hpv77_blackPebblable (ptcPebDAG m),
   ptc_black_pebbling_omega_n_over_log_n m⟩

/-! ## Section 2: Proof-Complexity Pebbling Contrast (`PebblingSubstitutionTimeSpace` & `NarrowSpaciousPebblingCore`) -/

/-- **Bridge 1 & 2 (Proof-Complexity Pebbling Contrast):**
Contrasts HPV77's universal `O(n / log n)` black-pebble upper bound for every live `PebDAG`
against proof-complexity pebbling lower bounds:
1. every `PebDAG` is black-pebblable in `O(N / log₂ N)` pebbles (`pebDAG_hpv77_blackPebblable`);
2. on `csTradeoffDAG`, `pebXorCNF` exhibits a sharp resolution length–space trade-off
   (`PNP.pebbling_resolution_time_space_tradeoff`);
3. `clauseSpace` strictly exceeds width on `pebXorCNF (treePebDAG h)`
   (`PNP.clauseSpace_strictly_exceeds_width`);
4. on every `PebDAG`, `pebOR2CNF` has linear-length constant-width-`≤ 4` blackboard resolution
   refutations (`pebOR2CNF_resSpace_linear_const_width`), and every subconfiguration derivation
   upper-bounds black–white pebbling cost (`bwPebCost_le_subcfgDeriv_peak`). -/
theorem pebbling_proof_complexity_contrast_bridge (k L m W : ℕ)
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    (∀ G : PNP.PebDAG,
      BlackPebblable G (hpvVertexConst 2 * (G.numVerts / max 1 (Nat.log 2 G.numVerts) + 1))) ∧
    (let G := PNP.csTradeoffDAG k L m hk hL hm;
      PNP.DAGResolutionWidthSize.cnfWidth (PNP.pebXorCNF G) ≤ 6 ∧
      PNP.PigeonholeTreeResolution.CNF.Unsatisfiable (PNP.pebXorCNF G) ∧
      (∀ (π : PNP.ResolutionBlackboardSpaceCore.ResConfigProof (PNP.pebXorCNF G)) (q : ℕ),
        q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length)) ∧
    (∃ (n : ℕ) (cnf : PNP.PigeonholeTreeResolution.CNF n),
      PNP.DAGResolutionWidthSize.cnfWidth cnf ≤ 6 ∧
      PNP.PigeonholeTreeResolution.CNF.Unsatisfiable cnf ∧
      ∀ π : PNP.ResolutionBlackboardSpaceCore.ResConfigProof cnf, W < π.clauseSpace) ∧
    (∀ G : PNP.PebDAG,
      (∃ π : PNP.BlackboardProofSpaceCore.ResSpaceProof (pebOR2CNF G),
        π.steps.length ≤ 10 * G.numVerts + 4 ∧
        ∀ mem ∈ PNP.BlackboardProofSpaceCore.resSpaceTrace [] π.steps,
          ∀ c ∈ mem, PNP.DAGResolutionWidthSize.clauseWidth c ≤ 4) ∧
      (∀ D : SubcfgDeriv G, PNP.bwPebCost G ≤ D.peak)) := by
  have htr := PNP.pebbling_resolution_time_space_tradeoff k L m hk hL hm
  refine ⟨pebDAG_hpv77_blackPebblable,
    ⟨htr.1, htr.2.1, htr.2.2.2.2⟩,
    PNP.clauseSpace_strictly_exceeds_width W,
    fun G => ⟨pebOR2CNF_resSpace_linear_const_width G, fun D => bwPebCost_le_subcfgDeriv_peak D⟩⟩

/-! ## Section 3: Exact Multi-Tape Machine Adapter to Williams (2025) & Pippenger–Fischer (1979) -/

/-- Translate `HPV77ComputationDAGPebbleCore.Move` into `WilliamsBlockRespectingTMCore.Move`. -/
def moveToWilliams : Move → PNP.WilliamsBlockRespectingTMCore.Move
  | .left => .left
  | .stay => .stay
  | .right => .right

/-- `moveToWilliams` preserves head displacement `delta`. -/
theorem moveToWilliams_delta (mv : Move) :
    (moveToWilliams mv).delta = mv.delta := by
  cases mv <;> rfl

/-- Translate a `BlockTM k Q Γ` faithfully into a live `WilliamsBlockRespectingTMCore.MultiTapeTM`. -/
def blockTMToWilliamsTM {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ) :
    PNP.WilliamsBlockRespectingTMCore.MultiTapeTM k Q Γ where
  start := M.start
  blank := M.blank
  δ q syms :=
    let out := M.δ q syms
    (out.1, out.2.1, fun r => moveToWilliams (out.2.2 r))

/-- Translate a `TMConfig` into a live `WilliamsBlockRespectingTMCore.Config`. -/
def configToWilliams {k : ℕ} {Q Γ : Type} (c : TMConfig k Q Γ) :
    PNP.WilliamsBlockRespectingTMCore.Config k Q Γ where
  state := c.state
  head := c.head
  tape := c.tape

/-- `blockTMToWilliamsTM` commutes with `initConfig`. -/
theorem blockTMToWilliamsTM_initConfig {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ) (x : List Γ) :
    (blockTMToWilliamsTM M).initConfig x = configToWilliams (M.initConfig x) := rfl

/-- `blockTMToWilliamsTM` commutes with single-step execution. -/
theorem blockTMToWilliamsTM_step {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ) (c : TMConfig k Q Γ) :
    (blockTMToWilliamsTM M).step (configToWilliams c) = configToWilliams (M.step c) := by
  cases c with
  | mk st hd tp =>
    simp only [PNP.WilliamsBlockRespectingTMCore.MultiTapeTM.step,
      PNP.WilliamsBlockRespectingTMCore.MultiTapeTM.stepOut, blockTMToWilliamsTM,
      configToWilliams, BlockTM.step, BlockTM.stepOut, moveToWilliams_delta]
    rfl

/-- Exact step-by-step simulation isomorphism between `BlockTM` and live
`WilliamsBlockRespectingTMCore.MultiTapeTM`. -/
theorem blockTMToWilliamsTM_run_eq {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (c : TMConfig k Q Γ) :
    ∀ t : ℕ, (blockTMToWilliamsTM M).run (configToWilliams c) t = configToWilliams (M.run c t)
  | 0 => rfl
  | t + 1 => by
    rw [PNP.WilliamsBlockRespectingTMCore.MultiTapeTM.run_succ, BlockTM.run_succ,
      blockTMToWilliamsTM_run_eq M c t, blockTMToWilliamsTM_step]

/-- **Bridge 3 & 4 (Pippenger–Fischer 1979 `O(T log T)` Circuits & Williams 2025 `O(√(T log T))`
Space):**
Places HPV77's `DTIME(T) ⊆ DSPACE(T / log T)` simulation directly alongside:
1. Williams's 2025 `O(√(T log T))` catalytic `TreeEval` simulation on the exact same machine
   `blockTMToWilliamsTM M` (which beats `T / log T` by any constant factor asymptotically);
2. Pippenger–Fischer's 1979 `O(T log T)` oblivious-simulation and circuit-size atlas
   (`PNP.ObliviousTMCircuitPF79Atlas.pippenger_fischer_atlas`). -/
theorem hpv77_vs_pf79_and_williams25_bridge {k : ℕ} {Q Γ : Type} [Fintype Q] [Fintype Γ]
    (M : BlockTM k Q Γ) (hk : 1 ≤ k) (x : List Γ) (T : ℕ) (hT : 1 ≤ T) :
    -- (1) HPV77 `O(T / log T)` exact simulation of `M`
    (simSpaceBounded M x T hT hk = M.evalTM x T ∧
      hpv77TotalSpaceBits k Q Γ T ≤
        hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)) ∧
    -- (2) Exact correspondence with Williams 2025 on `blockTMToWilliamsTM M` + `√(T log T) ≪ T / log T`
    ((blockTMToWilliamsTM M).run ((blockTMToWilliamsTM M).initConfig x) T =
        configToWilliams (M.run (M.initConfig x) T) ∧
      (∀ c : ℕ, ∃ T₀, ∀ T' ≥ T₀,
        c * PNP.WilliamsSqrtSpaceSimulationTheorem.williamsSqrtSpace T' ≤
          PNP.WilliamsSqrtSpaceSimulationTheorem.hpvSpace T')) ∧
    -- (3) Pippenger–Fischer 1979 `O(T log T)` circuit-size atlas on multi-tape machines
    (∀ {k' : ℕ} {Q' Γ' : Type} [Fintype Q'] [DecidableEq Q'] [Fintype Γ'] [DecidableEq Γ']
      (M' : PNP.PippengerFischerObliviousTMCore.MultiTapeTM k' Q' Γ') (n T' : ℕ),
      ∃ C : PNP.OracleCircuit.Circuit,
        C.WellFormed ∧ C.varCount = n ∧
        C.gates.length ≤
          PNP.PippengerFischerTLogTCircuitTheorem.pfCircuitConst k' Q' Γ' *
            (T' * (Nat.log 2 T' + 1) + 1) ∧
        ∀ (Or : PNP.OracleCircuit.Word → Bool) (z : PNP.OracleCircuit.Word),
          z.length = n → PNP.OracleCircuit.evaluate Or C z = M'.accepts z T') := by
  refine ⟨⟨simSpaceBounded_eq_evalTM M x T hT hk, hpv77TotalSpaceBits_le k Q Γ hT⟩,
    ⟨by rw [blockTMToWilliamsTM_initConfig, blockTMToWilliamsTM_run_eq],
     (PNP.SqrtSpaceTimeSimulationRW25Atlas.pillar_space_bounds
        (blockTMToWilliamsTM M) x hT).2.2.1⟩,
    fun M' n T' => (PNP.ObliviousTMCircuitPF79Atlas.pippenger_fischer_atlas M').2.2.1 n T'⟩

/-! ## Section 4: Time–Space Lower Bounds, Barriers, and Unified Grand Atlas -/

/-- **Bridge 5, 6, & 7 (Time–Space Lower Bounds & Complexity Barrier Landscape):**
Connects HPV77's deterministic `DTIME(T) ⊆ DSPACE(T / log T)` upper bound to:
1. indirect-diagonalization `SAT` time–space lower bounds and their `c = 2` ceiling
   (`PNP.SATTimeSpaceTradeoff.one_round_c_squared_lt_two`, `indirect_diag_barrier_model`);
2. non-uniformity of uniform QBF solvers across collapsing oracles
   (`PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver`);
3. the unconditional constructive separation core (`PNP.GrandBarrierSynthesis`). -/
theorem hpv77_time_space_barrier_landscape :
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang) (c : ℚ),
      sys.D = 1 → 0 ≤ c → c ^ 2 < 2 → ¬ PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (¬ ∃ e : ℕ, ∀ A : PNP.SATCertificate.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : ℕ, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun sys _ hD1 hc hc2 hsat =>
     PNP.SATTimeSpaceTradeoff.one_round_c_squared_lt_two sys hD1 hc hsat hc2,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-- **Unified Grand Atlas: Hopcroft–Paul–Valiant (1977) Time Versus Space:**
Assembles all five pillars into a single unconditional theorem:
1. **Unconditional `O(n / log₂ n)` Black-Pebble Upper Bound** on every `BoundedDAG n d` (`d ≥ 2`,
   `n ≥ 2`) with explicit constant `hpvVertexConst d = 256 * d^2 + 1` and zero `log log n` slack;
2. **Flagship `DTIME(T) ⊆ DSPACE(T / log₂ T)` Simulation Theorem** for every `k`-tape `BlockTM`
   (`k ≥ 1`), with exact semantic equivalence `simSpaceBounded = evalTM`, exact pebble-memory
   bounds, and strict `space < T` savings for `T ≥ 2 ^ (2 * hpvSpaceConst k Q Γ + 4)`;
3. **Concrete DAG & Machine Witnesses** (chains `≤ 2`, complete binary trees `≤ h + 2`,
   pyramids `≤ h + 1`, and concrete `toggleBlockTM` strict savings);
4. **Sharpness at the Paul–Tarjan–Celoni `Θ(n / log n)` Barrier & Live `PebDAG` Upgrade**
   (general-DAG `O(N / log N)` `BlackPebblable` matching `ptc_black_pebbling_omega_n_over_log_n`);
5. **Cross-Landscape Synthesis** bridging proof-complexity pebbling (`PebblingSubstitutionTimeSpace`,
   `NarrowSpaciousPebblingCore`), oblivious circuits (`ObliviousTMCircuitPF79Atlas`), Williams
   2025 `O(√(T log T))` (`SqrtSpaceTimeSimulationRW25Atlas`), and `SAT`/QBF/barrier landmarks
   (`SATTimeSpaceTradeoff`, `SelfReduciblePSPACE`, `GrandBarrierSynthesis`). -/
theorem time_versus_space_hpv77_atlas :
    -- Pillar 1: HPV77 unconditional `O(n / log n)` black-pebble upper bound
    (∀ {n d : ℕ}, 2 ≤ d → 2 ≤ n → ∀ (G : BoundedDAG n d) (v : Fin n),
      ∃ tr : PebbleTrace G v,
        (tr.maxPebbles : ℚ) ≤ (hpvVertexConst d : ℚ) * (n : ℚ) / (Nat.log 2 n : ℚ)) ∧
    -- Pillar 2: HPV77 `DTIME(T) ⊆ DSPACE(T / log T)` simulation & strict space savings
    (∀ {k : ℕ} {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : BlockTM k Q Γ) (hk : 1 ≤ k)
      (x : List Γ) (T : ℕ) (hT : 1 ≤ T),
      simSpaceBounded M x T hT hk = M.evalTM x T ∧
      hpv77TotalSpaceBits k Q Γ T ≤
        hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)) ∧
    (∀ (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] {T : ℕ},
      2 ^ (2 * hpvSpaceConst k Q Γ + 4) ≤ T → hpv77TotalSpaceBits k Q Γ T < T) ∧
    -- Pillar 3: Concrete DAG witnesses (chain, binary tree, pyramid) & concrete machine witness
    ((∀ n (v : Fin n), ∃ tr : PebbleTrace (chainDAG n) v, tr.maxPebbles ≤ 2) ∧
     (∀ h (v : Fin (2 ^ (h + 1) - 1)),
       ∃ tr : PebbleTrace (binaryTreeDAG h) v, tr.maxPebbles ≤ h + 2) ∧
     (∀ h (v : Fin (pyrVerts h)),
       ∃ tr : PebbleTrace (pyramidDAG h) v, tr.maxPebbles ≤ h + 1) ∧
     (∀ x : List Bool,
       let T₀ := 2 ^ (2 * hpvSpaceConst 1 Bool Bool + 4)
       have hT₀ : 1 ≤ T₀ := Nat.one_le_pow _ _ (by omega)
       simSpaceBounded toggleBlockTM x T₀ hT₀ le_rfl = toggleBlockTM.evalTM x T₀ ∧
       hpv77TotalSpaceBits 1 Bool Bool T₀ < T₀)) ∧
    -- Pillar 4: Live `PebDAG` upgrade & Paul–Tarjan–Celoni `Θ(n / log n)` tightness
    (∀ m : ℕ,
      BlackPebblable (ptcPebDAG m)
        (hpvVertexConst 2 *
          ((ptcPebDAG m).numVerts / max 1 (Nat.log 2 (ptcPebDAG m).numVerts) + 1)) ∧
      (∀ s : ℕ, BlackPebblable (ptcPebDAG m) s → m ≤ 2 * (s + 1) * (Nat.log 2 m + 1))) ∧
    -- Pillar 5: Live time–space, proof-complexity, and barrier landscape
    (PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
     (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
     (∀ c : ℕ, ∃ T₀, ∀ T' ≥ T₀,
       c * PNP.WilliamsSqrtSpaceSimulationTheorem.williamsSqrtSpace T' ≤
         PNP.WilliamsSqrtSpaceSimulationTheorem.hpvSpace T')) :=
  ⟨fun hd hn G v => hpv77_vertex_pebbling_ub_rat hd hn G v,
   fun M hk x T hT => ⟨simSpaceBounded_eq_evalTM M x T hT hk, hpv77TotalSpaceBits_le _ _ _ hT⟩,
   fun k Q Γ _ _ _ hT => hpv77_strict_space_savings k Q Γ hT,
   ⟨chainDAG_pebbling_ub, binaryTreeDAG_pebbling_ub, pyramidDAG_pebbling_ub,
    toggleBlockTM_strict_space_savings⟩,
   fun m => ⟨pebDAG_hpv77_blackPebblable (ptcPebDAG m),
     ptc_black_pebbling_omega_n_over_log_n m⟩,
   ⟨PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.WilliamsSqrtSpaceSimulationTheorem.williams_beats_hpv_t_over_log_t⟩⟩

end PNP.TimeVersusSpaceHPV77Atlas
