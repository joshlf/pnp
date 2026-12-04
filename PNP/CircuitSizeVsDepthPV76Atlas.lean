/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PV76DAGSeparatorAndDepthCore
import PNP.PV76BoundedFanInCircuitSimCore
import PNP.PV76CircuitSizeNonlinearDepthTheorem
import PNP.BasisFormulaBalancing
import PNP.BSIWGraphPebblingHardDAGCore
import PNP.BSIWNearOptimalDAGToTreeSim
import PNP.BussFormulaPebblingCore
import PNP.BenSassonTreeVsDAGSpaceCore

/-!
# Atlas: Circuit Size Is Nonlinear in Depth (Paterson & Valiant, 1976)

This atlas packages the four-module Lean 4 formalization of M. S. Paterson and L. G. Valiant,
*"Circuit size is nonlinear in depth"*, *Theoretical Computer Science* 2(3):397–400, 1976
(`doi:10.1016/0304-3975(76)90090-6`), and bridges it directly to five live modules on formula
balancing, Valiant depth reduction, DAG-to-tree resolution simulation, formula pebbling, and
tree-versus-DAG pebbling space.

## Architecture

1. `PNP.PV76DAGSeparatorAndDepthCore`: general fan-in-2 Boolean circuits (`FanIn2Circuit n`)
   over the full binary basis `B₂`, binary formulas (`BinFormula n`) with exact depth-preserving
   embedding and unwinding, the Paterson–Valiant two-player pebble game (`PVWin`, `PVWinIn`),
   the batch-query, cut-below, and shallow-prefix stripping combinators, the exact `≤ 2 * R + 1`
   game-to-circuit compiler (`pv_game_to_depth_circuit`), and Spira's `O(log L)` tree
   specialization (`pv_tree_log_rounds`, `spira_formula_balancing_via_pv_game`).
2. `PNP.PV76BoundedFanInCircuitSimCore`: the unconditional `O(C / log C)` Paterson–Valiant
   pebble-game strategy (`pvWinIn_edge_div_log` at `32 * e / Nat.log 2 e`, lifting to
   `pv76_pebble_game_size_div_log` at `75 * C / Nat.log 2 C` for every fan-in-2 DAG of size
   `C ≥ 4`), contrasted with the one-shot Valiant `msbDiff` cut-height bound
   (`pv_valiant_one_shot_bound`).
3. `PNP.PV76CircuitSizeNonlinearDepthTheorem`: the headline depth-compression theorem
   (`pv76_circuit_depth_le_size_div_log`, depth `≤ 160 * C / Nat.log 2 C`), the nonlinear
   size-versus-depth contrapositive (`pv76_circuit_size_nonlinear_in_depth`,
   `D * Nat.log 2 D ≤ 160 * C`), the linear-size-to-sublinear-depth barrier
   (`pv76_linear_size_implies_sublinear_depth`), the explicit sequential XOR-chain compression
   witness (`pv76_sequential_chain_witness`), the simultaneous Shannon size/depth lower bound
   (`pv76_shannon_depth_size_contrast`), and the formula-versus-DAG gap
   (`pv76_formula_vs_dag_depth_contrast`).
4. `PNP.CircuitSizeVsDepthPV76Atlas` (this module): five live cross-module bridges and the
   bundled master atlas `PV76CircuitSizeDepthAtlas`.

## Honest scope notes

- **Exact constants:** The formalized Paterson–Valiant pebble-game strategy achieves at most
  `75 * C / Nat.log 2 C` rounds on every fan-in-2 DAG of size `C ≥ 4`, compiling to an
  equivalent fan-in-2 Boolean circuit of depth at most `160 * C / Nat.log 2 C`, and yielding
  the size lower bound `D * Nat.log 2 D ≤ 160 * C` whenever `D = minCircuitDepth f ≥ 4`.
  These constants are explicit and unconditional, with zero `log log C` overhead; sharper
  asymptotic constants are not optimized here.
- **Exponential size of the shallow circuit:** Compiling an `R`-round Paterson–Valiant
  pebble-game strategy via parallel `ite` multiplexers produces a shallow circuit (in fact a
  formula) of depth `≤ 2 * R + 1` and size up to `3 ^ R = 2 ^ O(C / log C)`. Achieving
  *simultaneous* polynomial circuit size and `O(C / log C)` depth for arbitrary fan-in-2
  circuits remains an open problem in circuit complexity (in sharp contrast to formulas, where
  Spira and Buss achieve simultaneous polynomial size and `O(log L)` depth).
- **Non-uniform circuits vs. uniform Turing machines:** All theorems here concern non-uniform
  fan-in-2 Boolean circuits and finite index DAGs. Uniform Turing-machine time-space and
  alternation speedups such as Savitch's theorem and Dymond–Tompa
  (`DTIME(T) ⊆ ATIME(T / log T)`) are distinct uniform follow-ups outside the scope of this
  development.
-/

namespace PNP

namespace CircuitSizeVsDepthPV76Atlas

open PNP.BSIWGraphPebblingHardDAGCore
open PNP.BSIWNearOptimalDAGToTreeSim
open PNP.PV76DAGSeparatorAndDepthCore
open PNP.PV76BoundedFanInCircuitSimCore
open PNP.PV76CircuitSizeNonlinearDepthTheorem
open PNP.BasisFormulaBalancing
open PNP.GeneralFregeRobustness
open PNP.BussFormulaPebbling
open PNP.AlogtimeAndBFVP
open PNP.BenSassonTreeVsDAGSpaceCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Five live cross-module bridges -/

/-- **Bridge 1 (`PNP.BasisFormulaBalancing`):** contrasts arbitrary-basis dyadic formula
balancing (`O(log |φ|)` depth with polynomial formula size) alongside PV76's `O(log L)`
Spira tree specialization and `O(C / log C)` general-DAG depth compression. -/
theorem pv76_bridge_basis_formula_balancing :
    (∀ {B : ConnectiveSig} (φ : BasisForm B),
      (dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      (dyadicToBForm φ).bSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity) ∧
      ∀ ρ : Nat → Bool, (dyadicToBForm φ).bEval ρ = φ.eval ρ) ∧
    (∀ (n : Nat) (φ : BinFormula n),
      ∃ c' : FanIn2Circuit n, c'.depth ≤ 4 * Nat.log 2 φ.leaves + 11 ∧
        Computes c' φ.eval) ∧
    (∀ (n : Nat) (f : (Fin n → Bool) → Bool) (c : FanIn2Circuit n),
      Computes c f → 4 ≤ c.size →
      ∃ c' : FanIn2Circuit n, c'.depth ≤ 160 * c.size / Nat.log 2 c.size ∧ Computes c' f) :=
  ⟨fun φ => ⟨(dyadicToBForm_bounds φ).1, (dyadicToBForm_bounds φ).2,
      fun ρ => bEval_dyadicToBForm ρ φ⟩,
   fun _ φ => spira_formula_balancing_via_pv_game φ,
   fun _ _ c hc hC => pv76_circuit_depth_le_size_div_log c hc hC⟩

/-- **Bridge 2 (`PNP.BSIWGraphPebblingHardDAGCore`):** every fan-in-2 `PebDAG` `G` with
`G.numVerts ≥ 4` projects via `pebToIdxDAG G` to a fan-in-2 `IdxDAG` where Paterson–Valiant's
pebble game finishes in `≤ 75 * G.numVerts / Nat.log 2 G.numVerts` rounds, placed alongside
Valiant's one-shot depth reduction and topological black pebbling. -/
theorem pv76_bridge_bsiw_graph_pebbling (G : PebDAG) (hN : 4 ≤ G.numVerts) :
    PVWin (pebToIdxDAG G) ∅ G.sink.val (75 * G.numVerts / Nat.log 2 G.numVerts) ∧
    BlackPebblable G G.numVerts ∧
    (∀ r s, G.numVerts ≤ 2 ^ r → s ≤ r →
      ∃ (K : Finset Nat) (ht : Nat → Nat),
        K.card * (r - s + 1) ≤ 2 * s * G.numVerts ∧
          IsCutHeight (pebToIdxDAG G) K (2 ^ (r - s)) ht) :=
  ⟨pv76_pebble_game_size_div_log (pebToIdxDAG G) (pebPreds_length_le G) hN G.sink.val G.sink.isLt,
   blackPebblable_numVerts G,
   fun r s hr hs => pebDAG_valiant_depth_reduction G r hr s hs⟩

/-- **Bridge 3 (`PNP.BSIWNearOptimalDAGToTreeSim`):** every DAG-like resolution refutation `π`
of size `π.size ≥ 4` projects via `proofDAG π` to a fan-in-2 `IdxDAG` winnable in the
Paterson–Valiant pebble game in `≤ 75 * π.size / Nat.log 2 π.size` rounds, set beside the
BSIW Valiant-cut DAG-to-tree resolution simulation. -/
theorem pv76_bridge_bsiw_dag_to_tree_sim {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (hS : 4 ≤ π.size) :
    PVWin (proofDAG π) ∅ (π.size - 1) (75 * π.size / Nat.log 2 π.size) ∧
    (∀ r s, π.size ≤ 2 ^ r → s ≤ r →
      ∃ (T : TreeResProof cnf) (k : Nat),
        k * (r - s + 1) ≤ 2 * s * π.size ∧
          T.tree.leaves ≤ binSum n (k + 2 ^ (r - s))) :=
  ⟨pv76_pebble_game_size_div_log (proofDAG π) (proofDAG_preds_length_le π) hS (π.size - 1)
     (by dsimp [proofDAG]; omega),
   fun r s hr hs => bsiw_dagRes_to_treeRes_valiant π r s hr hs⟩

/-- **Bridge 4 (`PNP.BussFormulaPebblingCore`):** contrasts Buss's constructive formula pebbling
compilation (simultaneous linear circuit size `≤ 32 * F.size` and logarithmic depth
`≤ 10 * Nat.log2 F.size + 10`) with PV76's general-DAG `O(C / log C)` depth compression. -/
theorem pv76_bridge_buss_formula_pebbling :
    (∀ (n : Nat) (F : BoolFormula), F.WellFormed n →
      let C := bussToCircuit n F
      C.WellFormed ∧
      C.depth ≤ 10 * Nat.log2 F.size + 10 ∧
      C.gates.length ≤ 32 * F.size ∧
      ∀ x : PNP.OracleCircuit.Word, C.eval x = bfvpEvalWord x F) ∧
    (∀ (n : Nat) (f : (Fin n → Bool) → Bool),
      4 ≤ minCircuitDepth f →
      minCircuitDepth f * Nat.log 2 (minCircuitDepth f) ≤ 160 * minCircuitSize f) :=
  ⟨fun n F hv => by
     have h := buss_unbalanced_formula_to_log_depth_circuit n F hv
     exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
   fun _ f hD => pv76_minCircuitSize_nonlinear_in_depth f hD⟩

/-- **Bridge 5 (`PNP.BenSassonTreeVsDAGSpaceCore`):** applies Paterson–Valiant's `O(N / log N)`
pebble-game upper bound directly to Ben-Sasson's pyramid (`pyrPebDAG h`) and complete binary
tree (`treePebDAG h`) pebbling DAGs, paired with their `h ≤ s` black-pebbling lower bounds. -/
theorem pv76_bridge_bensasson_tree_vs_dag_space (h : Nat) (hh : 3 ≤ h) :
    let P := pyrPebDAG h (by omega)
    let T := treePebDAG h (by omega)
    PVWin (pebToIdxDAG P) ∅ P.sink.val (75 * P.numVerts / Nat.log 2 P.numVerts) ∧
    (∀ s, BlackPebReachDAG P s ∅ {P.sink} → h ≤ s) ∧
    PVWin (pebToIdxDAG T) ∅ T.sink.val (75 * T.numVerts / Nat.log 2 T.numVerts) ∧
    (∀ s, BlackPebReachDAG T s ∅ {T.sink} → h ≤ s) := by
  have hh1 : 1 ≤ h := by omega
  have hP4 : 4 ≤ (pyrPebDAG h hh1).numVerts := by
    have htri : (pyrPebDAG h hh1).numVerts = h * (h + 1) / 2 := rfl
    rw [htri]
    have hmul : 12 ≤ h * (h + 1) := by nlinarith
    omega
  have hT4 : 4 ≤ (treePebDAG h hh1).numVerts := by
    have hsz : (treePebDAG h hh1).numVerts = 2 ^ h - 1 := rfl
    rw [hsz]
    have hpow : 2 ^ 3 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    have h8 : 2 ^ 3 = 8 := by decide
    omega
  exact ⟨pv76_pebble_game_size_div_log (pebToIdxDAG (pyrPebDAG h hh1))
           (pebPreds_length_le _) hP4 _ (pyrPebDAG h hh1).sink.isLt,
         fun _ hr => pyrPebDAG_blackPeb_lb h hh1 hr,
         pv76_pebble_game_size_div_log (pebToIdxDAG (treePebDAG h hh1))
           (pebPreds_length_le _) hT4 _ (treePebDAG h hh1).sink.isLt,
         fun _ hr => treePebDAG_blackPeb_lb h hh1 hr⟩

/-! ## Section 2: Master bundled Paterson–Valiant (1976) atlas -/

/-- **Bundled Paterson–Valiant (1976) circuit size-versus-depth atlas:**
unifies the `O(C / log C)` pebble-game engine, the `O(C / log C)` depth compression theorem,
the `C(f) = Ω(D(f) log D(f))` nonlinearity theorem, the linear-size `O(n / log n)` barrier,
the explicit sequential XOR-chain compression witness, the simultaneous Shannon counting
lower bound, and all five live cross-module bridges. -/
def PV76CircuitSizeDepthAtlas : Prop :=
  -- 1. Core `O(C / log C)` Paterson–Valiant pebble-game strategy for all fan-in-2 DAGs (`C ≥ 4`).
  (∀ (G : IdxDAG), (∀ v, (G.preds v).length ≤ 2) → 4 ≤ G.size → ∀ t, t < G.size →
    PVWin G ∅ t (75 * G.size / Nat.log 2 G.size)) ∧
  -- 2. Headline depth compression: size `C ≥ 4` implies depth `≤ 160 * C / Nat.log 2 C`.
  (∀ (n : Nat) (f : (Fin n → Bool) → Bool) (c : FanIn2Circuit n),
    Computes c f → 4 ≤ c.size →
    ∃ c' : FanIn2Circuit n, c'.depth ≤ 160 * c.size / Nat.log 2 c.size ∧ Computes c' f) ∧
  -- 3. Headline nonlinearity: minimum depth `D ≥ 4` implies `D * Nat.log 2 D ≤ 160 * C`.
  (∀ (n : Nat) (f : (Fin n → Bool) → Bool),
    4 ≤ minCircuitDepth f →
    minCircuitDepth f * Nat.log 2 (minCircuitDepth f) ≤ 160 * minCircuitSize f) ∧
  -- 4. Linear size `≤ k * n` implies sublinear depth `≤ 160 * (k * n) / Nat.log 2 n`.
  (∀ (n k : Nat), 4 ≤ n → 1 ≤ k → ∀ (f : (Fin n → Bool) → Bool),
    HasCircuitSize f (k * n) → HasCircuitDepth f (160 * (k * n) / Nat.log 2 n)) ∧
  -- 5. Explicit sequential XOR-chain compression witness (`n ≥ 5`).
  (∀ n (hn : 5 ≤ n),
    let c := xorChainCircuit n (by omega)
    c.size = n - 1 ∧ c.depth = n - 1 ∧ Computes c (parityFun n) ∧
    (∃ cPV : FanIn2Circuit n,
      cPV.depth ≤ 160 * (n - 1) / Nat.log 2 (n - 1) ∧ Computes cPV (parityFun n)) ∧
    (∃ cTree : FanIn2Circuit n,
      cTree.depth ≤ Nat.log 2 n + 1 ∧ Computes cTree (parityFun n))) ∧
  -- 6. Simultaneous Shannon counting size (`> 2^n / (4n)`) and depth (`≥ n - log2 n - 4`) LB.
  (∀ n, 12 ≤ n →
    ∃ f : (Fin n → Bool) → Bool,
      2 ^ n / (4 * n) < minCircuitSize f ∧
      n - Nat.log 2 n - 4 ≤ minCircuitDepth f ∧
      minCircuitDepth f ≤ 2 * n) ∧
  -- 7. Live `PebDAG` bridge (PV76 + Valiant depth reduction + black pebbling).
  (∀ (G : PebDAG), 4 ≤ G.numVerts →
    PVWin (pebToIdxDAG G) ∅ G.sink.val (75 * G.numVerts / Nat.log 2 G.numVerts) ∧
    BlackPebblable G G.numVerts) ∧
  -- 8. Live DAG-resolution bridge (PV76 on `proofDAG π`).
  (∀ (n : Nat) (cnf : CNF n) (π : DAGResProof cnf), 4 ≤ π.size →
    PVWin (proofDAG π) ∅ (π.size - 1) (75 * π.size / Nat.log 2 π.size))

/-- Proof of the bundled Paterson–Valiant (1976) circuit size-versus-depth atlas. -/
theorem pv76_circuit_size_depth_atlas : PV76CircuitSizeDepthAtlas :=
  ⟨fun G hdeg hC t ht => pv76_pebble_game_size_div_log G hdeg hC t ht,
   fun _ _ c hc hC => pv76_circuit_depth_le_size_div_log c hc hC,
   fun _ f hD => pv76_minCircuitSize_nonlinear_in_depth f hD,
   fun _ _ hn hk f hlin => pv76_linear_size_implies_sublinear_depth hn hk f hlin,
   fun n hn => pv76_sequential_chain_witness n hn,
   fun n hn => pv76_shannon_depth_size_contrast n hn,
   fun G hN => ⟨(pv76_bridge_bsiw_graph_pebbling G hN).1,
     (pv76_bridge_bsiw_graph_pebbling G hN).2.1⟩,
   fun _ _ π hS => (pv76_bridge_bsiw_dag_to_tree_sim π hS).1⟩

end CircuitSizeVsDepthPV76Atlas

end PNP
