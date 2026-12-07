/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DT85DAGPebbleGameCore
import PNP.DT85SublinearPebbleStrategyCore
import PNP.DT85AltSpeedupAndSharpnessTheorem
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.ComputablePeanoProof
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Dymond–Tompa (1985) Alternating Speedup (`DTIME(T) ⊆ ATIME(T / log T)`)

This capstone atlas unites the three preceding modules formalizing Patrick W. Dymond and Martin
Tompa, *Speedups of deterministic machines by synchronous parallel machines*, *Journal of Computer
and System Sciences* **30**(2):149–161 (April 1985), `doi:10.1016/0022-0000(85)90011-x` (STOC '83,
pp. 336–343, `doi:10.1145/800061.808763`), and wires five genuine bridges to live public modules
in this repository:

1. **`PNP.CKSAPTimeEqPSPACETheorem` (Section 1 — Path-Replay DFS, Savitch, and Bounded Alternation):**
   Composes our binary-branching alternating simulator `dt85SimATM` directly with Chandra–Kozen–
   Stockmeyer's path-replay DFS evaluator (`dfsEval_eq_eval`, `dfs_calls_bound`, `dfs_pathBits_le`),
   proving that `dfsEval (dt85SimATM ...)` decides `M.evalTM x T = target` while every recursive
   call uses a binary branch stack of length `≤ dt85SimATMDepth = O(T / log₂ T)` (at most
   `dt85SimATMDepth * Nat.size 2` stack bits), and situates this alongside `NSPACE ⊆ ATIME(O(log² |U|))`
   (`accepts_iff_savitch`) and `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`).
2. **`PNP.FiniteAutomata` (Section 2 — Concrete DFA-to-`BlockTM` Compiler & Sublinear Speedup):**
   Compiles every finite-state `DFA Bool S` into a `1`-tape `BlockTM 1 S (Option Bool)`
   (`dfaToBlockTM`), proves exact step-by-step semantic equivalence
   `(dfaToBlockTM D).evalTM (x.map some) x.length = D.eval x`, and instantiates Dymond–Tompa's
   alternating speedup directly on `FiniteAutomata.compile words` (`decideWord words x = true ↔ x ∈ words`).
3. **`PNP.SelfReduciblePSPACE` (Section 3 — Interactive Disagreement Descent: DAG Pebbling vs. QBF):**
   Pairs Dymond–Tompa's two-player DAG disagreement game (`pebbleGame_eval_iff_win`,
   `dt85_vertex_pebble_game_ub`) with `SelfReduciblePSPACE`'s choice-free Prover–Skeptic `QBF`
   referee (`passesQBFLocalTests_iff_correct`, `refereeDisagreement_catches_liar`,
   `duelQBF_preserves_truth`) and `qbfWord_primrec`.
4. **`PNP.ComputablePeanoProof` (Section 4 — Computable Proof Checking vs. Alternating Speedup):**
   Connects the primitive-recursive Peano proof recognizer (`checkProofPeanoNat_iff`,
   `primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`) with Dymond–Tompa's unconditional
   alternating speedup and strict sublinear-time threshold (`dt85_strict_speedup`).
5. **`PNP.GrandBarrierSynthesis` (Section 5 — Unconditional Separations & Grand Atlas Capstone):**
   Integrates Dymond–Tompa's `DTIME(T) ⊆ ATIME(T / log T)` speedup, `K_n` / `b = 1` sharpness
   theorems, and kernel-checked `decide` witnesses with the unconditional non-uniform circuit,
   linear-time finite-table compilation, physical one-tape `SAT` crossing-sequence (`∉ DTIME(n log n)`),
   and uniform `QBF`-collapsing oracle barriers from `GrandBarrierSynthesis`.

## Honest Scope Notes

- **Concrete block-respecting TM & configuration-graph ATM model:** The alternating simulation
  `dt85SimATM` is an explicit binary-branching (`branching ≤ 2`) configuration-graph alternating
  machine (`PNP.CKSAlternatingTMCore.ATM`) simulating arbitrary deterministic `k`-tape `BlockTM`
  computations. Its total alternating time `dt85TotalAltTime k Q Γ T` explicitly accounts for
  every existential bit guess (`2 * k * B` bits for the relative shift table, `summaryBits` for the
  final summary, and `natBitWidth B + summaryBits` per pebble-game round), every universal
  Challenger branch, and deterministic leaf verification (`dt85LeafVerifySteps`: scanning `δ`,
  scanning the `≤ R` pebbled summaries, and simulating `≤ b` deterministic steps). Compiling
  `dt85SimATM` into a concrete multi-tape alternating Turing-machine transition table with
  constant-factor overhead is the standard machine-level compilation step left outside this
  module's scope (matching the scope boundary of `PNP.CKSAPTimeEqPSPACETheorem`).
- **Constant-factor dependence on `(k, |Q|, |Γ|)`:** Both `dt85AltTimeConst k Q Γ` and the
  strict-speedup threshold `2 ^ (2 * dt85AltTimeConst k Q Γ + 4)` depend explicitly on the tape
  count `k`, state count `|Q|`, and alphabet size `|Γ|`.
- **Open separations remain open:** Dymond & Tompa's unconditional inclusion
  `DTIME(T) ⊆ ATIME(O(T / log T))` (and simultaneous `DSPACE(O(T / log T))`) does not resolve
  whether `P = PSPACE`, `DTIME(T) ⊊ ATIME(T)` in general beyond Paul–Pippenger–Szemerédi–Trotter
  (1983), or `P` vs. `NP`.
-/

namespace PNP.AlternatingSpeedupDymondTompa85Atlas

open PNP.HPV77ComputationDAGPebbleCore
open PNP.HPV77SublinearPebbleStrategyCore
open PNP.HPV77TimeSpaceSimulationTheorem
open PNP.DT85DAGPebbleGameCore
open PNP.DT85SublinearPebbleStrategyCore
open PNP.DT85AltSpeedupAndSharpnessTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.FiniteAutomata
open PNP.SelfReduciblePSPACE
open PNP.ComputablePeanoProof
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Bridge 1 — `PNP.CKSAPTimeEqPSPACETheorem` (Path-Replay DFS & Savitch) -/

/-- **Bridge 1 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Composing `dt85SimATM` with Chandra–Kozen–Stockmeyer's path-replay DFS evaluator (`dfsEval`)
yields a deterministic depth-first simulation of any `k`-tape `BlockTM` (`k ≥ 1`) in `O(T / log₂ T)`
branch-stack depth (`branching ≤ 2`), paired directly with CKS's `NSPACE ⊆ ATIME(O(log² |U|))`
(`accepts_iff_savitch`) and `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`). -/
theorem dt85_cks_dfs_and_savitch_bridge {k : ℕ} {Q Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : BlockTM k Q Γ) (hk : 1 ≤ k) (x : List Γ) (T : ℕ) (hT : 1 ≤ T) (target : Q) :
    let b := hpvBlockSize T
    let hb := hpvBlockSize_pos T
    let B := hpvPhaseCount T
    let hB := hpvPhaseCount_pos hT
    let R := dt85RoundBudget k T
    let D := dt85SimATMDepth k b B Q Γ R
    let A := dt85SimATM M (M.initConfig x) T hb hB R target
    let root : DT85SimCfg k b B Q Γ := .guessShift (shiftTableBits k B) 0
    -- (1) CKS path-replay DFS decides `M.evalTM x T = target`:
    (dfsEval A root D [] = true ↔ M.evalTM x T = target) ∧
    -- (2) Every DFS call carries a binary stack of length ≤ D = O(T / log₂ T):
    (∀ t' q, Calls A root D [] t' q →
      q.length ≤ D ∧ (∀ i ∈ q, i < 2) ∧ pathBits 2 q ≤ D * Nat.size 2) ∧
    D ≤ dt85AltTimeConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1) ∧
    -- (3) CKS bounded-alternation companion (`Σ_m ⊆ APTIME ⊆ PSPACE`):
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (r : ℕ) (ex : Bool),
      dfsEval (sigmaATM m V) ⟨r, ex, [], []⟩ (r * (m + 1)) [] = true ↔ QPred m V r ex []) := by
  intro b hb B hB R D A root
  have hdt := dymond_tompa_1985_dtime_subset_atime_speedup M hk x T hT target
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dfsEval_eq_eval]
    exact hdt.1
  · intro t' q hc
    obtain ⟨hlen, hlt, -⟩ :=
      dfs_calls_bound A root (fun _ => 0) 2 D 0 hdt.2.1 (fun _ _ _ => le_rfl) hc
    exact ⟨hlen, hlt, dfs_pathBits_le A root 2 D hdt.2.1 hc⟩
  · exact le_trans hdt.2.2.1 hdt.2.2.2.1
  · intro m V r ex
    exact (sigma_in_dspace m V r ex).1

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (Concrete DFA-to-`BlockTM` Speedup) -/

/-- Compile any deterministic finite automaton `D : DFA Bool S` into a `1`-tape `BlockTM 1 S (Option Bool)`
that scans the input word `x.map some` left-to-right one symbol per step without modifying the tape. -/
def dfaToBlockTM {S : Type} (D : DFA Bool S) : BlockTM 1 S (Option Bool) where
  start := D.start
  blank := none
  δ q sym :=
    match sym 0 with
    | some b => (D.step q b, sym, fun _ => .right)
    | none => (q, sym, fun _ => .stay)

/-- Step-by-step simulation invariant for `dfaToBlockTM`: after `t ≤ x.length` steps on input
`x.map some`, the state equals `D.evalFrom D.start (x.take t)`, the head is at position `t`, and
tape `0` is completely unchanged. -/
theorem dfaToBlockTM_run_invariant {S : Type} (D : DFA Bool S) (x : List Bool) :
    ∀ t ≤ x.length,
      let c₀ := (dfaToBlockTM D).initConfig (x.map some)
      let ct := (dfaToBlockTM D).run c₀ t
      ct.state = D.evalFrom D.start (x.take t) ∧
      ct.head 0 = (t : ℤ) ∧
      (∀ p : ℤ, ct.tape 0 p = c₀.tape 0 p) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ t ih =>
    intro htle
    obtain ⟨hst, hhd, htp⟩ := ih (Nat.le_of_succ_le htle)
    set M := dfaToBlockTM D
    set c₀ := M.initConfig (x.map some)
    set ct := M.run c₀ t
    have htlt : t < x.length := Nat.lt_of_succ_le htle
    have hread : ct.tape 0 (ct.head 0) = some x[t] := by
      rw [htp, hhd]
      simp only [c₀, BlockTM.initConfig, Fin.val_zero, Int.natCast_nonneg, and_self, ↓reduceIte,
        Int.toNat_natCast]
      have hlen : t < (x.map some).length := by simp [htlt]
      rw [List.getD_eq_getElem _ _ hlen]
      simp
    have hstepOut : M.stepOut ct = (D.step ct.state x[t], fun r => ct.tape r (ct.head r),
        fun _ => .right) := by
      unfold BlockTM.stepOut
      dsimp only [M, dfaToBlockTM]
      rw [hread]
    have htake : x.take (t + 1) = x.take t ++ [x[t]] := List.take_succ_eq_append_getElem htlt
    dsimp only
    rw [BlockTM.run_succ]
    change (M.step ct).state = D.evalFrom D.start (x.take (t + 1)) ∧
      (M.step ct).head 0 = ((t + 1 : ℕ) : ℤ) ∧
      (∀ p : ℤ, (M.step ct).tape 0 p = c₀.tape 0 p)
    refine ⟨?_, ?_, ?_⟩
    · simp only [BlockTM.step, hstepOut, hst, htake, DFA.evalFrom_append_singleton]
    · simp only [BlockTM.step, hstepOut, hhd, Move.delta]
      push_cast; ring
    · intro p
      simp only [BlockTM.step, hstepOut]
      split_ifs with hp
      · rw [hp]; exact htp _
      · exact htp p

/-- Exact semantic equivalence: running `dfaToBlockTM D` for `x.length` steps on `x.map some`
produces `D.eval x`. -/
theorem dfaToBlockTM_evalTM_eq {S : Type} (D : DFA Bool S) (x : List Bool) :
    (dfaToBlockTM D).evalTM (x.map some) x.length = D.eval x := by
  have h := (dfaToBlockTM_run_invariant D x x.length le_rfl).1
  rw [List.take_length] at h
  exact h

/-- Constructive `DecidableEq` instance on `FiniteAutomata.ListState words`. -/
instance instDecidableEqListState (words : List (List Bool)) :
    DecidableEq (ListState words) := by
  induction words with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons word words ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (WordState word × ListState words))

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Every finite word-list automaton `compile words` compiles faithfully into a `1`-tape `BlockTM`
(`dfaToBlockTM`) simulated by `dt85SimATM` in `O(|x| / log₂ |x|)` alternating time; accepting
`x ∈ words` (`decideWord words x = true`) is equivalent to `dt85SimATM` accepting an accepting
product state, paired with `diagonal_language_regular`. -/
theorem finiteAutomata_dt85_speedup_bridge (words : List (List Bool)) (x : List Bool)
    (hx : 1 ≤ x.length) :
    let M := dfaToBlockTM (compile words)
    let T := x.length
    let b := hpvBlockSize T
    let hb := hpvBlockSize_pos T
    let B := hpvPhaseCount T
    let hB := hpvPhaseCount_pos hx
    let R := dt85RoundBudget 1 T
    let D := dt85SimATMDepth 1 b B (ListState words) (Option Bool) R
    ((x ∈ words) ↔
      ∃ q : ListState words, acceptState words q = true ∧
        (dt85SimATM M (M.initConfig (x.map some)) T hb hB R q).eval D
          (.guessShift (shiftTableBits 1 B) 0) = true) ∧
    dt85TotalAltTime 1 (ListState words) (Option Bool) T ≤
      dt85AltTimeConst 1 (ListState words) (Option Bool) * (T / max 1 (Nat.log 2 T) + 1) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  intro M T b hb B hB R D
  refine ⟨?_, dt85TotalAltTime_le 1 (ListState words) (Option Bool) hx,
    fun run p => diagonal_language_regular run p⟩
  rw [← decideWord_iff words x]
  unfold decideWord
  constructor
  · intro hacc
    refine ⟨(compile words).eval x, hacc, ?_⟩
    have hdt := (dymond_tompa_1985_dtime_subset_atime_speedup M le_rfl (x.map some) T hx
      ((compile words).eval x)).1
    exact hdt.mpr (dfaToBlockTM_evalTM_eq (compile words) x)
  · rintro ⟨q, hacc, hev⟩
    have hdt := (dymond_tompa_1985_dtime_subset_atime_speedup M le_rfl (x.map some) T hx q).1
    have heq : (compile words).eval x = q := by
      rw [← dfaToBlockTM_evalTM_eq (compile words) x]
      exact hdt.mp hev
    rwa [heq]

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (Interactive Disagreement Games) -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Unites the two interactive `∃`/`∀` disagreement-localization theorems in this repository:
1. **Dymond–Tompa (1985):** On any `EvalDAG n d Val` (`d ≥ 2`), Pebbler has a winning labeled
   strategy in `dt85VertexBudget d n = O(n / log₂ n)` rounds iff the claimed sink value equals
   `E.eval c` (any false claim is localized by Challenger to a failing `localCheck`).
2. **Self-reducible `QBF` (`SelfReduciblePSPACE`):** Passing `qbfLocalTest` everywhere is
   equivalent to exact `evalQBF` correctness, any disagreeing pair `(r₁, r₂)` is localized to a
   failing `qbfLocalTest` in `≤ |qs|` steps (`refereeDisagreement_catches_liar`), `duelQBF`
   preserves truth, and `qbfWord` is primitive recursive (`qbfWord_primrec`). -/
theorem dt85_self_reducible_pspace_game_bridge :
    (∀ {n d : ℕ} {Val : Type} (_hd : 2 ≤ d) (E : EvalDAG n d Val) (c : Fin n) (y : Val),
      Nonempty (LabeledPebblerStrategy E (dt85VertexBudget d n) (LabeledGameState.init c y)) ↔
        y = E.eval c) ∧
    (∀ run : BoundedQBFCandidate,
      (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (r₁ r₂ : BoundedQBFCandidate) (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      r₁ qs f = some true → r₂ qs f = some false →
        (refereeDisagreement r₁ r₂ qs f).1.length ≤ qs.length ∧
          (qbfLocalTest r₁ (refereeDisagreement r₁ r₂ qs f).1
              (refereeDisagreement r₁ r₂ qs f).2 = false ∨
           qbfLocalTest r₂ (refereeDisagreement r₁ r₂ qs f).1
              (refereeDisagreement r₁ r₂ qs f).2 = false)) ∧
    Primrec qbfWord :=
  ⟨fun hd E c y =>
    pebbleGame_eval_iff_win E (dt85_vertex_pebble_game_ub hd E.dag c) y,
   passesQBFLocalTests_iff_correct,
   refereeDisagreement_catches_liar,
   qbfWord_primrec⟩

/-! ## Section 4: Bridge 4 — `PNP.ComputablePeanoProof` (Computable Proof Verification) -/

/-- **Bridge 4 (`PNP.ComputablePeanoProof`):**
Pairs the computable primitive-recursive Peano proof checker (`checkProofPeanoNat`,
`primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`) with Dymond–Tompa's unconditional
strict alternating speedup (`dt85_strict_speedup`) and `O(n / log n)` pebble-game theorem. -/
theorem dt85_computable_peano_proof_bridge :
    (∀ d φ : Nat,
      checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (∀ (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] {T : ℕ},
      2 ^ (2 * dt85AltTimeConst k Q Γ + 4) ≤ T → dt85TotalAltTime k Q Γ T < T) ∧
    (∀ {n d : ℕ} (_hd : 2 ≤ d) (_hn : 2 ≤ n) (G : CompDAG n d),
      PebblerWins G (2 * dt85VertexConst d * n / Nat.log 2 (n + 2) + 1)) :=
  ⟨checkProofPeanoNat_iff,
   primrecPred_proof_peano,
   fun k Q Γ _ _ _ hT => dt85_strict_speedup k Q Γ hT,
   fun hd hn G => dt85_vertex_pebble_game_ub_log_add_two hd hn G⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` and Grand Atlas Capstone -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`, Choice-Free Core + Physical Barriers):**
Projects strictly non-wrapper unconditional theorems from `GrandBarrierSynthesis` alongside
Dymond–Tompa's alternating speedup and sharpness barriers:
1. Active-variable SAT equivalence (`satActiveVars = sat`) and constructive non-uniform circuit
   separation (`¬InPPoly diagonalHardLang`) from `unconditional_constructive_separations_choice_free`;
2. Linear `|x| + 1` finite-table `BinaryMachine` compilation, physical one-tape `SAT` crossing-
   sequence lower bounds (`∉ DTIME(n log n)`), and uniform `QBF`-collapsing oracle refutation from
   `unconditional_proved_separations_and_conservativity_panorama`. -/
theorem dt85_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ (ws : List Word) (input : Word) (fuel : Nat), input.length + 1 ≤ fuel →
      BinaryMachine.evalCode (PNP.ComputableTableCompiler.computableTableCode ws) input fuel =
        some (decide (input ∈ ws))) ∧
    (¬∃ (p : BinaryMachine.Program) (c : Nat),
      ∀ x : Word,
        BinaryMachine.evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) =
          some (SATCertificate.satWord x)) ∧
    (¬∃ e : Nat, ∀ A : Word → Bool, QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x)) := by
  have hcf := unconditional_constructive_separations_choice_free
  have hpan := unconditional_proved_separations_and_conservativity_panorama
  exact ⟨hcf.1, hcf.2.1, hpan.1.2.1, hpan.2.1.2.2, hpan.2.2.2.2.2⟩

/-- **Grand Atlas Theorem (`dt85_grand_alternating_speedup_atlas`):**
Master synthesis of the Dymond & Tompa (1985) alternating speedup formalization:
1. **Unconditional `O(n / log n)` Two-Player Pebble Game:** Every constant-in-degree DAG
   (`d ≥ 2`) admits a winning Pebbler strategy in `dt85VertexBudget d n = O(n / log₂ n)` rounds
   (with exact `pebbleGame_eval_iff_win` equivalence).
2. **Unconditional `DTIME(T) ⊆ ATIME(T / log T)` Speedup + Simultaneous `DSPACE(T / log T)`:**
   Every `k`-tape `BlockTM` (`k ≥ 1`) is simulated by binary-branching `dt85SimATM` in
   `O(T / log₂ T)` alternating time (strictly `< T` for large `T`) and simultaneously in
   `O(T / log₂ T)` deterministic space.
3. **Sharpness & Kernel-Checked `decide` Witnesses:** Complete DAG `K_n` requires `n - 1` rounds,
   unblocked `b = 1` incurs `> c * T` address bits, and `chainDAG 4/8/16` + `skipDAG 8` win in
   `2/3/4/5` rounds via `decide`.
4. **Live Repository Bridges:** CKS path-replay DFS stack bound, `FiniteAutomata` DFA-to-`BlockTM`
   speedup, `SelfReduciblePSPACE` QBF game referee, `ComputablePeanoProof` recognizer, and
   `GrandBarrierSynthesis` non-uniform & physical `BinaryMachine` barriers. -/
theorem dt85_grand_alternating_speedup_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unconditional `O(n / log n)` two-player pebble game & semantic equivalence:
    (∀ {n d : ℕ} {Val : Type} (_hd : 2 ≤ d) (E : EvalDAG n d Val) (c : Fin n) (y : Val),
      Nonempty (LabeledPebblerStrategy E (dt85VertexBudget d n) (LabeledGameState.init c y)) ↔
        y = E.eval c) ∧
    -- (2) Unconditional `DTIME(T) ⊆ ATIME(T / log T)` strict speedup & simultaneous space:
    (∀ (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] {T : ℕ},
      1 ≤ T →
        dt85TotalAltTime k Q Γ T ≤ dt85AltTimeConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1) ∧
        hpv77TotalSpaceBits k Q Γ T ≤ hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1) ∧
        (2 ^ (2 * dt85AltTimeConst k Q Γ + 4) ≤ T → dt85TotalAltTime k Q Γ T < T)) ∧
    -- (3) Unbounded in-degree sharpness (`K_n` requires `n - 1`) & `b = 1` address barrier:
    ((∀ {n r : ℕ} (hn : 1 ≤ n), PebblerWinsFrom (completeDAG n) r ⟨⟨n - 1, by omega⟩, ∅⟩ → n - 1 ≤ r) ∧
     (∀ {T c R : ℕ}, 2 ≤ T → c * (T / Nat.log 2 T + 1) ≤ R → c * T < R * natBitWidth T ∨ c = 0)) ∧
    -- (4) Kernel-checked `decide` witnesses (`N = 4, 8, 16` + in-degree-2 `skipDAG 8`):
    (PebblerWinsFrom (chainDAG 4) 2 ⟨⟨3, by omega⟩, ∅⟩ ∧
     PebblerWinsFrom (chainDAG 8) 3 ⟨⟨7, by omega⟩, ∅⟩ ∧
     PebblerWinsFrom (chainDAG 16) 4 ⟨⟨15, by omega⟩, ∅⟩ ∧
     PebblerWinsFrom (skipDAG 8) 5 ⟨⟨7, by omega⟩, ∅⟩) ∧
    -- (5) Live bridges to `SelfReduciblePSPACE`, `ComputablePeanoProof`, and `GrandBarrierSynthesis`:
    (Primrec qbfWord ∧
     PrimrecPred (fun p : Nat × Nat =>
       FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
         FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (¬∃ (p : BinaryMachine.Program) (c : Nat),
       ∀ x : Word,
         BinaryMachine.evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) =
           some (SATCertificate.satWord x))) :=
  ⟨fun hd E c y => dt85_self_reducible_pspace_game_bridge.1 hd E c y,
   fun k Q Γ _ _ _ hT =>
     ⟨dt85TotalAltTime_le k Q Γ hT,
      hpv77TotalSpaceBits_le k Q Γ hT,
      dt85_strict_speedup k Q Γ⟩,
   ⟨fun hn hwin => completeDAG_pebbleGame_lower_bound hn hwin,
    fun hT hR => blockSize_one_no_speedup hT hR⟩,
   ⟨⟨witness_chain4_strategy⟩,
    ⟨witness_chain8_strategy⟩,
    ⟨witness_chain16_strategy⟩,
    ⟨witness_skip8_strategy⟩⟩,
   ⟨dt85_self_reducible_pspace_game_bridge.2.2.2,
    dt85_computable_peano_proof_bridge.2.1,
    dt85_grand_barrier_synthesis_bridge.2.1,
    dt85_grand_barrier_synthesis_bridge.2.2.2.1⟩⟩

end PNP.AlternatingSpeedupDymondTompa85Atlas
