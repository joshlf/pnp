/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Kildall73SemilatticeCFGCore
import PNP.Kildall73WorklistMFPAndMOPCore
import PNP.Kildall73DistributiveCoincidenceTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

set_option autoImplicit false

/-!
# Kildall (1973) Synthesis Atlas: Unified Dataflow Analysis Framework

This synthesis atlas unifies our four-module formalization of Gary A. Kildall,
*"A unified approach to global program optimization"*, *Proceedings of the 1st Annual ACM
SIGACT-SIGPLAN Symposium on Principles of Programming Languages (POPL '73)*, pp. 194–206 (1973),
`doi:10.1145/512927.512945`, and establishes five genuine structural bridges to live modules
of this repository:

1. **DFA Reachability as Distributive Boolean Dataflow (`PNP.FiniteAutomata`):**
   Constructs `dfaReachDF M alphabet` over `mayBitSetLat 1` for any finite automaton `DFA α (Fin n)`
   and proves the exact structural equivalence
   `(mfp (dfaReachDF M alphabet) q) 0 = true ↔ ∃ w, (∀ a ∈ w, a ∈ alphabet) ∧ M.eval w = q`
   (`dfaReach_mfp_iff_eval`), paired with `compile_accepts`, `decideWord_iff`, and
   `diagonal_language_regular`.
2. **Configuration-Graph Reachability and Monotone Fixed-Point Labeling (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Constructs `atmReachDF M q₀` for any finite-state alternating configuration graph `ATM (Fin n)`
   and proves the exact equivalence
   `(mfp (atmReachDF M q₀) q) 0 = true ↔ ∃ k, M.Reach k q₀ q` (`atmReach_mfp_iff_reach`),
   connecting Kildall's finite-height worklist convergence with CKS81's bottom-up fixed-point
   labeling (`mem_labels`, `eval_iff_path_of_nondet`, `alogspace_subset_p_fixpoint`, `qbfATM_eval`).
3. **Distributive Bitvector Coincidence and Verified Encodings (`PNP.SelfReduciblePSPACE`):**
   Pairs Kildall's distributive `MFP = MOP` coincidence across cyclic Reaching Definitions,
   backward Live Variables, and must-analysis Available Expressions with verified `OracleQBF`
   codec soundness (`parseOracleQBF_encodeOracleQBF`, `parseOracleQBF_sound`,
   `qbfOracleSatBool_iff_sat`).
4. **Path-Transfer Composition and Space-Bounded Trajectory Splitting (`PNP.SATTimeSpaceTradeoff`):**
   Pairs Kildall's path-transfer composition law (`pathTransfer_append`), `|V| · H` strict
   lattice-update bound (`kildallWorklist_updates_le`), and worklist–iteration agreement
   (`mfp_eq_kildallIter`) with exact space-bounded trajectory splitting (`stepNSpace_add`,
   `steps_split_waypoints`, `indirect_diag_ceiling_barrier`).
5. **Distributivity Sharpness and Complexity Boundaries (`PNP.GrandBarrierSynthesis`):**
   Pairs Kildall's strict `MFP < MOP` Constant Propagation sharpness theorem
   (`kildall_nondistributive_sharpness`) with the seven-way equivalence characterizing
   `¬ SATCertificate.InP SATCertificate.satWord` (`seven_way_not_inP_satWord_equivalence`).

## Historical Credit and Prior Art

- **Gary A. Kildall (1973, POPL '73, `doi:10.1145/512927.512945`):** Formulated the unified
  meet-semilattice dataflow framework, worklist algorithm, general soundness (`MFP ≤ MOP`),
  distributive coincidence (`MFP = MOP`), and constant-propagation non-distributivity.
- **John B. Kam & Jeffrey D. Ullman (1977):** Extended the theory to general monotone frameworks,
  proved undecidability of `MOP` in general, and characterized iterative convergence rates.
- **Prior Mechanizations:** Kildall's worklist algorithm and dataflow analyses have been
  mechanized in CompCert (`backend/Kildall.v`) and Isabelle/HOL (`Jinja`/`DataFlow`), among
  other verified compiler frameworks.

## Honest Scope Notes

- Our `MeetSemilattice` requires an explicit finite descending-chain height function
  `height : L → Nat`, matching finite-height domains (constant propagation, bitvectors, finite
  products) and yielding concrete `|V| · H` strict-update and round-iteration bounds. Infinite
  descending chains requiring widening/narrowing (Cousot & Cousot 1977 abstract interpretation)
  are outside the scope of Kildall's finite-chain framework.
- `kildall_distributive_coincidence` assumes Kildall's flow-graph reachability hypothesis
  `cfg.AllReachable` (so `f ⊤ = ⊤` is not required, covering gen/kill bitvector analyses);
  `kildall_distributive_coincidence_topPreserving` covers arbitrary (possibly disconnected) CFGs
  when every edge transfer preserves `⊤`, as used in our DFA and ATM reachability bridges.
-/

namespace PNP.DataflowAnalysisKildall73Atlas

open PNP.Kildall73SemilatticeCFGCore
open PNP.Kildall73WorklistMFPAndMOPCore
open PNP.Kildall73DistributiveCoincidenceTheorem

/-! ## Section 1: Bridge 1 (`PNP.FiniteAutomata`) — DFA Reachability as Boolean Dataflow -/

/-- Induce a finite CFG on `Fin n` from a deterministic finite automaton `M : DFA α (Fin n)`
and a finite input alphabet list `alphabet : List α`. -/
def dfaCFG {α : Type} {n : Nat} (M : DFA α (Fin n)) (alphabet : List α) : CFG n where
  entry := M.start
  succs q := alphabet.map (fun a => M.step q a)

/-- Distributive Boolean reachability dataflow framework for a finite automaton `M : DFA α (Fin n)`
over `mayBitSetLat 1` (`true` = reachable from `M.start`, `false` = `⊤` = unreachable). -/
def dfaReachDF {α : Type} {n : Nat} (M : DFA α (Fin n)) (alphabet : List α) :
    DataflowFramework n (BitSet 1) where
  lat := mayBitSetLat 1
  cfg := dfaCFG M alphabet
  transfer _ _ s := s
  entryFact _ := true

/-- Identity transfer on `mayBitSetLat 1` is distributive. -/
theorem dfaReachDF_isDistributive {α : Type} {n : Nat}
    (M : DFA α (Fin n)) (alphabet : List α) :
    (dfaReachDF M alphabet).IsDistributive :=
  fun _ _ _ _ _ => rfl

/-- Identity transfer on `dfaReachDF` preserves `⊤`, so `MFP = MOP` holds even for DFAs with
unreachable states. -/
theorem dfaReachDF_mfp_eq_mop {α : Type} {n : Nat}
    (M : DFA α (Fin n)) (alphabet : List α) (q : Fin n) :
    mfp (dfaReachDF M alphabet) q = (dfaReachDF M alphabet).mop q :=
  kildall_distributive_coincidence_topPreserving (dfaReachDF M alphabet)
    (dfaReachDF_isDistributive M alphabet) (fun _ _ _ => rfl) q

/-- Identity path transfer in `dfaReachDF` leaves the entry fact unchanged along every path. -/
theorem dfaReachDF_pathTransfer {α : Type} {n : Nat}
    (M : DFA α (Fin n)) (alphabet : List α) {u v : Fin n}
    (p : CFGPath (dfaReachDF M alphabet).cfg u v) (s : BitSet 1) :
    (dfaReachDF M alphabet).pathTransfer p s = s := by
  induction p with
  | nil => rfl
  | snoc _ _ ih =>
    rw [DataflowFramework.pathTransfer_snoc]
    exact ih

/-- Exact path correspondence between `dfaCFG M alphabet` and DFA word evaluation `M.eval`. -/
theorem dfaReach_path_iff_eval {α : Type} {n : Nat}
    (M : DFA α (Fin n)) (alphabet : List α) (q : Fin n) :
    (dfaCFG M alphabet).Reachable q ↔
      ∃ w : List α, (∀ a ∈ w, a ∈ alphabet) ∧ M.eval w = q := by
  constructor
  · intro ⟨p⟩
    induction p with
    | nil =>
      exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
    | @snoc v w _ hedge ih =>
      obtain ⟨word, hmem, heval⟩ := ih
      obtain ⟨a, ha, hstep⟩ := List.mem_map.mp hedge
      refine ⟨word ++ [a], ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hxw | hxa
        · exact hmem x hxw
        · simp only [List.mem_singleton] at hxa
          subst hxa; exact ha
      · rw [DFA.eval, DFA.evalFrom_append_singleton, ← DFA.eval, heval, hstep]
  · intro ⟨w, hmem, heval⟩
    induction w using List.reverseRecOn generalizing q with
    | nil =>
      have hq : M.start = q := heval
      subst hq
      exact ⟨.nil⟩
    | append_singleton ws a ih =>
      have hws_mem : ∀ x ∈ ws, x ∈ alphabet :=
        fun x hx => hmem x (List.mem_append_left [a] hx)
      have ha_mem : a ∈ alphabet := hmem a (List.mem_append_right ws (List.mem_singleton_self a))
      obtain ⟨p⟩ := ih (M.eval ws) hws_mem rfl
      have hedge : (dfaCFG M alphabet).HasEdge (M.eval ws) q := by
        change q ∈ alphabet.map (fun b => M.step (M.eval ws) b)
        refine List.mem_map.mpr ⟨a, ha_mem, ?_⟩
        rw [DFA.eval, DFA.evalFrom_append_singleton] at heval
        exact heval
      exact ⟨.snoc p hedge⟩

/-- **Exact DFA Reachability via Kildall's Worklist:** `mfp (dfaReachDF M alphabet) q 0 = true`
if and only if state `q` is reachable in `M` by some word over `alphabet`. -/
theorem dfaReach_mfp_iff_eval {α : Type} {n : Nat}
    (M : DFA α (Fin n)) (alphabet : List α) (q : Fin n) :
    (mfp (dfaReachDF M alphabet) q) ⟨0, by decide⟩ = true ↔
      ∃ w : List α, (∀ a ∈ w, a ∈ alphabet) ∧ M.eval w = q := by
  rw [dfaReachDF_mfp_eq_mop M alphabet q, ← dfaReach_path_iff_eval M alphabet q]
  constructor
  · intro htrue
    by_contra hunreach
    have htop := (dfaReachDF M alphabet).mop_unreachable hunreach
    rw [htop] at htrue
    exact Bool.false_ne_true htrue
  · intro ⟨p⟩
    let p' : CFGPath (dfaReachDF M alphabet).cfg (dfaReachDF M alphabet).cfg.entry q := p
    have hle := (dfaReachDF M alphabet).mop_le_pathTransfer p'
    rw [dfaReachDF_pathTransfer M alphabet p'] at hle
    exact hle ⟨0, by decide⟩ rfl

/-- **Bridge 1 (`PNP.FiniteAutomata`):** combines exact DFA reachability via Kildall's
distributive Boolean worklist (`dfaReach_mfp_iff_eval`) with verified finite-list-to-DFA
compilation (`compile_accepts`, `decideWord_iff`, `diagonal_language_regular`). -/
theorem kildall73_finite_automata_bridge :
    (∀ {α : Type} {n : Nat} (M : DFA α (Fin n)) (alphabet : List α) (q : Fin n),
      (mfp (dfaReachDF M alphabet) q) ⟨0, by decide⟩ = true ↔
        ∃ w : List α, (∀ a ∈ w, a ∈ alphabet) ∧ M.eval w = q) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
        Language Bool)) :=
  ⟨fun M alphabet q => dfaReach_mfp_iff_eval M alphabet q,
   fun words input => PNP.FiniteAutomata.compile_accepts words input,
   fun words input => PNP.FiniteAutomata.decideWord_iff words input,
   fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-! ## Section 2: Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`) — ATM Configuration Reachability -/

/-- Induce a finite CFG on `Fin n` from an alternating machine `M : ATM (Fin n)` starting at
`q₀`, keeping transitions out of active (`exist` or `univ`) configurations. -/
def atmCFG {n : Nat} (M : PNP.CKSAlternatingTMCore.ATM (Fin n)) (q₀ : Fin n) : CFG n where
  entry := q₀
  succs q := if (M.mode q).IsActive then M.next q else []

/-- Distributive Boolean reachability dataflow framework for an alternating configuration graph
`M : ATM (Fin n)` starting at `q₀`. -/
def atmReachDF {n : Nat} (M : PNP.CKSAlternatingTMCore.ATM (Fin n)) (q₀ : Fin n) :
    DataflowFramework n (BitSet 1) where
  lat := mayBitSetLat 1
  cfg := atmCFG M q₀
  transfer _ _ s := s
  entryFact _ := true

/-- Helper: `ATM.Reach` is transitive under step-count addition. -/
theorem atm_reach_trans {C : Type} {M : PNP.CKSAlternatingTMCore.ATM C}
    {a b c : C} {k₁ k₂ : Nat}
    (h₁ : M.Reach k₁ a b) (h₂ : M.Reach k₂ b c) :
    M.Reach (k₁ + k₂) a c := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hact hnext _ ih =>
    rw [Nat.succ_add]
    exact .step hact hnext (ih h₂)

/-- Exact correspondence between CFG reachability in `atmCFG M q₀` and CKS81 `ATM.Reach`. -/
theorem atmCFG_reachable_iff_reach {n : Nat}
    (M : PNP.CKSAlternatingTMCore.ATM (Fin n)) (q₀ q : Fin n) :
    (atmCFG M q₀).Reachable q ↔ ∃ k : Nat, M.Reach k q₀ q := by
  constructor
  · intro ⟨p⟩
    induction p with
    | nil => exact ⟨0, .refl q₀⟩
    | @snoc v w _ hedge ih =>
      obtain ⟨k, hk⟩ := ih
      change w ∈ (if (M.mode v).IsActive then M.next v else []) at hedge
      by_cases hact : (M.mode v).IsActive
      · simp only [hact, ↓reduceIte] at hedge
        exact ⟨k + 1, atm_reach_trans hk (.step hact hedge (.refl w))⟩
      · simp only [hact, ↓reduceIte] at hedge
        exact False.elim (List.not_mem_nil hedge)
  · intro ⟨k, hreach⟩
    induction hreach with
    | refl _ => exact ⟨.nil⟩
    | @step c d e _ hact hnext _ ih =>
      obtain ⟨p⟩ := ih
      have hedge : (atmCFG M d).HasEdge c d := by
        change d ∈ (if (M.mode c).IsActive then M.next c else [])
        simp only [hact, ↓reduceIte]
        exact hnext
      have hconv : ∀ {u v : Fin n},
          CFGPath (atmCFG M d) u v → CFGPath (atmCFG M c) u v := by
        intro u v path
        induction path with
        | nil => exact .nil
        | snoc _ he ihp => exact .snoc ihp he
      exact ⟨CFGPath.cons hedge (hconv p)⟩

/-- **Exact CKS81 Configuration-Graph Reachability via Kildall's Worklist:**
`mfp (atmReachDF M q₀) q 0 = true ↔ ∃ k, M.Reach k q₀ q`. -/
theorem atmReach_mfp_iff_reach {n : Nat}
    (M : PNP.CKSAlternatingTMCore.ATM (Fin n)) (q₀ q : Fin n) :
    (mfp (atmReachDF M q₀) q) ⟨0, by decide⟩ = true ↔ ∃ k : Nat, M.Reach k q₀ q := by
  have hcoinc : mfp (atmReachDF M q₀) q = (atmReachDF M q₀).mop q :=
    kildall_distributive_coincidence_topPreserving (atmReachDF M q₀)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) q
  rw [hcoinc, ← atmCFG_reachable_iff_reach M q₀ q]
  constructor
  · intro htrue
    by_contra hunreach
    have htop := (atmReachDF M q₀).mop_unreachable hunreach
    rw [htop] at htrue
    exact Bool.false_ne_true htrue
  · intro ⟨p⟩
    let p' : CFGPath (atmReachDF M q₀).cfg (atmReachDF M q₀).cfg.entry q := p
    have hle := (atmReachDF M q₀).mop_le_pathTransfer p'
    have hpt : ∀ {u v : Fin n} (path : CFGPath (atmReachDF M q₀).cfg u v) (s : BitSet 1),
        (atmReachDF M q₀).pathTransfer path s = s := by
      intro u v path s
      induction path with
      | nil => rfl
      | snoc _ _ ih =>
        rw [DataflowFramework.pathTransfer_snoc]
        exact ih
    rw [hpt p'] at hle
    exact hle ⟨0, by decide⟩ rfl

/-- **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** connects Kildall's Boolean reachability
worklist (`atmReach_mfp_iff_reach`) and general monotone soundness (`kildall_mfp_le_mop`)
with CKS81's bottom-up fixed-point labeling (`mem_labels`), nondeterministic path equivalence
(`eval_iff_path_of_nondet`), and `QBF` alternating evaluation (`qbfATM_eval`). -/
theorem kildall73_cks81_alternation_bridge :
    (∀ {n : Nat} (M : PNP.CKSAlternatingTMCore.ATM (Fin n)) (q₀ q : Fin n),
      (mfp (atmReachDF M q₀) q) ⟨0, by decide⟩ = true ↔ ∃ k : Nat, M.Reach k q₀ q) ∧
    (∀ {C : Type} [DecidableEq C] (M : PNP.CKSAlternatingTMCore.ATM C)
      (U : Finset C) (i : Nat) (c : C),
      c ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels M U i ↔
        (PNP.CKSAlternatingTimeVsSpaceCore.restrictSet M U).eval i c = true) ∧
    (∀ {C : Type} {M : PNP.CKSAlternatingTMCore.ATM C},
      M.IsNondet → ∀ {t : Nat} {c : C},
        M.eval t c = true ↔ ∃ k ≤ t, ∃ d, M.Reach k c d ∧ M.mode d = .acc) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨fun M q₀ q => atmReach_mfp_iff_reach M q₀ q,
   fun M U i c => PNP.CKSAlternatingTimeVsSpaceCore.mem_labels M U i c,
   fun hN => PNP.CKSAlternatingTMCore.ATM.eval_iff_path_of_nondet hN,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩

/-! ## Section 3: Bridge 3 (`PNP.SelfReduciblePSPACE`) — Distributive Coincidence & `OracleQBF` -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** pairs Kildall's distributive `MFP = MOP`
coincidence across Reaching Definitions, Live Variables, and Available Expressions with
exact encoding/parsing and evaluation soundness of `OracleQBF`. -/
theorem kildall73_self_reducible_pspace_bridge :
    (∀ u : Fin 5, mfp reachingDefsDF u = reachingDefsDF.mop u) ∧
    (∀ u : Fin 4, mfp liveVarsDF u = liveVarsDF.mop u) ∧
    (∀ u : Fin 4, mfp availExprsDF u = availExprsDF.mop u) ∧
    (∀ (Φ : PNP.SelfReduciblePSPACE.OracleQBF),
      Φ.WellFormed →
      PNP.SelfReduciblePSPACE.parseOracleQBF
        (PNP.SelfReduciblePSPACE.encodeOracleQBF Φ) = some Φ) ∧
    (∀ (xs : List Bool) (Φ : PNP.SelfReduciblePSPACE.OracleQBF),
      PNP.SelfReduciblePSPACE.parseOracleQBF xs = some Φ →
      xs = PNP.SelfReduciblePSPACE.encodeOracleQBF Φ ∧ Φ.WellFormed) ∧
    (∀ (A : List Bool → Bool) (xs : List Bool),
      PNP.SelfReduciblePSPACE.qbfOracleSatBool A xs = true ↔
        PNP.SelfReduciblePSPACE.OracleQBF.Sat A xs) :=
  ⟨reachingDefs_mfp_eq_mop,
   liveVars_mfp_eq_mop,
   availExprs_mfp_eq_mop,
   PNP.SelfReduciblePSPACE.parseOracleQBF_encodeOracleQBF,
   PNP.SelfReduciblePSPACE.parseOracleQBF_sound,
   PNP.SelfReduciblePSPACE.qbfOracleSatBool_iff_sat⟩

/-! ## Section 4: Bridge 4 (`PNP.SATTimeSpaceTradeoff`) — Path Composition & Waypoint Splitting -/

/-- **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** pairs Kildall's path-transfer semigroup law
(`pathTransfer_append`), `|V| · H` strict lattice-update bound (`kildallWorklist_updates_le`),
and worklist–iteration agreement (`mfp_eq_kildallIter`) with exact space-bounded trajectory
splitting (`stepNSpace_add`, `steps_split_waypoints`). -/
theorem kildall73_sat_time_space_bridge :
    (∀ {n : Nat} {L : Type} (df : DataflowFramework n L) {u v w : Fin n}
      (p : CFGPath df.cfg u v) (q : CFGPath df.cfg v w) (x : L),
      df.pathTransfer (p.append q) x = df.pathTransfer q (df.pathTransfer p x)) ∧
    (∀ {n : Nat} {L : Type} (df : DataflowFramework n L),
      (kildallWorklist df).updates ≤ n * df.lat.maxHeight) ∧
    (∀ {n : Nat} {L : Type} (df : DataflowFramework n L),
      df.IsMonotone → mfp df = kildallIter df (n * df.lat.maxHeight) (initVal df)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (S a b : Nat) (c : PNP.BinaryMachine.Config),
      PNP.SATTimeSpaceTradeoff.stepNSpace p S (a + b) c =
        (PNP.SATTimeSpaceTradeoff.stepNSpace p S a c).bind
          (PNP.SATTimeSpaceTradeoff.stepNSpace p S b)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (S b L : Nat)
      (c₀ c_b : PNP.BinaryMachine.Config),
      PNP.SATTimeSpaceTradeoff.stepNSpace p S (b * L) c₀ = some c_b ↔
        ∃ cs : Fin (b + 1) → PNP.BinaryMachine.Config,
          cs 0 = c₀ ∧ cs ⟨b, Nat.lt_succ_self b⟩ = c_b ∧
          (∀ j : Fin (b + 1), PNP.SATTimeSpaceTradeoff.SpaceBounded S (cs j)) ∧
          (∀ j : Fin b,
            PNP.SATTimeSpaceTradeoff.stepNSpace p S L (cs j.castSucc) = some (cs j.succ))) :=
  ⟨fun df _ _ _ p q x => df.pathTransfer_append p q x,
   fun df => kildallWorklist_updates_le df,
   fun df hm => mfp_eq_kildallIter df hm,
   PNP.SATTimeSpaceTradeoff.stepNSpace_add,
   PNP.SATTimeSpaceTradeoff.steps_split_waypoints⟩

/-! ## Section 5: Bridge 5 (`PNP.GrandBarrierSynthesis`) — Sharpness & Completeness Boundaries -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** pairs Kildall's strict non-distributive
Constant Propagation sharpness (`MFP < MOP`, showing distributivity cannot be dropped) with
the seven-way equivalence characterizing `¬ SATCertificate.InP SATCertificate.satWord`. -/
theorem kildall73_grand_barrier_bridge :
    (constPropDF.IsMonotone ∧
      constPropDF.cfg.AllReachable ∧
      ¬ constPropDF.IsDistributive ∧
      constPropDF.lat.lt (mfp constPropDF ⟨4, by decide⟩) (constPropDF.mop ⟨4, by decide⟩) ∧
      (mfp constPropDF ⟨4, by decide⟩).2.2 = .overdef ∧
      (constPropDF.mop ⟨4, by decide⟩).2.2 = .const 5) ∧
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
     ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
      PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck)) :=
  ⟨kildall_nondistributive_sharpness,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.2.1⟩

/-! ## Section 6: Master Unified Capstone -/

/-- **Kildall (1973) Unified Dataflow Analysis Atlas Capstone:** bundles general monotone
soundness (`MFP ≤ MOP`), worklist termination and `|V| · H` strict-update bound, distributive
coincidence (`MFP = MOP`), Constant Propagation `MFP < MOP` sharpness, verified bitvector
execution traces, and exact DFA/ATM reachability coincidence into a single verified theorem. -/
theorem kildall73_unified_dataflow_atlas :
    (∀ {n : Nat} {L : Type} (df : DataflowFramework n L),
      df.IsMonotone → ∀ u : Fin n, df.lat.le (mfp df u) (df.mop u)) ∧
    (∀ {n : Nat} {L : Type} (df : DataflowFramework n L),
      (kildallWorklist df).wl = [] ∧ (kildallWorklist df).updates ≤ n * df.lat.maxHeight) ∧
    (∀ {n : Nat} {L : Type} (df : DataflowFramework n L),
      df.IsDistributive → df.cfg.AllReachable → ∀ u : Fin n, mfp df u = df.mop u) ∧
    (constPropDF.IsMonotone ∧
      constPropDF.cfg.AllReachable ∧
      ¬ constPropDF.IsDistributive ∧
      constPropDF.lat.lt (mfp constPropDF ⟨4, by decide⟩) (constPropDF.mop ⟨4, by decide⟩) ∧
      (mfp constPropDF ⟨4, by decide⟩).2.2 = .overdef ∧
      (constPropDF.mop ⟨4, by decide⟩).2.2 = .const 5) ∧
    (bitSetToBools (mfp reachingDefsDF ⟨1, by decide⟩) = [true, true, true, true] ∧
     bitSetToBools (mfp liveVarsDF ⟨1, by decide⟩) = [true, false, false] ∧
     bitSetToBools (mfp availExprsDF ⟨3, by decide⟩) = [true, false]) :=
  ⟨fun df hm u => kildall_mfp_le_mop df hm u,
   fun df => ⟨kildallWorklist_terminates df, kildallWorklist_updates_le df⟩,
   fun df hd hr u => kildall_distributive_coincidence df hd hr u,
   kildall_nondistributive_sharpness,
   ⟨reachingDefs_trace_rfl.2.1, liveVars_trace_rfl.2.1, availExprs_trace_rfl.2.2.2⟩⟩

end PNP.DataflowAnalysisKildall73Atlas
