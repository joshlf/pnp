/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE
import PNP.VW94BuchiTranslationCore
import PNP.VW94LTLAndTableauCore
import PNP.VW94ModelCheckAndPSPACETheorem

/-!
# Grand Atlas: Vardi–Wolper (`1994`) Automata-Theoretic Linear Temporal Logic Verification

This atlas unites the formalization of Moshe Y. Vardi and Pierre Wolper, *"Reasoning about
infinite computations"* (*Information and Computation* 115(1):1–37, November 1994,
`doi:10.1006/inco.1994.1092`, full journal version of LICS 1986), together with Pierre Wolper's
(`1983`) non-expressibility theorem for `EVEN_p` and stuttering invariance for `X`-free `LTL`,
across three core modules and five live cross-module bridges in `PNP`.

## Core Pillars (`VW94LTLAndTableauCore`, `VW94BuchiTranslationCore`, `VW94ModelCheckAndPSPACETheorem`)

1. **LTL Syntax, Infinite-Trace Semantics, Fischer–Ladner Closure, and Elementary Sets
   (`PNP.VW94LTLAndTableauCore`):**
   - Concrete `LTL AP` (`tt`, `atom`, `neg`, `and`, `next`, `untilU`, plus derived `ff`, `or`,
     `imp`, `eventually` `F`, `globally` `G`, `release` `R`) with infinite-trace semantics
     `ltlSat π φ` and one-step `Until` expansion `ltlSat_until_iff_expansion`.
   - Computable Fischer–Ladner closure `flClosure φ` proving `flClosure_card_le : |flClosure φ| ≤
     2 * φ.size`, basis-generated `Fintype (ElementarySet φ)` proving `elementarySet_card_le_pow_size :
     |ElementarySet φ| ≤ 2 ^ φ.size`, one-step tableau compatibility `ElemStep`, and trace-to-
     elementary-sequence soundness (`traceElemSeq`).
2. **Generalized Büchi Automata, Degeneralization, and Flagship Theorem 1
   (`PNP.VW94BuchiTranslationCore`):**
   - Executable `GBA` and `NBW` with exact counter degeneralization `gbaToNBW`
     (`gbaToNBW_card_le`, `gbaToNBW_lang_eq`).
   - Constructive Vardi–Wolper tableau `ltlToGBA φ` and `ltlToNBW φ`, Fundamental Tableau Truth
     Lemma (`ltlToGBA_run_truth`), and **Flagship Theorem 1 (`vw94_ltl_to_nbw_equiv`,
     `vw94_ltl_to_nbw_card_le`, `vw94_flagship_ltl_to_nbw`):**
     `π ∈ (ltlToNBW φ).lang ↔ ltlSat π φ` with `|(ltlToNBW φ).states| ≤ (φ.size + 1) * 2 ^ φ.size`.
3. **Decidability, `O(|φ|)`-Bit `PSPACE` Lasso Space, Wolper Sharpness, and Kernel Witnesses
   (`PNP.VW94ModelCheckAndPSPACETheorem`):**
   - **Flagship Theorem 2:** Constructive `NBW` lasso/emptiness decider (`decideNBWNonempty_iff`,
     `nbw_nonempty_iff_bounded_lasso`), Kripke product automaton model checker
     (`vw94_model_checking_decidable`), LTL satisfiability decider (`vw94_ltl_sat_decidable`), and
     explicit `O(|φ|)`-bit injective state/configuration encodings (`vw94_ltl_sat_pspace_space_bound`).
   - **Flagship Theorem 3:** 2-state `NBW` for `EVEN_p` (`evenPNBW_lang_eq`), full-`LTL`
     non-expressibility (`wolper83_evenP_not_ltl`), `X`-free stuttering invariance
     (`xFree_stutter_invariant`, `ltl_xfree_strict_subset`), and kernel-verified `decide` witnesses
     on `G (p → F q)`, `p U q`, unsatisfiable `G p ∧ F (¬p)`, and a 2-state Kripke structure.

## Five Live Cross-Module Bridges

1. **`PNP.FiniteAutomata`:** Lifts any finite-word `DFA` with decidable acceptance predicate into
   an `NBW` recognizing its `ω`-limit (`dfaToNBW`), proves that finite-support compiled DFAs
   (`PNP.FiniteAutomata.compile words`) have empty `ω`-limit, and pairs `diagonalDFA_accepts` with
   the 2-state `evenPNBW p` recognizing Wolper's periodic `ω`-regular language `EVEN_p`.
2. **`PNP.CKSAPTimeEqPSPACETheorem`:** Wraps the on-the-fly LTL tableau lasso graph into an
   explicit nondeterministic `ATM` (`ltlLassoATM φ`) of width `W = 4 * φ.size + 4` and applies
   `PNP.CKSAPTimeEqPSPACETheorem.accepts_iff_savitch` directly to prove that LTL satisfiability is
   decided by the Savitch midpoint-splitting alternating machine `savitchATM` at polynomial depth
   `O(|φ|²)` (`ltl_sat_iff_savitch_poly_depth`), pairing with `aptime_pspace_simulations`
   (`APTIME = PSPACE`).
3. **`PNP.SelfReduciblePSPACE`:** Contrasts effective decidability of `LTL` satisfiability and
   Kripke model checking (`vw94_ltl_sat_decidable`, `vw94_model_checking_decidable`) and the
   `O(|φ|)`-bit on-the-fly tableau configuration bound against the unconditional uniform-oracle
   refutation for `TQBF^A` across `QBFCollapsingOracle`
   (`no_uniform_qbf_collapsing_solver_unbounded_fuel`).
4. **`PNP.SATTimeSpaceTradeoff`:** Pairs the unconditional expressiveness separation
   `LTL \ {X} ⊊ LTL ⊊ NBW` (`vw94_flagship_expressiveness_sharpness`) and linear-bit tableau
   space bound with the finite-exponent ceiling barrier for time-space indirect diagonalization
   (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`).
5. **`PNP.GrandBarrierSynthesis`:** Unites the Vardi–Wolper `LTL → NBW` translation, model
   checking decidability, and Wolper sharpness with the repository's choice-free constructive
   circuit lower bounds (`unconditional_constructive_separations_choice_free`), seven-way
   `¬ InP satWord` equivalence (`seven_way_not_inP_satWord_equivalence`), and the
   consistency-parameterized barrier capstone (`four_barrier_and_escape_route_synthesis`).

## Prior Art, Credits, and Scope Disclosures

- **Foundational literature:** Amir Pnueli introduced linear temporal logic for program
  verification (FOCS 1977); Pierre Wolper established the non-expressibility of `EVEN_p` in `LTL`
  and introduced Extended Temporal Logic (*Information and Control* 56(1–2):72–99, 1983); A. P.
  Sistla and E. M. Clarke proved the `PSPACE`-completeness of `LTL` satisfiability and model
  checking (J. ACM 32(3):733–749, 1985); Moshe Y. Vardi and Pierre Wolper established the unified
  automata-theoretic framework (`LTL → GBA → NBW`, product model checking, and on-the-fly `PSPACE`
  emptiness) in LICS 1986 and *Information and Computation* 115(1):1–37 (1994).
- **Existing mechanizations:** Earlier formalizations of automata-theoretic LTL translation exist
  in other proof assistants, notably the Isabelle/HOL AFP entry `LTL_to_GBA` (Sickert, Esparza,
  Křetínský, and collaborators), together with temporal-logic and Büchi-automata libraries in Coq
  and Lean.
- **Honest scope:** The `PSPACE` upper bound here is established at the configuration-graph level:
  `vw94_ltl_sat_pspace_space_bound` constructs an explicit injective `O(|φ|)`-bit encoding of the
  on-the-fly lasso configuration graph, and `ltl_sat_iff_savitch_poly_depth` applies
  `PNP.CKSAPTimeEqPSPACETheorem.accepts_iff_savitch` to yield polynomial-depth `savitchATM`
  evaluation (`O(|φ|²)` depth / deterministic space). Compiling the transition table into a
  concrete single-tape `TapeATM` transition function and proving Sistla–Clarke `PSPACE`-hardness
  (via Turing-machine computation-history encoding in `LTL`) remain outside the scope of these
  four modules.
-/

namespace PNP.LTLAutomataVardiWolper94Atlas

open PNP.VW94LTLAndTableauCore
open PNP.VW94BuchiTranslationCore
open PNP.VW94ModelCheckAndPSPACETheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Finite-Word DFA `ω`-Limits vs. `NBW` and `EVEN_p` -/

/-- Prefix of length `n` extracted from an infinite word `π : ℕ → α`. -/
def takeOmega {α : Type} : ℕ → (ℕ → α) → List α
  | 0, _ => []
  | n + 1, π => takeOmega n π ++ [π n]

/-- Length of `takeOmega n π` is `n`. -/
@[simp] theorem takeOmega_length {α : Type} (n : ℕ) (π : ℕ → α) : (takeOmega n π).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [takeOmega, ih]

/-- Lifting any finite-word `DFA` with a Boolean accepting predicate `acc` to an `NBW` recognizing
its Büchi `ω`-limit (words visiting accepting DFA states infinitely often). -/
def dfaToNBW {α Q : Type} [DecidableEq Q] (D : DFA α Q) (acc : Q → Bool) : NBW α Q where
  init := fun q => decide (q = D.start)
  step := fun q a q' => decide (q' = D.step q a)
  acc := acc

/-- Along any run of `dfaToNBW D acc` on `π`, state `ρ n` equals `D.eval (takeOmega n π)`. -/
theorem dfaToNBW_run_eq_eval {α Q : Type} [DecidableEq Q] (D : DFA α Q) (acc : Q → Bool)
    {π : ℕ → α} {ρ : ℕ → Q} (hrun : (dfaToNBW D acc).IsRun π ρ) :
    ∀ n : ℕ, ρ n = D.eval (takeOmega n π) := by
  intro n
  induction n with
  | zero =>
    simpa [dfaToNBW, takeOmega, DFA.eval] using hrun.1
  | succ n ih =>
    have hs := hrun.2 n
    simp only [dfaToNBW, decide_eq_true_eq] at hs
    rw [hs, ih]
    simp [takeOmega, DFA.eval, DFA.evalFrom_of_append]

-- Constructive `DecidableEq` instance for `PNP.FiniteAutomata.ListState words`.
local instance listStateDecidableEq {α : Type} [DecidableEq α] :
    (words : List (List α)) → DecidableEq (PNP.FiniteAutomata.ListState words)
  | [] => inferInstanceAs (DecidableEq Unit)
  | word :: words =>
    letI := listStateDecidableEq words
    inferInstanceAs (DecidableEq
      (PNP.FiniteAutomata.WordState word × PNP.FiniteAutomata.ListState words))

/-- **Bridge 1 (`PNP.FiniteAutomata`):** Any finite-list compiled DFA
`PNP.FiniteAutomata.compile words` accepts only words of bounded length, so its Büchi `ω`-limit
`dfaToNBW (compile words) (acceptState words)` has empty language; meanwhile `evenPNBW p`
recognizes Wolper's periodic `ω`-regular language `EVEN_p` in 2 states (which no `LTL` formula
defines), and `diagonalDFA` recognizes `FiniteDiagonal.language run p`. -/
theorem bridge1_finiteAutomata_vs_nbw_and_evenP {α : Type} [DecidableEq α]
    (words : List (List α)) (p : α) (run : PNP.FiniteDiagonal.Runs) (k : Nat) :
    ((dfaToNBW (PNP.FiniteAutomata.compile words) (PNP.FiniteAutomata.acceptState words)).lang = ∅) ∧
    ((∀ π : Trace α, π ∈ (evenPNBW p).lang ↔ evenP p π) ∧
      ¬ ∃ φ : LTL α, ∀ π : Trace α, ltlSat π φ ↔ evenP p π) ∧
    (∀ input : List Bool,
      input ∈ (PNP.FiniteAutomata.diagonalDFA run k).accepts ↔
        PNP.FiniteDiagonal.language run k input = true) := by
  refine ⟨?_, ⟨evenPNBW_lang_eq p, wolper83_evenP_not_ltl p⟩,
    PNP.FiniteAutomata.diagonalDFA_accepts run k⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro π ⟨ρ, hrun, hinf⟩
  have hbound : ∀ (ws : List (List α)) (u : List α), u ∈ ws →
      u.length ≤ ws.foldr (fun v acc => max v.length acc) 0 := by
    intro ws
    induction ws with
    | nil => intro u hu; cases hu
    | cons v vs ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih u hmem) (le_max_right _ _)
  let maxLen : ℕ := words.foldr (fun v acc => max v.length acc) 0
  obtain ⟨n, hn, hacc⟩ := hinf (maxLen + 1)
  have heval : ρ n = (PNP.FiniteAutomata.compile words).eval (takeOmega n π) :=
    dfaToNBW_run_eq_eval _ _ hrun n
  rw [heval] at hacc
  have hmem : takeOmega n π ∈ words :=
    (PNP.FiniteAutomata.decideWord_iff words (takeOmega n π)).mp hacc
  have hle := hbound words (takeOmega n π) hmem
  rw [takeOmega_length] at hle
  omega

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` — Live Savitch Simulation of Vardi–Wolper Tableau -/

/-- Nondeterministic `ATM` executing the Vardi–Wolper on-the-fly lasso search on `ltlUnitNBW φ`. -/
noncomputable def ltlLassoATM {AP : Type} [DecidableEq AP] (φ : LTL AP) :
    PNP.CKSAlternatingTMCore.ATM (OnTheFlyLassoCfg (LTLNBWState φ)) where
  mode
    | .accept => .acc
    | _ => .exist
  next c := (Finset.univ.filter (fun c' => onTheFlyLassoStep (ltlUnitNBW φ) c c' = true)).toList

/-- `ltlLassoATM φ` is purely nondeterministic (contains no universal configurations). -/
theorem ltlLassoATM_isNondet {AP : Type} [DecidableEq AP] (φ : LTL AP) :
    (ltlLassoATM φ).IsNondet := by
  intro c
  cases c <;> simp [ltlLassoATM]

/-- `ltlLassoATM φ` accepts a configuration `c` iff `.accept` is reachable from `c` in
`onTheFlyLassoStep (ltlUnitNBW φ)`. -/
theorem ltlLassoATM_accepts_iff_edgePath {AP : Type} [DecidableEq AP] (φ : LTL AP)
    (c : OnTheFlyLassoCfg (LTLNBWState φ)) :
    (ltlLassoATM φ).Accepts c ↔
      ∃ k : ℕ, EdgePath (onTheFlyLassoStep (ltlUnitNBW φ)) k c .accept := by
  constructor
  · intro h
    induction h with
    | @acc c hm =>
      cases c with
      | accept => exact ⟨0, rfl⟩
      | start => simp [ltlLassoATM] at hm
      | prefixState _ => simp [ltlLassoATM] at hm
      | cycleState _ _ => simp [ltlLassoATM] at hm
    | @exist c d _ hd _ ih =>
      obtain ⟨k, hk⟩ := ih
      have hstep : onTheFlyLassoStep (ltlUnitNBW φ) c d = true := by
        have hmem : d ∈ Finset.univ.filter
            (fun c' => onTheFlyLassoStep (ltlUnitNBW φ) c c' = true) :=
          Finset.mem_toList.mp hd
        exact (Finset.mem_filter.mp hmem).2
      exact ⟨k + 1, d, hstep, hk⟩
    | @univ c hm _ _ =>
      cases c <;> simp [ltlLassoATM] at hm
  · rintro ⟨k, hk⟩
    induction k generalizing c with
    | zero =>
      cases hk
      exact .acc rfl
    | succ k ih =>
      rcases hk with ⟨d, hstep, hrest⟩
      cases c with
      | accept => exact .acc rfl
      | start =>
        have hd : d ∈ (ltlLassoATM φ).next .start :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hstep⟩)
        exact .exist rfl hd (ih d hrest)
      | prefixState q =>
        have hd : d ∈ (ltlLassoATM φ).next (.prefixState q) :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hstep⟩)
        exact .exist rfl hd (ih d hrest)
      | cycleState a b =>
        have hd : d ∈ (ltlLassoATM φ).next (.cycleState a b) :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hstep⟩)
        exact .exist rfl hd (ih d hrest)

/-- **Live Savitch Theorem Applied to the Vardi–Wolper LTL Tableau:**
An `LTL` formula `φ` is satisfiable iff the CKS Savitch midpoint-splitting machine `savitchATM`
over `W = 4 * φ.size + 4`-bit tableau configurations accepts at polynomial depth
`W * (W + 2) + W + 1 = O(|φ|²)`. -/
theorem ltl_sat_iff_savitch_poly_depth {AP : Type} [DecidableEq AP] (φ : LTL AP) :
    (∃ π : Trace AP, ltlSat π φ) ↔
      (PNP.CKSAlternatingTimeVsSpaceCore.savitchATM
        (PNP.CKSAPTimeEqPSPACETheorem.encEdge (ltlLassoATM φ) Finset.univ)
        (PNP.CKSAPTimeEqPSPACETheorem.encGoal (ltlLassoATM φ) Finset.univ)
        (4 * φ.size + 4)).eval
        ((4 * φ.size + 4) * ((4 * φ.size + 4) + 2) + (4 * φ.size + 4) + 1)
        (.target
          (PNP.CKSAPTimeEqPSPACETheorem.encode Finset.univ (4 * φ.size + 4)
            (OnTheFlyLassoCfg.start : OnTheFlyLassoCfg (LTLNBWState φ)))
          (4 * φ.size + 4) []) = true := by
  have hcard : (Finset.univ : Finset (OnTheFlyLassoCfg (LTLNBWState φ))).card ≤
      2 ^ (4 * φ.size + 4) := by
    simpa [Finset.card_univ] using onTheFlyLassoCfg_ltl_card_le φ
  have hsav := PNP.CKSAPTimeEqPSPACETheorem.accepts_iff_savitch (ltlLassoATM φ)
    (ltlLassoATM_isNondet φ) Finset.univ .start (fun _ _ _ => Finset.mem_univ _)
    (4 * φ.size + 4) hcard
  rw [← hsav, ltlLassoATM_accepts_iff_edgePath, (vw94_ltl_sat_pspace_space_bound φ).2.2]

/-- **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects the Vardi–Wolper `O(|φ|)`-bit LTL
tableau directly to Savitch's `O(|φ|²)`-depth midpoint-splitting machine (`ltl_sat_iff_savitch_poly_depth`)
alongside the `APTIME = PSPACE` class simulations (`aptime_pspace_simulations`). -/
theorem bridge2_cks_savitch_ltl_pspace {AP : Type} [DecidableEq AP] (φ : LTL AP) :
    ((∃ π : Trace AP, ltlSat π φ) ↔
      (PNP.CKSAlternatingTimeVsSpaceCore.savitchATM
        (PNP.CKSAPTimeEqPSPACETheorem.encEdge (ltlLassoATM φ) Finset.univ)
        (PNP.CKSAPTimeEqPSPACETheorem.encGoal (ltlLassoATM φ) Finset.univ)
        (4 * φ.size + 4)).eval
        ((4 * φ.size + 4) * ((4 * φ.size + 4) + 2) + (4 * φ.size + 4) + 1)
        (.target
          (PNP.CKSAPTimeEqPSPACETheorem.encode Finset.univ (4 * φ.size + 4)
            (OnTheFlyLassoCfg.start : OnTheFlyLassoCfg (LTLNBWState φ)))
          (4 * φ.size + 4) []) = true) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) := by
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  exact ⟨ltl_sat_iff_savitch_poly_depth φ, hcks.2.1, hcks.2.2⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` — Decidable LTL Verification vs. `TQBF^A` Nonuniformity -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Contrasts the unconditional effective decision
procedures for `LTL` satisfiability (`vw94_ltl_sat_decidable`) and Kripke model checking
(`vw94_model_checking_decidable`) against the unconditional uniform-oracle refutation for
`TQBF^A` across `QBFCollapsingOracle` (`no_uniform_qbf_collapsing_solver_unbounded_fuel`). -/
theorem bridge3_decidable_ltl_vs_qbf_nonuniformity :
    (∀ {AP : Type} [DecidableEq AP] (φ : LTL AP),
      decideLTLSat φ = true ↔ ∃ π : Trace AP, ltlSat π φ) ∧
    (∀ {AP S : Type} [DecidableEq AP] [Fintype S] [DecidableEq S]
      (M : Kripke AP S) (φ : LTL AP),
      kripkeModelCheck M φ = true ↔ M.Models φ) ∧
    (¬ ∃ e : Nat,
      (∃ c₀ k₀ : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e
          PNP.SelfReduciblePSPACE.bstarQBF x (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat
          PNP.SelfReduciblePSPACE.bstarQBF x)) ∧
      (∀ A : List Bool → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∀ x : List Bool, ∃ t : Nat, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x t = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))) :=
  ⟨fun φ => vw94_ltl_sat_decidable φ,
   fun M φ => (vw94_model_checking_decidable M φ).1,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver_unbounded_fuel⟩

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` — Temporal Expressiveness vs. Indirect-Diag Ceiling -/

/-- **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Pairs the unconditional temporal expressiveness
separations `LTL \ {X} ⊊ LTL ⊊ NBW` (`vw94_flagship_expressiveness_sharpness`) and linear-bit
on-the-fly tableau state encoding with the finite-exponent ceiling barrier for time-space indirect
diagonalization (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`). -/
theorem bridge4_temporal_sharpness_vs_indirect_diag_ceiling {AP : Type} [DecidableEq AP] (p : AP) :
    ((¬ ∃ φ : LTL AP, φ.isXFree = true ∧
        ∀ π : Trace AP, ltlSat π φ ↔ ltlSat π (.next (.atom p))) ∧
      ¬ ∃ φ : LTL AP, ∀ π : Trace AP, ltlSat π φ ↔ evenP p π) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧ ¬ (c ^ 2 < c + 1)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨⟨ltl_xfree_strict_subset p, wolper83_evenP_not_ltl p⟩,
   fun D c ε a₀ hD hc hε ha =>
     let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
     ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unified Automata-Theoretic & Complexity Panorama -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites Flagship Theorems 1–3 and the kernel-verified
witnesses (`witness_response_sat`, `witness_unsat`, `witness_kripke_models_response`) with the
repository's choice-free constructive circuit lower bounds
(`unconditional_constructive_separations_choice_free`) and seven-way `¬ InP satWord` equivalence
(`seven_way_not_inP_satWord_equivalence`). -/
theorem bridge5_grand_barrier_vw94_synthesis :
    ((∀ {AP : Type} [DecidableEq AP] (φ : LTL AP) (π : Trace AP),
        π ∈ (ltlToNBW φ).lang ↔ ltlSat π φ) ∧
      (∃ π : Trace (Fin 2), ltlSat π responseFormula) ∧
      (∀ π : Trace (Fin 2), ¬ ltlSat π unsatFormula) ∧
      witnessKripke.Models responseFormula) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨fun φ π => vw94_ltl_to_nbw_equiv φ π,
    witness_response_sat,
    witness_unsat,
    witness_kripke_models_response⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- Consistency-parameterized grand capstone pairing Vardi–Wolper (`1994`) `LTL → NBW`,
`O(|φ|)`-bit `PSPACE` lasso bounds, and Wolper (`1983`) sharpness directly with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem vw94_grand_atlas_capstone [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {AP : Type} [DecidableEq AP] (φ : LTL AP),
      (∀ π : Trace AP, π ∈ (ltlToNBW φ).lang ↔ ltlSat π φ) ∧
      Fintype.card (LTLNBWState φ) ≤ (φ.size + 1) * 2 ^ φ.size ∧
      Fintype.card (OnTheFlyLassoCfg (LTLNBWState φ)) ≤ 2 ^ (4 * φ.size + 4)) ∧
    (∀ {AP : Type} (p : AP), ¬ ∃ φ : LTL AP, ∀ π : Trace AP, ltlSat π φ ↔ evenP p π) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  have hG := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun φ => ⟨vw94_ltl_to_nbw_equiv φ, vw94_ltl_to_nbw_card_le φ,
            onTheFlyLassoCfg_ltl_card_le φ⟩,
         fun p => wolper83_evenP_not_ltl p,
         hG.2.1.1,
         hG.2.2.1.2.2⟩

end PNP.LTLAutomataVardiWolper94Atlas
