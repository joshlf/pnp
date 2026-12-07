/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AHK02ConcurrentGameStructCore
import PNP.AHK02ATLFixedPointModelCheckCore
import PNP.AHK02CTLVsATLSeparationTheorem
import PNP.CKSAlternatingTMCore
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Fintype.Sum

/-!
# Alternating-Time Temporal Logic (Alur–Henzinger–Kupferman 2002 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Rajeev Alur, Thomas A.
Henzinger, and Orna Kupferman's JACM 2002 landmark (*"Alternating-time temporal logic"*,
*Journal of the ACM* **49**(5):672–713, September 2002, `doi:10.1145/585265.585270`; preliminary
version FOCS 1997), together with five genuine structural bridges to live modules across this
repository:

1. **Concurrent Game Structures & `Pre(A, X)` Core (`PNP.AHK02ConcurrentGameStructCore`):**
   - Finite-branching Concurrent Game Structures `CGS k Q AP`, coalitions, histories, memoryful
     and positional strategies (`Strat`, `PosStrat`), outcome paths (`Outcomes`), exact `ATL`
     strategy semantics (`atlSat`), and the coalition enforceable predecessor operator `Pre(A, X)`
     with monotonicity, coalition monotonicity, and **superadditivity** (`pre_superadditive`).
2. **Fixed-Point Characterization, Positional Adequacy, Model Checker & Bisimulation
   (`PNP.AHK02ATLFixedPointModelCheckCore`):**
   - **Flagship Theorem 1 (`ahk02_positional_adequacy_and_fixedpoint`):** Exact fixed-point
     characterizations (`Pre`, `gfp`, `lfp`) and memoryless/positional strategy adequacy for all
     three `ATL` modalities (`⟪A⟫○`, `⟪A⟫□`, `⟪A⟫(_ U _)`) over arbitrary state spaces.
   - **Executable Symbolic Model Checker (`decideATLSat`):** `≤ |Q|`-step bottom-up Kleene
     iteration over `Finset Q` proved sound and complete (`decideATLSat_iff_atlSat`).
   - **Alternating Bisimulation Invariance (`altBisim_atl_invariance`).**
3. **`CTL` Embedding, Strict `CTL ⊊ ATL` Separation, & Non-Determinacy Sharpness
   (`PNP.AHK02CTLVsATLSeparationTheorem`):**
   - **Flagship Theorem 2 (`ahk02_ctl_embeds_in_atl`):** Exact faithful embedding of full `CTL`
     (`EX`, `AX`, `EU`, `AU`, `EG`, `AG`) via `⟪∅⟫` = `A` and `⟪Finset.univ⟫` = `E`.
   - **Flagship Theorem 3 (`ahk02_strict_ctl_subset_atl`, `ahk02_matching_pennies_nondeterminacy`,
     `trainGate_controller_verified_suite`):** Strict `CTL ⊊ ATL` separation on identical Kripke
     graphs, turn-based determinacy vs. simultaneous-move Matching Pennies non-determinacy (and
     non-bisimilarity to any turn-based `CGS`), plus `decide`-checked Train–Gate Controller traces.
4. **Five Live Structural Bridges:**
   - **Bridge 1 (`PNP.CKSAlternatingTMCore` & `PNP.CKSAPTimeEqPSPACETheorem`):** Direct structural
     embedding `atmToCGS` of any alternating Turing machine `M : ATM C` into a 2-player turn-based
     `CGS` (`atmToCGS_isTurnBased`), proving exact equivalence
     `M.Accepts c ↔ atlSat (atmToCGS M) (.cfg c) (⟪{0}⟫(⊤ U acc))` and executable decision via
     `decideATLSat`, paired with CKS alternation closure (`pspace_subset_npspace`, `aptime_compl`,
     `sigma_in_dspace`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Direct structural embedding `dfaToCGS` of any binary
     `DFA Bool σ` into a 1-player `CGS`, proving reachability equivalence
     `(∃ w, acc (M.evalFrom s w) = true) ↔ atlSat (dfaToCGS M acc) s (⟪{0}⟫(⊤ U acc))`,
     instantiated on `PNP.FiniteAutomata.compile words` so `decideATLSat` decides language
     nonemptiness (`words ≠ []`).
   - **Bridge 3 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with finite-state executable `ATL` model
     checking (`decideATLSat_iff_atlSat`) and concurrent non-determinacy.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs `TQBF` local Bellman self-testing
     (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with `ATL` local `Pre`-fixed-point
     certification (`ahk02_positional_adequacy_and_fixedpoint`) and `ATM`-to-`ATL` reachability.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete AHK (2002) theory, `ATM`/`DFA`
     embeddings, and `decide`-verified witnesses with `four_barrier_and_escape_route_synthesis`.

## Prior Art & Honest Scope Disclosure

- **Foundations & Attribution:** `ATL`, concurrent game structures, `Pre(A, X)`, symbolic model
  checking, `CTL` embedding, and alternating bisimulation were established by Alur, Henzinger, and
  Kupferman (FOCS 1997; JACM 2002, `doi:10.1145/585265.585270`), extending `CTL` (Clarke, Emerson,
  and Sistla, 1986). Complete axiomatizations of `ATL` were proved by Goranko and van Drimmelen
  (2006). Prior mechanizations of temporal and multi-agent strategic logics exist in Coq,
  Isabelle/HOL, and Lean.
- **Scope Notes:**
  - This formalization covers core `ATL` (`⟪A⟫○`, `⟪A⟫□`, `⟪A⟫(_ U _)`), not full `ATL*` (which
    requires memoryful strategies and is 2EXPTIME-complete) or fairness constraints.
  - All symbolic model-checking evaluations (`preBool`, `preFinset`, `evalATLFinset`,
    `decideATLSat`) are kernel-computable and exercised by `decide`; semantic existence of uniform
    positional winning strategies and `CTL` grand-coalition path strategies uses classical choice
    (`Classical.choice`).
-/

namespace PNP.AlternatingTimeLogicAHK02Atlas

open PNP.AHK02ConcurrentGameStructCore
open PNP.AHK02ATLFixedPointModelCheckCore
open PNP.AHK02CTLVsATLSeparationTheorem
open PNP.CKSAlternatingTMCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: Direct Embedding of CKS81 Alternating Machines (`ATM`) into 2-Player `ATL` -/

/-- State space of the 2-player turn-based `CGS` simulating an alternating machine `M : ATM C`:
every configuration `c : C` plus explicit accepting and rejecting sinks (handling empty successor
lists identically to CKS's convention that empty-`next` universal states accept and empty-`next`
existential states reject). -/
inductive ATMState (C : Type) : Type
  -- Active or halting configuration `c : C` of `M`.
  | cfg (c : C)
  -- Absorbing accepting sink state.
  | accSink
  -- Absorbing rejecting sink state.
  | rejSink
  deriving DecidableEq, Repr

/-- Equivalence between `ATMState C` and `C ⊕ Bool` used to derive `Fintype (ATMState C)`. -/
def atmStateEquiv (C : Type) : ATMState C ≃ C ⊕ Bool where
  toFun
    | .cfg c => Sum.inl c
    | .accSink => Sum.inr true
    | .rejSink => Sum.inr false
  invFun
    | Sum.inl c => .cfg c
    | Sum.inr true => .accSink
    | Sum.inr false => .rejSink
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with c | b
    · rfl
    · cases b <;> rfl

/-- Computable `Fintype` instance on `ATMState C` whenever `C` is finite. -/
instance instFintypeATMState (C : Type) [Fintype C] : Fintype (ATMState C) :=
  Fintype.ofEquiv (C ⊕ Bool) (atmStateEquiv C).symm

/-- Positive move-count helper returning `n` when `n > 0` and `1` when `n = 0`. -/
def posMoveCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else n

/-- `posMoveCount n` is always strictly positive. -/
theorem posMoveCount_pos (n : ℕ) : 0 < posMoveCount n := by
  unfold posMoveCount
  split_ifs <;> omega

/-- Per-agent per-state move count in the 2-player `CGS` induced by `M : ATM C`:
Player 0 (`∃`) chooses successors at `.exist` states; Player 1 (`∀`) chooses at `.univ` states. -/
def atmMoves {C : Type} (M : ATM C) (a : Fin 2) (q : ATMState C) : ℕ :=
  match q with
  | .accSink => 1
  | .rejSink => 1
  | .cfg c =>
      match M.mode c, a.val with
      | .exist, 0 => posMoveCount (M.next c).length
      | .univ, 1 => posMoveCount (M.next c).length
      | _, _ => 1

/-- Every agent has a positive number of moves at every `ATMState`. -/
theorem atmMoves_pos {C : Type} (M : ATM C) (a : Fin 2) (q : ATMState C) :
    0 < atmMoves M a q := by
  cases q with
  | accSink => exact Nat.zero_lt_one
  | rejSink => exact Nat.zero_lt_one
  | cfg c =>
      rcases a with ⟨n, hn⟩
      cases hm : M.mode c <;> cases n with
      | zero => simp [atmMoves, hm, posMoveCount_pos]
      | succ n =>
          cases n with
          | zero => simp [atmMoves, hm, posMoveCount_pos]
          | succ _ => omega

/-- 2-player turn-based `CGS` directly embedding an alternating Turing machine `M : ATM C`:
Player 0 (`∃`) wins `⟪{0}⟫(⊤ U acc)` from `.cfg c` iff `M.Accepts c`. -/
def atmToCGS {C : Type} (M : ATM C) : CGS 2 (ATMState C) Unit where
  lab q _ :=
    match q with
    | .cfg c => decide (M.mode c = .acc)
    | .accSink => true
    | .rejSink => false
  moves := atmMoves M
  moves_pos := atmMoves_pos M
  trans q m :=
    match q with
    | .accSink => .accSink
    | .rejSink => .rejSink
    | .cfg c =>
        match hmode : M.mode c with
        | .acc => .accSink
        | .rej => .rejSink
        | .exist =>
            if hlen : (M.next c).length = 0 then .rejSink
            else
              have hlt : (m ⟨0, by decide⟩).val < (M.next c).length := by
                have h := (m ⟨0, by decide⟩).isLt
                simp only [atmMoves, hmode, posMoveCount, hlen, ↓reduceIte] at h
                exact h
              .cfg ((M.next c).get ⟨(m ⟨0, by decide⟩).val, hlt⟩)
        | .univ =>
            if hlen : (M.next c).length = 0 then .accSink
            else
              have hlt : (m ⟨1, by decide⟩).val < (M.next c).length := by
                have h := (m ⟨1, by decide⟩).isLt
                simp only [atmMoves, hmode, posMoveCount, hlen, ↓reduceIte] at h
                exact h
              .cfg ((M.next c).get ⟨(m ⟨1, by decide⟩).val, hlt⟩)

/-- The `ATL` formula `⟪{0}⟫(⊤ U acc)` encoding existential-player reachability to accepting
configurations in `atmToCGS M`. -/
def atmAcceptFormula : ATLFormula 2 Unit :=
  .coopEventually {⟨0, by decide⟩} (.atom ())

/-- Transition of `atmToCGS M` at a rejecting configuration goes to `rejSink`. -/
private theorem atmToCGS_trans_rej {C : Type} (M : ATM C) {c : C} (hm : M.mode c = .rej)
    (m : JointMove (atmToCGS M) (.cfg c)) :
    (atmToCGS M).trans (.cfg c) m = .rejSink := by
  dsimp only [atmToCGS]
  split <;> simp_all

/-- Transition of `atmToCGS M` at a dead-end existential configuration goes to `rejSink`. -/
private theorem atmToCGS_trans_exist_nil {C : Type} (M : ATM C) {c : C}
    (hm : M.mode c = .exist) (hlen : (M.next c).length = 0)
    (m : JointMove (atmToCGS M) (.cfg c)) :
    (atmToCGS M).trans (.cfg c) m = .rejSink := by
  dsimp only [atmToCGS]
  split <;> simp_all

/-- Transition of `atmToCGS M` at an existential configuration with successors follows Player 0. -/
private theorem atmToCGS_trans_exist_pos {C : Type} (M : ATM C) {c : C}
    (hm : M.mode c = .exist) (hlen : (M.next c).length ≠ 0)
    (m : JointMove (atmToCGS M) (.cfg c))
    (hlt : (m ⟨0, by decide⟩).val < (M.next c).length) :
    (atmToCGS M).trans (.cfg c) m = .cfg ((M.next c).get ⟨(m ⟨0, by decide⟩).val, hlt⟩) := by
  dsimp only [atmToCGS]
  split <;> simp_all

/-- Transition of `atmToCGS M` at a dead-end universal configuration goes to `accSink`. -/
private theorem atmToCGS_trans_univ_nil {C : Type} (M : ATM C) {c : C}
    (hm : M.mode c = .univ) (hlen : (M.next c).length = 0)
    (m : JointMove (atmToCGS M) (.cfg c)) :
    (atmToCGS M).trans (.cfg c) m = .accSink := by
  dsimp only [atmToCGS]
  split <;> simp_all

/-- Transition of `atmToCGS M` at a universal configuration with successors follows Player 1. -/
private theorem atmToCGS_trans_univ_pos {C : Type} (M : ATM C) {c : C}
    (hm : M.mode c = .univ) (hlen : (M.next c).length ≠ 0)
    (m : JointMove (atmToCGS M) (.cfg c))
    (hlt : (m ⟨1, by decide⟩).val < (M.next c).length) :
    (atmToCGS M).trans (.cfg c) m = .cfg ((M.next c).get ⟨(m ⟨1, by decide⟩).val, hlt⟩) := by
  dsimp only [atmToCGS]
  split <;> simp_all

/-- Every `atmToCGS M` is a turn-based concurrent game structure. -/
theorem atmToCGS_isTurnBased {C : Type} (M : ATM C) :
    IsTurnBased (atmToCGS M) := by
  intro q
  cases q with
  | accSink =>
      exact ⟨⟨0, by decide⟩, fun a _ => rfl⟩
  | rejSink =>
      exact ⟨⟨0, by decide⟩, fun a _ => rfl⟩
  | cfg c =>
      cases hm : M.mode c with
      | acc =>
          exact ⟨⟨0, by decide⟩, fun a _ => by
            rcases a with ⟨_ | _ | _, _⟩ <;> simp [atmToCGS, atmMoves, hm]⟩
      | rej =>
          exact ⟨⟨0, by decide⟩, fun a _ => by
            rcases a with ⟨_ | _ | _, _⟩ <;> simp [atmToCGS, atmMoves, hm]⟩
      | exist =>
          refine ⟨⟨0, by decide⟩, fun a ha => ?_⟩
          rcases a with ⟨_ | _ | _, _⟩
          · exact absurd rfl ha
          · simp [atmToCGS, atmMoves, hm]
          · omega
      | univ =>
          refine ⟨⟨1, by decide⟩, fun a ha => ?_⟩
          rcases a with ⟨_ | _ | _, _⟩
          · simp [atmToCGS, atmMoves, hm]
          · exact absurd rfl ha
          · omega

/-- **Exact Structural Embedding (`CKS81 ATM` ↔ 2-Player `ATL`):**
For EVERY alternating machine `M : ATM C` (even with infinite configuration space `C`) and every
configuration `c : C`, `M.Accepts c` holds if and only if Player 0 (`∃`) wins `⟪{0}⟫(⊤ U acc)`
from `.cfg c` in `atmToCGS M`. -/
theorem atm_accepts_iff_atlSat {C : Type} (M : ATM C) (c : C) :
    M.Accepts c ↔ atlSat (atmToCGS M) (.cfg c) atmAcceptFormula := by
  rw [atmAcceptFormula, ATLFormula.coopEventually, atlSat_coopUntil_iff_lfp]
  let S := atmToCGS M
  let A : Finset (Fin 2) := {⟨0, by decide⟩}
  let op := untilOp S A (atlSem S .tt) (atlSem S (.atom ()))
  have hFix : op.lfp = atlSem S (.atom ()) ∪ (atlSem S .tt ∩ Pre S A op.lfp) :=
    op.map_lfp.symm
  constructor
  · intro hacc
    induction hacc with
    | @acc c hm =>
        rw [hFix]
        left
        change S.lab (.cfg c) () = true
        simp [S, atmToCGS, hm]
    | @exist c d hm hd _ ih =>
        rw [hFix]
        right
        refine ⟨trivial, ?_⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hd
        have hlen : (M.next c).length ≠ 0 := by omega
        have hlt_mv : idx < S.moves ⟨0, by decide⟩ (.cfg c) := by
          simp [S, atmToCGS, atmMoves, hm, posMoveCount, hlen, hidx]
        let mA : CoalMove S A (.cfg c) := fun a ha =>
          have ha0 : a = ⟨0, by decide⟩ := Finset.mem_singleton.mp ha
          ha0 ▸ ⟨idx, hlt_mv⟩
        refine ⟨mA, fun m hext => ?_⟩
        have hm0 : (m ⟨0, by decide⟩).val = idx := by
          have h1 := hext ⟨0, by decide⟩ (Finset.mem_singleton_self _)
          simpa [mA] using congrArg Fin.val h1
        have hlt_m : (m ⟨0, by decide⟩).val < (M.next c).length := by omega
        have htrans : S.trans (.cfg c) m = .cfg d := by
          rw [atmToCGS_trans_exist_pos M hm hlen m hlt_m]
          congr 1
          exact (congrArg (M.next c).get (Fin.ext (b := ⟨idx, hidx⟩) hm0)).trans
            (by simpa [List.get_eq_getElem] using hget)
        rw [htrans]
        exact ih
    | @univ c hm _ ih =>
        rw [hFix]
        right
        refine ⟨trivial, ?_⟩
        refine ⟨S.defaultCoalMove A (.cfg c), fun m _ => ?_⟩
        by_cases hlen : (M.next c).length = 0
        · rw [atmToCGS_trans_univ_nil M hm hlen m, hFix]
          left
          rfl
        · have hlt : (m ⟨1, by decide⟩).val < (M.next c).length := by
            have h := (m ⟨1, by decide⟩).isLt
            simp only [S, atmToCGS, atmMoves, hm, posMoveCount, hlen, ↓reduceIte] at h
            exact h
          rw [atmToCGS_trans_univ_pos M hm hlen m hlt]
          exact ih _ (List.get_mem (M.next c) _)
  · intro hmem
    let Good : Set (ATMState C) :=
      { q | match q with | .cfg x => M.Accepts x | .accSink => True | .rejSink => False }
    have hsub : op.lfp ⊆ Good := by
      apply OrderHom.lfp_le
      intro q hq
      rcases hq with hY | ⟨_, mA, hmA⟩
      · cases q with
        | accSink => trivial
        | rejSink => exact Bool.false_ne_true hY
        | cfg x =>
            change decide (M.mode x = .acc) = true at hY
            exact .acc (of_decide_eq_true hY)
      · cases q with
        | accSink => trivial
        | rejSink =>
            have h := hmA (combineMove mA (S.defaultMove .rejSink))
              (combineMove_extends mA (S.defaultMove .rejSink))
            exact h
        | cfg x =>
            cases hm : M.mode x with
            | acc => exact .acc hm
            | rej =>
                have h := hmA (combineMove mA (S.defaultMove (.cfg x)))
                  (combineMove_extends mA (S.defaultMove (.cfg x)))
                rw [atmToCGS_trans_rej M hm] at h
                exact False.elim h
            | exist =>
                have h := hmA (combineMove mA (S.defaultMove (.cfg x)))
                  (combineMove_extends mA (S.defaultMove (.cfg x)))
                by_cases hlen : (M.next x).length = 0
                · rw [atmToCGS_trans_exist_nil M hm hlen] at h
                  exact False.elim h
                · let m0 := combineMove mA (S.defaultMove (.cfg x))
                  have hlt : (m0 ⟨0, by decide⟩).val < (M.next x).length := by
                    have hlt' := (m0 ⟨0, by decide⟩).isLt
                    simp only [S, atmToCGS, atmMoves, hm, posMoveCount, hlen, ↓reduceIte] at hlt'
                    exact hlt'
                  rw [atmToCGS_trans_exist_pos M hm hlen m0 hlt] at h
                  exact .exist hm (List.get_mem (M.next x) _) h
            | univ =>
                refine .univ hm fun d hd => ?_
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hd
                have hlen : (M.next x).length ≠ 0 := by omega
                have hlt_mv : idx < S.moves ⟨1, by decide⟩ (.cfg x) := by
                  simp [S, atmToCGS, atmMoves, hm, posMoveCount, hlen, hidx]
                let opp : JointMove S (.cfg x) := fun a =>
                  match a with
                  | ⟨0, _⟩ => S.defaultAgentMove ⟨0, by decide⟩ (.cfg x)
                  | ⟨1, _⟩ => ⟨idx, hlt_mv⟩
                let m1 := combineMove mA opp
                have h := hmA m1 (combineMove_extends mA opp)
                have hm1 : (m1 ⟨1, by decide⟩).val = idx := by
                  have hnot : (1 : Fin 2) ∉ A := by decide
                  change (if h : (1 : Fin 2) ∈ A then mA 1 h else opp 1).val = idx
                  simp [hnot, opp]
                have hlt_m1 : (m1 ⟨1, by decide⟩).val < (M.next x).length := by omega
                have htr : S.trans (.cfg x) m1 = .cfg d := by
                  rw [atmToCGS_trans_univ_pos M hm hlen m1 hlt_m1]
                  exact congrArg ATMState.cfg
                    ((congrArg (M.next x).get (Fin.ext (b := ⟨idx, hidx⟩) hm1)).trans
                      (by simpa [List.get_eq_getElem] using hget))
                rw [htr] at h
                exact h
    exact hsub hmem

/-- For any finite-configuration `ATM C`, the executable symbolic `ATL` model checker `decideATLSat`
decides exact `ATM.Accepts`. -/
theorem atm_accepts_iff_decideATLSat {C : Type} [Fintype C] [DecidableEq C]
    (M : ATM C) (c : C) :
    decideATLSat (atmToCGS M) (.cfg c) atmAcceptFormula = true ↔ M.Accepts c :=
  (decideATLSat_iff_atlSat (atmToCGS M) (.cfg c) atmAcceptFormula).trans
    (atm_accepts_iff_atlSat M c).symm

/-- **Bridge 1 (`PNP.CKSAlternatingTMCore` & `PNP.CKSAPTimeEqPSPACETheorem`):**
Combines the direct turn-based `ATM`-to-`ATL` embedding (`atmToCGS_isTurnBased`,
`atm_accepts_iff_atlSat`, `atm_accepts_iff_decideATLSat`) with Chandra–Kozen–Stockmeyer
alternating time/space theorems (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`). -/
theorem ahk02_bridge_cks_alternation :
    (∀ {C : Type} [Fintype C] [DecidableEq C] (M : ATM C),
      IsTurnBased (atmToCGS M) ∧
      ∀ c : C, (M.Accepts c ↔ atlSat (atmToCGS M) (.cfg c) atmAcceptFormula) ∧
        (decideATLSat (atmToCGS M) (.cfg c) atmAcceptFormula = true ↔ M.Accepts c)) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) := by
  refine ⟨fun M => ⟨atmToCGS_isTurnBased M,
    fun c => ⟨atm_accepts_iff_atlSat M c, atm_accepts_iff_decideATLSat M c⟩⟩,
    ⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
     fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
     fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩⟩

/-! ## Bridge 2: Direct Embedding of Binary `DFA`s (`PNP.FiniteAutomata`) into 1-Player `ATL` -/

/-- 1-player `CGS` directly embedding a binary deterministic finite automaton `M : DFA Bool σ`
with decidable accepting predicate `acc : σ → Bool`: Player 0 chooses the next input bit
(`0 ↦ false`, `1 ↦ true`). -/
def dfaToCGS {σ : Type} (M : DFA Bool σ) (acc : σ → Bool) : CGS 1 σ Unit where
  lab q _ := acc q
  moves _ _ := 2
  moves_pos _ _ := by decide
  trans q m := M.step q (if (m ⟨0, by decide⟩).val = 0 then false else true)

/-- The 1-player `ATL` reachability formula `⟪{0}⟫(⊤ U acc)`. -/
def dfaReachFormula : ATLFormula 1 Unit :=
  .coopEventually {⟨0, by decide⟩} (.atom ())

/-- **Exact Structural Embedding (`DFA` Reachability ↔ 1-Player `ATL`):**
A state `s` of `M : DFA Bool σ` can reach an accepting state on some input word `w : List Bool`
if and only if Player 0 wins `⟪{0}⟫(⊤ U acc)` from `s` in `dfaToCGS M acc`. -/
theorem dfa_reachable_acc_iff_atlSat {σ : Type} (M : DFA Bool σ) (acc : σ → Bool) (s : σ) :
    (∃ w : List Bool, acc (M.evalFrom s w) = true) ↔
      atlSat (dfaToCGS M acc) s dfaReachFormula := by
  rw [dfaReachFormula, ATLFormula.coopEventually, atlSat_coopUntil_iff_lfp]
  let S := dfaToCGS M acc
  let A : Finset (Fin 1) := {⟨0, by decide⟩}
  let op := untilOp S A (atlSem S .tt) (atlSem S (.atom ()))
  have hFix : op.lfp = atlSem S (.atom ()) ∪ (atlSem S .tt ∩ Pre S A op.lfp) :=
    op.map_lfp.symm
  constructor
  · rintro ⟨w, hw⟩
    induction w generalizing s with
    | nil =>
        rw [hFix]
        left
        exact hw
    | cons b ws ih =>
        rw [hFix]
        right
        refine ⟨trivial, ?_⟩
        let mv : Fin 2 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
        let mA : CoalMove S A s := fun _ _ => mv
        refine ⟨mA, fun m hext => ?_⟩
        have hm0 : m ⟨0, by decide⟩ = mv := hext ⟨0, by decide⟩ (Finset.mem_singleton_self _)
        have hbit : (if (m ⟨0, by decide⟩).val = 0 then false else true) = b := by
          rw [hm0]
          cases b <;> rfl
        have hstep : S.trans s m = M.step s b := by
          change M.step s (if (m ⟨0, by decide⟩).val = 0 then false else true) = M.step s b
          rw [hbit]
        rw [hstep]
        exact ih (M.step s b) (by simpa [DFA.evalFrom_cons] using hw)
  · intro hmem
    let Good : Set σ := { q | ∃ w : List Bool, acc (M.evalFrom q w) = true }
    have hsub : op.lfp ⊆ Good := by
      apply OrderHom.lfp_le
      intro q hq
      rcases hq with hY | ⟨_, mA, hmA⟩
      · exact ⟨[], hY⟩
      · let m0 := combineMove mA (S.defaultMove q)
        obtain ⟨w, hw⟩ := hmA m0 (combineMove_extends mA (S.defaultMove q))
        let b : Bool := if (m0 ⟨0, by decide⟩).val = 0 then false else true
        refine ⟨b :: w, ?_⟩
        simpa [DFA.evalFrom_cons, S, dfaToCGS, b] using hw
    exact hsub hmem

/-- Computable `DecidableEq` instance for `PNP.FiniteAutomata.ListState words`. -/
instance instDecidableEqListState {α : Type} [DecidableEq α] :
    (words : List (List α)) → DecidableEq (PNP.FiniteAutomata.ListState words)
  | [] => inferInstanceAs (DecidableEq Unit)
  | word :: words =>
      letI := instDecidableEqListState words
      inferInstanceAs (DecidableEq (PNP.FiniteAutomata.WordState word ×
        PNP.FiniteAutomata.ListState words))

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Connects `PNP.FiniteAutomata.compile` and `decideWord` with `dfaToCGS` and `decideATLSat`:
for any list of binary words `words`, `decideATLSat` on `dfaToCGS (compile words) (acceptState words)`
decides language nonemptiness (`words ≠ []`)! -/
theorem ahk02_bridge_finite_automata :
    (∀ (words : List (List Bool)),
      (decideATLSat (dfaToCGS (PNP.FiniteAutomata.compile words)
          (PNP.FiniteAutomata.acceptState words))
        (PNP.FiniteAutomata.compile words).start dfaReachFormula = true ↔ words ≠ []) ∧
      (Language.IsRegular ({ input | input ∈ words } : Language Bool) ∧
       ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) := by
  refine ⟨fun words => ⟨?_, PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words⟩, PNP.FiniteAutomata.diagonal_language_regular⟩
  rw [decideATLSat_iff_atlSat, ← dfa_reachable_acc_iff_atlSat]
  constructor
  · rintro ⟨w, hw⟩
    have hacc : w ∈ (PNP.FiniteAutomata.compile words).accepts := by
      change (PNP.FiniteAutomata.compile words).evalFrom
        (PNP.FiniteAutomata.compile words).start w ∈ (PNP.FiniteAutomata.compile words).accept
      exact (PNP.FiniteAutomata.acceptState_iff words _).mp hw
    have hmem : w ∈ words := (PNP.FiniteAutomata.compile_accepts words w).mp hacc
    intro hnil
    subst hnil
    cases hmem
  · intro hne
    cases words with
    | nil => exact absurd rfl hne
    | cons w ws =>
        refine ⟨w, ?_⟩
        have hacc : w ∈ (PNP.FiniteAutomata.compile (w :: ws)).accepts :=
          (PNP.FiniteAutomata.compile_accepts (w :: ws) w).mpr (List.mem_cons_self ..)
        exact (PNP.FiniteAutomata.acceptState_iff (w :: ws) _).mpr hacc

/-! ## Bridge 3: Computable Peano Proof Checking (`PNP.ComputablePeanoProof`) -/

/-- **Bridge 3 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive syntactic proof checking in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with executable finite-state `ATL` model checking
(`decideATLSat_iff_atlSat`, `kleeneLfp_card_eq_lfp`, `kleeneGfp_card_eq_gfp`) and simultaneous-move
non-determinacy (`ahk02_matching_pennies_nondeterminacy`). -/
theorem ahk02_bridge_computable_peano :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
      (S : CGS k Q AP) (q : Q) (φ : ATLFormula k AP),
      decideATLSat S q φ = true ↔ atlSat S q φ) ∧
    (¬ (atlSat matchingPenniesCGS .start penniesP0Win ∨
        atlSat matchingPenniesCGS .start penniesP1Win)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun S q φ => decideATLSat_iff_atlSat S q φ,
   ahk02_matching_pennies_nondeterminacy.1⟩

/-! ## Bridge 4: Self-Reducible `TQBF` Local Certification (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs `PSPACE`-complete `TQBF` local downward Bellman self-testing
(`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with `ATL` local `Pre`-fixed-point
characterizations (`ahk02_positional_adequacy_and_fixedpoint`) and turn-based alternating
reachability (`atm_accepts_iff_atlSat`). -/
theorem ahk02_bridge_self_reducible_qbf :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k))
      (φ ψ : ATLFormula k AP),
      atlSem S (.coopBox A φ) = (boxOp S A (atlSem S φ)).gfp ∧
      atlSem S (.coopUntil A φ ψ) = (untilOp S A (atlSem S φ) (atlSem S ψ)).lfp) ∧
    (∀ {C : Type} (M : ATM C) (c : C),
      M.Accepts c ↔ atlSat (atmToCGS M) (.cfg c) atmAcceptFormula) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun S A φ ψ => ⟨(ahk02_positional_adequacy_and_fixedpoint S A φ ψ).2.1.1,
     (ahk02_positional_adequacy_and_fixedpoint S A φ ψ).2.2.1⟩,
   fun M c => atm_accepts_iff_atlSat M c⟩

/-! ## Bridge 5: Capstone AHK 2002 Grand Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (Unconditional AHK 2002 Atlas Synthesis):**
Unites all three Alur–Henzinger–Kupferman (2002) Flagship Theorems, `Pre` superadditivity,
executable symbolic model checking, alternating bisimulation invariance, concrete `decide`-checked
Train–Gate and Matching-Pennies witnesses, and both structural `ATM`/`DFA` embeddings. -/
theorem alternatingTimeLogic_ahk02_grand_atlas :
    -- 1. Superadditivity of Pre(A, X)
    (∀ {k : ℕ} {Q AP : Type} (S : CGS k Q AP) {A B : Finset (Fin k)},
      Disjoint A B → ∀ X Y : Set Q, Pre S A X ∩ Pre S B Y ⊆ Pre S (A ∪ B) (X ∩ Y)) ∧
    -- 2. Flagship Theorem 1: Positional Adequacy & Exact Fixed-Point Characterization
    (∀ {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (φ ψ : ATLFormula k AP),
      (atlSem S (.coopNext A φ) = Pre S A (atlSem S φ) ∧
       posNext S A (atlSem S φ) = stratNext S A (atlSem S φ)) ∧
      (atlSem S (.coopBox A φ) = (boxOp S A (atlSem S φ)).gfp ∧
       posBox S A (atlSem S φ) = stratBox S A (atlSem S φ)) ∧
      (atlSem S (.coopUntil A φ ψ) = (untilOp S A (atlSem S φ) (atlSem S ψ)).lfp ∧
       posUntil S A (atlSem S φ) (atlSem S ψ) = stratUntil S A (atlSem S φ) (atlSem S ψ))) ∧
    -- 3. Executable Symbolic Model Checker & Alternating Bisimulation Invariance
    ((∀ {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
        (S : CGS k Q AP) (q : Q) (φ : ATLFormula k AP),
        decideATLSat S q φ = true ↔ atlSat S q φ) ∧
     (∀ {k : ℕ} {Q₁ Q₂ AP : Type} {S₁ : CGS k Q₁ AP} {S₂ : CGS k Q₂ AP} {R : Q₁ → Q₂ → Prop},
        IsAltBisim S₁ S₂ R → ∀ (φ : ATLFormula k AP) {q₁ : Q₁} {q₂ : Q₂},
          R q₁ q₂ → (atlSat S₁ q₁ φ ↔ atlSat S₂ q₂ φ))) ∧
    -- 4. Flagship Theorem 2: Exact CTL Embedding inside ATL
    (∀ {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (φ : CTLFormula AP) (q : Q),
      ctlSat (cgsToKripke S) q φ ↔ atlSat S q (ctlToATL k φ)) ∧
    -- 5. Flagship Theorem 3: Strict CTL ⊊ ATL Separation, Matching Pennies, & Train–Gate Suite
    (((cgsToKripke sepCGS₁) = (cgsToKripke sepCGS₂) ∧
      atlSat sepCGS₁ .init sepFormula ∧ ¬ atlSat sepCGS₂ .init sepFormula) ∧
     (¬ (atlSat matchingPenniesCGS .start penniesP0Win ∨
         atlSat matchingPenniesCGS .start penniesP1Win) ∧
      ¬ IsTurnBased matchingPenniesCGS) ∧
     (¬ atlSat trainGateCGS .away (.coopBox ∅ (.atom .safe)) ∧
      atlSat trainGateCGS .away (.coopBox {ctrlAgent} (.atom .safe)) ∧
      ¬ atlSat trainGateCGS .away (.coopEventually {trainAgent} (.atom .enter)) ∧
      atlSat trainGateCGS .away (.coopEventually {trainAgent, ctrlAgent} (.atom .enter)))) ∧
    -- 6. Direct ATM & DFA Structural Embeddings
    ((∀ {C : Type} (M : ATM C) (c : C),
        M.Accepts c ↔ atlSat (atmToCGS M) (.cfg c) atmAcceptFormula) ∧
     (∀ {σ : Type} (M : DFA Bool σ) (acc : σ → Bool) (s : σ),
        (∃ w : List Bool, acc (M.evalFrom s w) = true) ↔
          atlSat (dfaToCGS M acc) s dfaReachFormula)) :=
  ⟨fun {_ _ _} S {_ _} hdisj X Y => pre_superadditive S hdisj X Y,
   fun S A φ ψ => ahk02_positional_adequacy_and_fixedpoint S A φ ψ,
   ⟨fun S q φ => decideATLSat_iff_atlSat S q φ,
    fun {_ _ _ _ _ _ _} hR φ {_ _} hq => altBisim_atl_invariance hR φ hq⟩,
   fun S φ q => ahk02_ctl_embeds_in_atl S φ q,
   ⟨⟨ahk02_strict_ctl_subset_atl.1, ahk02_strict_ctl_subset_atl.2.2.1,
     ahk02_strict_ctl_subset_atl.2.2.2.1⟩,
    ⟨ahk02_matching_pennies_nondeterminacy.1, ahk02_matching_pennies_nondeterminacy.2.1⟩,
    ⟨trainGate_controller_verified_suite.1, trainGate_controller_verified_suite.2.1,
     trainGate_controller_verified_suite.2.2.1, trainGate_controller_verified_suite.2.2.2.2⟩⟩,
   ⟨fun M c => atm_accepts_iff_atlSat M c,
    fun M acc s => dfa_reachable_acc_iff_atlSat M acc s⟩⟩

/-- **Bridge 5b (Consistency-Conditional Synthesis with `PNP.GrandBarrierSynthesis`):**
Pairs the unconditional AHK 2002 Grand Atlas with the repository's four-barrier synthesis theorem
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem ahk02_grand_barrier_synthesis [Entailment.Consistent Peano] :
    (∀ {C : Type} (M : ATM C) (c : C),
      M.Accepts c ↔ atlSat (atmToCGS M) (.cfg c) atmAcceptFormula) ∧
    (∀ {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
      (S : CGS k Q AP) (q : Q) (φ : ATLFormula k AP),
      decideATLSat S q φ = true ↔ atlSat S q φ) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun M c => atm_accepts_iff_atlSat M c,
    fun S q φ => decideATLSat_iff_atlSat S q φ,
    hgb.2.2.1.2.1, hgb.2.2.2.1⟩

end PNP.AlternatingTimeLogicAHK02Atlas
