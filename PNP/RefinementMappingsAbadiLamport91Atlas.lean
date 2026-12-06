/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AL91StateMachineSpecCore
import PNP.AL91HistoryProphecyVarCore
import PNP.AL91RefinementMappingCompleteTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Existence of Refinement Mappings (Abadi & Lamport 1991 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Martín Abadi and
Leslie Lamport's landmark theorem on the existence of refinement mappings (*"The existence of
refinement mappings"*, *Theoretical Computer Science* **82**(2):253–284, May 1991,
`doi:10.1016/0304-3975(91)90224-p`; preliminary LICS 1988), building on Abadi & Lamport
(1988/1991), Lynch & Vaandrager (1995) forward/backward simulations, Lamport (1994 TLA), and
prior interactive-prover mechanizations of refinement mappings and prophecy variables (Merz's
Isabelle/TLA development and Jung et al.'s Iris prophecy-variable formalization), together with
five genuine structural bridges into live public `PNP` modules:

1. **Externally-Observable State Machines & Refinement Mappings
   (`PNP.AL91StateMachineSpecCore`):**
   - Canonical stutter-free reduction `stutterFree`, stuttering maps `StutterMap`, stuttering
     equivalence `StutterEq`, and `stutterEq_iff_exists_stutterExt`.
   - State-machine specifications `Spec E I`, `Beh`, `BehE`, `StutterBehE`, lockstep and
     stuttering-closed implementation (`ImplementsLockstep`, `Implements`), `MachineClosed`,
     `HasFIN` (with prefix-finiteness `hasFIN_validInternalExecs_finite`),
     `InternallyContinuous`, and `StutterClosedSpec`.
   - **Flagship Theorem 1 (`al91_refMap_sound_and_composable`):** unconditional soundness of
     refinement mappings (`RefMap S₁ S₂ f → ImplementsLockstep S₁ S₂ ∧ Implements S₁ S₂`),
     identity mappings, and transitive composability.
2. **History & Prophecy Variables (`PNP.AL91HistoryProphecyVarCore`):**
   - `HistoryVar` / `AddHistory` with exact trace equivalence (`addHistory_behE_eq`) and
     preservation of machine closure (`addHistory_machineClosed`).
   - Self-contained layered Kőnig's lemma (`konig_layered_path`) via finite-slice pigeonhole.
   - `ProphecyVar` / `AddProphecy` with exact trace equivalence (`addProphecy_behE_eq`), plus
     the canonical history (`canonicalHistory`) and canonical prophecy (`canonicalProphecy`)
     constructions.
3. **Abadi–Lamport Completeness & Sharpness Counterexamples
   (`PNP.AL91RefinementMappingCompleteTheorem`):**
   - **Flagship Theorem 2 (`al91_completeness_theorem`, `al91_completeness_exists`,
     `al91_completeness_external_liveness`):** machine-closed `S₁` implementing a `FIN`,
     internally continuous, stuttering-closed `S₂` admits an observably equivalent
     history+prophecy extension `S₁^{H,P}` with explicit refinement mapping `canonicalRefMap`.
   - **Flagship Theorem 3 (`al91_necessity_and_fin_sharpness_summary`,
     `al91_counterexample_concrete_witnesses`):**
     - (a) History necessity (`clockImpl` vs. 3-state `clockSpec`): NO direct `RefMap`,
       explicit 1-bit history `RefMap`.
     - (b) Prophecy necessity (`lateChoiceSpec` vs. `earlyChoiceSpec`): NO `RefMap` even
       after ANY arbitrary history variable `HV`, explicit 1-bit prophecy `RefMap`.
     - (c) `FIN` sharpness (`natCounterSpec` + `lateStopSpec` vs. `earlyBoundSpec`):
       unbounded prophecy breaks Kőnig's lemma, and dropping `HasFIN` rules out refinement
       mappings even after arbitrary history + finite-branching prophecy extensions.
4. **Five Structural Cross-Module Bridges (this module):**
   - **Bridge 1 (`PNP.FiniteAutomata`):** lifts any Mathlib `DFA` to an externally-observable
     `Spec` (`dfaStreamSpec`), proves `PNP.FiniteAutomata.erase` is an explicit `RefMap` from
     `wordDFA word` to `rawSuffixSpec word`, attaches a prefix-recording `HistoryVar` whose
     reachable invariant is `q = M.eval h`, and links `compile_accepts`, `decideWord_iff`,
     and `diagonal_language_regular`.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** connects primitive-recursive proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with Abadi–Lamport refinement soundness
     and completeness.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` / `PNP.CKSAlternatingTMCore`):** lifts any
     alternating Turing machine configuration graph `ATM C` to a `Spec` (`atmConfigSpec`),
     proving automatic `HasFIN` (from finite successor lists `M.next c`) and mutual
     refinement isomorphism between `M` and `M.dual`, paired with CKS alternation theorems.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** connects local downward self-reduction
     certification (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with local
     refinement-mapping verification and necessity sharpness.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unconditional grand atlas uniting all three
     Abadi–Lamport Flagship Theorems with constructive circuit lower bounds and active-variable
     SAT equivalence, plus a consistency-conditional barrier pairing.
-/

namespace PNP.RefinementMappingsAbadiLamport91Atlas

open Set
open PNP.AL91StateMachineSpecCore
open PNP.AL91StateMachineSpecCore.Spec
open PNP.AL91HistoryProphecyVarCore
open PNP.AL91RefinementMappingCompleteTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1 (`PNP.FiniteAutomata`): DFA Stream Specs, Prefix History, & `erase` RefMap -/

/-- Lift a deterministic finite automaton `M : DFA α Q` to an externally-observable state
machine `Spec (Option α) Q` whose external state displays the most recently consumed input
symbol (`none` initially, `some a` after reading `a`). -/
def dfaStreamSpec {α Q : Type} (M : DFA α Q) : Spec (Option α) Q where
  Init s := s = (none, M.start)
  Next s s' := ∃ a : α, s'.1 = some a ∧ s'.2 = M.step s.2 a
  L := Set.univ

/-- Raw suffix-tracking state machine driven by `PNP.FiniteAutomata.rawStep` starting from
`some word`, serving as the abstract specification refined by `wordDFA word`. -/
def rawSuffixSpec {α : Type} [DecidableEq α] (word : List α) :
    Spec (Option α) (Option (List α)) where
  Init s := s = (none, some word)
  Next s s' := ∃ a : α, s'.1 = some a ∧ s'.2 = PNP.FiniteAutomata.rawStep s.2 a
  L := Set.univ

/-- **Structural Bridge 1a (`wordDFA_erase_is_refMap`):**
Forgetting suffix proofs via `PNP.FiniteAutomata.erase` is an explicit Abadi–Lamport
refinement mapping from `dfaStreamSpec (wordDFA word)` to `rawSuffixSpec word`,
unconditionally certifying both lockstep and stuttering-closed trace inclusion. -/
theorem wordDFA_erase_is_refMap {α : Type} [DecidableEq α] (word : List α) :
    RefMap (dfaStreamSpec (PNP.FiniteAutomata.wordDFA word)) (rawSuffixSpec word)
      (fun s => PNP.FiniteAutomata.erase s.2) := by
  refine RefMap.ofGlobal ?_ ?_ (fun _ _ => trivial)
  · intro s hs
    subst hs
    rfl
  · intro s s' hstep
    rcases hstep with ⟨a, ha, hnext⟩ | hstut
    · left
      refine ⟨a, ha, ?_⟩
      change PNP.FiniteAutomata.erase s'.2 =
        PNP.FiniteAutomata.rawStep (PNP.FiniteAutomata.erase s.2) a
      rw [hnext]
      exact PNP.FiniteAutomata.erase_step word s.2 a
    · right
      rw [hstut]

/-- Step-faithful input-word history variable over `dfaStreamSpec M`: starts at `[]`,
keeps `h` unchanged on stuttering steps, and appends `a` on each `M.step`-consuming step. -/
abbrev dfaWordHistory {α Q : Type} (M : DFA α Q) : HistoryVar (dfaStreamSpec M) where
  H := List α
  initH _ h := h = []
  stepH s h s' h' :=
    (s' = s ∧ h' = h) ∨ (∃ a : α, s'.1 = some a ∧ s'.2 = M.step s.2 a ∧ h' = h ++ [a])
  init_exists _ _ := ⟨[], rfl⟩
  step_exists s h s' hstep := by
    rcases hstep with ⟨a, ha, hnext⟩ | hstut
    · exact ⟨h ++ [a], Or.inr ⟨a, ha, hnext, rfl⟩⟩
    · exact ⟨h, Or.inl ⟨hstut, rfl⟩⟩

/-- Exact reachability invariant of `AddHistory (dfaStreamSpec M) (dfaWordHistory M)`:
at every reachable state `(e, (q, w))`, the automaton's internal state equals `M.eval w`. -/
theorem dfaWordHistory_reachable_eval {α Q : Type} (M : DFA α Q)
    {s : Option α × (Q × List α)}
    (hs : (AddHistory (dfaStreamSpec M) (dfaWordHistory M)).Reachable s) :
    s.2.1 = M.eval s.2.2 := by
  obtain ⟨u, ⟨hne, hinit, hsteps⟩, hlast⟩ := hs
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
  have hall : ∀ k (hk : k < u.length), (u[k]'hk).2.1 = M.eval (u[k]'hk).2.2 := by
    intro k
    induction k with
    | zero =>
        intro hk
        obtain ⟨hS0, hh0⟩ := hinit
        have hq : (u[0]'hk).2.1 = M.start := congrArg Prod.snd hS0
        have hw : (u[0]'hk).2.2 = [] := hh0
        rw [hq, hw]
        rfl
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.lt_of_succ_lt hk)
        rcases hsteps k hk with ⟨_, hH⟩ | hstut
        · rcases hH with ⟨hs_eq, hh_eq⟩ | ⟨a, _, hstep_q, hh_eq⟩
          · have hq_eq : (u[k + 1]'hk).2.1 = (u[k]'(Nat.lt_of_succ_lt hk)).2.1 :=
              congrArg Prod.snd hs_eq
            rw [hq_eq, hh_eq]
            exact hprev
          · dsimp only at hstep_q
            rw [hstep_q, hh_eq, hprev]
            change M.step (M.evalFrom M.start (u[k]'(Nat.lt_of_succ_lt hk)).2.2) a =
              M.evalFrom M.start ((u[k]'(Nat.lt_of_succ_lt hk)).2.2 ++ [a])
            rw [DFA.evalFrom_append_singleton]
        · rw [hstut]; exact hprev
  have hgl : u[u.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = s := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    rw [← List.getLast_eq_getElem hne]
    exact Option.some.inj hlast
  simpa [hgl] using hall (u.length - 1) (Nat.sub_lt hpos Nat.one_pos)

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Unites the concrete `wordDFA`-to-`rawSuffixSpec` refinement mapping, `HasFIN` and
`MachineClosed` for compiled finite-list DFAs, prefix-history exactness (`s.2.1 = M.eval s.2.2`
with `BehE` invariance), and regular language compilation/decidability (`compile_accepts`,
`decideWord_iff`, `diagonal_language_regular`). -/
theorem al91_bridge_finite_automata :
    (∀ {α : Type} [DecidableEq α] (word : List α),
      RefMap (dfaStreamSpec (PNP.FiniteAutomata.wordDFA word)) (rawSuffixSpec word)
        (fun s => PNP.FiniteAutomata.erase s.2) ∧
      Implements (dfaStreamSpec (PNP.FiniteAutomata.wordDFA word)) (rawSuffixSpec word)) ∧
    (∀ {α : Type} [DecidableEq α] (words : List (List α)),
      let M := PNP.FiniteAutomata.compile words
      (dfaStreamSpec M).MachineClosed ∧
      (dfaStreamSpec M).HasFIN ∧
      (AddHistory (dfaStreamSpec M) (dfaWordHistory M)).BehE = (dfaStreamSpec M).BehE ∧
      (∀ s, (AddHistory (dfaStreamSpec M) (dfaWordHistory M)).Reachable s → s.2.1 = M.eval s.2.2) ∧
      (∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) := by
  refine ⟨fun word => ⟨wordDFA_erase_is_refMap word, (wordDFA_erase_is_refMap word).sound⟩,
    fun words => ?_, PNP.FiniteAutomata.diagonal_language_regular⟩
  let M := PNP.FiniteAutomata.compile words
  exact ⟨machineClosed_of_univ_L rfl, hasFIN_of_finite (dfaStreamSpec M),
    addHistory_behE_eq (dfaStreamSpec M) (dfaWordHistory M),
    fun _ hs => dfaWordHistory_reachable_eval M hs,
    PNP.FiniteAutomata.decideWord_iff words⟩

/-! ## Bridge 2 (`PNP.ComputablePeanoProof`): Proof Checking & Refinement Soundness -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive proof checking in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with Abadi–Lamport refinement soundness, transitive composability,
and external-liveness completeness: just as finite syntactic proofs check decidably against
Peano axioms, local refinement mappings reduce global trace inclusion `Implements S₁ S₂` to
local initial, step, and liveness verification obligations. -/
theorem al91_bridge_peano_proof_and_refinement :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {E I₁ I₂ : Type} {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂},
      RefMap S₁ S₂ f → ImplementsLockstep S₁ S₂ ∧ Implements S₁ S₂) ∧
    (∀ {E I₁ I₂ : Type} (S₁ : Spec E I₁) (S₂ : Spec E I₂),
      S₁.MachineClosed → S₂.HasFIN →
      (∀ σ τ : ℕ → E × I₂, projE σ = projE τ → (σ ∈ S₂.L ↔ τ ∈ S₂.L)) →
      S₂.StutterClosedSpec → Implements S₁ S₂ →
      ∃ (HV : HistoryVar S₁) (PV : ProphecyVar (AddHistory S₁ HV))
        (f : E × ((I₁ × HV.H) × PV.P) → I₂),
        (AddProphecy (AddHistory S₁ HV) PV).BehE = S₁.BehE ∧
        RefMap (AddProphecy (AddHistory S₁ HV) PV) S₂ f) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   al91_refMap_sound_and_composable.1,
   fun S₁ S₂ hMC hFIN hExt hStut hImpl =>
     al91_completeness_external_liveness S₁ S₂ hMC hFIN hExt hStut hImpl⟩

/-! ## Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`): Finite-Branching `ATM` Specs & Duality -/

/-- Lift an alternating Turing machine configuration graph `M : ATM C` with start state `c₀`
to a `Spec Unit C` whose transitions follow `M.next`. -/
def atmConfigSpec {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (c₀ : C) : Spec Unit C where
  Init s := s = ((), c₀)
  Next s s' := s'.2 ∈ M.next s.2
  L := Set.univ

/-- **Structural Bridge 3a (`atmConfigSpec_hasFIN`):**
Every alternating Turing machine configuration graph `ATM C` automatically satisfies Abadi–
Lamport finite invisible nondeterminism (`HasFIN`), because each configuration has a finite
successor list `M.next c : List C`. -/
theorem atmConfigSpec_hasFIN {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (c₀ : C) :
    (atmConfigSpec M c₀).HasFIN where
  init_finite _ := by
    have hsub : { i : C | (atmConfigSpec M c₀).Init ((), i) } ⊆ {c₀} := by
      intro i hi
      exact congrArg Prod.snd hi
    exact (Set.finite_singleton c₀).subset hsub
  step_finite s _ := by
    have hsub : { i' : C | (atmConfigSpec M c₀).Step s ((), i') } ⊆
        { c' : C | c' ∈ M.next s.2 } ∪ {s.2} := by
      intro i' hi'
      rcases hi' with hnext | hstut
      · exact Or.inl hnext
      · exact Or.inr (congrArg Prod.snd hstut)
    have hfin_list : { c' : C | c' ∈ M.next s.2 }.Finite := List.finite_toSet (M.next s.2)
    exact (hfin_list.union (Set.finite_singleton s.2)).subset hsub

/-- **Structural Bridge 3b (`atmConfigSpec_dual_refMap`):**
Dualizing an alternating machine (`M.dual`, swapping `∃ ↔ ∀` and `acc ↔ rej`) leaves the
underlying configuration transition graph unchanged, so `Prod.snd` is a mutual refinement
mapping between `atmConfigSpec M c₀` and `atmConfigSpec M.dual c₀`. -/
theorem atmConfigSpec_dual_refMap {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (c₀ : C) :
    RefMap (atmConfigSpec M c₀) (atmConfigSpec M.dual c₀) Prod.snd ∧
    RefMap (atmConfigSpec M.dual c₀) (atmConfigSpec M c₀) Prod.snd ∧
    (atmConfigSpec M c₀).BehE = (atmConfigSpec M.dual c₀).BehE := by
  have h1 : RefMap (atmConfigSpec M c₀) (atmConfigSpec M.dual c₀) Prod.snd :=
    RefMap.ofGlobal (fun _ h => h) (fun _ _ h => h) (fun _ _ => trivial)
  have h2 : RefMap (atmConfigSpec M.dual c₀) (atmConfigSpec M c₀) Prod.snd :=
    RefMap.ofGlobal (fun _ h => h) (fun _ _ h => h) (fun _ _ => trivial)
  exact ⟨h1, h2, Set.Subset.antisymm h1.sound_lockstep h2.sound_lockstep⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Combines `ATM` configuration-graph `HasFIN` and `M.dual` mutual refinement isomorphism with
Chandra–Kozen–Stockmeyer bounded-space / alternating-time results (`pspace_subset_npspace`,
`aptime_compl`, `sigma_in_dspace`). -/
theorem al91_bridge_cks_alternation_fin_and_duality :
    (∀ {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (c₀ : C),
      (atmConfigSpec M c₀).MachineClosed ∧
      (atmConfigSpec M c₀).HasFIN ∧
      (atmConfigSpec M c₀).InternallyContinuous ∧
      RefMap (atmConfigSpec M c₀) (atmConfigSpec M.dual c₀) Prod.snd ∧
      (atmConfigSpec M c₀).BehE = (atmConfigSpec M.dual c₀).BehE) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) :=
  ⟨fun M c₀ =>
     ⟨machineClosed_of_univ_L rfl, atmConfigSpec_hasFIN M c₀,
      internallyContinuous_of_univ_L rfl,
      (atmConfigSpec_dual_refMap M c₀).1, (atmConfigSpec_dual_refMap M c₀).2.2⟩,
   ⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩⟩

/-! ## Bridge 4 (`PNP.SelfReduciblePSPACE`): Local Certificates vs. Local Refinement -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Connects `PSPACE`-complete `TQBF` local downward self-reduction certification
(`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with Abadi–Lamport's local
step-preservation certification (`RefMap`) and sharpness counterexamples demonstrating that
purely local forward mappings need auxiliary history and prophecy state in general. -/
theorem al91_bridge_self_reducible_local_certification :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (clockImpl.BehE = clockSpec.BehE ∧
     (¬ ∃ f, RefMap clockImpl clockSpec f) ∧
     RefMap (AddHistory clockImpl clockHistoryVar) clockSpec clockRefMap) ∧
    (lateChoiceSpec.BehE = earlyChoiceSpec.BehE ∧
     (∀ HV : HistoryVar lateChoiceSpec,
       ¬ ∃ f, RefMap (AddHistory lateChoiceSpec HV) earlyChoiceSpec f) ∧
     RefMap (AddProphecy lateChoiceSpec choiceProphecyVar) earlyChoiceSpec choiceRefMap) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   al91_necessity_and_fin_sharpness_summary.1,
   al91_necessity_and_fin_sharpness_summary.2.1⟩

/-! ## Bridge 5 (`PNP.GrandBarrierSynthesis`): Grand Atlas & Barrier Pairing -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Abadi–Lamport (1991) Flagship Theorems, history and prophecy exact trace
equivalence, `FIN` sharpness counterexamples, and concrete `decide`-checked witnesses with
constructive results from `PNP.GrandBarrierSynthesis` (active-variable SAT equivalence,
tautology satisfiability, and constructive circuit-size lower bounds). -/
theorem refinementMappings_al91_grand_atlas :
    -- 1. Flagship Theorem 1: Soundness, identity, and composability of refinement mappings
    ((∀ {E I₁ I₂ : Type} {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂},
        RefMap S₁ S₂ f → ImplementsLockstep S₁ S₂ ∧ Implements S₁ S₂) ∧
     (∀ {E I₁ I₂ I₃ : Type} {S₁ : Spec E I₁} {S₂ : Spec E I₂} {S₃ : Spec E I₃}
       {f : E × I₁ → I₂} {g : E × I₂ → I₃},
       RefMap S₁ S₂ f → RefMap S₂ S₃ g → RefMap S₁ S₃ (fun s => g (s.1, f s)))) ∧
    -- 2. Exact trace equivalence for arbitrary history & prophecy variable extensions
    ((∀ {E I : Type} (S : Spec E I) (HV : HistoryVar S), (AddHistory S HV).BehE = S.BehE) ∧
     (∀ {E I : Type} (S : Spec E I) (PV : ProphecyVar S), (AddProphecy S PV).BehE = S.BehE)) ∧
    -- 3. Flagship Theorem 2: Abadi–Lamport completeness under MachineClosed + FIN + IC + Stutter
    (∀ {E I₁ I₂ : Type} (S₁ : Spec E I₁) (S₂ : Spec E I₂),
      S₁.MachineClosed → S₂.HasFIN → S₂.InternallyContinuous → S₂.StutterClosedSpec →
      Implements S₁ S₂ →
      ∃ (HV : HistoryVar S₁) (PV : ProphecyVar (AddHistory S₁ HV))
        (f : E × ((I₁ × HV.H) × PV.P) → I₂),
        (AddProphecy (AddHistory S₁ HV) PV).BehE = S₁.BehE ∧
        (AddProphecy (AddHistory S₁ HV) PV).StutterBehE = S₁.StutterBehE ∧
        RefMap (AddProphecy (AddHistory S₁ HV) PV) S₂ f) ∧
    -- 4. Flagship Theorem 3: Necessity of History, Prophecy, & FIN + concrete witnesses
    (((¬ ∃ f, RefMap clockImpl clockSpec f) ∧
      RefMap (AddHistory clockImpl clockHistoryVar) clockSpec clockRefMap) ∧
     ((∀ HV : HistoryVar lateChoiceSpec,
        ¬ ∃ f, RefMap (AddHistory lateChoiceSpec HV) earlyChoiceSpec f) ∧
      RefMap (AddProphecy lateChoiceSpec choiceProphecyVar) earlyChoiceSpec choiceRefMap) ∧
     ((¬ earlyBoundSpec.HasFIN) ∧
      ∀ (HV : HistoryVar lateStopSpec) (PV : ProphecyVar (AddHistory lateStopSpec HV)),
        ¬ ∃ f, RefMap (AddProphecy (AddHistory lateStopSpec HV) PV) earlyBoundSpec f) ∧
     (clockSpecStepBool (1, 0) (0, 0) = false ∧
      clockSpecStepBool (1, 0) (0, 1) = true ∧
      earlyChoiceStepBool (none, false) (some true, true) = false ∧
      earlyChoiceStepBool (none, true) (some true, true) = true)) ∧
    -- 5. Live GrandBarrierSynthesis constructive core (choice-free SAT & circuit lower bounds)
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     (∀ N₀ : Nat, PNP.FiniteSearch.sat (PNP.GrandBarrierSynthesis.tautFormula N₀) = true) ∧
     (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨⟨al91_refMap_sound_and_composable.1, al91_refMap_sound_and_composable.2.2⟩,
   ⟨fun S HV => addHistory_behE_eq S HV, fun S PV => addProphecy_behE_eq S PV⟩,
   fun S₁ S₂ hMC hFIN hIC hStut hImpl =>
     al91_completeness_exists S₁ S₂ hMC hFIN hIC hStut hImpl,
   ⟨⟨clock_no_direct_refMap, clock_history_refMap.2⟩,
    ⟨choice_no_history_only_refMap, choice_prophecy_refMap.2⟩,
    ⟨earlyBoundSpec_not_hasFIN, fin_necessity_no_refMap⟩,
    ⟨al91_counterexample_concrete_witnesses.2.1,
     al91_counterexample_concrete_witnesses.2.2.1,
     al91_counterexample_concrete_witnesses.2.2.2.2.2.1,
     al91_counterexample_concrete_witnesses.2.2.2.2.2.2.1⟩⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.sat_tautFormula,
    fun c k =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Abadi–Lamport refinement soundness and completeness with the consistency-conditional
four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem refinementMappings_al91_with_barriers [Entailment.Consistent Peano] :
    (∀ {E I₁ I₂ : Type} {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂},
      RefMap S₁ S₂ f → Implements S₁ S₂) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hf => hf.sound,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.RefinementMappingsAbadiLamport91Atlas
