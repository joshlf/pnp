/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Pnueli77TransitionSystemCore
import PNP.Pnueli77InvarianceAndEventualityCore
import PNP.Pnueli77FairnessRankingCompletenessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Pnueli (1977) Temporal Logic of Programs Atlas

This atlas unifies the 4-module formalization of Amir Pnueli, *"The temporal logic of
programs"*, *18th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1977)*,
pp. 46–57 (October 1977), `doi:10.1109/sfcs.1977.32`, together with five cross-module bridges
to live modules in this repository covering finite automata, computable Peano arithmetic proof
checking, Chandra–Kozen–Stockmeyer alternation (`APTIME = PSPACE`), self-reducible `PSPACE`
(`TQBF`), and the constructive complexity barrier synthesis.

## 4-Module Architecture

1. **`PNP.Pnueli77TransitionSystemCore`**:
   Concrete Fair Transition Systems (`FTS State`) with initial-state predicate `Init`, labeled
   transition relations `Step`, built-in stuttering (`AnyStep`), justice (weak fairness) family
   `Justice`, and compassion (strong fairness) family `Compassion`; infinite computation
   semantics (`Run`, `JustRun`, `FairRun`); linear-time temporal operators (`Next`, `Always`,
   `Eventually`, `Until`, `WeakUntil`, `Response`, `InfOften`, `EventuallyAlways`); and the
   Alpern–Schneider / Pnueli Safety–Liveness topology (`IsSafetyProp`, `IsLivenessProp`,
   `isSafetyProp_always`, `isSafetyProp_weakUntil`, `isLivenessProp_eventually`,
   `isLivenessProp_infOften`, `isLivenessProp_response`, `safety_and_liveness_iff_univ`, and
   `pnueli77_safety_liveness_decomposition`).
2. **`PNP.Pnueli77InvarianceAndEventualityCore`**:
   - **Flagship Theorem 1 (Safety Rules `INV` and `WAIT`):** Soundness and semantic completeness
     of Pnueli's inductive invariance rule (`pnueli77_inv_sound`, `pnueli77_inv_complete`,
     `pnueli77_inv_sound_and_complete`) and wait-for / precedence rule (`pnueli77_wait_sound`,
     `pnueli77_wait_complete`, `pnueli77_wait_sound_and_complete`) over arbitrary state spaces.
   - **Flagship Theorem 2 (Eventuality Rule `WELL` and Compassion Rule):** Soundness of
     Pnueli's well-founded helpful-justice rule (`pnueli77_well_sound`) over arbitrary state
     spaces and well-founded orders `(W, lt)`, soundness of strong-fairness response
     (`pnueli77_compassion_sound`), and finite-state semantic completeness of `WELL`
     (`pnueli77_eventuality_complete`, `pnueli77_eventuality_sound_and_complete`) via
     terminal-SCC peeling and periodic lasso counterexample extraction.
3. **`PNP.Pnueli77FairnessRankingCompletenessTheorem`**:
   - **Flagship Theorem 3 (Strict 3-Tier Fairness Hierarchy Separation):** Concrete 128-state
     Peterson 2-process mutual exclusion FTS (`petersonFTS`) proving mutual-exclusion safety on
     all runs (`peterson_mutex_safety`), unfair starvation (`peterson_unfair_starvation`), and
     wait-free liveness under weak fairness (`peterson_just_liveness`) via an explicit 6-level
     ranking function `petRank` and kernel-verified `decide` receipts; plus a concrete 8-state
     binary semaphore contention FTS (`semaphoreFTS`) separating weak fairness from strong
     fairness (`semaphore_justice_insufficient`, `semaphore_compassion_liveness`,
     `pnueli77_justice_strictly_weaker_than_compassion`, `pnueli77_fairness_hierarchy_strict`).
4. **`PNP.TemporalLogicProgramsPnueli77Atlas`** (this module):
   Builds five concrete cross-module bridges to live repository modules:
   - `PNP.FiniteAutomata`: DFA-to-FTS embedding (`dfaFTS`), exact reachability equivalence
     (`dfaFTS_reachable_iff_eval`), automaton emptiness as `INV` safety (`dfaFTS_empty_iff_inv`),
     and specialization to `wordDFA` and `compile`.
   - `PNP.CKSAPTimeEqPSPACETheorem`: Nondeterministic `ATM`-to-FTS embedding (`atmFTS`), exact
     reachability correspondence (`atmFTS_reachable_iff_reach`), and Savitch / `PSPACE` safety
     equivalence (`pnueli77_cks_savitch_safety_bridge`).
   - `PNP.ComputablePeanoProof`: Unbounded Peano proof-search FTS (`peanoProofSearchFTS`),
     connecting unprovability in `Peano` to Pnueli `INV` invariance (`pnueli77_peano_inv_bridge`)
     alongside primitive-recursive proof checking (`primrecRel_proof_peano`).
   - `PNP.SelfReduciblePSPACE`: Downward QBF self-reduction FTS (`qbfDownwardFTS`) proving both
     `INV` equivalence with global QBF correctness (`qbfDownwardFTS_localTest_iff_correct`) and
     `WELL`-certified leaf termination (`qbfDownwardFTS_terminates`).
   - `PNP.GrandBarrierSynthesis`: Unified synthesis (`pnueli77_grand_atlas_synthesis`) combining
     Pnueli's safety–liveness topology, `INV`/`WAIT`/`WELL` soundness and completeness, and
     3-tier fairness separations with unconditional constructive complexity separations.

## Prior-Art Credit and Honest Scope

- **Prior-art credit:** This work formalizes Amir Pnueli (1977 FOCS,
  `doi:10.1109/sfcs.1977.32`; 1981 TCS), drawing on the deductive calculus of Manna and Pnueli
  (1992/1995, *Temporal Verification of Reactive Systems*), the safety–liveness topology of
  Alpern and Schneider (1985), and Lamport's TLA+ (1994). Temporal transition systems, LTL,
  and safety/liveness rules have also been formalized previously in Isabelle/HOL, Coq, and Lean.
- **Semantic vs. syntactic completeness:** `pnueli77_inv_complete`, `pnueli77_wait_complete`,
  and `pnueli77_eventuality_complete` establish **semantic completeness** over arbitrary
  `State → Prop` predicates and `State → ℕ` ranking functions, rather than relative
  arithmetical expressibility inside a fixed first-order signature (such as `Peano`).
- **Finite-state completeness scope:** While soundness of `INV`, `WAIT`, `WELL`, and the
  compassion rule (`pnueli77_inv_sound`, `pnueli77_wait_sound`, `pnueli77_well_sound`,
  `pnueli77_compassion_sound`) holds for arbitrary (including infinite) state spaces and
  arbitrary well-founded ranking orders `(W, lt)`, the completeness theorem
  `pnueli77_eventuality_complete` is proved for finite-state, finite-transition systems
  (`[Fintype State] [Fintype S.Trans] [Nonempty S.Trans]`) using `ℕ`-valued SCC-peeling ranks.
-/

namespace PNP.TemporalLogicProgramsPnueli77Atlas

open PNP.Pnueli77TransitionSystemCore
open PNP.Pnueli77InvarianceAndEventualityCore
open PNP.Pnueli77FairnessRankingCompletenessTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (DFA Emptiness as `INV` Safety) -/

/-- Embed any deterministic finite automaton `M : DFA α σ` as a Fair Transition System whose
atomic transitions are indexed by alphabet symbols `a : α`. -/
def dfaFTS {α σ : Type} (M : DFA α σ) : FTS σ where
  Trans := α
  Init := fun s => s = M.start
  Step := fun a s s' => s' = M.step s a
  Justice := fun _ => False
  Compassion := fun _ => False

/-- Executing a finite word `w` from any reachable state of `dfaFTS M` stays reachable. -/
theorem dfaFTS_reachable_evalFrom {α σ : Type} (M : DFA α σ) :
    ∀ (w : List α) {s : σ}, Reachable (dfaFTS M) s →
      Reachable (dfaFTS M) (M.evalFrom s w)
  | [], _, hs => hs
  | a :: ws, _, hs =>
    dfaFTS_reachable_evalFrom M ws
      (Reachable.step hs ((dfaFTS M).anyStep_of_step (τ := a) rfl))

/-- **DFA-to-FTS Reachability Equivalence:** a state `s` is reachable in `dfaFTS M` iff some
finite input word `w : List α` drives `M` from `M.start` to `s`. -/
theorem dfaFTS_reachable_iff_eval {α σ : Type} (M : DFA α σ) (s : σ) :
    Reachable (dfaFTS M) s ↔ ∃ w : List α, M.evalFrom M.start w = s := by
  constructor
  · intro hr
    induction hr with
    | base hinit =>
      exact ⟨[], by simpa [dfaFTS] using hinit.symm⟩
    | step _ hstep ih =>
      rcases ih with ⟨w, hw⟩
      rcases hstep with ⟨a, ha⟩ | rfl
      · let a' : α := a
        refine ⟨w ++ [a'], ?_⟩
        rw [DFA.evalFrom_append_singleton, hw]
        exact ha.symm
      · exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    exact dfaFTS_reachable_evalFrom M w (Reachable.base rfl)

/-- **Automaton Emptiness as Pnueli `INV` Safety:** a DFA's language `M.accepts` is empty iff
there exists an inductive invariant `I` proving `□(∉ M.accept)` for `dfaFTS M`. -/
theorem dfaFTS_empty_iff_inv {α σ : Type} (M : DFA α σ) :
    (∀ w : List α, w ∉ M.accepts) ↔
      ∃ I, InvPremises (dfaFTS M) (fun s => s ∉ M.accept) I := by
  rw [← pnueli77_inv_sound_and_complete]
  constructor
  · intro hempty σ_tr hrun
    rw [always_stateP_iff]
    intro k hacc
    rcases (dfaFTS_reachable_iff_eval M (σ_tr k)).mp (reachable_of_run hrun k) with ⟨w, hw⟩
    exact hempty w (by change M.evalFrom M.start w ∈ M.accept; rw [hw]; exact hacc)
  · intro hsafe w hw
    have hr : Reachable (dfaFTS M) (M.evalFrom M.start w) :=
      (dfaFTS_reachable_iff_eval M _).mpr ⟨w, rfl⟩
    rcases (reachable_iff_exists_run (dfaFTS M) _).mp hr with ⟨σ_tr, k, hrun, hk⟩
    have hnot := (always_stateP_iff _ σ_tr).mp (hsafe σ_tr hrun) k
    rw [hk] at hnot
    exact hnot hw

/-- Specialization to `PNP.FiniteAutomata.compile`: the compiled finite-list DFA admits a
Pnueli `INV` non-acceptance safety proof iff the word list `words` is empty. -/
theorem compile_fts_inv_iff_nil {α : Type} [DecidableEq α] (words : List (List α)) :
    (∃ I, InvPremises (dfaFTS (PNP.FiniteAutomata.compile words))
        (fun s => s ∉ (PNP.FiniteAutomata.compile words).accept) I) ↔ words = [] := by
  rw [← dfaFTS_empty_iff_inv]
  constructor
  · intro hempty
    cases words with
    | nil => rfl
    | cons w ws =>
      exfalso
      exact hempty w ((PNP.FiniteAutomata.compile_accepts (w :: ws) w).mpr List.mem_cons_self)
  · intro hnil w hw
    subst hnil
    have hmem := (PNP.FiniteAutomata.compile_accepts [] w).mp hw
    exact List.not_mem_nil hmem

/-! ## Section 2: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (`ATM` Reachability & Savitch Safety) -/

/-- Embed any configuration-graph alternating machine `M : ATM C` starting from `root : C` as
a Fair Transition System whose transitions follow active edges of `M`. -/
def atmFTS {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (root : C) : FTS C where
  Trans := Unit
  Init := fun c => c = root
  Step := fun _ c d => (M.mode c).IsActive ∧ d ∈ M.next c
  Justice := fun _ => False
  Compassion := fun _ => False

/-- Appending one active edge preserves `ATM.Reach`. -/
theorem atm_reach_snoc {C : Type} {M : PNP.CKSAlternatingTMCore.ATM C} {n : ℕ} {a b c : C}
    (hab : M.Reach n a b) (hact : (M.mode b).IsActive) (hbc : c ∈ M.next b) :
    M.Reach (n + 1) a c := by
  induction hab with
  | refl _ => exact .step hact hbc (.refl c)
  | step ha hnext _ ih => exact .step ha hnext (ih hact hbc)

/-- **ATM-to-FTS Reachability Equivalence:** a configuration `d` is reachable in `atmFTS M root`
iff `d` is reachable in finitely many active steps `M.Reach n root d`. -/
theorem atmFTS_reachable_iff_reach {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (root d : C) :
    Reachable (atmFTS M root) d ↔ ∃ n, M.Reach n root d := by
  constructor
  · intro hr
    induction hr with
    | base hinit =>
      subst hinit
      exact ⟨0, .refl _⟩
    | step _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      rcases hstep with ⟨_, hact, hmem⟩ | rfl
      · exact ⟨n + 1, atm_reach_snoc hn hact hmem⟩
      · exact ⟨n, hn⟩
  · rintro ⟨n, hr⟩
    have hfwd : ∀ {m : ℕ} {x y : C}, Reachable (atmFTS M root) x → M.Reach m x y →
        Reachable (atmFTS M root) y := by
      intro m x y hx hxy
      induction hxy with
      | refl _ => exact hx
      | step ha hm _ ih =>
        exact ih (Reachable.step hx ((atmFTS M root).anyStep_of_step (τ := ()) ⟨ha, hm⟩))
    exact hfwd (Reachable.base rfl) hr

/-- **Nondeterministic `ATM` Non-Acceptance as Pnueli `INV` Safety:** for any nondeterministic
`ATM` `M`, `¬ M.Accepts root` iff `atmFTS M root` admits an inductive invariant `I` proving
`□(fun c => M.mode c ≠ .acc)`. -/
theorem atmFTS_nondet_nonaccept_iff_inv {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C)
    (hN : M.IsNondet) (root : C) :
    ¬ M.Accepts root ↔
      ∃ I, InvPremises (atmFTS M root) (fun c => M.mode c ≠ .acc) I := by
  rw [← pnueli77_inv_sound_and_complete, M.accepts_iff_exists_eval]
  constructor
  · intro hno σ hrun
    rw [always_stateP_iff]
    intro k hacc
    rcases (atmFTS_reachable_iff_reach M root (σ k)).mp (reachable_of_run hrun k) with ⟨n, hr⟩
    have hev : M.eval n root = true :=
      (M.eval_iff_path_of_nondet hN).mpr ⟨n, Nat.le_refl n, σ k, hr, hacc⟩
    exact hno ⟨n, hev⟩
  · intro hsafe ⟨t, ht⟩
    rcases (M.eval_iff_path_of_nondet hN).mp ht with ⟨n, _, d, hr, hacc⟩
    have hreach : Reachable (atmFTS M root) d := (atmFTS_reachable_iff_reach M root d).mpr ⟨n, hr⟩
    rcases (reachable_iff_exists_run (atmFTS M root) d).mp hreach with ⟨σ, k, hrun, hk⟩
    have hne := (always_stateP_iff _ σ).mp (hsafe σ hrun) k
    exact hne (hk.symm ▸ hacc)

/-- **Bridge to CKS81 Savitch & `APTIME = PSPACE`:** on any finite closed configuration space
`U` (`U.card ≤ 2 ^ W`), Savitch's alternating reachability evaluator rejects `root` iff
`atmFTS M root` has a Pnueli `INV` safety proof of `□(mode ≠ acc)`, coupled with CKS81's
`aptime_pspace_simulations`. -/
theorem pnueli77_cks_savitch_safety_bridge {C : Type} [DecidableEq C]
    (M : PNP.CKSAlternatingTMCore.ATM C) (hN : M.IsNondet) (U : Finset C) (root : C)
    (hU : ∀ n d, M.Reach n root d → d ∈ U) (W : ℕ) (hW : U.card ≤ 2 ^ W) :
    ((PNP.CKSAlternatingTimeVsSpaceCore.savitchATM
        (PNP.CKSAPTimeEqPSPACETheorem.encEdge M U)
        (PNP.CKSAPTimeEqPSPACETheorem.encGoal M U) W).eval
        (W * (W + 2) + W + 1)
        (.target (PNP.CKSAPTimeEqPSPACETheorem.encode U W root) W []) = false ↔
      ∃ I, InvPremises (atmFTS M root) (fun c => M.mode c ≠ .acc) I) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) := by
  refine ⟨?_, PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1⟩
  rw [← atmFTS_nondet_nonaccept_iff_inv M hN root,
      PNP.CKSAPTimeEqPSPACETheorem.accepts_iff_savitch M hN U root hU W hW]
  cases (PNP.CKSAlternatingTimeVsSpaceCore.savitchATM
      (PNP.CKSAPTimeEqPSPACETheorem.encEdge M U)
      (PNP.CKSAPTimeEqPSPACETheorem.encGoal M U) W).eval
      (W * (W + 2) + W + 1)
      (.target (PNP.CKSAPTimeEqPSPACETheorem.encode U W root) W []) <;> simp

/-! ## Section 3: Bridge to `PNP.ComputablePeanoProof` (Proof Search as `INV` Safety) -/

/-- Transition system enumerating all natural-number proof codes `0, 1, 2, ...` one step at a
time. -/
def peanoProofSearchFTS : FTS Nat where
  Trans := Unit
  Init := fun n => n = 0
  Step := fun _ n n' => n' = n + 1
  Justice := fun _ => False
  Compassion := fun _ => False

/-- Every natural number `n` is reachable in `peanoProofSearchFTS`. -/
theorem peanoProofSearchFTS_reachable (n : Nat) : Reachable peanoProofSearchFTS n := by
  induction n with
  | zero => exact Reachable.base rfl
  | succ n ih => exact Reachable.step ih (peanoProofSearchFTS.anyStep_of_step (τ := ()) rfl)

open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
  FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic in
/-- **Bridge to `PNP.ComputablePeanoProof`:** a sentence code `φ` has no Peano proof iff the
computable proof checker `checkProofPeanoNat d φ = false` admits a Pnueli `INV` inductive
safety proof on `peanoProofSearchFTS`, paired with primitive-recursive proof checking
(`primrecRel_proof_peano`). -/
theorem pnueli77_peano_inv_bridge (φ : Nat) :
    ((∀ d, ¬ Proof (V := Nat) Peano d φ) ↔
      ∃ I, InvPremises peanoProofSearchFTS
        (fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ = false) I) ∧
    PrimrecRel (Proof (V := Nat) Peano) := by
  refine ⟨?_, PNP.ComputablePeanoProof.primrecRel_proof_peano⟩
  rw [← pnueli77_inv_sound_and_complete]
  constructor
  · intro hno σ _
    rw [always_stateP_iff]
    intro k
    exact (PNP.ComputablePeanoProof.checkProofPeanoNat_eq_false_iff (σ k) φ).mpr (hno (σ k))
  · intro hsafe d
    rcases (reachable_iff_exists_run peanoProofSearchFTS d).mp (peanoProofSearchFTS_reachable d)
      with ⟨σ, k, hrun, hk⟩
    have hf := (always_stateP_iff _ σ).mp (hsafe σ hrun) k
    rw [hk] at hf
    exact (PNP.ComputablePeanoProof.checkProofPeanoNat_eq_false_iff d φ).mp hf

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` (QBF Self-Reduction `INV` & `WELL`) -/

/-- State type for downward QBF self-reduction: a quantifier prefix `qs` paired with a formula
of arity `qs.length`. -/
abbrev QBFState := Σ qs : List Bool, PNP.FiniteSearch.Formula qs.length

/-- Fair Transition System modeling downward QBF self-reduction: from `(q :: qs, f)`, transition
`b : Bool` restricts the leading quantified variable to `b`, yielding `(qs, f.restrict b)`.
Both restriction branches are weakly fair (`Justice := fun _ => True`). -/
def qbfDownwardFTS : FTS QBFState where
  Trans := Bool
  Init := fun _ => True
  Step := fun b s s' =>
    match s with
    | ⟨[], _⟩ => False
    | ⟨_ :: qs, f⟩ => s' = ⟨qs, f.restrict b⟩
  Justice := fun _ => True
  Compassion := fun _ => False

/-- **QBF Local Self-Consistency as Pnueli `INV` Safety:** a `BoundedQBFCandidate` `run` is
globally correct (`∀ qs f, run qs f = some (evalQBF qs f)`) iff `qbfLocalTest run` holds as a
Pnueli `INV` inductive invariant on `qbfDownwardFTS`. -/
theorem qbfDownwardFTS_localTest_iff_correct
    (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate) :
    (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f)) ↔
      ∃ I, InvPremises qbfDownwardFTS
        (fun s => PNP.SelfReduciblePSPACE.qbfLocalTest run s.1 s.2 = true) I := by
  rw [← PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
      ← pnueli77_inv_sound_and_complete]
  constructor
  · intro hall σ _
    rw [always_stateP_iff]
    intro k
    exact hall (σ k).1 (σ k).2
  · intro hsafe qs f
    have hrun : Run qbfDownwardFTS (fun _ => ⟨qs, f⟩) := run_const_of_init trivial
    exact (always_stateP_iff _ _).mp (hsafe _ hrun) 0

/-- **QBF Downward Self-Reduction Termination via Pnueli `WELL`:** every `JustRun` of
`qbfDownwardFTS` eventually reaches a quantifier-free base formula (`qs = []`), proved via
`pnueli77_well_sound` with ranking function `δ s := s.1.length` and helpful transition `false`. -/
theorem qbfDownwardFTS_terminates :
    ∀ σ, JustRun qbfDownwardFTS σ →
      Response (StateP (fun _ : QBFState => True)) (StateP (fun s : QBFState => s.1 = [])) σ := by
  apply pnueli77_well_sound (lt := (· < ·))
    (I := fun _ => True) (φ := fun _ => True) (δ := fun s => s.1.length) (helpful := fun _ => false)
  exact
    { wf := Nat.lt_wfRel.wf
      init_inv := fun _ _ => trivial
      inv_step := fun _ _ _ _ => trivial
      entry := fun _ _ _ => Or.inl trivial
      helpful_just := fun _ _ _ _ => trivial
      helpful_enabled := by
        rintro ⟨qs, f⟩ _ _ hne
        cases qs with
        | nil => exact (hne rfl).elim
        | cons q qs' => exact ⟨⟨qs', f.restrict false⟩, rfl⟩
      no_increase := by
        rintro ⟨qs, f⟩ s' _ _ hne hstep
        rcases hstep with ⟨b, hb⟩ | rfl
        · cases qs with
          | nil => exact hb.elim
          | cons q qs' =>
            subst hb
            exact Or.inr ⟨trivial, Or.inl (Nat.lt_succ_self qs'.length)⟩
        · exact Or.inr ⟨trivial, Or.inr rfl⟩
      helpful_decrease := by
        rintro ⟨qs, f⟩ s' _ _ hne hstep
        cases qs with
        | nil => exact (hne rfl).elim
        | cons q qs' =>
          subst hstep
          exact Or.inr ⟨trivial, Nat.lt_succ_self qs'.length⟩ }

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` (Grand Pnueli 1977 Atlas Synthesis) -/

/-- **Grand Pnueli (1977) Temporal Logic of Programs Atlas Synthesis:**
Unifies all four pillars of the Pnueli (1977 FOCS, `doi:10.1109/sfcs.1977.32`) formalization:
1. Alpern–Schneider / Pnueli Safety–Liveness Decomposition (`pnueli77_safety_liveness_decomposition`),
2. Soundness and semantic completeness of Pnueli's `INV` and `WAIT` safety rules
   (`pnueli77_inv_sound_and_complete`, `pnueli77_wait_sound_and_complete`),
3. Soundness (`pnueli77_well_sound`) and finite-state semantic completeness
   (`pnueli77_eventuality_complete`) of Pnueli's `WELL` eventuality rule,
4. Strict 3-tier separation of unfair, weakly fair (just), and strongly fair (compassionate)
   runs via Peterson mutual exclusion and binary semaphore contention
   (`pnueli77_fairness_hierarchy_strict`),
5. Together with QBF downward self-reduction termination (`qbfDownwardFTS_terminates`) and the
   repository's choice-free constructive complexity separations
   (`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`). -/
theorem pnueli77_grand_atlas_synthesis :
    (∀ {State : Type} (Φ : TraceProp State),
      ∃ S L, IsSafetyProp S ∧ IsLivenessProp L ∧ Φ = (fun σ => S σ ∧ L σ)) ∧
    (∀ {State : Type} (S : FTS State) (P : StatePred State),
      (∀ σ, Run S σ → Always (StateP P) σ) ↔ ∃ I, InvPremises S P I) ∧
    (∀ {State : Type} (S : FTS State) (P Q R : StatePred State),
      (∀ σ, Run S σ → Always (fun τ => StateP P τ → WeakUntil (StateP Q) (StateP R) τ) σ) ↔
        ∃ I φ, WaitPremises S P Q R I φ) ∧
    (∀ {State : Type} [Fintype State] [DecidableEq State]
      (S : FTS State) [Fintype S.Trans] [Nonempty S.Trans] (P Q : StatePred State),
      (∀ σ, JustRun S σ → Response (StateP P) (StateP Q) σ) ↔
        ∃ (I φ : StatePred State) (δ : State → ℕ) (helpful : ℕ → S.Trans),
          WellPremises S P Q (· < ·) I φ δ helpful) ∧
    ((∀ σ, Run petersonFTS σ → Always (StateP PetMutex) σ) ∧
     (∃ σ, Run petersonFTS σ ∧ ¬ Response (StateP PetTry1) (StateP PetCrit1) σ) ∧
     (∀ σ, JustRun petersonFTS σ → Response (StateP PetTry1) (StateP PetCrit1) σ)) ∧
    ((∀ σ, Run semaphoreFTS σ → Always (StateP SemMutex) σ) ∧
     (∃ σ, JustRun semaphoreFTS σ ∧ ¬ Response (StateP SemTry1) (StateP SemCrit1) σ) ∧
     (∀ σ, FairRun semaphoreFTS σ → Response (StateP SemTry1) (StateP SemCrit1) σ)) ∧
    (∀ σ, JustRun qbfDownwardFTS σ →
      Response (StateP (fun _ : QBFState => True)) (StateP (fun s : QBFState => s.1 = [])) σ) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun Φ => pnueli77_safety_liveness_decomposition Φ,
   fun S P => pnueli77_inv_sound_and_complete S P,
   fun S P Q R => pnueli77_wait_sound_and_complete S P Q R,
   fun {_ _ _} S {_ _} P Q => pnueli77_eventuality_sound_and_complete S P Q,
   peterson_three_way_theorem,
   ⟨semaphore_mutex_safety, semaphore_justice_insufficient, semaphore_compassion_liveness⟩,
   qbfDownwardFTS_terminates,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.TemporalLogicProgramsPnueli77Atlas
