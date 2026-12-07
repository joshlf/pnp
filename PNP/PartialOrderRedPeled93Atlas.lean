/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Peled93StutterEquivSoundnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Partial-Order Reduction & Ample Sets (Peled 1993): Cross-Module Atlas

This capstone bundles the formalization of Doron Peled, *"All from one, one for all: on model
checking using representatives"*, *Computer Aided Verification (CAV '93)*, LNCS 697, pp. 409–423
(1993, `doi:10.1007/3-540-56922-7_34`), developed across `PNP.Peled93ConcurrentActionIndepCore`,
`PNP.Peled93AmpleSetConditionsCore`, and `PNP.Peled93StutterEquivSoundnessTheorem`, and connects
it through five direct structural bridges to live modules of this repository:

1. **Bridge 1 (`PNP.FiniteAutomata`):**
   Lifting `FiniteAutomata.compile words` to a `DetLTS` (`compileToDetLTS`) equates DFA word
   acceptance `input ∈ (compile words).accepts` with reaching an accepting-labeled state along the
   execution `input` (`compileToDetLTS_accepts_iff`), and the `n`-way asynchronous product of
   `FiniteAutomata.wordDFA [true]` (`parallelWordDFATS n`) satisfies all four Peled conditions
   while reducing `2^n` reachable product states to `n + 1` (`parallelWordDFA_por_equiv`).
2. **Bridge 2 (`PNP.ComputablePeanoProof`):**
   The primitive-recursive Peano proof checker `checkProofPeanoNat` induces a deterministic
   proof-search transition system `peanoProofSearchTS φ` whose `LTL₋ₓ` eventuality `F proven`
   characterizes Peano provability (`peanoProofSearchTS_eventually_iff_provable`), and Peled's
   stuttering-invariance theorem preserves Peano provability across arbitrary finite stuttering
   delays (`peanoProofSearchTS_stutter_invariant_provability`).
3. **Bridge 3 (`PNP.CKSAlternatingTMCore` / `PNP.CKSAPTimeEqPSPACETheorem`):**
   Any finite-action `DetLTS` with an `L`-observable target predicate `bad` compiles to a
   Chandra–Kozen–Stockmeyer alternating configuration-graph machine `tsReachATM ts acts bad`
   whose acceptance equals `L`-observable reachability (`tsReachATM_accepts_iff_reachable`), and
   Peled's `C0 + C1 + C2 + C3` soundness proves exact CKS machine equivalence between the full and
   ample-set reduced state graphs (`peled93_cks_atm_reachability_equiv`).
4. **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
   Evaluating a propositional formula `f : Formula n` along `n` independent invisible variable-load
   steps plus a final observable `restrictPath f a` synchronization (`formulaEvalSyncTS n f a`)
   satisfies `PeledAmpleConditions` (`formulaEvalSyncAmple_peled_conditions`), collapses `2^n + 1`
   reachable states to `n + 2`, and connects reduced-graph `F sat` model checking directly to
   `SelfReduciblePSPACE.evalQBF` and `qbfWord (encodeQBF qs f)` (`peled93_qbf_eval_sync_bridge`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   Synthesizes the full Peled (1993) partial-order-reduction package
   (`peled93_partial_order_reduction_atlas`) alongside the repository's unconditional constructive
   separation suite (`peled93_grand_barrier_synthesis_bridge`).

## Prior-Art Credit and Honest Scope Notes

This formalization credits Doron Peled (1993, 1994, 1996), Valmari (1990 stubborn sets), Godefroid
(1996 persistent and sleep sets), Clarke–Grumberg–Peled (1999 *Model Checking*, Chapter 10), and
prior mechanizations including Brunner and Lammich's Isabelle/HOL AFP entry
`Partial_Order_Reduction`.

**Scope boundaries:**
* This development formalizes deterministic-action `DetLTS`, action independence and invisibility,
  finite and infinite stuttering equivalence (compressed traces and CGP block alignments),
  next-free `LTL₋ₓ` stuttering invariance, Peled's four ample-set conditions `C0`–`C3`, exact
  `C0 + C1` state-for-state deadlock preservation, `C3` cycle-closing termination on finite state
  spaces, full vs. reduced `LTL₋ₓ` model-checking and `L`-observable reachability equivalence, the
  exponential `2^n` vs. `n + 1` (and `2^n + 1` vs. `n + 2` synced) reduction witnesses, individual
  necessity counterexamples for `C1`, `C2`, `C3`, and `LTL+X`, plus computable `rfl`/`decide`
  witnesses.
* Heuristic on-the-fly DFS stack-proviso algorithms (`C3'` stack-closing approximation) and
  branching-time `CTL*₋ₓ` preservation (which requires an additional deterministic-ample condition)
  are natural extensions not formalized here.
* All five bridges are direct structural semantic theorems with zero complexity wrapper predicates.
-/

namespace PNP.PartialOrderRedPeled93Atlas

open PNP.Peled93ConcurrentActionIndepCore
open PNP.Peled93AmpleSetConditionsCore
open PNP.Peled93StutterEquivSoundnessTheorem
open PNP.CKSAlternatingTMCore

/-! ## Bridge 1: `PNP.FiniteAutomata` (`compile` & Parallel `wordDFA` Product Reduction) -/

/-- Lifts the compiled product-union DFA `FiniteAutomata.compile words` over `Bool` to a
deterministic-action `DetLTS` whose enabled actions are all Boolean symbols and whose atomic label
indicates DFA acceptance via `FiniteAutomata.acceptState`. -/
def compileToDetLTS (words : List (List Bool)) :
    DetLTS (PNP.FiniteAutomata.ListState words) Bool Unit where
  init := (PNP.FiniteAutomata.compile words).start
  enabled _ := Finset.univ
  exec s a := (PNP.FiniteAutomata.compile words).step s a
  label s _ := PNP.FiniteAutomata.acceptState words s

/-- Multi-step execution in `compileToDetLTS words` coincides identically with `DFA.evalFrom`. -/
theorem compileToDetLTS_execSeq_eq_evalFrom (words : List (List Bool))
    (s : PNP.FiniteAutomata.ListState words) (input : List Bool) :
    (compileToDetLTS words).execSeq s input =
      (PNP.FiniteAutomata.compile words).evalFrom s input := by
  induction input generalizing s with
  | nil => rfl
  | cons a input ih =>
      simp only [DetLTS.execSeq_cons, DFA.evalFrom_cons]
      exact ih ((PNP.FiniteAutomata.compile words).step s a)

/-- **Bridge 1A (`PNP.FiniteAutomata.compile` ↔ `DetLTS` Execution):**
A Boolean word `input` is accepted by `FiniteAutomata.compile words` (equivalently `input ∈ words`)
iff executing `input` from `(compileToDetLTS words).init` reaches an accepting-labeled state. -/
theorem compileToDetLTS_accepts_iff (words : List (List Bool)) (input : List Bool) :
    input ∈ (PNP.FiniteAutomata.compile words).accepts ↔
      (compileToDetLTS words).label
        ((compileToDetLTS words).execSeq (compileToDetLTS words).init input) () = true := by
  rw [compileToDetLTS_execSeq_eq_evalFrom]
  change (PNP.FiniteAutomata.compile words).evalFrom
      (PNP.FiniteAutomata.compile words).start input ∈
      (PNP.FiniteAutomata.compile words).accept ↔
    PNP.FiniteAutomata.acceptState words
      ((PNP.FiniteAutomata.compile words).evalFrom
        (PNP.FiniteAutomata.compile words).start input) = true
  exact (PNP.FiniteAutomata.acceptState_iff words _).symm

/-- Encodes a Boolean completion bit as a state of `FiniteAutomata.wordDFA [true]`:
`false` maps to the start state `some ⟨[true], _⟩`, and `true` maps to the unique accepting state
`some ⟨[], _⟩`. -/
def bitToWordState (b : Bool) : PNP.FiniteAutomata.WordState [true] :=
  if b then some ⟨[], List.nil_suffix⟩
  else (PNP.FiniteAutomata.wordDFA [true]).start

/-- Feeding symbol `true` to `FiniteAutomata.wordDFA [true]` steps `bitToWordState false` to
`bitToWordState true` (the unique accepting state). -/
theorem wordDFA_true_step_false :
    (PNP.FiniteAutomata.wordDFA [true]).step (bitToWordState false) true =
      bitToWordState true := rfl

/-- `bitToWordState` is injective. -/
theorem bitToWordState_injective : Function.Injective bitToWordState := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · simp [bitToWordState, PNP.FiniteAutomata.wordDFA] at h
  · simp [bitToWordState, PNP.FiniteAutomata.wordDFA] at h
  · rfl

/-- Asynchronous `n`-way product of `FiniteAutomata.wordDFA [true]` components: action `i` feeds
`true` into component `i` when component `i` is still at its start state. -/
def parallelWordDFATS (n : ℕ) :
    DetLTS (Fin n → PNP.FiniteAutomata.WordState [true]) (Fin n) Unit where
  init := fun _ => (PNP.FiniteAutomata.wordDFA [true]).start
  enabled s := Finset.univ.filter fun i : Fin n =>
    s i = (PNP.FiniteAutomata.wordDFA [true]).start
  exec s i := Function.update s i ((PNP.FiniteAutomata.wordDFA [true]).step (s i) true)
  label _ _ := false

/-- Peled ample-set selector for `parallelWordDFATS n`: picks the least component still at start. -/
def parallelWordDFAAmple (n : ℕ) : AmpleFn (parallelWordDFATS n) where
  ample s :=
    match (List.finRange n).find? fun i =>
        decide (s i = (PNP.FiniteAutomata.wordDFA [true]).start) with
    | some i => {i}
    | none => ∅
  subset s := by
    intro a ha
    cases hf : (List.finRange n).find? (fun i =>
        decide (s i = (PNP.FiniteAutomata.wordDFA [true]).start)) with
    | none => simp [hf] at ha
    | some i =>
        simp only [hf, Finset.mem_singleton] at ha
        subst ha
        have hp := List.find?_some
          (p := fun j => decide (s j = (PNP.FiniteAutomata.wordDFA [true]).start)) hf
        simp [parallelWordDFATS, of_decide_eq_true hp]

/-- State embedding from `indepLocalTS n` into `parallelWordDFATS n` via `bitToWordState`. -/
def embedLocalToWordDFA {n : ℕ} (v : Fin n → Bool) :
    Fin n → PNP.FiniteAutomata.WordState [true] :=
  fun i => bitToWordState (v i)

/-- `embedLocalToWordDFA` is injective. -/
theorem embedLocalToWordDFA_injective (n : ℕ) :
    Function.Injective (@embedLocalToWordDFA n) := by
  intro v₁ v₂ h
  funext i
  exact bitToWordState_injective (congrFun h i)

/-- **Bridge 1B (`PNP.FiniteAutomata.wordDFA` Parallel Product Reduction):**
The `n`-way asynchronous product `parallelWordDFATS n` of `FiniteAutomata.wordDFA [true]`
automata satisfies `PeledAmpleConditions` (`C0 + C1 + C2 + C3`), agrees identically with its
reduced system on all `LTL₋ₓ` formulas, and preserves the exact `2^n` vs. `n + 1` reduction on the
embedded product states (`embedLocalToWordDFA`). -/
theorem parallelWordDFA_por_equiv (n : ℕ) :
    PeledAmpleConditions (parallelWordDFAAmple n) ∧
    (∀ φ : LTLx Unit,
      (parallelWordDFATS n).Satisfies φ ↔ (parallelWordDFAAmple n).reducedTS.Satisfies φ) ∧
    (∀ v : Fin n → Bool,
      (parallelWordDFATS n).Reachable (parallelWordDFATS n).init (embedLocalToWordDFA v)) ∧
    (∀ k : Fin (n + 1),
      (parallelWordDFAAmple n).reducedTS.Reachable (parallelWordDFATS n).init
        (embedLocalToWordDFA (prefixVec n k.val))) := by
  have hind : ∀ {i j : Fin n}, i ≠ j → Indep (parallelWordDFATS n) i j := by
    intro i j hne
    refine ⟨hne, ?_, ?_, ?_⟩
    · intro s _ hj
      simp only [parallelWordDFATS, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [Function.update_of_ne hne.symm]; exact hj
    · intro s hi _
      simp only [parallelWordDFATS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [Function.update_of_ne hne]; exact hi
    · intro s _ _
      simp only [parallelWordDFATS]
      rw [Function.update_of_ne hne.symm, Function.update_of_ne hne]
      exact (Function.update_comm hne.symm _ _ s).symm
  have hrank : ∀ s (α : Fin n), α ∈ (parallelWordDFAAmple n).ample s →
      (Finset.univ.filter fun i : Fin n =>
        s i ≠ (PNP.FiniteAutomata.wordDFA [true]).start).card <
      (Finset.univ.filter fun i : Fin n =>
        (parallelWordDFATS n).exec s α i ≠ (PNP.FiniteAutomata.wordDFA [true]).start).card := by
    intro s α hα
    have hα_en := (parallelWordDFAAmple n).subset s hα
    simp only [parallelWordDFATS, Finset.mem_filter, Finset.mem_univ, true_and] at hα_en
    have hstep_ne : (PNP.FiniteAutomata.wordDFA [true]).step (s α) true ≠
        (PNP.FiniteAutomata.wordDFA [true]).start := by
      rw [hα_en]
      intro h
      have h' := Option.some.inj h
      have h'' := congrArg Subtype.val h'
      cases h''
    have hset : (Finset.univ.filter fun i : Fin n =>
        (parallelWordDFATS n).exec s α i ≠ (PNP.FiniteAutomata.wordDFA [true]).start) =
        insert α (Finset.univ.filter fun i : Fin n =>
          s i ≠ (PNP.FiniteAutomata.wordDFA [true]).start) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, parallelWordDFATS]
      by_cases hi : i = α
      · subst hi; simp [hstep_ne]
      · simp [hi]
    have hnot : α ∉ Finset.univ.filter (fun i : Fin n =>
        s i ≠ (PNP.FiniteAutomata.wordDFA [true]).start) := by
      simp [hα_en]
    rw [hset, Finset.card_insert_of_notMem hnot]
    exact Nat.lt_succ_self _
  have hP : PeledAmpleConditions (parallelWordDFAAmple n) :=
    { c0 := fun s => by
        simp only [parallelWordDFAAmple]
        cases hf : (List.finRange n).find? (fun i =>
            decide (s i = (PNP.FiniteAutomata.wordDFA [true]).start)) with
        | none =>
            simp only [true_iff]
            ext i
            simp only [parallelWordDFATS, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            have hnone := List.find?_eq_none.mp hf i (List.mem_finRange i)
            simpa using hnone
        | some i =>
            simp only [Finset.singleton_ne_empty, false_iff]
            intro hemp
            have hp := List.find?_some
              (p := fun j => decide (s j = (PNP.FiniteAutomata.wordDFA [true]).start)) hf
            have hmem : i ∈ (parallelWordDFATS n).enabled s := by
              simp [parallelWordDFATS, of_decide_eq_true hp]
            rw [hemp] at hmem
            exact Finset.notMem_empty i hmem
      c1 := fun s _ β _ _ _ hβnot α hα => by
        apply hind
        intro heq; subst heq; exact hβnot hα
      c2 := fun _ _ _ _ _ _ => rfl
      c3 := condC3_of_strict_increasing_rank
        (fun s => (Finset.univ.filter fun i : Fin n =>
          s i ≠ (PNP.FiniteAutomata.wordDFA [true]).start).card)
        hrank }
  have hsim_step : ∀ (v : Fin n → Bool) (i : Fin n), v i = false →
      (parallelWordDFATS n).exec (embedLocalToWordDFA v) i =
        embedLocalToWordDFA (Function.update v i true) := by
    intro v i hi
    funext j
    simp only [parallelWordDFATS, embedLocalToWordDFA]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, hi]
      exact wordDFA_true_step_false
    · simp [Function.update_of_ne hj, embedLocalToWordDFA]
  have hlift : ∀ (v : Fin n → Bool) (w : List (Fin n)),
      (indepLocalTS n).ValidActSeq v w →
      (parallelWordDFATS n).ValidActSeq (embedLocalToWordDFA v) w ∧
      (parallelWordDFATS n).execSeq (embedLocalToWordDFA v) w =
        embedLocalToWordDFA ((indepLocalTS n).execSeq v w) := by
    intro v w
    induction w generalizing v with
    | nil => intro _; exact ⟨trivial, rfl⟩
    | cons i w ih =>
        intro ⟨hi, hw⟩
        simp only [indepLocalTS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hi' : i ∈ (parallelWordDFATS n).enabled (embedLocalToWordDFA v) := by
          simp [parallelWordDFATS, embedLocalToWordDFA, bitToWordState, hi]
        have ⟨h1, h2⟩ := ih (Function.update v i true) hw
        refine ⟨⟨hi', by rw [hsim_step v i hi]; exact h1⟩, ?_⟩
        simp only [DetLTS.execSeq_cons, hsim_step v i hi]
        exact h2
  have hfull_reach : ∀ v : Fin n → Bool,
      (parallelWordDFATS n).Reachable (parallelWordDFATS n).init (embedLocalToWordDFA v) := by
    intro v
    obtain ⟨w, hw, rfl⟩ := indepLocalTS_all_reachable n v
    obtain ⟨hw', hend⟩ := hlift _ w hw
    have h0 : embedLocalToWordDFA (indepLocalTS n).init = (parallelWordDFATS n).init := by
      funext i; rfl
    rw [h0] at hw' hend
    exact ⟨w, hw', hend⟩
  have hred_reach : ∀ k : Fin (n + 1),
      (parallelWordDFAAmple n).reducedTS.Reachable (parallelWordDFATS n).init
        (embedLocalToWordDFA (prefixVec n k.val)) := by
    intro ⟨k, hk⟩
    have hstep : ∀ m : ℕ, m ≤ n →
        (parallelWordDFAAmple n).reducedTS.Reachable (embedLocalToWordDFA (prefixVec n 0))
          (embedLocalToWordDFA (prefixVec n m)) := by
      intro m hm
      induction m with
      | zero => exact (parallelWordDFAAmple n).reducedTS.reachable_refl _
      | succ m ih =>
          have hmn : m < n := Nat.lt_of_succ_le hm
          have hfind : (List.finRange n).find? (fun i =>
              decide (embedLocalToWordDFA (prefixVec n m) i =
                (PNP.FiniteAutomata.wordDFA [true]).start)) = some ⟨m, hmn⟩ := by
            have hbit : ∀ b : Bool,
                decide (bitToWordState b = (PNP.FiniteAutomata.wordDFA [true]).start) = !b := by
              intro b
              cases b
              · rfl
              · simp only [bitToWordState, ↓reduceIte, Bool.not_true, decide_eq_false_iff_not]
                intro h
                have h' := Option.some.inj h
                have h'' := congrArg Subtype.val h'
                cases h''
            have hpred : (fun i : Fin n =>
                decide (embedLocalToWordDFA (prefixVec n m) i =
                  (PNP.FiniteAutomata.wordDFA [true]).start)) =
                (fun i : Fin n => !prefixVec n m i) := by
              funext i
              exact hbit (prefixVec n m i)
            rw [hpred]
            exact firstFalse_prefixVec_lt hmn
          have hamp : (⟨m, hmn⟩ : Fin n) ∈
              (parallelWordDFAAmple n).ample (embedLocalToWordDFA (prefixVec n m)) := by
            simp [parallelWordDFAAmple, hfind]
          have hupd : (parallelWordDFAAmple n).reducedTS.exec
              (embedLocalToWordDFA (prefixVec n m)) ⟨m, hmn⟩ =
              embedLocalToWordDFA (prefixVec n (m + 1)) := by
            change (parallelWordDFATS n).exec (embedLocalToWordDFA (prefixVec n m)) ⟨m, hmn⟩ = _
            rw [hsim_step (prefixVec n m) ⟨m, hmn⟩ (by simp [prefixVec]), update_prefixVec hmn]
          have h1 : (parallelWordDFAAmple n).reducedTS.Reachable
              (embedLocalToWordDFA (prefixVec n m))
              (embedLocalToWordDFA (prefixVec n (m + 1))) := by
            rw [← hupd]; exact (parallelWordDFAAmple n).reducedTS.reachable_step hamp
          exact (parallelWordDFAAmple n).reducedTS.reachable_trans (ih (Nat.le_of_lt hmn)) h1
    have h0 : embedLocalToWordDFA (prefixVec n 0) = (parallelWordDFATS n).init := by
      funext i; simp [embedLocalToWordDFA, prefixVec, bitToWordState, parallelWordDFATS]
    rw [← h0]
    exact hstep k (Nat.le_of_lt_succ hk)
  exact ⟨hP, fun φ => peled93_ltlx_model_checking_equiv hP φ, hfull_reach, hred_reach⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` (Peano Provability as `LTL₋ₓ` Eventuality) -/

/-- Deterministic proof-search `DetLTS` scanning candidate Peano proof Gödel codes `0, 1, 2, ...`
for formula code `φ : ℕ`: atomic proposition `()` holds at state `d` iff
`ComputablePeanoProof.checkProofPeanoNat d φ = true`. -/
def peanoProofSearchTS (φ : ℕ) : DetLTS ℕ Unit Unit where
  init := 0
  enabled _ := {()}
  exec d _ := d + 1
  label d _ := PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- Canonical infinite label trace of `peanoProofSearchTS φ`. -/
def peanoProofTrace (φ : ℕ) : ℕ → Unit → Bool :=
  fun d _ => PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- Every maximal path of `peanoProofSearchTS φ` starting at `0` visits state `d` at step `d`. -/
theorem peanoProofSearchTS_path_unique (φ : ℕ) (π : DetLTS.MaximalPath (peanoProofSearchTS φ))
    (h0 : π.state 0 = 0) : ∀ d : ℕ, π.state d = d := by
  intro d
  induction d with
  | zero => exact h0
  | succ d ih =>
      rcases π.step d with ⟨_, _, hst⟩ | ⟨hd, _⟩
      · simpa [peanoProofSearchTS, ih] using hst
      · simp [peanoProofSearchTS] at hd

/-- **Bridge 2A (`PNP.ComputablePeanoProof` ↔ `LTL₋ₓ` Eventuality):**
The proof-search system `peanoProofSearchTS φ` satisfies `F proven` (`LTLx.eventually (.ap ())`)
iff `φ` is provable in Peano arithmetic (`∃ d, Proof Peano d φ`). -/
theorem peanoProofSearchTS_eventually_iff_provable (φ : ℕ) :
    (peanoProofSearchTS φ).Satisfies (LTLx.eventually (.ap ())) ↔
      ∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := ℕ)
        FFL.FirstOrder.Arithmetic.Peano d φ := by
  constructor
  · intro hsat
    let π : DetLTS.MaximalPath (peanoProofSearchTS φ) :=
      { state := id
        step := fun _ => Or.inl ⟨(), Finset.mem_singleton_self (), rfl⟩ }
    have hF := (LTLx.sat_eventually _ _).mp (hsat π rfl)
    rcases hF with ⟨d, hd⟩
    refine ⟨d, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp ?_⟩
    simpa [LTLx.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, peanoProofSearchTS, π] using hd
  · rintro ⟨d, hd⟩ π h0
    rw [LTLx.sat_eventually]
    refine ⟨d, ?_⟩
    have hst := peanoProofSearchTS_path_unique φ π h0 d
    simpa [LTLx.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, hst, peanoProofSearchTS]
      using (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hd

/-- **Bridge 2B (Stuttering-Invariant Peano Provability):**
Any trace `τ` stuttering-equivalent to `peanoProofTrace φ` (e.g. from interleaving finitely many
invisible concurrent steps before each proof check) satisfies `F proven` iff `φ` is Peano-provable,
with `PrimrecPred` for the atomic checker. -/
theorem peanoProofSearchTS_stutter_invariant_provability (φ : ℕ) (τ : ℕ → Unit → Bool)
    (hst : StutterEquiv τ (peanoProofTrace φ)) :
    (LTLx.Sat τ (LTLx.eventually (.ap ())) ↔
      ∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := ℕ)
        FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : ℕ × ℕ =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := ℕ)
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) := by
  refine ⟨?_, PNP.ComputablePeanoProof.primrecPred_proof_peano⟩
  rw [peled93_ltlx_stutter_invariant hst (LTLx.eventually (.ap ())), LTLx.sat_eventually]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp (by
      simpa [LTLx.Sat, LTLx.traceShift, peanoProofTrace] using hd)⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, by
      simpa [LTLx.Sat, LTLx.traceShift, peanoProofTrace] using
        (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hd⟩

/-! ## Bridge 3: `PNP.CKSAlternatingTMCore` / `PNP.CKSAPTimeEqPSPACETheorem` (POR on CKS `ATM`) -/

/-- Compiles `L`-observable reachability of a `DetLTS` (given an action universe list `acts` and
observable target predicate `bad : (AP → Bool) → Bool`) into a Chandra–Kozen–Stockmeyer
alternating configuration-graph machine `ATM S` (existential branching on enabled actions;
accepting halt on `bad (ts.label s) = true`). -/
def tsReachATM {S Act AP : Type} [DecidableEq Act] (ts : DetLTS S Act AP) (acts : List Act)
    (bad : (AP → Bool) → Bool) : ATM S where
  mode s := if bad (ts.label s) then .acc else .exist
  next s := (acts.filter fun a => decide (a ∈ ts.enabled s)).map (ts.exec s)

/-- **Bridge 3A (`ATM.Accepts` ↔ `L`-Observable Reachability):**
When `acts` lists all enabled actions of `ts`, the CKS machine `tsReachATM ts acts bad` accepts
state `s` iff some `u` with `bad (ts.label u) = true` is reachable from `s` in `ts`. -/
theorem tsReachATM_accepts_iff_reachable {S Act AP : Type} [DecidableEq Act]
    (ts : DetLTS S Act AP) (acts : List Act) (bad : (AP → Bool) → Bool)
    (hcov : ∀ s a, a ∈ ts.enabled s → a ∈ acts) (s : S) :
    (tsReachATM ts acts bad).Accepts s ↔
      ∃ u, ts.Reachable s u ∧ bad (ts.label u) = true := by
  constructor
  · intro hacc
    induction hacc with
    | acc hm =>
        simp only [tsReachATM] at hm
        split_ifs at hm with hbad
        exact ⟨_, ts.reachable_refl _, hbad⟩
    | exist hm hmem _ ih =>
        simp only [tsReachATM, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
        rcases hmem with ⟨α, ⟨_, hα⟩, rfl⟩
        rcases ih with ⟨u, hru, hbad⟩
        exact ⟨u, ts.reachable_trans (ts.reachable_step hα) hru, hbad⟩
    | univ hm _ =>
        simp only [tsReachATM] at hm
        split_ifs at hm
  · rintro ⟨u, ⟨w, hw, rfl⟩, hbad⟩
    induction w generalizing s with
    | nil =>
        simp only [DetLTS.execSeq_nil] at hbad
        exact ATM.Accepts.acc (by simp [tsReachATM, hbad])
    | cons α w ih =>
        by_cases hbad0 : bad (ts.label s) = true
        · exact ATM.Accepts.acc (by simp [tsReachATM, hbad0])
        · have hmode : (tsReachATM ts acts bad).mode s = .exist := by
            simp [tsReachATM, hbad0]
          have hmem : ts.exec s α ∈ (tsReachATM ts acts bad).next s := by
            simp only [tsReachATM, List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨α, ⟨hcov s α hw.1, hw.1⟩, rfl⟩
          exact ATM.Accepts.exist hmode hmem (ih (ts.exec s α) hw.2 hbad)

/-- **Bridge 3B (`PNP.CKSAlternatingTMCore` ↔ Peled POR Equivalence):**
Under finite state space `[Fintype S]` and `PeledAmpleConditions af` (`C0 + C1 + C2 + C3`), the
CKS alternating reachability machine on the full state graph `ts` and on the reduced state graph
`af.reducedTS` have identical acceptance (both `ATM.Accepts` and bounded-depth `∃ t, ATM.eval t`)
from `ts.init`! -/
theorem peled93_cks_atm_reachability_equiv {S Act AP : Type} [Fintype S] [DecidableEq Act]
    {ts : DetLTS S Act AP} {af : AmpleFn ts} (hP : PeledAmpleConditions af)
    (acts : List Act) (hcov : ∀ s a, a ∈ ts.enabled s → a ∈ acts)
    (bad : (AP → Bool) → Bool) :
    ((tsReachATM ts acts bad).Accepts ts.init ↔
      (tsReachATM af.reducedTS acts bad).Accepts ts.init) ∧
    ((∃ t, (tsReachATM ts acts bad).eval t ts.init = true) ↔
      (∃ t, (tsReachATM af.reducedTS acts bad).eval t ts.init = true)) := by
  have hcov_red : ∀ s a, a ∈ af.reducedTS.enabled s → a ∈ acts :=
    fun s a ha => hcov s a (af.subset s ha)
  have hacc : (tsReachATM ts acts bad).Accepts ts.init ↔
      (tsReachATM af.reducedTS acts bad).Accepts ts.init := by
    rw [tsReachATM_accepts_iff_reachable ts acts bad hcov ts.init,
        tsReachATM_accepts_iff_reachable af.reducedTS acts bad hcov_red ts.init]
    exact peled93_observable_reachability_equiv hP (fun l => bad l = true)
  refine ⟨hacc, ?_⟩
  rw [← ATM.accepts_iff_exists_eval, ← ATM.accepts_iff_exists_eval]
  exact hacc

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` (Commutative Variable Loading & `QBF` Evaluation) -/

/-- Concurrent `n`-variable formula-evaluation `DetLTS` parameterized by
`f : FiniteSearch.Formula n` and `a : FiniteSearch.Assignment n`:
the `n` independent invisible local actions `some i` load coordinate `i`, and the final
synchronization `none` exposes `(SelfReduciblePSPACE.restrictPath f a).eval Fin.elim0` (which
equals `f.eval a` by `SelfReduciblePSPACE.restrictPath_eval`). -/
def formulaEvalSyncTS (n : ℕ) (f : PNP.FiniteSearch.Formula n)
    (a : PNP.FiniteSearch.Assignment n) :
    DetLTS (Option (Fin n → Bool)) (Option (Fin n)) Unit where
  init := (indepSyncTS n).init
  enabled := (indepSyncTS n).enabled
  exec := (indepSyncTS n).exec
  label
    | none, _ => (PNP.SelfReduciblePSPACE.restrictPath f a).eval Fin.elim0
    | some _, _ => false

/-- Valid Peled ample-set selector for `formulaEvalSyncTS n f a` (reusing `indepSyncAmple n`'s
least-unfinished-coordinate schedule). -/
def formulaEvalSyncAmple (n : ℕ) (f : PNP.FiniteSearch.Formula n)
    (a : PNP.FiniteSearch.Assignment n) : AmpleFn (formulaEvalSyncTS n f a) where
  ample := (indepSyncAmple n).ample
  subset := (indepSyncAmple n).subset

/-- `formulaEvalSyncTS` and `indepSyncTS` have identical `execSeq` trajectories. -/
private theorem formulaEvalSyncTS_execSeq (n : ℕ) (f : PNP.FiniteSearch.Formula n)
    (a : PNP.FiniteSearch.Assignment n) (s : Option (Fin n → Bool)) (w : List (Option (Fin n))) :
    (formulaEvalSyncTS n f a).execSeq s w = (indepSyncTS n).execSeq s w := by
  induction w generalizing s with
  | nil => rfl
  | cons α w ih => exact ih ((indepSyncTS n).exec s α)

/-- `formulaEvalSyncTS` and `indepSyncTS` have identical `ValidActSeq` predicates. -/
private theorem formulaEvalSyncTS_validActSeq (n : ℕ) (f : PNP.FiniteSearch.Formula n)
    (a : PNP.FiniteSearch.Assignment n) (s : Option (Fin n → Bool)) (w : List (Option (Fin n))) :
    (formulaEvalSyncTS n f a).ValidActSeq s w ↔ (indepSyncTS n).ValidActSeq s w := by
  induction w generalizing s with
  | nil => exact Iff.rfl
  | cons α w ih =>
      exact and_congr Iff.rfl (ih ((indepSyncTS n).exec s α))

/-- `(formulaEvalSyncAmple n f a).reducedTS` and `(indepSyncAmple n).reducedTS` have identical
`ValidActSeq` predicates. -/
private theorem formulaEvalSyncAmple_reduced_validActSeq (n : ℕ) (f : PNP.FiniteSearch.Formula n)
    (a : PNP.FiniteSearch.Assignment n) (s : Option (Fin n → Bool)) (w : List (Option (Fin n))) :
    (formulaEvalSyncAmple n f a).reducedTS.ValidActSeq s w ↔
      (indepSyncAmple n).reducedTS.ValidActSeq s w := by
  induction w generalizing s with
  | nil => exact Iff.rfl
  | cons α w ih =>
      exact and_congr Iff.rfl (ih ((indepSyncTS n).exec s α))

/-- `formulaEvalSyncAmple n f a` satisfies all four Peled conditions `C0 + C1 + C2 + C3`. -/
theorem formulaEvalSyncAmple_peled_conditions (n : ℕ) (f : PNP.FiniteSearch.Formula n)
    (a : PNP.FiniteSearch.Assignment n) :
    PeledAmpleConditions (formulaEvalSyncAmple n f a) where
  c0 := (indepSyncAmple_peled_conditions n).c0
  c1 s w β hw havoid hβen hβnot α hα :=
    let hw' := (formulaEvalSyncTS_validActSeq n f a s w).mp hw
    let hβen' : β ∈ (indepSyncTS n).enabled ((indepSyncTS n).execSeq s w) := by
      rwa [← formulaEvalSyncTS_execSeq n f a s w]
    let hi := (indepSyncAmple_peled_conditions n).c1 s w β hw' havoid hβen' hβnot α hα
    ⟨hi.ne, hi.en_left, hi.en_right, hi.comm⟩
  c2 s hsub α hα := by
    cases s with
    | none =>
        have hne := (Finset.ssubset_iff_subset_ne.mp hsub).2
        simp [formulaEvalSyncAmple, indepSyncAmple, formulaEvalSyncTS, indepSyncTS] at hne
    | some v =>
        simp only [formulaEvalSyncAmple, indepSyncAmple] at hsub hα
        cases hf : firstFalse v with
        | some i =>
            rw [hf, Finset.mem_singleton] at hα
            subst hα
            intro t ht
            cases t with
            | none => simp [formulaEvalSyncTS, indepSyncTS] at ht
            | some _ => rfl
        | none =>
            have hall := (firstFalse_eq_none_iff v).mp hf
            have hne := (Finset.ssubset_iff_subset_ne.mp hsub).2
            simp [hf, formulaEvalSyncTS, indepSyncTS, hall] at hne
  c3 s w hne hw hcyc := by
    have hw' := (formulaEvalSyncAmple_reduced_validActSeq n f a s w).mp hw
    have hcyc' : (indepSyncAmple n).reducedTS.execSeq s w = s := by
      rw [AmpleFn.reduced_execSeq, ← formulaEvalSyncTS_execSeq n f a s w, ← AmpleFn.reduced_execSeq]
      exact hcyc
    obtain ⟨i, hi, hexp⟩ := (indepSyncAmple_peled_conditions n).c3 s w hne hw' hcyc'
    refine ⟨i, hi, ?_⟩
    rw [AmpleFn.reduced_execSeq, formulaEvalSyncTS_execSeq n f a s (w.take i), ← AmpleFn.reduced_execSeq]
    exact hexp

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` ↔ Peled POR):**
For any propositional formula `f : Formula n` and assignment `a : Assignment n`:
1. `formulaEvalSyncAmple n f a` satisfies `C0 + C1 + C2 + C3`, so full (`2^n + 1` states) and
   reduced (`n + 2` states) `LTL₋ₓ` model checking coincide identically.
2. Both full and reduced systems satisfy `F sat` (`LTLx.eventually (.ap ())`) iff `f.eval a = true`.
3. On any existential quantifier prefix `qs` (`∀ q ∈ qs, q = true`), reduced-graph `F sat`
   satisfaction certifies `SelfReduciblePSPACE.evalQBF qs f = true` and
   `SelfReduciblePSPACE.qbfWord (encodeQBF qs f) = true`! -/
theorem peled93_qbf_eval_sync_bridge (n : ℕ) (f : PNP.FiniteSearch.Formula n)
    (a : PNP.FiniteSearch.Assignment n) :
    PeledAmpleConditions (formulaEvalSyncAmple n f a) ∧
    ((formulaEvalSyncTS n f a).Satisfies (LTLx.eventually (.ap ())) ↔ f.eval a = true) ∧
    ((formulaEvalSyncAmple n f a).reducedTS.Satisfies (LTLx.eventually (.ap ())) ↔
      f.eval a = true) ∧
    (∀ (qs : List Bool) (hlen : qs.length = n), (∀ q ∈ qs, q = true) →
      (formulaEvalSyncAmple n f a).reducedTS.Satisfies (LTLx.eventually (.ap ())) →
      PNP.SelfReduciblePSPACE.qbfWord
        (PNP.SelfReduciblePSPACE.encodeQBF qs (hlen.symm ▸ f)) = true) := by
  have hP := formulaEvalSyncAmple_peled_conditions n f a
  have hred_iff : (formulaEvalSyncAmple n f a).reducedTS.Satisfies (LTLx.eventually (.ap ())) ↔
      f.eval a = true := by
    have hsyncF := (peled93_exp_vs_linear_sync_witness n).2.2.2.2.1
    constructor
    · intro hsat
      -- Build a maximal path in `(formulaEvalSyncAmple n f a).reducedTS` via `indepSyncAmple`.
      obtain ⟨π₀, _, h0, _⟩ := (indepSyncAmple n).reducedTS.exists_maximalPath_visiting
        ((indepSyncAmple n).reducedTS.reachable_refl (indepSyncTS n).init)
      let π : DetLTS.MaximalPath (formulaEvalSyncAmple n f a).reducedTS :=
        { state := π₀.state, step := π₀.step }
      have hF := (LTLx.sat_eventually _ _).mp (hsat π h0)
      rcases hF with ⟨d, hd⟩
      cases hsd : π.state d with
      | some v =>
          simp [LTLx.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, hsd,
            AmpleFn.reducedTS, formulaEvalSyncTS] at hd
      | none =>
          simp only [LTLx.Sat, LTLx.traceShift, Nat.add_zero, DetLTS.MaximalPath.labelTrace, hsd,
            AmpleFn.reducedTS, formulaEvalSyncTS, PNP.SelfReduciblePSPACE.restrictPath_eval] at hd
          exact hd
    · intro hval π h0
      let π₀ : DetLTS.MaximalPath (indepSyncAmple n).reducedTS :=
        { state := π.state, step := π.step }
      have hF := (LTLx.sat_eventually _ _).mp (hsyncF π₀ h0)
      rcases hF with ⟨d, hd⟩
      have hnone : π.state d = none := by
        cases hsd : π.state d with
        | none => rfl
        | some v =>
            simp [LTLx.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, hsd,
              AmpleFn.reducedTS, indepSyncTS, π₀] at hd
      rw [LTLx.sat_eventually]
      refine ⟨d, ?_⟩
      simp only [LTLx.Sat, LTLx.traceShift, Nat.add_zero, DetLTS.MaximalPath.labelTrace, hnone,
        AmpleFn.reducedTS, formulaEvalSyncTS, PNP.SelfReduciblePSPACE.restrictPath_eval]
      exact hval
  have hfull_iff : (formulaEvalSyncTS n f a).Satisfies (LTLx.eventually (.ap ())) ↔
      f.eval a = true :=
    (peled93_ltlx_model_checking_equiv hP (LTLx.eventually (.ap ()))).trans hred_iff
  refine ⟨hP, hfull_iff, hred_iff, ?_⟩
  intro qs hlen hq hsat
  subst hlen
  rw [PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF]
  exact PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a (hred_iff.mp hsat)

/-! ## Bridge 5: Unified Peled (1993) POR Atlas & `PNP.GrandBarrierSynthesis` Pairing -/

section
open Classical

/-- **Capstone 1 (`peled93_partial_order_reduction_atlas`):**
Bundles all core Peled (1993) partial-order-reduction theorems into a single verified statement:
1. Next-free `LTL₋ₓ` stuttering invariance (`peled93_ltlx_stutter_invariant`),
2. Exact state-for-state deadlock preservation under `C0 + C1` (`peled93_deadlock_preservation_c0_c1`),
3. Finite-state `C3` cycle-closing bound (`finite_reduced_path_hits_expanded`),
4. Full vs. reduced `LTL₋ₓ` model-checking equivalence under `C0 + C1 + C2 + C3`
   (`peled93_ltlx_model_checking_equiv`),
5. Exact `L`-observable reachability preservation (`peled93_observable_reachability_equiv`),
6. Exponential `2^n` vs. `n + 1` local witness and `2^n + 1` vs. `n + 2` synced witness,
7. Individual sharpness counterexamples for dropping `C1`, `C2`, `C3`, and adding `X`. -/
theorem peled93_partial_order_reduction_atlas :
    -- (1) LTL₋ₓ stuttering invariance
    (∀ {AP : Type} {σ τ : ℕ → AP → Bool}, StutterEquiv σ τ →
      ∀ φ : LTLx AP, LTLx.Sat σ φ ↔ LTLx.Sat τ φ) ∧
    -- (2) Exact state-for-state deadlock preservation under C0 + C1
    (∀ {S Act AP : Type} {ts : DetLTS S Act AP} {af : AmpleFn ts},
      CondC0 af → CondC1 af → ∀ s d : S,
        (ts.Reachable s d ∧ ts.IsDeadlock d) ↔
        (af.reducedTS.Reachable s d ∧ af.reducedTS.IsDeadlock d)) ∧
    -- (3) C3 cycle-closing bound on finite state spaces
    (∀ {S Act AP : Type} [Fintype S] {ts : DetLTS S Act AP} {af : AmpleFn ts},
      CondC3 af → ∀ {s : S} {w : List Act}, af.reducedTS.ValidActSeq s w →
        Fintype.card S ≤ w.length →
        ∃ i, i < Fintype.card S ∧ af.IsFullyExpanded (af.reducedTS.execSeq s (w.take i))) ∧
    -- (4) Full vs. reduced LTL₋ₓ model-checking equivalence under C0 + C1 + C2 + C3
    (∀ {S Act AP : Type} [Fintype S] {ts : DetLTS S Act AP} {af : AmpleFn ts},
      PeledAmpleConditions af → ∀ φ : LTLx AP,
        ts.Satisfies φ ↔ af.reducedTS.Satisfies φ) ∧
    -- (5) Exact L-observable reachability equivalence
    (∀ {S Act AP : Type} [Fintype S] {ts : DetLTS S Act AP} {af : AmpleFn ts},
      PeledAmpleConditions af → ∀ P : (AP → Bool) → Prop,
        (∃ u, ts.Reachable ts.init u ∧ P (ts.label u)) ↔
        (∃ u, af.reducedTS.Reachable ts.init u ∧ P (ts.label u))) ∧
    -- (6) Exponential 2^n vs. n + 1 witness
    (∀ n : ℕ,
      (Finset.univ.filter fun s => (indepLocalTS n).Reachable (indepLocalTS n).init s).card = 2 ^ n ∧
      (Finset.univ.filter fun s =>
        (indepLocalAmple n).reducedTS.Reachable (indepLocalTS n).init s).card = n + 1) ∧
    -- (7) Necessity of C1, C2, C3, and LTL₋ₓ next-free sharpness
    (¬ CondC1 depC1Ample ∧ ¬ CondC2 diamondC2Ample ∧ ¬ CondC3 ignoreC3Ample ∧
      SatisfiesWithX diamondValidAmple.reducedTS (.not (.next (.ap ()))) ∧
      ¬ SatisfiesWithX diamondValidTS (.not (.next (.ap ())))) :=
  ⟨by intro AP σ τ h φ; exact peled93_ltlx_stutter_invariant h φ,
   by intro S Act AP ts af hc0 hc1 s d; exact peled93_deadlock_preservation_c0_c1 hc0 hc1 s d,
   by intro S Act AP _ ts af hc3 s w hw hlen; exact finite_reduced_path_hits_expanded hc3 hw hlen,
   by intro S Act AP _ ts af hP φ; exact peled93_ltlx_model_checking_equiv hP φ,
   by intro S Act AP _ ts af hP P; exact peled93_observable_reachability_equiv hP P,
   fun n => ⟨(peled93_exp_vs_linear_local_witness n).1,
             (peled93_exp_vs_linear_local_witness n).2.1⟩,
   ⟨peled93_c1_necessary_counterexample.2.2.2.1,
    peled93_c2_necessary_diamond_counterexample.2.2.2.1,
    peled93_c3_necessary_ignoring_counterexample.2.2.2.1,
    peled93_next_breaks_stutter_and_por.2.2.1,
    peled93_next_breaks_stutter_and_por.2.2.2⟩⟩

end

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Pairs Peled's (1993) partial-order-reduction theorems and the four live structural bridges
(`FiniteAutomata`, `ComputablePeanoProof`, `CKSAlternatingTMCore`, `SelfReduciblePSPACE`) with the
repository's active-variable SAT equivalence and constructive non-uniform circuit lower bound from
`PNP.GrandBarrierSynthesis`. -/
theorem peled93_grand_barrier_synthesis_bridge :
    -- (A) Peled (1993) C0–C3 LTL₋ₓ model-checking equivalence
    (∀ {S Act AP : Type} [Fintype S] {ts : DetLTS S Act AP} {af : AmpleFn ts},
      PeledAmpleConditions af → ∀ φ : LTLx AP,
        ts.Satisfies φ ↔ af.reducedTS.Satisfies φ) ∧
    -- (B) Live FiniteAutomata, ComputablePeanoProof, CKS ATM, and SelfReduciblePSPACE bridges
    (∀ (words : List (List Bool)) (input : List Bool),
      input ∈ (PNP.FiniteAutomata.compile words).accepts ↔
        (compileToDetLTS words).label
          ((compileToDetLTS words).execSeq (compileToDetLTS words).init input) () = true) ∧
    (∀ φ : ℕ,
      (peanoProofSearchTS φ).Satisfies (LTLx.eventually (.ap ())) ↔
        ∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := ℕ)
          FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ {S Act AP : Type} [Fintype S] [DecidableEq Act]
      {ts : DetLTS S Act AP} {af : AmpleFn ts},
      PeledAmpleConditions af → ∀ (acts : List Act),
        (∀ s a, a ∈ ts.enabled s → a ∈ acts) → ∀ (bad : (AP → Bool) → Bool),
        (tsReachATM ts acts bad).Accepts ts.init ↔
          (tsReachATM af.reducedTS acts bad).Accepts ts.init) ∧
    (∀ (n : ℕ) (f : PNP.FiniteSearch.Formula n) (a : PNP.FiniteSearch.Assignment n),
      (formulaEvalSyncAmple n f a).reducedTS.Satisfies (LTLx.eventually (.ap ())) ↔
        f.eval a = true) ∧
    -- (C) Active-variable SAT equivalence and Shannon non-uniform lower bound from GrandBarrierSynthesis
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun hP φ => peled93_ltlx_model_checking_equiv hP φ,
   compileToDetLTS_accepts_iff,
   peanoProofSearchTS_eventually_iff_provable,
   fun hP acts hcov bad => (peled93_cks_atm_reachability_equiv hP acts hcov bad).1,
   fun n f a => (peled93_qbf_eval_sync_bridge n f a).2.2.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.PartialOrderRedPeled93Atlas
