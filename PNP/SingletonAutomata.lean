import PNP.FiniteAutomata
import PNP.FiniteObstruction
import PNP.NegativeCertificates
import Foundation.FirstOrder.Arithmetic.HFS.PRF

/-!
# Arithmetized Unary Finite Automata and Non-Constructive Existence (`PNP.SingletonAutomata`)

This module formalizes unary deterministic finite automata (inputs over a
one-letter alphabet represented by their lengths `n`) inside first-order
arithmetic (`IΣ₁` / `Peano`), and proves a concrete witness-free existence
phenomenon separating classical `Peano` provability from both individual
numeral certification and intuitionistic `Heyting` provability:

1. **Arithmetized automaton evaluation:** Using hereditarily finite sequence
   primitive recursion (`PR.Blueprint` / `PR.Construction`), `run t q n`
   iterates an encoded transition table `t` from start state `q` for `n` steps
   in any model `V ⊧* 𝗜𝚺₁`, with `Σ₁` graph `runDef` and `Σ₀` validity
   predicate `Valid` / `validDef`.
2. **Classical PA existence (`recognizer_exists`, `coded_recognizer_exists`):**
   Every model element `p` has a `(p + 2)`-state singleton counting automaton
   (`internal_singleton_compiler`), so `Peano` proves unconditionally that some
   coded unary DFA recognizes the language `{n | leastProof n}` (empty if PA is
   consistent, singleton `{p}` at the least contradiction proof otherwise).
3. **Obstruction for every named standard DFA (`no_named_recognizer`,
   `no_named_coded_recognizer`):** By the short-path lemma lifted into every
   model of `IΣ₁` (`short_run_model`), any fixed standard `s`-state recognizer
   forces any contradiction proof to lie below `s`
   (`named_recognizer_forces_cutoff`), contradicting `FiniteObstruction` under
   `Consistent Peano`.
4. **Intuitionistic separation (`heyting_double_negated_recognizer`,
   `heyting_no_recognizer`, `heyting_recognizer_not_stable`):** `Heyting`
   proves `∼∼(∃¹ codeRecognizerDefᴺ)`, but under `Consistent Peano` cannot
   prove `∃¹ codeRecognizerDefᴺ` or its double-negation stability.

**Scope boundary:** Under `Consistent Peano`, the standard language
`leastProof` is empty (`standard_language_empty`). The unprovability results
concern the arithmetic presentation of the language and its encoded automata,
not extensional regularity of the empty language.
-/

namespace PNP.SingletonAutomata
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.FiniteObstruction

/-- `IΣ₁` primitive-recursion blueprint defining unary automaton transition
iteration: base case `z = q` (start state) and step `znth t z`. -/
def runBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z t q. z = q”
  succ := .mkSigma “u z i t q. !znthDef u t z”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
@[simp] private theorem operator_numeral_val (n : Nat) (v : Fin 0 → V) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = ORingStructure.numeral n := by
  have hv : v = ![] := funext (fun i => Fin.elim0 i)
  rw [hv]
  simp

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
@[simp] private theorem operator_add_val (v : Fin 2 → V) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val v = v 0 + v 1 := by
  rw [Matrix.fun_eq_vec_two v]
  simp

/-- Model-level realization of `runBlueprint` in any `V ⊧* 𝗜𝚺₁`. -/
noncomputable def runConstruction : PR.Construction V runBlueprint where
  zero := fun v => v 1
  succ := fun v _ z => znth (v 0) z
  zero_defined := .mk fun _ => by simp [runBlueprint]
  succ_defined := .mk fun _ => by simp [runBlueprint]

/-- Iterates the encoded unary transition table `table` starting from state
`start` for `length` steps in `V ⊧* 𝗜𝚺₁`. -/
noncomputable def run (table start length : V) : V :=
  runConstruction.result ![table, start] length

/-- Zero steps leave the automaton at its `start` state. -/
@[simp] theorem run_zero (table start : V) : run table start 0 = start := by
  simp [run, runConstruction]

/-- Advancing by one step indexes `table` at the current state via `znth`. -/
@[simp] theorem run_succ (table start length : V) :
    run table start (length + 1) = znth table (run table start length) := by
  simp [run, runConstruction]

/-- `Σ₁` formula defining the graph `z = run t q n` with arguments ordered
`(z, n, t, q)`. -/
def runDef : 𝚺ᴬ₁.Semisentence 4 := runBlueprint.resultDef

instance run_defined : 𝚺ᴬ₁-Function₃[V] (fun n t q => run t q n) via runDef := .mk
  fun v => by simp [runDef, runConstruction.result_defined_iff]; rfl

instance run_definable : 𝚺ᴬ₁-Function₃[V] (fun n t q => run t q n) :=
  run_defined.to_definable

/-- Reindexed `Σ₁` formula defining the graph `z = run t q n` in argument order
`(z, t, q, n)`. -/
def runOrderedDef : 𝚺ᴬ₁.Semisentence 4 :=
  runDef.rew (Rew.subst ![#0, #3, #1, #2])

instance run_ordered_defined : 𝚺ᴬ₁-Function₃[V] run via runOrderedDef := .mk
  fun _ => by simp [runOrderedDef]

instance run_ordered_definable : 𝚺ᴬ₁-Function₃[V] run := run_ordered_defined.to_definable

/-- Semantic evaluation of `runDef` in any model `V ⊧* 𝗜𝚺₁`. -/
theorem runDef_eval (z n t q : V) :
    runDef.val.Evalb ![z,n,t,q] ↔ z = run t q n := by simp

/-- Semantic validity of an encoded unary transition table `(s, q, t)`:
`0 < s`, start state `q < s`, `t` is an encoded sequence of length `s`, and
every entry `znth t i` for `i < s` stays strictly below `s`. Acceptance sets
are arbitrary HFS sets and need not exclude out-of-range elements. -/
def Valid (s q t : V) : Prop :=
  0 < s ∧ q < s ∧ Seq t ∧ lh t = s ∧ ∀ i < s, znth t i < s

/-- `Σ₀` arithmetic formula formalizing `Valid s q t`. -/
def validDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “s q t. 0 < s ∧ q < s ∧ :Seq t ∧ !lhDef s t ∧ ∀ i < s, ∃ z < s, !znthDef z t i”

/-- `validDef` evaluates to `Valid s q t` in every model `V ⊧* 𝗜𝚺₁`. -/
theorem validDef_eval (s q t : V) : validDef.val.Evalb ![s,q,t] ↔ Valid s q t := by
  simp [validDef, Valid, eq_comm]

/-- `Σ₁` formula asserting that unary automaton `(q, t, a)` accepts input
length `n`, i.e., `run t q n ∈ a`. -/
def acceptsDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “n q t a. ∃ z, !runDef z n t q ∧ z ∈ a”

/-- `acceptsDef` evaluates to `run t q n ∈ a` in every model `V ⊧* 𝗜𝚺₁`. -/
theorem acceptsDef_eval (n q t a : V) :
    acceptsDef.val.Evalb ![n,q,t,a] ↔ run t q n ∈ a := by simp [acceptsDef]

/-- Existence in `V ⊧* 𝗜𝚺₁` of a `(p + 2)`-state transition table whose entries
step `i ↦ min (i + 1) (p + 1)`, counting up to `p` and trapping in sink `p + 1`. -/
theorem singleton_table_exists (p : V) :
    ∃ t : V, Seq t ∧ lh t = p + 2 ∧
      ∀ i < p + 2, znth t i = min (i + 1) (p + 1) := by
  obtain ⟨t, ht, hlen, hentry⟩ := sigmaOne_skolem_seq
    (R := fun i z : V => z = min (i + 1) (p + 1)) (by definability)
    (l := p + 2) (fun i _ => ⟨min (i + 1) (p + 1), rfl⟩)
  refine ⟨t, ht, hlen, ?_⟩
  intro i hi
  exact hentry i _ (ht.znth (by simpa [hlen] using hi))

/-- Any counting table specified as in `singleton_table_exists` satisfies
`Valid (p + 2) 0 t`. -/
theorem singleton_table_valid (p t : V) (ht : Seq t) (hlen : lh t = p + 2)
    (hentry : ∀ i < p + 2, znth t i = min (i + 1) (p + 1)) :
    Valid (p + 2) 0 t := by
  have h12 : p + 1 < p + 2 := by
    simpa only [←one_add_one_eq_two, ←add_assoc] using lt_add_one (p + 1)
  have hp : 0 < p + 2 := lt_of_le_of_lt (Arithmetic.zero_le p) ((lt_add_one p).trans h12)
  refine ⟨hp, hp, ht, hlen, ?_⟩
  intro i hi
  rw [hentry i hi]
  exact lt_of_le_of_lt (min_le_right (i + 1) (p + 1)) h12

/-- Executing the `(p + 2)`-state counting table from state `0` for `n` steps
reaches state `min n (p + 1)`, proved by internal `Σ₁` induction on `n`. -/
theorem singleton_run (p t : V)
    (hentry : ∀ i < p + 2, znth t i = min (i + 1) (p + 1)) (n : V) :
    run t 0 n = min n (p + 1) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    have h12 : p + 1 < p + 2 := by
      simpa only [←one_add_one_eq_two, ←add_assoc] using lt_add_one (p + 1)
    rw [run_succ, ih, hentry _ (lt_of_le_of_lt (min_le_right n (p + 1)) h12)]
    by_cases hn : n ≤ p
    · have hnp : n ≤ p + 1 := hn.trans (le_of_lt (lt_add_one p))
      simp [min_eq_left hnp]
    · have hnp : p + 1 ≤ n := succ_le_iff_lt.mpr (lt_of_not_ge hn)
      simp [min_eq_right hnp, le_of_lt (lt_of_not_ge hn)]

/-- With accepting set `{p}`, the `(p + 2)`-state counting table accepts `n`
if and only if `n = p`. -/
theorem singleton_accepts (p t : V)
    (hentry : ∀ i < p + 2, znth t i = min (i + 1) (p + 1)) (n : V) :
    run t 0 n ∈ ({p} : V) ↔ n = p := by
  rw [singleton_run p t hentry n]
  simp only [mem_singleton_iff]
  constructor
  · intro h
    by_cases hn : n ≤ p + 1
    · simpa [min_eq_left hn] using h
    · have hnp : p + 1 ≤ n := le_of_lt (lt_of_not_ge hn)
      simp [min_eq_right hnp] at h
  · rintro rfl
    simp

/-- Arithmetic formula asserting that quadruple `(s, q, t, a)` is a valid unary
DFA recognizing the `leastProof` predicate. -/
noncomputable def recognizesDef : ArithmeticSemisentence 4 :=
  “s q t a. !validDef s q t ∧ ∀ n, (!acceptsDef n q t a ↔ !leastProof.sigma n)”

/-- Semantic evaluation of `recognizesDef` in any model `V ⊧* 𝗜𝚺₁`. -/
theorem recognizesDef_eval (s q t a : V) :
    recognizesDef.Evalb ![s,q,t,a] ↔
      Valid s q t ∧ ∀ n : V, run t q n ∈ a ↔ leastProof.val.Evalb ![n] := by
  simp [recognizesDef, validDef, Valid, acceptsDef, leastProof, eq_comm,
    Semiformula.eval_substs, Rew.q_subst, Function.comp_def]

/-- Internal singleton-automaton compiler in `Peano`: for every `p` (including
nonstandard elements in nonstandard models), there exist a valid `(p + 2)`-state
transition table `t` and accepting set `a` recognizing `{p}`. -/
theorem internal_singleton_compiler :
    Peano ⊢ (“∀ p, ∃ t, ∃ a,
      !validDef.val (p + 2) 0 t ∧ ∀ n, (!acceptsDef.val n 0 t a ↔ n = p)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  suffices h : ∀ p : V, ∃ t a : V,
      Valid (p + 2) 0 t ∧ ∀ n : V, run t 0 n ∈ a ↔ n = p by
    simpa [models_iff, validDef, Valid, acceptsDef, eq_comm,
      Semiformula.eval_substs, Rew.q_subst, Function.comp_def] using h
  intro p
  obtain ⟨t, ht, hlen, hentry⟩ := singleton_table_exists p
  exact ⟨t, {p}, singleton_table_valid p t ht hlen hentry, singleton_accepts p t hentry⟩

/-- Closed sentence asserting the existence of four DFA components
`(s, q, t, a)` recognizing `leastProof`. -/
noncomputable def someRecognizer : ArithmeticSentence :=
  “∃ s, ∃ q, ∃ t, ∃ a, !recognizesDef s q t a”

/-- `Peano` proves unconditionally that some four-component encoded unary DFA
recognizes the `leastProof` language (singleton `{p}` if a least proof `p`
exists, or the empty-accepting automaton otherwise). -/
theorem recognizer_exists : Peano ⊢ someRecognizer := by
  apply complete.{0} Peano _
  intro V _ _
  suffices h : ∃ s q t a : V,
      Valid s q t ∧ ∀ n : V, run t q n ∈ a ↔ leastProof.val.Evalb ![n] by
    simpa [someRecognizer, models_iff, recognizesDef, validDef, Valid,
      acceptsDef, leastProof, eq_comm, Semiformula.eval_substs, Rew.q_subst,
      Function.comp_def] using h
  by_cases hbad : ∃ p : V, leastProof.val.Evalb ![p]
  · obtain ⟨p, hp⟩ := hbad
    obtain ⟨t, ht, hlen, hentry⟩ := singleton_table_exists p
    refine ⟨p + 2, 0, t, {p}, singleton_table_valid p t ht hlen hentry, ?_⟩
    intro n
    rw [singleton_accepts p t hentry n]
    constructor
    · rintro rfl
      exact hp
    · intro hn
      have huniq := Theory.Proof.sound leastProof_unique
        (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
      have hu : ∀ x y : V, leastProof.val.Evalb ![x] → leastProof.val.Evalb ![y] → x = y := by
        simpa [models_iff, leastProof] using huniq
      exact hu n p hn hp
  · obtain ⟨t, ht, hlen, hentry⟩ := singleton_table_exists (0 : V)
    refine ⟨0 + 2, 0, t, (∅ : V), singleton_table_valid 0 t ht hlen hentry, ?_⟩
    intro n
    have hn : ¬leastProof.val.Evalb ![n] := fun hh => hbad ⟨n, hh⟩
    simp [hn]

/-- Standard short-path lemma for finite DFAs: every state reachable by a word
`x` is reachable by some word `y` of length strictly less than `Fintype.card Q`,
obtained by excising any repeated-state cycle from a shortest path. -/
theorem short_reaching_word {α Q : Type*} [Fintype Q] (M : DFA α Q) (x : List α) :
    ∃ y : List α, y.length < Fintype.card Q ∧ M.eval y = M.eval x := by
  classical
  let P : Nat → Prop := fun n => ∃ y : List α, y.length = n ∧ M.eval y = M.eval x
  have hp : ∃ n, P n := ⟨x.length, x, rfl, rfl⟩
  obtain ⟨y, hylen, hyeval⟩ := Nat.find_spec hp
  refine ⟨y, ?_, hyeval⟩
  by_contra hlong
  have hlong' : Fintype.card Q ≤ y.length := Nat.le_of_not_lt hlong
  obtain ⟨r, a, b, c, habc, _, hb, ha, _, hc⟩ :=
    M.evalFrom_split (s := M.start) hlong' (rfl : M.evalFrom M.start y = M.eval y)
  have hshort : (a ++ c).length < y.length := by
    have hlen := congrArg List.length habc
    have hbpos : 0 < b.length := List.length_pos_iff.mpr hb
    simp only [List.length_append] at hlen ⊢
    omega
  have heval : M.eval (a ++ c) = M.eval x := by
    change M.evalFrom M.start (a ++ c) = _
    rw [M.evalFrom_of_append, ha, hc]
    exact hyeval
  have hmin := Nat.find_min' hp (show P (a ++ c).length from ⟨a ++ c, rfl, heval⟩)
  omega

/-- Concrete Mathlib `DFA Unit (Fin s)` induced by a valid standard transition
table `(s, q, t, a)` on `Nat`. -/
noncomputable def tableDFA (s q t a : Nat) (h : Valid s q t) : DFA Unit (Fin s) where
  step := fun i _ => ⟨znth t i, h.2.2.2.2 i i.isLt⟩
  start := ⟨q, h.2.1⟩
  accept := {i | i.val ∈ a}

/-- Evaluating `tableDFA s q t a h` on the unary word `List.replicate n ()`
yields state `run t q n`. -/
theorem tableDFA_run (s q t a : Nat) (h : Valid s q t) (n : Nat) :
    ((tableDFA s q t a h).eval (List.replicate n ())).val = run t q n := by
  induction n with
  | zero => simp [tableDFA]
  | succ n ih =>
      rw [List.replicate_succ', DFA.eval_append_singleton]
      change znth t ((tableDFA s q t a h).eval (List.replicate n ())).val = _
      rw [ih, run_succ]

/-- Short-path property for the numeral-coded unary table evaluator on `Nat`:
every state `run t q n` is already reached at some `m < s`. -/
theorem short_run_nat (s q t : Nat) (h : Valid s q t) (n : Nat) :
    ∃ m < s, run t q m = run t q n := by
  obtain ⟨y, hylen, hyeval⟩ := short_reaching_word (tableDFA s q t 0 h) (List.replicate n ())
  have hy : y = List.replicate y.length () := List.length_injective (by simp)
  refine ⟨y.length, by simpa using hylen, ?_⟩
  have hv := congrArg Fin.val hyeval
  rw [hy, tableDFA_run, tableDFA_run] at hv
  exact hv

/-- `Σ₁`-absoluteness of `run` on standard numerals `(t, q, n)` across all
models `V ⊧* 𝗜𝚺₁`. -/
theorem run_natCast (t q n : Nat) :
    ((run t q n : Nat) : V) = run (t : V) (q : V) (n : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.shigmaOne_absolute_func V
      (run_ordered_defined (V := Nat)) (run_ordered_defined (V := V)) ![t,q,n]

/-- `Σ₀`-absoluteness of `Valid` on standard numerals `(s, q, t)` across all
models `V ⊧* 𝗜𝚺₁`. -/
theorem valid_natCast (s q t : Nat) :
    Valid (s : V) (q : V) (t : V) ↔ Valid s q t := by
  have h := sigmaZero_absolute V validDef ![s,q,t]
  simpa only [Matrix.comp₃, validDef_eval] using h.symm

/-- Model-level short-path lemma: for a fixed valid standard table `(s, q, t)`,
every (possibly nonstandard) input length `n : V` reaches the same state as
some `m < (s : V)`, proved by internal `Σ₁` induction on `n`. -/
theorem short_run_model (s q t : Nat) (h : Valid s q t) (n : V) :
    ∃ m : V, m < (s : V) ∧ run (t : V) (q : V) m = run (t : V) (q : V) n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    refine ⟨0, ?_, rfl⟩
    exact_mod_cast h.1
  case succ n ih =>
    obtain ⟨m, hm, heq⟩ := ih
    obtain ⟨i, hi⟩ := lt_numeral_iff.mp (show m < ORingStructure.numeral s by
      simpa [numeral_eq_natCast] using hm)
    have hmcast : m = (i.val : V) := by simpa [numeral_eq_natCast] using hi
    obtain ⟨j, hj, hjrun⟩ := short_run_nat s q t h (i.val + 1)
    refine ⟨(j : V), ?_, ?_⟩
    · exact_mod_cast hj
    · rw [←run_natCast]
      rw [run_succ, ←heq, hmcast, ←run_succ]
      simpa only [Nat.cast_add, Nat.cast_one, run_natCast] using
        congrArg (fun k : Nat => (k : V)) hjrun

/-- Sentence asserting that the fixed standard quadruple `(s, q, t, a)`
recognizes `leastProof`. -/
noncomputable def recognizerAt (s q t a : Nat) : ArithmeticSentence :=
  recognizesDef ⇜ ![↑s, ↑q, ↑t, ↑a]

/-- Semantic evaluation of `recognizerAt s q t a` in any model `V ⊧* 𝗜𝚺₁`. -/
theorem recognizerAt_eval (s q t a : Nat) :
    (recognizerAt s q t a).Evalb (M := V) ![] ↔
      Valid (s : V) (q : V) (t : V) ∧
        ∀ n : V, run (t : V) (q : V) n ∈ (a : V) ↔ leastProof.val.Evalb ![n] := by
  simpa [recognizerAt, Semiformula.eval_substs, Matrix.comp₄, numeral_eq_natCast] using
    recognizesDef_eval (s : V) (q : V) (t : V) (a : V)

/-- Cutoff implication in `Peano`: if the fixed standard `s`-state DFA
`(s, q, t, a)` recognizes `leastProof`, then any contradiction proof implies a
contradiction proof strictly below `s`. -/
theorem named_recognizer_forces_cutoff (s q t a : Nat) :
    Peano ⊢ recognizerAt s q t a 🡒 (someProof 🡒 (boundedProofLT s).val) := by
  apply complete.{0} Peano _
  intro V _ _
  have h : (recognizerAt s q t a).Evalb (M := V) ![] →
      someProof.Evalb (M := V) ![] → (boundedProofLT s).val.Evalb (M := V) ![] := by
    rw [recognizerAt_eval, boundedProofLT_eval]
    rintro ⟨hv, hrec⟩ hbad
    have hvnat : Valid s q t := (valid_natCast (V := V) s q t).mp hv
    have hleast := Theory.Proof.sound someProof_has_least
      (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
    have hleast' : someProof.Evalb (M := V) ![] →
        ∃ p : V, leastProof.val.Evalb ![p] := by
      simpa [models_iff, leastProof] using hleast
    obtain ⟨p, hp⟩ := hleast' hbad
    obtain ⟨m, hm, heq⟩ := short_run_model (V := V) s q t hvnat p
    have hacc : run (t : V) (q : V) p ∈ (a : V) := (hrec p).mpr hp
    have hmfirst : leastProof.val.Evalb ![m] :=
      (hrec m).mp (by rw [heq]; exact hacc)
    exact ⟨m, by simpa [numeral_eq_natCast] using hm, (leastProof_eval m).mp hmfirst |>.1⟩
  simpa [models_iff] using h

/-- Assuming `Peano` is consistent, no fixed standard quadruple `(s, q, t, a)`
can be proved in `Peano` to recognize `leastProof`. -/
theorem no_named_recognizer [Entailment.Consistent Peano] (s q t a : Nat) :
    Peano ⊬ recognizerAt s q t a :=
  finite_obstruction (recognizerAt s q t a) s
    (named_recognizer_forces_cutoff s q t a)

/-- Single-variable formula asserting that a single natural number `d` decodes
via 4-tuple pairing (`unNpair`) to a valid unary DFA recognizing `leastProof`. -/
noncomputable def codeRecognizerDef : ArithmeticSemisentence 1 :=
  “d. ∃ s, ∃ q, ∃ t, ∃ a,
    !(unNpairDef (0 : Fin 4)).val s d ∧ !(unNpairDef (1 : Fin 4)).val q d ∧
    !(unNpairDef (2 : Fin 4)).val t d ∧ !(unNpairDef (3 : Fin 4)).val a d ∧
    !recognizesDef s q t a”

/-- Semantic evaluation of `codeRecognizerDef` on an arbitrary `d : V`. -/
theorem codeRecognizerDef_eval (d : V) :
    codeRecognizerDef.Evalb ![d] ↔
      Valid (unNpair (0 : Fin 4) d) (unNpair (1 : Fin 4) d) (unNpair (2 : Fin 4) d) ∧
        ∀ n : V, run (unNpair (2 : Fin 4) d) (unNpair (1 : Fin 4) d) n ∈
          unNpair (3 : Fin 4) d ↔ leastProof.val.Evalb ![n] := by
  simp [codeRecognizerDef, recognizesDef, validDef, Valid, acceptsDef,
    leastProof, eq_comm, Semiformula.eval_substs, Rew.q_subst, Function.comp_def]

/-- `Σ₀`-absoluteness of the 4-tuple projection `unNpair i` on standard
numerals `d : Nat`. -/
theorem decode_natCast (i : Fin 4) (d : Nat) :
    ((unNpair i d : Nat) : V) = unNpair i (d : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.sigmaZero_absolute_func V
      (unNpair_defined (V := Nat) i) (unNpair_defined (V := V) i) ![d]

/-- Single-quantifier classical existence in `Peano`: `Peano` proves
`∃ d, codeRecognizerDef d` (quantifying over all model elements, including
nonstandard DFA codes). -/
theorem coded_recognizer_exists : Peano ⊢ “∃ d, !codeRecognizerDef d” := by
  apply complete.{0} Peano _
  intro V _ _
  have hex := Theory.Proof.sound recognizer_exists
    (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have hex' : ∃ s q t a : V,
      Valid s q t ∧ ∀ n : V, run t q n ∈ a ↔ leastProof.val.Evalb ![n] := by
    simpa [someRecognizer, models_iff, recognizesDef, validDef, Valid,
      acceptsDef, leastProof, eq_comm, Semiformula.eval_substs, Rew.q_subst,
      Function.comp_def] using hex
  obtain ⟨s, q, t, a, h⟩ := hex'
  have hc : codeRecognizerDef.Evalb ![npair ![s,q,t,a]] := by
    simpa [codeRecognizerDef_eval] using h
  simpa [models_iff, Semiformula.eval_substs] using
    (show ∃ d : V, codeRecognizerDef.Evalb ![d] from ⟨_, hc⟩)

/-- Numeral instance `codeRecognizerDef ⇜ ![↑d]` for a standard DFA code `d`. -/
noncomputable def codedRecognizerAt (d : Nat) : ArithmeticSentence :=
  codeRecognizerDef ⇜ ![↑d]

/-- Semantic equivalence between `codedRecognizerAt d` and `recognizerAt` on
the four decoded standard components of `d`. -/
theorem codedRecognizerAt_eval (d : Nat) :
    (codedRecognizerAt d).Evalb (M := V) ![] ↔
      (recognizerAt (unNpair (0 : Fin 4) d) (unNpair (1 : Fin 4) d)
        (unNpair (2 : Fin 4) d) (unNpair (3 : Fin 4) d)).Evalb (M := V) ![] := by
  simp [codedRecognizerAt, Semiformula.eval_substs, numeral_eq_natCast,
    codeRecognizerDef_eval, recognizerAt_eval, decode_natCast]

/-- Assuming `Peano` is consistent, no single standard DFA code `d : Nat` is
provably a recognizer in `Peano`, despite `coded_recognizer_exists`. -/
theorem no_named_coded_recognizer [Entailment.Consistent Peano] (d : Nat) :
    Peano ⊬ codedRecognizerAt d := by
  have hdecode : Peano ⊢ codedRecognizerAt d 🡒
      recognizerAt (unNpair (0 : Fin 4) d) (unNpair (1 : Fin 4) d)
        (unNpair (2 : Fin 4) d) (unNpair (3 : Fin 4) d) := by
    apply complete.{0} Peano _
    intro V _ _
    simpa only [models_iff, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq] using (codedRecognizerAt_eval (V := V) d).mp
  intro h
  exact no_named_recognizer _ _ _ _ (Entailment.mdp hdecode h)

/-- Under `Consistent Peano`, the standard `leastProof` predicate holds for no
`n : Nat`. The obstruction above therefore concerns the arithmetic
presentation of the language, not extensional non-regularity. -/
theorem standard_language_empty [Entailment.Consistent Peano] (n : Nat) :
    ¬leastProof.val.Evalb ![n] :=
  fun h => no_badCode n ((leastProof_eval n).mp h).1

/-- `Heyting` proves the double-negated existential `∼∼(∃¹ codeRecognizerDefᴺ)`
directly from `coded_recognizer_exists` via the negative translation. -/
theorem heyting_double_negated_recognizer :
    StandardRoot.Heyting ⊢ ∼∼(∃¹ codeRecognizerDefᴺ) := by
  apply (NegativeCertificates.pa_existential_iff_heyting_double_negation codeRecognizerDef).mp
  simpa using coded_recognizer_exists

/-- Assuming `Peano` is consistent, `Heyting` cannot prove the existential
`∃¹ codeRecognizerDefᴺ`, because any such proof would extract a standard PA
numeral witness contradicting `no_named_coded_recognizer`. -/
theorem heyting_no_recognizer [Entailment.Consistent Peano] :
    StandardRoot.Heyting ⊬ ∃¹ codeRecognizerDefᴺ := by
  intro h
  obtain ⟨d, hd⟩ := NegativeCertificates.negative_existential_has_pa_certificate codeRecognizerDef h
  exact no_named_coded_recognizer d hd

/-- Assuming `Peano` is consistent, `Heyting` cannot prove double-negation
stability `∼∼(∃¹ codeRecognizerDefᴺ) 🡒 ∃¹ codeRecognizerDefᴺ`. -/
theorem heyting_recognizer_not_stable [Entailment.Consistent Peano] :
    StandardRoot.Heyting ⊬ (∼∼(∃¹ codeRecognizerDefᴺ) 🡒 ∃¹ codeRecognizerDefᴺ) := by
  intro h
  exact heyting_no_recognizer
    ((ObjectLogic.stability_iff_provable heyting_double_negated_recognizer).mp h)

end PNP.SingletonAutomata
