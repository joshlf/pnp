/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.RS59FiniteAutomataCore
import PNP.RS59TwoWayCrossingTableCore
import PNP.MF71AutomataSuccinctnessCore
import PNP.Rabin63ProbAutomataCore

/-!
# Promise-Problem Classical Automata Models and Determinization (Geffert–Yakaryılmaz 2015)

Core definitions and self-contained determinization theorems for classical finite automata
solving promise problems, following Viliam Geffert and Abuzer Yakaryılmaz,
*"Classical Automata on Promise Problems"* (*DMTCS* 17(2):157–180, 2015,
`https://doi.org/10.46298/dmtcs.2138`; `https://doi.org/10.48550/arXiv.1405.6671`;
*DCFS 2014*, LNCS 8614, pp. 126–137, `https://doi.org/10.1007/978-3-319-09704-6_12`):

1. **Promise problems and solvability (`Section 1`):** `PromiseProblem`, `SolvesPromise`,
   `PartialDFA`, `SolvesBoundedError`, `LasVegas1PFA` (built over
   `PNP.Rabin63ProbAutomataCore.PFA`), generic trade-off transfer (`Corollary 3.2`), and
   `LasVegas1PFA -> RS59DFA` determinization (`2^n` states, `Corollary 3.4`).
2. **Uncountable 2-state unary promise family (`Section 2`):** `parityPromise` and `parity2DFA`
   showing that even a fixed 2-state `1DFA` over a unary alphabet solves uncountably many
   distinct promise problems (Section 3 of the paper).
3. **One-way alternating automata (`Section 3`):** `OneWayAFA`, `RtAFA`, reversal-based
   `2^n`-state determinization `revDFA`, and unary `1AFA -> 1DFA` conversion (`Lemma 4.4`).
4. **Two-way nondeterministic automata and Las Vegas `2PFA` (`Section 4`):** `TwoWayNFA` with
   left/stationary/right moves, exact-state embeddings from `RS59DFA`, `PartialDFA`, and
   `TwoWayDFA`, self-contained prefix crossing-relation determinization (`crossDFA2NFA`,
   `2^{(n+1)^2}` states), and `LasVegas2PFA -> 1DFA` (`Theorem 3.3`).
5. **Two-way alternating automata (`Section 5`):** `TwoWayAFA`, exact-state embeddings from
   `OneWayAFA` and `TwoWayNFA`, finite Boolean-lattice Kleene least fixed points (`kleeneLFP`),
   general prefix response-function determinization (`respDFA2AFA`, `2^{(n+1)·2^n}` states),
   and mirror-based suffix/reversal determinization (`revRespDFA2AFA`, exact `2^{n·2^n}`
   states on unary alphabets, `Theorem 3.1`).
-/

set_option autoImplicit false

namespace PNP.GY15PromiseAutomataModelCore

open scoped BigOperators
open PNP.RS59FiniteAutomataCore
open PNP.RS59TwoWayCrossingTableCore
open PNP.MF71AutomataSuccinctnessCore
open PNP.Rabin63ProbAutomataCore

/-! ## Section 1: Promise Problems, Partial DFAs, and Las Vegas 1PFAs -/

/-- A promise problem `P = (P_yes, P_no)` over alphabet `α` consists of two disjoint sets of
words `yes` and `no`. -/
structure PromiseProblem (α : Type) where
  -- Set of yes-instances that a solver must accept.
  yes : Set (List α)
  -- Set of no-instances that a solver must reject.
  no : Set (List α)
  -- Disjointness of yes- and no-instances.
  disjoint : ∀ w, w ∈ yes → w ∉ no

/-- A language predicate `L` solves promise problem `P` iff it accepts every `w ∈ P.yes` and
rejects every `w ∈ P.no`. -/
def SolvesPromise {α : Type} (L : List α → Prop) (P : PromiseProblem α) : Prop :=
  (∀ w, w ∈ P.yes → L w) ∧ (∀ w, w ∈ P.no → ¬ L w)

/-- **Corollary 3.2 (Generic Language-Equivalence Trade-Off Transfer):** any two automata models
recognizing the exact same language solve the exact same promise problems. -/
theorem solvesPromise_of_iff {α : Type} {L₁ L₂ : List α → Prop} {P : PromiseProblem α}
    (hsol : SolvesPromise L₁ P) (hiff : ∀ w, L₂ w ↔ L₁ w) :
    SolvesPromise L₂ P :=
  ⟨fun w hw => (hiff w).mpr (hsol.1 w hw), fun w hw h2 => hsol.2 w hw ((hiff w).mp h2)⟩

/-- A partial (possibly incomplete) one-way deterministic finite automaton whose transition
function may be undefined (`none`), blocking and rejecting prematurely on undefined moves. -/
structure PartialDFA (Q α : Type) where
  -- Initial state.
  start : Q
  -- Partial deterministic transition function.
  step : Q → α → Option Q
  -- Accepting-state predicate checked after consuming the entire input.
  accept : Q → Bool

namespace PartialDFA

variable {Q α : Type}

/-- Evaluates a `PartialDFA` from an optional state along a word. -/
def evalFrom (D : PartialDFA Q α) : Option Q → List α → Option Q
  | none, _ => none
  | some q, [] => some q
  | some q, a :: w => D.evalFrom (D.step q a) w

/-- Evaluates a `PartialDFA` from its start state on `w`. -/
def eval (D : PartialDFA Q α) (w : List α) : Option Q :=
  D.evalFrom (some D.start) w

/-- `D` accepts `w` iff it does not block and ends in an accepting state. -/
def accepts (D : PartialDFA Q α) (w : List α) : Prop :=
  ∃ q, D.eval w = some q ∧ D.accept q = true

/-- `evalFrom` from `none` stays `none`. -/
@[simp] theorem evalFrom_none (D : PartialDFA Q α) (w : List α) :
    D.evalFrom none w = none := by
  cases w <;> rfl

/-- `evalFrom` on empty word is identity. -/
@[simp] theorem evalFrom_nil (D : PartialDFA Q α) (o : Option Q) :
    D.evalFrom o [] = o := by
  cases o <;> rfl

/-- `evalFrom` on `a :: w` from `some q`. -/
@[simp] theorem evalFrom_cons_some (D : PartialDFA Q α) (q : Q) (a : α) (w : List α) :
    D.evalFrom (some q) (a :: w) = D.evalFrom (D.step q a) w := rfl

/-- Completes a `PartialDFA` into a total `RS59DFA` on `Option Q` by adding one rejecting sink
state `none` (`|Q| + 1` states). -/
def toRS59DFA (D : PartialDFA Q α) : RS59DFA (Option Q) α where
  start := some D.start
  step o a := match o with
    | none => none
    | some q => D.step q a
  accept o := match o with
    | none => false
    | some q => D.accept q

/-- State evolution of `D.toRS59DFA` matches `D.evalFrom`. -/
theorem toRS59DFA_evalFrom (D : PartialDFA Q α) (o : Option Q) (w : List α) :
    D.toRS59DFA.evalFrom o w = D.evalFrom o w := by
  induction w generalizing o with
  | nil => simp [evalFrom_nil]
  | cons a w ih =>
      cases o with
      | none =>
          rw [RS59DFA.evalFrom_cons]
          change D.toRS59DFA.evalFrom none w = none
          rw [ih none, evalFrom_none]
      | some q =>
          rw [RS59DFA.evalFrom_cons]
          exact ih (D.step q a)

/-- `D.toRS59DFA` accepts the exact same language as `D`. -/
theorem toRS59DFA_accepts (D : PartialDFA Q α) (w : List α) :
    D.toRS59DFA.accepts w ↔ D.accepts w := by
  unfold RS59DFA.accepts RS59DFA.eval accepts eval
  rw [toRS59DFA_evalFrom]
  cases h : D.evalFrom (some D.start) w with
  | none =>
      simp [toRS59DFA, h]
  | some q =>
      simp [toRS59DFA, h]

/-- Completing a `PartialDFA` uses `|Q| + 1` states. -/
theorem toRS59DFA_card [Fintype Q] :
    Fintype.card (Option Q) = Fintype.card Q + 1 :=
  Fintype.card_option

end PartialDFA

/-- A probabilistic finite automaton `A` solves promise problem `P` with two-sided error bound
`ε ∈ [0, 1/2)` iff every yes-instance is accepted with probability `≥ 1 - ε` and every
no-instance is accepted with probability `≤ ε`. -/
def SolvesBoundedError {n : ℕ} {α : Type} (A : PFA n α) (P : PromiseProblem α) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w, w ∈ P.yes → 1 - ε ≤ A.acceptProb w) ∧
    (∀ w, w ∈ P.no → A.acceptProb w ≤ ε)

/-- A Las Vegas one-way probabilistic finite automaton partitions its `n` states into disjoint
accepting (`pfa.accept`), rejecting (`reject`), and neutral ("don't know") subsets. -/
structure LasVegas1PFA (n : ℕ) (α : Type) where
  -- Underlying Rabin `1PFA` carrying initial distribution, transition matrices, and `S_A`.
  pfa : PFA n α
  -- Set of rejecting states `S_R ⊆ Fin n`.
  reject : Finset (Fin n)
  -- Accepting and rejecting state sets are disjoint.
  disjoint : Disjoint pfa.accept reject

namespace LasVegas1PFA

variable {n : ℕ} {α : Type}

/-- Acceptance probability of a Las Vegas `1PFA` on word `w`. -/
def acceptProb (M : LasVegas1PFA n α) (w : List α) : ℝ :=
  M.pfa.acceptProb w

/-- Rejection probability of a Las Vegas `1PFA` on word `w`. -/
def rejectProb (M : LasVegas1PFA n α) (w : List α) : ℝ :=
  ∑ i ∈ M.reject, M.pfa.dist w i

/-- Neutral ("don't know") probability of a Las Vegas `1PFA` on word `w`. -/
def neutralProb (M : LasVegas1PFA n α) (w : List α) : ℝ :=
  ∑ i ∈ (M.pfa.accept ∪ M.reject)ᶜ, M.pfa.dist w i

/-- The accepting, rejecting, and neutral probabilities sum to `1`. -/
theorem prob_sum_eq_one (M : LasVegas1PFA n α) (w : List α) :
    M.acceptProb w + M.rejectProb w + M.neutralProb w = 1 := by
  unfold acceptProb rejectProb neutralProb PFA.acceptProb
  rw [← Finset.sum_union M.disjoint, Finset.sum_add_sum_compl]
  exact (M.pfa.dist_stoch w).2

/-- A Las Vegas `1PFA` solves `P` with success probability `p ∈ (0, 1]` iff every yes-instance
is accepted with probability `≥ p` and rejected with probability `0`, and every no-instance is
rejected with probability `≥ p` and accepted with probability `0`. -/
def Solves (M : LasVegas1PFA n α) (P : PromiseProblem α) (p : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧
    (∀ w, w ∈ P.yes → p ≤ M.acceptProb w ∧ M.rejectProb w = 0) ∧
    (∀ w, w ∈ P.no → p ≤ M.rejectProb w ∧ M.acceptProb w = 0)

/-- Underlying support `1NFA` obtained by keeping all transitions and start states of strictly
positive probability. -/
noncomputable def supportNFA (M : LasVegas1PFA n α) : RS59NFA (Fin n) α where
  start q := by classical exact decide (0 < M.pfa.init q)
  step q a q' := by classical exact decide (0 < M.pfa.trans a q q')
  accept q := decide (q ∈ M.pfa.accept)

/-- Positive probability at state `q'` under `distFrom` is equivalent to reachability in
`supportNFA M` from a state of positive initial mass. -/
theorem supportNFA_distFrom_pos (M : LasVegas1PFA n α) :
    ∀ (w : List α) (v : Fin n → ℝ) (_hv : ∀ i, 0 ≤ v i) (q' : Fin n),
      0 < M.pfa.distFrom v w q' ↔
        ∃ q, 0 < v q ∧ (M.supportNFA).reaches q w q'
  | [], v, _, q' => by
      simp only [PFA.distFrom_nil, RS59NFA.reaches_nil]
      exact ⟨fun h => ⟨q', h, rfl⟩, fun ⟨q, hq, hEq⟩ => hEq ▸ hq⟩
  | a :: w, v, hv, q' => by
      have hstep_nn : ∀ j, 0 ≤ vecMatMul v (M.pfa.trans a) j := fun j =>
        Finset.sum_nonneg fun i _ => mul_nonneg (hv i) ((M.pfa.trans_stoch a).1 i j)
      rw [PFA.distFrom_cons, supportNFA_distFrom_pos M w _ hstep_nn q']
      constructor
      · rintro ⟨q₁, hq₁, hreach⟩
        have hpos : ∃ i ∈ (Finset.univ : Finset (Fin n)), 0 < v i * M.pfa.trans a i q₁ := by
          by_contra hall
          push Not at hall
          have hle : ∑ i : Fin n, v i * M.pfa.trans a i q₁ ≤ 0 :=
            Finset.sum_nonpos fun i _ => hall i (Finset.mem_univ i)
          exact not_lt.mpr hle hq₁
        obtain ⟨q, _, hmul⟩ := hpos
        have hvq : 0 < v q := by
          by_contra hle
          have hz : v q = 0 := le_antisymm (not_lt.mp hle) (hv q)
          rw [hz, zero_mul] at hmul
          exact lt_irrefl 0 hmul
        have htq : 0 < M.pfa.trans a q q₁ := by
          by_contra hle
          have hz : M.pfa.trans a q q₁ = 0 :=
            le_antisymm (not_lt.mp hle) ((M.pfa.trans_stoch a).1 q q₁)
          rw [hz, mul_zero] at hmul
          exact lt_irrefl 0 hmul
        exact ⟨q, hvq, q₁, by simp [supportNFA, htq], hreach⟩
      · rintro ⟨q, hvq, q₁, hst, hreach⟩
        have htq : 0 < M.pfa.trans a q q₁ := by simpa [supportNFA] using hst
        refine ⟨q₁, ?_, hreach⟩
        have hterm : 0 < v q * M.pfa.trans a q q₁ := mul_pos hvq htq
        have hle : v q * M.pfa.trans a q q₁ ≤ ∑ i : Fin n, v i * M.pfa.trans a i q₁ :=
          Finset.single_le_sum (fun i _ => mul_nonneg (hv i) ((M.pfa.trans_stoch a).1 i q₁))
            (Finset.mem_univ q)
        exact lt_of_lt_of_le hterm hle

/-- `supportNFA M` accepts `w` iff `M.acceptProb w > 0`. -/
theorem supportNFA_accepts_iff (M : LasVegas1PFA n α) (w : List α) :
    (M.supportNFA).accepts w ↔ 0 < M.acceptProb w := by
  unfold RS59NFA.accepts acceptProb PFA.acceptProb
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    have h0' : 0 < M.pfa.init q₀ := by simpa [supportNFA] using h0
    have hq₁ : q₁ ∈ M.pfa.accept := by simpa [supportNFA] using hacc
    have hpos : 0 < M.pfa.dist w q₁ :=
      (M.supportNFA_distFrom_pos w M.pfa.init M.pfa.init_stoch.1 q₁).mpr ⟨q₀, h0', hreach⟩
    have hle : M.pfa.dist w q₁ ≤ ∑ i ∈ M.pfa.accept, M.pfa.dist w i :=
      Finset.single_le_sum (fun i _ => (M.pfa.dist_stoch w).1 i) hq₁
    exact lt_of_lt_of_le hpos hle
  · intro hpos
    have hex : ∃ q₁ ∈ M.pfa.accept, 0 < M.pfa.dist w q₁ := by
      by_contra hall
      push Not at hall
      have hle : ∑ i ∈ M.pfa.accept, M.pfa.dist w i ≤ 0 := Finset.sum_nonpos hall
      exact not_lt.mpr hle hpos
    obtain ⟨q₁, hq₁, hdist⟩ := hex
    obtain ⟨q₀, h0, hreach⟩ :=
      (M.supportNFA_distFrom_pos w M.pfa.init M.pfa.init_stoch.1 q₁).mp hdist
    exact ⟨q₀, q₁, by simp [supportNFA, h0], hreach, by simp [supportNFA, hq₁]⟩

/-- **Corollary 3.4 (Las Vegas `1PFA` to `1DFA`):** every `n`-state Las Vegas `1PFA` solving a
promise problem `P` with any positive success probability `p > 0` yields an equivalent `1DFA`
with `2^n` states solving `P` (via `RS59NFA.subsetDFA`). -/
theorem to_1dfa_solves (M : LasVegas1PFA n α) {P : PromiseProblem α} {p : ℝ}
    (hsol : M.Solves P p) :
    SolvesPromise (RS59NFA.subsetDFA M.supportNFA).accepts P ∧
      Fintype.card (Finset (Fin n)) = 2 ^ n := by
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · intro w hw
    rw [RS59NFA.subsetDFA_accepts, M.supportNFA_accepts_iff]
    exact lt_of_lt_of_le hsol.1 (hsol.2.2.1 w hw).1
  · intro w hw hacc
    rw [RS59NFA.subsetDFA_accepts, M.supportNFA_accepts_iff] at hacc
    linarith [(hsol.2.2.2 w hw).2]

end LasVegas1PFA

/-! ## Section 2: Uncountable 2-State Unary Promise Family (Section 3) -/

/-- The unary promise problem `P(U) = ({a^{2n} | n ∈ U}, {a^{2n+1} | n ∈ U})` parameterized by an
arbitrary set `U ⊆ ℕ` (Section 3 of Geffert–Yakaryılmaz 2015). -/
def parityPromise (U : Set ℕ) : PromiseProblem Unit where
  yes := { w | ∃ n ∈ U, w.length = 2 * n }
  no := { w | ∃ n ∈ U, w.length = 2 * n + 1 }
  disjoint := by
    rintro w ⟨n, _, hn⟩ ⟨m, _, hm⟩
    omega

/-- Fixed 2-state `1DFA` over the unary alphabet accepting words of even length. -/
def parity2DFA : RS59DFA Bool Unit where
  start := true
  step b _ := !b
  accept b := b

/-- `parity2DFA` evaluates on a unary word `w` to `b` iff `w.length` is even. -/
theorem parity2DFA_evalFrom (b : Bool) (w : List Unit) :
    parity2DFA.evalFrom b w = if w.length % 2 = 0 then b else !b := by
  induction w generalizing b with
  | nil => simp [parity2DFA]
  | cons _ w ih =>
      rw [RS59DFA.evalFrom_cons, ih]
      simp only [parity2DFA, List.length_cons]
      by_cases h : w.length % 2 = 0
      · have h1 : (w.length + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (w.length + 1) % 2 = 0 := by omega
        simp [h, h1]

/-- `parity2DFA` accepts `w` iff `w.length % 2 = 0`. -/
theorem parity2DFA_accepts_iff (w : List Unit) :
    parity2DFA.accepts w ↔ w.length % 2 = 0 := by
  unfold RS59DFA.accepts RS59DFA.eval
  rw [parity2DFA_evalFrom]
  by_cases h : w.length % 2 = 0 <;> simp [parity2DFA, h]

/-- `parity2DFA` solves `parityPromise U` for every subset `U ⊆ ℕ`. -/
theorem parity2DFA_solves_parityPromise (U : Set ℕ) :
    SolvesPromise parity2DFA.accepts (parityPromise U) := by
  constructor
  · rintro w ⟨n, _, hn⟩
    rw [parity2DFA_accepts_iff, hn]
    omega
  · rintro w ⟨n, _, hn⟩ hacc
    rw [parity2DFA_accepts_iff, hn] at hacc
    omega

/-- Distinct subsets `U₁ ≠ U₂` of `ℕ` induce distinct promise problems
`parityPromise U₁ ≠ parityPromise U₂`. -/
theorem parityPromise_injective : Function.Injective parityPromise := by
  intro U₁ U₂ hEq
  ext n
  have hyes : (parityPromise U₁).yes = (parityPromise U₂).yes := congrArg PromiseProblem.yes hEq
  constructor
  · intro hn
    have hmem : List.replicate (2 * n) () ∈ (parityPromise U₁).yes := ⟨n, hn, by simp⟩
    rw [hyes] at hmem
    obtain ⟨m, hm, hlen⟩ := hmem
    simp only [List.length_replicate] at hlen
    have : n = m := by omega
    exact this ▸ hm
  · intro hn
    have hmem : List.replicate (2 * n) () ∈ (parityPromise U₂).yes := ⟨n, hn, by simp⟩
    rw [← hyes] at hmem
    obtain ⟨m, hm, hlen⟩ := hmem
    simp only [List.length_replicate] at hlen
    have : n = m := by omega
    exact this ▸ hm

/-- **Section 3 Uncountability:** no function `ℕ → { P // SolvesPromise parity2DFA.accepts P }`
can be surjective, proving that even the fixed 2-state `1DFA` `parity2DFA` solves uncountably
many distinct unary promise problems. -/
theorem parity2DFA_solves_uncountably_many :
    ¬ ∃ f : ℕ → { P : PromiseProblem Unit // SolvesPromise parity2DFA.accepts P },
        Function.Surjective f := by
  rintro ⟨f, hsurj⟩
  let D : Set ℕ := { n | List.replicate (2 * n) () ∉ (f n).1.yes }
  obtain ⟨k, hk⟩ := hsurj ⟨parityPromise D, parity2DFA_solves_parityPromise D⟩
  have hyes : (f k).1.yes = (parityPromise D).yes := congrArg (fun x => x.1.yes) hk
  have hiff : k ∈ D ↔ List.replicate (2 * k) () ∈ (parityPromise D).yes := by
    constructor
    · intro hkD; exact ⟨k, hkD, by simp⟩
    · rintro ⟨m, hm, hlen⟩
      simp only [List.length_replicate] at hlen
      have : k = m := by omega
      exact this ▸ hm
  have hself : k ∈ D ↔ k ∉ D := by
    calc
      k ∈ D ↔ List.replicate (2 * k) () ∉ (f k).1.yes := Iff.rfl
      _ ↔ List.replicate (2 * k) () ∉ (parityPromise D).yes := by rw [hyes]
      _ ↔ k ∉ D := not_congr hiff.symm
  exact iff_not_self hself

/-! ## Section 3: One-Way Alternating Automata (`OneWayAFA`, `RtAFA`) and Lemma 4.4 -/

/-- A one-way `ε`-free alternating finite automaton (`1AFA`). Universal states require at least
one executable transition and acceptance along all outgoing branches; existential states require
acceptance along at least one outgoing branch. -/
structure OneWayAFA (Q α : Type) where
  -- Initial state.
  start : Q
  -- Partition into universal (`true`) and existential (`false`) states.
  isUniv : Q → Bool
  -- Transition relation `q --a--> q'`.
  step : Q → α → Q → Bool
  -- Accepting-state predicate checked at the end of the input.
  accept : Q → Bool

namespace OneWayAFA

variable {Q α : Type}

/-- Alternating acceptance predicate `M.winsFrom q w` starting from state `q` on suffix `w`. -/
def winsFrom (M : OneWayAFA Q α) : Q → List α → Prop
  | q, [] => M.accept q = true
  | q, a :: w =>
      if M.isUniv q = true then
        (∃ q', M.step q a q' = true) ∧ ∀ q', M.step q a q' = true → M.winsFrom q' w
      else
        ∃ q', M.step q a q' = true ∧ M.winsFrom q' w

/-- `M` accepts `w` iff it wins from `M.start` on `w`. -/
def accepts (M : OneWayAFA Q α) (w : List α) : Prop :=
  M.winsFrom M.start w

/-- `winsFrom` on the empty word reduces to `M.accept q = true`. -/
@[simp] theorem winsFrom_nil (M : OneWayAFA Q α) (q : Q) :
    M.winsFrom q [] ↔ M.accept q = true := Iff.rfl

/-- Reversal `1DFA` (`Chandra–Kozen–Stockmeyer 1981` construction) on state space `Q → Bool`
(exact size `2^|Q|`), recognizing `L(M)^R`. -/
def revDFA [Fintype Q] (M : OneWayAFA Q α) : RS59DFA (Q → Bool) α where
  start := M.accept
  step W a := fun q =>
    if M.isUniv q = true then
      decide ((∃ q', M.step q a q' = true) ∧ ∀ q', M.step q a q' = true → W q' = true)
    else
      decide (∃ q', M.step q a q' = true ∧ W q' = true)
  accept W := W M.start

/-- State-set invariant of `revDFA M`: after reading `u`, bit `q` equals
`M.winsFrom q u.reverse`. -/
theorem revDFA_eval_iff [Fintype Q] (M : OneWayAFA Q α) (u : List α) :
    ∀ q : Q, (M.revDFA.eval u) q = true ↔ M.winsFrom q u.reverse := by
  induction u using List.reverseRecOn with
  | nil =>
      intro q
      simp [revDFA, RS59DFA.eval]
  | append_singleton u a ih =>
      intro q
      rw [RS59DFA.eval_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      unfold winsFrom
      by_cases hu : M.isUniv q = true
      · simp only [revDFA, hu, ↓reduceIte, decide_eq_true_eq]
        constructor
        · rintro ⟨hex, hall⟩
          exact ⟨hex, fun q' hst => (ih q').mp (hall q' hst)⟩
        · rintro ⟨hex, hall⟩
          exact ⟨hex, fun q' hst => (ih q').mpr (hall q' hst)⟩
      · simp only [revDFA, hu, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        constructor
        · rintro ⟨q', hst, hw⟩; exact ⟨q', hst, (ih q').mp hw⟩
        · rintro ⟨q', hst, hw⟩; exact ⟨q', hst, (ih q').mpr hw⟩

/-- `revDFA M` accepts `u` iff `M` accepts `u.reverse`. -/
theorem revDFA_accepts_iff [Fintype Q] (M : OneWayAFA Q α) (u : List α) :
    M.revDFA.accepts u ↔ M.accepts u.reverse :=
  M.revDFA_eval_iff u M.start

/-- `revDFA M` has exact state count `2^|Q|`. -/
theorem revDFA_card [Fintype Q] [DecidableEq Q] :
    Fintype.card (Q → Bool) = 2 ^ Fintype.card Q := by
  simp

/-- Every unary list equals its own reversal. -/
theorem unary_reverse_eq (w : List Unit) : w.reverse = w := by
  have hw : w = List.replicate w.length () := by
    induction w with
    | nil => rfl
    | cons u ws ih =>
        cases u
        simp only [List.length_cons, List.replicate_succ]
        exact congrArg (List.cons ()) ih
  rw [hw, List.reverse_replicate]

/-- **Lemma 4.4 (Unary `1AFA` to `1DFA`):** every `n`-state `1AFA` solving a unary promise
problem `P` admits an equivalent `2^n`-state `RS59DFA` solving `P`. -/
theorem unary_to_1dfa_solves [Fintype Q] [DecidableEq Q] (M : OneWayAFA Q Unit)
    {P : PromiseProblem Unit} (hsol : SolvesPromise M.accepts P) :
    SolvesPromise M.revDFA.accepts P ∧ Fintype.card (Q → Bool) = 2 ^ Fintype.card Q := by
  refine ⟨solvesPromise_of_iff hsol (fun w => ?_), revDFA_card⟩
  rw [M.revDFA_accepts_iff, unary_reverse_eq]

end OneWayAFA

/-- A realtime one-way alternating finite automaton (`rtAFA`) with bounded acyclic
`ε`-transitions (at most `epsBound` consecutive `ε`-steps between symbol reads). -/
structure RtAFA (Q α : Type) where
  -- Initial state.
  start : Q
  -- Partition into universal (`true`) and existential (`false`) states.
  isUniv : Q → Bool
  -- Symbol-reading transition relation.
  stepSym : Q → α → Q → Bool
  -- `ε`-transition relation (non-input-consuming).
  stepEps : Q → Q → Bool
  -- Accepting-state predicate checked when halting at the end of input.
  accept : Q → Bool
  -- Uniform constant bound on consecutive `ε`-steps.
  epsBound : ℕ
  -- Acyclic `ε`-rank proving termination within `epsBound` steps.
  epsRank : Q → ℕ
  -- Every state's rank is at most `epsBound`.
  epsRank_le : ∀ q, epsRank q ≤ epsBound
  -- Every `ε`-transition strictly decreases `epsRank`.
  epsRank_lt : ∀ q q', stepEps q q' = true → epsRank q' < epsRank q
  -- A state has `ε`-transitions iff its `epsRank` is strictly positive.
  eps_iff_rank_pos : ∀ q, (∃ q', stepEps q q' = true) ↔ 0 < epsRank q

namespace RtAFA

variable {Q α : Type}

/-- Bounded-fuel winning predicate for `RtAFA` along suffix `w`. At states with `epsRank q > 0`,
`M` executes `ε`-transitions (decreasing `fuel`); at states with `epsRank q = 0`, `M` reads the
next symbol of `w` or checks `M.accept q` if `w = []`. -/
def winsAt (M : RtAFA Q α) : List α → ℕ → Q → Prop
  | w, 0, q =>
      match w with
      | [] => M.accept q = true
      | a :: v =>
          if M.isUniv q = true then
            (∃ q', M.stepSym q a q' = true) ∧
              ∀ q', M.stepSym q a q' = true → M.winsAt v M.epsBound q'
          else
            ∃ q', M.stepSym q a q' = true ∧ M.winsAt v M.epsBound q'
  | w, fuel + 1, q =>
      if 0 < M.epsRank q then
        if M.isUniv q = true then
          ∀ q', M.stepEps q q' = true → M.winsAt w fuel q'
        else
          ∃ q', M.stepEps q q' = true ∧ M.winsAt w fuel q'
      else
        M.winsAt w 0 q

/-- `winsAt` is independent of the fuel `r` whenever `M.epsRank q ≤ r`. -/
theorem winsAt_indep (M : RtAFA Q α) (w : List α) :
    ∀ (r₁ r₂ : ℕ) (q : Q), M.epsRank q ≤ r₁ → M.epsRank q ≤ r₂ →
      (M.winsAt w r₁ q ↔ M.winsAt w r₂ q)
  | 0, 0, _, _, _ => Iff.rfl
  | 0, r₂ + 1, q, hr₁, _ => by
      have h0 : ¬ 0 < M.epsRank q := by omega
      simp [winsAt, h0]
  | r₁ + 1, 0, q, _, hr₂ => by
      have h0 : ¬ 0 < M.epsRank q := by omega
      simp [winsAt, h0]
  | r₁ + 1, r₂ + 1, q, hr₁, hr₂ => by
      by_cases hpos : 0 < M.epsRank q
      · simp only [winsAt, hpos, ↓reduceIte]
        by_cases hu : M.isUniv q = true
        · simp only [hu, ↓reduceIte]
          constructor
          · intro h q' hst
            have hlt := M.epsRank_lt q q' hst
            exact (M.winsAt_indep w r₁ r₂ q' (by omega) (by omega)).mp (h q' hst)
          · intro h q' hst
            have hlt := M.epsRank_lt q q' hst
            exact (M.winsAt_indep w r₁ r₂ q' (by omega) (by omega)).mpr (h q' hst)
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro ⟨q', hst, hw⟩
            have hlt := M.epsRank_lt q q' hst
            exact ⟨q', hst, (M.winsAt_indep w r₁ r₂ q' (by omega) (by omega)).mp hw⟩
          · rintro ⟨q', hst, hw⟩
            have hlt := M.epsRank_lt q q' hst
            exact ⟨q', hst, (M.winsAt_indep w r₁ r₂ q' (by omega) (by omega)).mpr hw⟩
      · simp [winsAt, hpos]

/-- Canonical winning predicate for `RtAFA` starting from state `q` on suffix `w`. -/
def winsFrom (M : RtAFA Q α) (q : Q) (w : List α) : Prop :=
  M.winsAt w M.epsBound q

/-- `RtAFA` acceptance predicate. -/
def accepts (M : RtAFA Q α) (w : List α) : Prop :=
  M.winsFrom M.start w

/-- Unfolding `winsFrom` at a rank-`0` (symbol-reading) state on `[]`. -/
theorem winsFrom_rank0_nil (M : RtAFA Q α) {q : Q} (hr : M.epsRank q = 0) :
    M.winsFrom q [] ↔ M.accept q = true := by
  unfold winsFrom
  rw [M.winsAt_indep [] M.epsBound 0 q (M.epsRank_le q) (by omega)]
  simp [winsAt]

/-- Unfolding `winsFrom` at a rank-`0` existential state on `a :: v`. -/
theorem winsFrom_rank0_exist_cons (M : RtAFA Q α) {q : Q} (hr : M.epsRank q = 0)
    (hE : M.isUniv q = false) (a : α) (v : List α) :
    M.winsFrom q (a :: v) ↔ ∃ q', M.stepSym q a q' = true ∧ M.winsFrom q' v := by
  unfold winsFrom
  rw [M.winsAt_indep (a :: v) M.epsBound 0 q (M.epsRank_le q) (by omega)]
  simp [winsAt, hE]

/-- Unfolding `winsFrom` at a rank-`0` universal state on `a :: v`. -/
theorem winsFrom_rank0_univ_cons (M : RtAFA Q α) {q : Q} (hr : M.epsRank q = 0)
    (hU : M.isUniv q = true) (a : α) (v : List α) :
    M.winsFrom q (a :: v) ↔
      (∃ q', M.stepSym q a q' = true) ∧ ∀ q', M.stepSym q a q' = true → M.winsFrom q' v := by
  unfold winsFrom
  rw [M.winsAt_indep (a :: v) M.epsBound 0 q (M.epsRank_le q) (by omega)]
  simp [winsAt, hU]

/-- Unfolding `winsFrom` at a positive-rank universal `ε`-state. -/
theorem winsFrom_eps_univ (M : RtAFA Q α) {q : Q} (hr : 0 < M.epsRank q)
    (hU : M.isUniv q = true) (w : List α) :
    M.winsFrom q w ↔ ∀ q', M.stepEps q q' = true → M.winsFrom q' w := by
  have hle : M.epsRank q ≤ M.epsBound := M.epsRank_le q
  obtain ⟨b, hb⟩ : ∃ b, M.epsBound = b + 1 := ⟨M.epsBound - 1, by omega⟩
  have hlhs : M.winsFrom q w ↔ ∀ q', M.stepEps q q' = true → M.winsAt w b q' := by
    unfold winsFrom
    rw [hb]
    simp [winsAt, hr, hU]
  rw [hlhs]
  constructor
  · intro h q' hst
    have hlt := M.epsRank_lt q q' hst
    unfold winsFrom
    rw [hb]
    exact (M.winsAt_indep w b (b + 1) q' (by omega) (by omega)).mp (h q' hst)
  · intro h q' hst
    have hlt := M.epsRank_lt q q' hst
    have h' : M.winsAt w (b + 1) q' := by rw [← hb]; exact h q' hst
    exact (M.winsAt_indep w b (b + 1) q' (by omega) (by omega)).mpr h'

/-- Unfolding `winsFrom` at a positive-rank existential `ε`-state. -/
theorem winsFrom_eps_exist (M : RtAFA Q α) {q : Q} (hr : 0 < M.epsRank q)
    (hE : M.isUniv q = false) (w : List α) :
    M.winsFrom q w ↔ ∃ q', M.stepEps q q' = true ∧ M.winsFrom q' w := by
  have hle : M.epsRank q ≤ M.epsBound := M.epsRank_le q
  obtain ⟨b, hb⟩ : ∃ b, M.epsBound = b + 1 := ⟨M.epsBound - 1, by omega⟩
  have hlhs : M.winsFrom q w ↔ ∃ q', M.stepEps q q' = true ∧ M.winsAt w b q' := by
    unfold winsFrom
    rw [hb]
    simp [winsAt, hr, hE]
  rw [hlhs]
  constructor
  · rintro ⟨q', hst, hw⟩
    have hlt := M.epsRank_lt q q' hst
    refine ⟨q', hst, ?_⟩
    unfold winsFrom
    rw [hb]
    exact (M.winsAt_indep w b (b + 1) q' (by omega) (by omega)).mp hw
  · rintro ⟨q', hst, hw⟩
    have hlt := M.epsRank_lt q q' hst
    have h' : M.winsAt w (b + 1) q' := by rw [← hb]; exact hw
    exact ⟨q', hst, (M.winsAt_indep w b (b + 1) q' (by omega) (by omega)).mpr h'⟩

end RtAFA

/-! ## Section 4: Two-Way NFAs, Exact-State Embeddings, Crossing Determinization, and Theorem 3.3 -/

/-- Head movement direction for two-way automata (left, stationary, or right). -/
inductive StepDir where
  -- Move one tape cell to the left.
  | L
  -- Keep the input head stationary.
  | S
  -- Move one tape cell to the right.
  | R
  deriving DecidableEq, Repr

/-- `StepDir` is finite of cardinality `3`. -/
instance : Fintype StepDir where
  elems := {.L, .S, .R}
  complete := by intro d; cases d <;> simp

/-- Outcome of applying one head movement `d` from cell `pos` on a tape of length `len`. -/
inductive MoveResult where
  -- Moved off the left edge (`pos = 0`, `d = .L`).
  | exitLeft
  -- Remained inside the tape at cell `pos' < len`.
  | inside (pos' : ℕ)
  -- Moved off the right edge (`pos + 1 = len`, `d = .R`).
  | exitRight
  deriving DecidableEq, Repr

/-- Computes the resulting tape position or boundary exit for a move from `pos < len`. -/
def movePos (len pos : ℕ) : StepDir → MoveResult
  | .L => if pos = 0 then .exitLeft else .inside (pos - 1)
  | .S => .inside pos
  | .R => if pos + 1 < len then .inside (pos + 1) else .exitRight

/-- If `movePos len pos d = .inside pos'` with `pos < len`, then `pos' < len`. -/
theorem movePos_inside_lt {len pos pos' : ℕ} {d : StepDir}
    (hpos : pos < len) (hm : movePos len pos d = .inside pos') :
    pos' < len := by
  cases d with
  | L =>
      by_cases h0 : pos = 0
      · simp [movePos, h0] at hm
      · simp only [movePos, h0, ↓reduceIte, MoveResult.inside.injEq] at hm
        omega
  | S =>
      simp only [movePos, MoveResult.inside.injEq] at hm
      omega
  | R =>
      by_cases hlt : pos + 1 < len
      · simp only [movePos, hlt, ↓reduceIte, MoveResult.inside.injEq] at hm
        omega
      · simp [movePos, hlt] at hm

/-- A two-way nondeterministic finite automaton (`2NFA`) reading `⊢ w ⊣` with left, stationary,
and right head moves, and symbol-aware accepting configurations `accept q sym`. -/
structure TwoWayNFA (Q α : Type) where
  -- Initial state entered at tape cell `0` (left endmarker `⊢`).
  start : Q
  -- Nondeterministic transition relation `q, sym ↦ (q', d)`.
  step : Q → TapeSym α → Q → StepDir → Bool
  -- Accepting-configuration predicate checked at `(q, symAt pos)`.
  accept : Q → TapeSym α → Bool

namespace TwoWayNFA

variable {Q α : Type}

/-- Single valid in-tape step `(q, pos) ⟶ (q', pos')` staying within `[0, T.length - 1]`. -/
def Step (M : TwoWayNFA Q α) (T : List (TapeSym α)) (c₁ c₂ : Q × ℕ) : Prop :=
  ∃ (hpos : c₁.2 < T.length) (d : StepDir),
    M.step c₁.1 (T[c₁.2]'hpos) c₂.1 d = true ∧ movePos T.length c₁.2 d = .inside c₂.2

/-- Multi-step reachability staying strictly inside tape `T`. -/
def Reaches (M : TwoWayNFA Q α) (T : List (TapeSym α)) (c₁ c₂ : Q × ℕ) : Prop :=
  Relation.ReflTransGen (M.Step T) c₁ c₂

/-- `M` accepts `w` iff `(M.start, 0)` reaches an accepting configuration inside `⊢ w ⊣`. -/
def accepts (M : TwoWayNFA Q α) (w : List α) : Prop :=
  ∃ (q : Q) (pos : ℕ) (hpos : pos < (TwoWayDFA.fullTape w).length),
    M.Reaches (TwoWayDFA.fullTape w) (M.start, 0) (q, pos) ∧
      M.accept q ((TwoWayDFA.fullTape w)[pos]'hpos) = true

/-- Exact-state-count embedding of a `PartialDFA Q α` into `TwoWayNFA Q α`. -/
def ofPartialDFA [DecidableEq Q] (D : PartialDFA Q α) : TwoWayNFA Q α where
  start := D.start
  step q s q' d := match s with
    | .leftEnd => decide (q' = q ∧ d = .R)
    | .sym a => decide (D.step q a = some q' ∧ d = .R)
    | .rightEnd => false
  accept q s := match s with
    | .rightEnd => D.accept q
    | _ => false

/-- Forward simulation of `PartialDFA` inside `ofPartialDFA`. -/
theorem ofPartialDFA_reaches_of_eval [DecidableEq Q] (D : PartialDFA Q α) (w : List α) :
    ∀ (u v : List α) (q q' : Q), w = u ++ v → D.evalFrom (some q) v = some q' →
      (ofPartialDFA D).Reaches (TwoWayDFA.fullTape w) (q, u.length + 1) (q', w.length + 1) := by
  intro u v
  induction v generalizing u with
  | nil =>
      intro q q' hw hev
      simp only [List.append_nil] at hw
      simp only [PartialDFA.evalFrom_nil, Option.some.injEq] at hev
      subst hw; subst hev
      exact Relation.ReflTransGen.refl
  | cons a v ih =>
      intro q q' hw hev
      simp only [PartialDFA.evalFrom_cons_some] at hev
      cases hst : D.step q a with
      | none => rw [hst] at hev; simp at hev
      | some q₁ =>
          rw [hst] at hev
          have hpos : u.length + 1 < (TwoWayDFA.fullTape w).length := by
            simp only [TwoWayDFA.fullTape_length, hw, List.length_append, List.length_cons]
            omega
          have hget : (TwoWayDFA.fullTape w)[u.length + 1]'hpos = .sym a := by
            subst hw
            simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
            rw [List.getElem_append_left (by simp)]
            simp
          have hlt : u.length + 1 + 1 < (TwoWayDFA.fullTape w).length := by
            simp only [TwoWayDFA.fullTape_length, hw, List.length_append, List.length_cons]
            omega
          have hstep : (ofPartialDFA D).Step (TwoWayDFA.fullTape w)
              (q, u.length + 1) (q₁, (u ++ [a]).length + 1) := by
            refine ⟨hpos, .R, ?_, ?_⟩
            · rw [hget]; simp [ofPartialDFA, hst]
            · simp only [movePos, hlt, ↓reduceIte, List.length_append, List.length_singleton]
          have hrest := ih (u ++ [a]) q₁ q' (by simp [hw]) hev
          exact Relation.ReflTransGen.head hstep hrest

/-- Backward simulation of `ofPartialDFA`: any reachability from `(q, u.length + 1)` to
`(q', w.length + 1)` on `fullTape (u ++ v)` matches `D.evalFrom (some q) v = some q'`. -/
theorem ofPartialDFA_reaches_to_eval [DecidableEq Q] (D : PartialDFA Q α) (w : List α)
    {c₁ c₂ : Q × ℕ} (hr : (ofPartialDFA D).Reaches (TwoWayDFA.fullTape w) c₁ c₂) :
    ∀ (u v : List α), w = u ++ v →
      (c₁.2 = u.length + 1 → c₂.2 = w.length + 1 → D.evalFrom (some c₁.1) v = some c₂.1) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro u v hw h1 h2
      have hv0 : v = [] := by
        have : w.length = u.length + v.length := by rw [hw, List.length_append]
        have : v.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      subst hv0; simp
  | @head c₁ c_mid hst _ ih =>
      intro u v hw h1 h2
      obtain ⟨hpos, d, hstep, hm⟩ := hst
      cases v with
      | nil =>
          have hlen : c₁.2 = w.length + 1 := by
            simp only [List.append_nil] at hw
            rw [hw]; exact h1
          have hget : (TwoWayDFA.fullTape w)[c₁.2]'hpos = .rightEnd := by
            simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, hlen]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hget] at hstep
          simp [ofPartialDFA] at hstep
      | cons a v' =>
          have hget : (TwoWayDFA.fullTape w)[c₁.2]'hpos = .sym a := by
            subst hw
            simp only [h1, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
            rw [List.getElem_append_left (by simp)]
            simp
          rw [hget] at hstep
          simp only [ofPartialDFA, decide_eq_true_eq] at hstep
          obtain ⟨hDa, rfl⟩ := hstep
          have hmid : c_mid.2 = (u ++ [a]).length + 1 := by
            by_cases hlt : c₁.2 + 1 < (TwoWayDFA.fullTape w).length
            · simp only [movePos, hlt, ↓reduceIte, MoveResult.inside.injEq] at hm
              simp [List.length_append, h1, ← hm]
            · simp only [movePos, hlt, ↓reduceIte] at hm
              cases hm
          rw [PartialDFA.evalFrom_cons_some, hDa]
          exact ih (u ++ [a]) v' (by simp [hw]) hmid h2

/-- `ofPartialDFA D` recognizes the exact same language as `D` using the exact same state type `Q`. -/
theorem ofPartialDFA_accepts [DecidableEq Q] (D : PartialDFA Q α) (w : List α) :
    (ofPartialDFA D).accepts w ↔ D.accepts w := by
  constructor
  · rintro ⟨q, pos, hpos, hreach, hacc⟩
    have hpos_end : pos = w.length + 1 := by
      by_contra hne
      have hlt : pos < (TwoWayDFA.prefixTape w).length := by
        simp only [TwoWayDFA.fullTape_length, TwoWayDFA.prefixTape_length] at hpos ⊢; omega
      have hsym : (TwoWayDFA.fullTape w)[pos]'hpos = (TwoWayDFA.prefixTape w)[pos]'hlt :=
        List.getElem_append_left hlt
      rw [hsym] at hacc
      cases pos with
      | zero => simp [TwoWayDFA.prefixTape, ofPartialDFA] at hacc
      | succ p => simp [TwoWayDFA.prefixTape, ofPartialDFA] at hacc
    have hacc' : D.accept q = true := by
      have hget : (TwoWayDFA.fullTape w)[pos]'hpos = .rightEnd := by
        simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, hpos_end]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hget] at hacc
      exact hacc
    cases Relation.ReflTransGen.cases_head hreach with
    | inl hEq =>
        simp only [Prod.mk.injEq] at hEq
        omega
    | inr hex =>
        obtain ⟨c_mid, hst, hrest⟩ := hex
        obtain ⟨h0, d, hstep0, hm0⟩ := hst
        have hget0 : (TwoWayDFA.fullTape w)[0]'h0 = .leftEnd := by
          simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
        rw [hget0] at hstep0
        simp only [ofPartialDFA, decide_eq_true_eq] at hstep0
        obtain ⟨hqmid, rfl⟩ := hstep0
        have hmid_pos : c_mid.2 = 1 := by
          by_cases hlt : 1 < (TwoWayDFA.fullTape w).length
          · simp only [movePos, hlt, ↓reduceIte, MoveResult.inside.injEq] at hm0; omega
          · simp only [movePos, hlt, ↓reduceIte] at hm0; cases hm0
        have hev := ofPartialDFA_reaches_to_eval D w hrest [] w rfl (by simp [hmid_pos]) hpos_end
        rw [hqmid] at hev
        exact ⟨q, hev, hacc'⟩
  · rintro ⟨q, hev, hacc⟩
    have h0 : 0 < (TwoWayDFA.fullTape w).length := by simp
    have hstep0 : (ofPartialDFA D).Step (TwoWayDFA.fullTape w) (D.start, 0) (D.start, 1) := by
      refine ⟨h0, .R, ?_, ?_⟩
      · have hget0 : (TwoWayDFA.fullTape w)[0]'h0 = .leftEnd := by
          simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
        rw [hget0]; simp [ofPartialDFA]
      · simp only [movePos, TwoWayDFA.fullTape_length]
        have : 1 < w.length + 2 := by omega
        simp [this]
    have hrest := ofPartialDFA_reaches_of_eval D w [] w D.start q rfl hev
    have hpend : w.length + 1 < (TwoWayDFA.fullTape w).length := by simp
    refine ⟨q, w.length + 1, hpend, Relation.ReflTransGen.head hstep0 hrest, ?_⟩
    have hget : (TwoWayDFA.fullTape w)[w.length + 1]'hpend = .rightEnd := by
      simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hget]; exact hacc

/-- Exact-state-count embedding of a total `RS59DFA Q α` into `TwoWayNFA Q α`. -/
def ofRS59DFA [DecidableEq Q] (D : RS59DFA Q α) : TwoWayNFA Q α :=
  ofPartialDFA ⟨D.start, fun q a => some (D.step q a), D.accept⟩

/-- `ofRS59DFA D` accepts the exact same language as `D`. -/
theorem ofRS59DFA_accepts [DecidableEq Q] (D : RS59DFA Q α) (w : List α) :
    (ofRS59DFA D).accepts w ↔ D.accepts w := by
  rw [ofRS59DFA, ofPartialDFA_accepts]
  have hev : ∀ (q : Q) (v : List α),
      PartialDFA.evalFrom ⟨D.start, fun q a => some (D.step q a), D.accept⟩ (some q) v =
        some (D.evalFrom q v) := by
    intro q v
    induction v generalizing q with
    | nil => rfl
    | cons a v ih => exact ih (D.step q a)
  unfold PartialDFA.accepts PartialDFA.eval RS59DFA.accepts RS59DFA.eval
  rw [hev]
  simp

/-- Exact-state-count embedding of `RS59FiniteAutomataCore.TwoWayDFA Q α` into `TwoWayNFA Q α`. -/
def ofTwoWayDFA [DecidableEq Q] (M : TwoWayDFA Q α) : TwoWayNFA Q α where
  start := M.start
  step q s q' d :=
    let p := M.step q s
    match p.2 with
    | .L => decide (q' = p.1 ∧ d = .L)
    | .R => decide (q' = p.1 ∧ d = .R)
  accept q s := match s with
    | .rightEnd =>
        let p := M.step q .rightEnd
        decide (p.2 = .R ∧ M.accept p.1 = true)
    | _ => false

/-- Single-step bridge between `TwoWayDFA.stepTape` and `ofTwoWayDFA.Step`. -/
theorem ofTwoWayDFA_step_iff [DecidableEq Q] (M : TwoWayDFA Q α) (T : List (TapeSym α))
    (q q' : Q) (pos pos' : ℕ) (hpos : pos < T.length) :
    (ofTwoWayDFA M).Step T (q, pos) (q', pos') ↔ M.stepTape T q pos = .running q' pos' := by
  unfold TwoWayDFA.stepTape
  simp only [hpos, ↓reduceDIte]
  cases hst : M.step q (T[pos]'hpos) with
  | mk q₁ dM =>
      cases dM with
      | L =>
          dsimp only
          constructor
          · rintro ⟨_, d, hstep, hm⟩
            simp only [ofTwoWayDFA, hst, decide_eq_true_eq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            by_cases h0 : pos = 0
            · simp [movePos, h0] at hm
            · simp only [movePos, h0, ↓reduceIte, MoveResult.inside.injEq] at hm
              simp [h0, hm]
          · intro hr
            by_cases h0 : pos = 0
            · simp [h0] at hr
            · simp only [h0, ↓reduceIte, TapeOutcome.running.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              exact ⟨hpos, .L, by simp [ofTwoWayDFA, hst], by simp [movePos, h0]⟩
      | R =>
          dsimp only
          constructor
          · rintro ⟨_, d, hstep, hm⟩
            simp only [ofTwoWayDFA, hst, decide_eq_true_eq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            by_cases hlt : pos + 1 < T.length
            · simp only [movePos, hlt, ↓reduceIte, MoveResult.inside.injEq] at hm
              have hne : pos + 1 ≠ T.length := by omega
              simp only [hne, ↓reduceIte]
              rw [hm]
            · simp only [movePos, hlt, ↓reduceIte] at hm; cases hm
          · intro hr
            by_cases heq : pos + 1 = T.length
            · simp [heq] at hr
            · simp only [heq, ↓reduceIte, TapeOutcome.running.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              have hlt : pos + 1 < T.length := by omega
              exact ⟨hpos, .R, by simp [ofTwoWayDFA, hst], by simp [movePos, hlt]⟩

/-- Forward simulation of `TwoWayDFA.runTape` running inside `ofTwoWayDFA`. -/
theorem ofTwoWayDFA_reaches_of_runTape [DecidableEq Q] (M : TwoWayDFA Q α)
    (T : List (TapeSym α)) :
    ∀ (t : ℕ) (q q' : Q) (pos pos' : ℕ), pos < T.length →
      M.runTape T t q pos = .running q' pos' →
        (ofTwoWayDFA M).Reaches T (q, pos) (q', pos')
  | 0, _, _, _, _, _, hr => by
      simp only [TwoWayDFA.runTape, TapeOutcome.running.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact Relation.ReflTransGen.refl
  | t + 1, q, q', pos, pos', hpos, hr => by
      simp only [TwoWayDFA.runTape] at hr
      cases hst : M.stepTape T q pos with
      | exitLeft _ => rw [hst] at hr; cases hr
      | exitRight _ => rw [hst] at hr; cases hr
      | running q₁ pos₁ =>
          rw [hst] at hr
          have hstep := (ofTwoWayDFA_step_iff M T q q₁ pos pos₁ hpos).mpr hst
          have hlt₁ := M.stepTape_running_lt T hst
          exact Relation.ReflTransGen.head hstep (ofTwoWayDFA_reaches_of_runTape M T t q₁ q' pos₁ pos' hlt₁ hr)

/-- Backward simulation: any `ofTwoWayDFA M` reachability corresponds to some `t` steps of
`TwoWayDFA.runTape`. -/
theorem ofTwoWayDFA_runTape_of_reaches [DecidableEq Q] (M : TwoWayDFA Q α)
    (T : List (TapeSym α)) {c₁ c₂ : Q × ℕ}
    (hr : (ofTwoWayDFA M).Reaches T c₁ c₂) :
    ∃ t, M.runTape T t c₁.1 c₁.2 = .running c₂.1 c₂.2 := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head a b hst _ ih =>
      obtain ⟨t, ht⟩ := ih
      have hpa : a.2 < T.length := hst.1
      have hstM := (ofTwoWayDFA_step_iff M T a.1 b.1 a.2 b.2 hpa).mp hst
      exact ⟨t + 1, by simp only [TwoWayDFA.runTape, hstM]; exact ht⟩

/-- Forward simulation of `TwoWayDFA.exitRight` into `ofTwoWayDFA` reaching the rightmost cell
with a right-exiting transition. -/
theorem ofTwoWayDFA_exitRight_reaches [DecidableEq Q] (M : TwoWayDFA Q α)
    (T : List (TapeSym α)) :
    ∀ (t : ℕ) (q qf : Q) (pos : ℕ), pos < T.length →
      M.runTape T t q pos = .exitRight qf →
        ∃ (ql : Q) (hl : T.length - 1 < T.length),
          (ofTwoWayDFA M).Reaches T (q, pos) (ql, T.length - 1) ∧
            M.step ql (T[T.length - 1]'hl) = (qf, .R)
  | 0, _, _, _, _, hr => by simp [TwoWayDFA.runTape] at hr
  | t + 1, q, qf, pos, hpos, hr => by
      simp only [TwoWayDFA.runTape] at hr
      cases hst : M.stepTape T q pos with
      | exitLeft _ => rw [hst] at hr; cases hr
      | exitRight q₁ =>
          rw [hst] at hr
          have hqeq : q₁ = qf := by cases hr; rfl
          subst hqeq
          unfold TwoWayDFA.stepTape at hst
          simp only [hpos, ↓reduceDIte] at hst
          cases hm : M.step q (T[pos]'hpos) with
          | mk q₂ dM =>
              rw [hm] at hst
              cases dM with
              | L =>
                  dsimp only at hst
                  by_cases h0 : pos = 0 <;> simp [h0] at hst
              | R =>
                  dsimp only at hst
                  by_cases heq : pos + 1 = T.length
                  · simp only [heq, ↓reduceIte, TapeOutcome.exitRight.injEq] at hst
                    subst hst
                    have hpeq : pos = T.length - 1 := by omega
                    subst hpeq
                    exact ⟨q, hpos, Relation.ReflTransGen.refl, hm⟩
                  · simp [heq] at hst
      | running q₁ pos₁ =>
          rw [hst] at hr
          have hstep := (ofTwoWayDFA_step_iff M T q q₁ pos pos₁ hpos).mpr hst
          have hlt₁ := M.stepTape_running_lt T hst
          obtain ⟨ql, hl, hreach, hend⟩ := ofTwoWayDFA_exitRight_reaches M T t q₁ qf pos₁ hlt₁ hr
          exact ⟨ql, hl, Relation.ReflTransGen.head hstep hreach, hend⟩

/-- `ofTwoWayDFA M` accepts the exact same language as `RS59FiniteAutomataCore.TwoWayDFA M`. -/
theorem ofTwoWayDFA_accepts [DecidableEq Q] (M : TwoWayDFA Q α) (w : List α) :
    (ofTwoWayDFA M).accepts w ↔ M.accepts w := by
  constructor
  · rintro ⟨q, pos, hpos, hreach, hacc⟩
    have hpos_end : pos = w.length + 1 := by
      by_contra hne
      have hlt : pos < (TwoWayDFA.prefixTape w).length := by
        simp only [TwoWayDFA.fullTape_length, TwoWayDFA.prefixTape_length] at hpos ⊢; omega
      have hsym : (TwoWayDFA.fullTape w)[pos]'hpos = (TwoWayDFA.prefixTape w)[pos]'hlt :=
        List.getElem_append_left hlt
      rw [hsym] at hacc
      cases pos with
      | zero => simp [TwoWayDFA.prefixTape, ofTwoWayDFA] at hacc
      | succ p => simp [TwoWayDFA.prefixTape, ofTwoWayDFA] at hacc
    have hget : (TwoWayDFA.fullTape w)[pos]'hpos = .rightEnd := by
      simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, hpos_end]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hget] at hacc
    simp only [ofTwoWayDFA, decide_eq_true_eq] at hacc
    obtain ⟨hdR, hMacc⟩ := hacc
    obtain ⟨t, ht⟩ := ofTwoWayDFA_runTape_of_reaches M (TwoWayDFA.fullTape w) hreach
    have ht' : M.runTape (TwoWayDFA.fullTape w) t M.start 0 = .running q pos := ht
    refine ⟨t + 1, (M.step q .rightEnd).1, ?_, hMacc⟩
    rw [TwoWayDFA.runTape_add, ht']
    simp only [TwoWayDFA.runTape, TwoWayDFA.stepTape, hpos, ↓reduceDIte, hget]
    cases hm : M.step q .rightEnd with
    | mk qf dM =>
        rw [hm] at hdR
        simp only at hdR
        subst hdR
        have heq : pos + 1 = (TwoWayDFA.fullTape w).length := by simp [hpos_end]
        simp [heq]
  · rintro ⟨t, qf, ht, hacc⟩
    have h0 : 0 < (TwoWayDFA.fullTape w).length := by simp
    obtain ⟨ql, hl, hreach, hstep_end⟩ :=
      ofTwoWayDFA_exitRight_reaches M (TwoWayDFA.fullTape w) t M.start qf 0 h0 ht
    have hget : (TwoWayDFA.fullTape w)[(TwoWayDFA.fullTape w).length - 1]'hl = .rightEnd := by
      simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, List.length_append, List.length_cons,
        List.length_map]
      rw [List.getElem_append_right (by simp)]
      simp
    refine ⟨ql, (TwoWayDFA.fullTape w).length - 1, hl, hreach, ?_⟩
    rw [hget] at hstep_end ⊢
    simp [ofTwoWayDFA, hstep_end, hacc]

/-! ### Prefix Crossing-Relation Determinization (`2NFA -> 1DFA`, `2^{(n+1)^2}` states) -/

/-- Crossing summary for a prefix tape `T` of a `TwoWayNFA Q α`: for `none` (start at `(M.start, 0)`)
and each `some q` (re-entry at `(q, |T| - 1)`), records the set of right-exit states and whether
an accepting configuration inside `T` is reachable. -/
abbrev Cross2NFA (Q : Type) := Option Q → (Q → Bool) × Bool

/-- Exact state count of `Cross2NFA Q`: `2^{(|Q| + 1)^2}`. -/
theorem cross2NFA_card (Q : Type) [Fintype Q] [DecidableEq Q] :
    Fintype.card (Cross2NFA Q) = 2 ^ ((Fintype.card Q + 1) ^ 2) := by
  simp only [Cross2NFA, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_option]
  rw [← pow_succ, ← pow_mul, sq]

/-- Predicate that starting at `c` in `T` can exit right off cell `T.length - 1` into `q_out`. -/
def ExitsRight (M : TwoWayNFA Q α) (T : List (TapeSym α)) (c : Q × ℕ) (q_out : Q) : Prop :=
  ∃ (q_end : Q) (hl : T.length - 1 < T.length),
    M.Reaches T c (q_end, T.length - 1) ∧ M.step q_end (T[T.length - 1]'hl) q_out .R = true

/-- Predicate that starting at `c` in `T` can reach an accepting configuration inside `T`. -/
def AcceptsIn (M : TwoWayNFA Q α) (T : List (TapeSym α)) (c : Q × ℕ) : Prop :=
  ∃ (q_end : Q) (pos_end : ℕ) (hpos : pos_end < T.length),
    M.Reaches T c (q_end, pos_end) ∧ M.accept q_end (T[pos_end]'hpos) = true

/-- Exact semantic crossing summary of a nonempty tape `T`. -/
noncomputable def tapeSummary (M : TwoWayNFA Q α) (T : List (TapeSym α)) : Cross2NFA Q :=
  fun e => by
    classical
    exact match e with
    | none =>
        (fun q_out => decide (M.ExitsRight T (M.start, 0) q_out),
         decide (M.AcceptsIn T (M.start, 0)))
    | some q =>
        (fun q_out => decide (M.ExitsRight T (q, T.length - 1) q_out),
         decide (M.AcceptsIn T (q, T.length - 1)))

/-- Single effective bounce step on the rightmost cell holding symbol `s` given prefix summary `σ`. -/
def cellStep2NFA (M : TwoWayNFA Q α) (σ : Cross2NFA Q) (s : TapeSym α) (q q' : Q) : Prop :=
  M.step q s q' .S = true ∨ ∃ q₁, M.step q s q₁ .L = true ∧ (σ (some q₁)).1 q' = true

/-- Finite summary update when appending symbol `s` to the right of a prefix tape with summary `σ`. -/
noncomputable def advanceCross2NFA [Fintype Q] (M : TwoWayNFA Q α) (σ : Cross2NFA Q)
    (s : TapeSym α) : Cross2NFA Q := by
  classical
  let reach := Relation.ReflTransGen (M.cellStep2NFA σ s)
  let exitFrom : Q → Q → Bool := fun q q_out =>
    decide (∃ q₁, reach q q₁ ∧ M.step q₁ s q_out .R = true)
  let accFrom : Q → Bool := fun q =>
    decide (∃ q₁, reach q q₁ ∧
      (M.accept q₁ s = true ∨ ∃ q₂, M.step q₁ s q₂ .L = true ∧ (σ (some q₂)).2 = true))
  exact fun e => match e with
    | some q => (exitFrom q, accFrom q)
    | none =>
        (fun q_out => decide (∃ q₀, (σ none).1 q₀ = true ∧ exitFrom q₀ q_out = true),
         decide ((σ none).2 = true ∨ ∃ q₀, (σ none).1 q₀ = true ∧ accFrom q₀ = true))

/-- Initial crossing summary before reading any symbol (virtual empty prefix). -/
def emptyCross2NFA [DecidableEq Q] (M : TwoWayNFA Q α) : Cross2NFA Q := fun e =>
  match e with
  | none => (fun q => decide (q = M.start), false)
  | some _ => (fun _ => false, false)

/-- Monotonicity: any in-tape run on `T` lifts verbatim to `T ++ [s]`. -/
theorem reaches_append_lift (M : TwoWayNFA Q α) (T : List (TapeSym α)) (s : TapeSym α)
    {c₁ c₂ : Q × ℕ} (hr : M.Reaches T c₁ c₂) :
    M.Reaches (T ++ [s]) c₁ c₂ := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b hst _ ih =>
      obtain ⟨hpos, d, hstep, hm⟩ := hst
      have hpos' : a.2 < (T ++ [s]).length := by simp; omega
      have hget : (T ++ [s])[a.2]'hpos' = T[a.2]'hpos := List.getElem_append_left hpos
      have hm' : movePos (T ++ [s]).length a.2 d = .inside b.2 := by
        cases d with
        | L => simpa [movePos] using hm
        | S => simpa [movePos] using hm
        | R =>
            by_cases hlt : a.2 + 1 < T.length
            · simp only [movePos, hlt, ↓reduceIte, MoveResult.inside.injEq] at hm
              have hlt' : a.2 + 1 < (T ++ [s]).length := by simp; omega
              simp only [movePos, hlt', ↓reduceIte]
              rw [hm]
            · simp only [movePos, hlt, ↓reduceIte] at hm; cases hm
      exact Relation.ReflTransGen.head ⟨hpos', d, by rw [hget]; exact hstep, hm'⟩ ih

/-- Soundness of `cellStep2NFA`: every `cellStep2NFA` chain corresponds to a valid in-tape run on
`T ++ [s]` between `(q, T.length)` and `(q', T.length)`. -/
theorem cellReach_sound (M : TwoWayNFA Q α) {T : List (TapeSym α)} (hT : 0 < T.length)
    (s : TapeSym α) {q q' : Q}
    (hr : Relation.ReflTransGen (M.cellStep2NFA (M.tapeSummary T) s) q q') :
    M.Reaches (T ++ [s]) (q, T.length) (q', T.length) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b hst _ ih =>
      have hlen : T.length < (T ++ [s]).length := by simp
      have hget : (T ++ [s])[T.length]'hlen = s := by simp
      rcases hst with hS | ⟨q₁, hL, hexit⟩
      · have h1 : M.Step (T ++ [s]) (a, T.length) (b, T.length) :=
          ⟨hlen, .S, by rw [hget]; exact hS, rfl⟩
        exact Relation.ReflTransGen.head h1 ih
      · simp only [tapeSummary, decide_eq_true_eq] at hexit
        obtain ⟨q_end, hl, hrunT, hR⟩ := hexit
        have hstepL : M.Step (T ++ [s]) (a, T.length) (q₁, T.length - 1) := by
          refine ⟨hlen, .L, by rw [hget]; exact hL, ?_⟩
          have hne : T.length ≠ 0 := by omega
          simp [movePos, hne]
        have hrunLift : M.Reaches (T ++ [s]) (q₁, T.length - 1) (q_end, T.length - 1) :=
          M.reaches_append_lift T s hrunT
        have hstepR : M.Step (T ++ [s]) (q_end, T.length - 1) (b, T.length) := by
          have hl' : T.length - 1 < (T ++ [s]).length := by simp; omega
          have hget' : (T ++ [s])[T.length - 1]'hl' = T[T.length - 1]'hl :=
            List.getElem_append_left hl
          refine ⟨hl', .R, by rw [hget']; exact hR, ?_⟩
          have heq : T.length - 1 + 1 = T.length := by omega
          simp [movePos, heq]
        exact Relation.ReflTransGen.head hstepL
          (hrunLift.trans (Relation.ReflTransGen.head hstepR ih))

/-- Bounded-length reachability inside tape `T` (exactly `k` steps). -/
def ReachesN (M : TwoWayNFA Q α) (T : List (TapeSym α)) : ℕ → Q × ℕ → Q × ℕ → Prop
  | 0, c₁, c₂ => c₁ = c₂
  | k + 1, c₁, c₂ => ∃ c_mid, M.Step T c₁ c_mid ∧ M.ReachesN T k c_mid c₂

/-- `Reaches` is equivalent to `∃ k, ReachesN k`. -/
theorem reaches_iff_reachesN (M : TwoWayNFA Q α) (T : List (TapeSym α)) (c₁ c₂ : Q × ℕ) :
    M.Reaches T c₁ c₂ ↔ ∃ k, M.ReachesN T k c₁ c₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | @head a b hst _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, b, hst, hk⟩
  · rintro ⟨k, hk⟩
    induction k generalizing c₁ with
    | zero => rw [hk]; exact Relation.ReflTransGen.refl
    | succ k ih =>
        obtain ⟨c_mid, hst, hrest⟩ := hk
        exact Relation.ReflTransGen.head hst (ih c_mid hrest)

/-- Unified first-exit decomposition on `T ++ [s]`: any `k`-step run starting strictly inside `T`
(`pos₁ < T.length`) either stays entirely inside `T` or exits `T` to the right into some state
`q_mid` with strictly fewer steps `k' < k` remaining. -/
theorem reachesN_split_end (M : TwoWayNFA Q α) {T : List (TapeSym α)} (s : TapeSym α) :
    ∀ (k : ℕ) (q₁ q₂ : Q) (pos₁ pos₂ : ℕ), pos₁ < T.length →
      M.ReachesN (T ++ [s]) k (q₁, pos₁) (q₂, pos₂) →
        (pos₂ < T.length ∧ M.Reaches T (q₁, pos₁) (q₂, pos₂)) ∨
        (∃ (q_mid : Q) (k' : ℕ), k' < k ∧ M.ExitsRight T (q₁, pos₁) q_mid ∧
          M.ReachesN (T ++ [s]) k' (q_mid, T.length) (q₂, pos₂))
  | 0, q₁, q₂, pos₁, pos₂, hlt, hr => by
      simp only [ReachesN, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact Or.inl ⟨hlt, Relation.ReflTransGen.refl⟩
  | k + 1, q₁, q₂, pos₁, pos₂, hlt, hr => by
      obtain ⟨c_mid, hst, hrest⟩ := hr
      obtain ⟨hpos, d, hstep, hm⟩ := hst
      have hget : (T ++ [s])[pos₁]'hpos = T[pos₁]'hlt := List.getElem_append_left hlt
      rw [hget] at hstep
      by_cases hmid : c_mid.2 < T.length
      · have hstT : M.Step T (q₁, pos₁) c_mid := by
          refine ⟨hlt, d, hstep, ?_⟩
          cases d with
          | L => simpa [movePos] using hm
          | S => simpa [movePos] using hm
          | R =>
              by_cases h1 : pos₁ + 1 < (T ++ [s]).length
              · simp only [movePos, h1, ↓reduceIte, MoveResult.inside.injEq] at hm
                have hlt' : pos₁ + 1 < T.length := by omega
                simp only [movePos, hlt', ↓reduceIte]
                rw [hm]
              · simp only [movePos, h1, ↓reduceIte] at hm; cases hm
        rcases reachesN_split_end M s k c_mid.1 q₂ c_mid.2 pos₂ hmid hrest with
          ⟨h2, hrunT⟩ | ⟨q_mid, k', hk', ⟨qe, hle, hrunT, hRe⟩, htail⟩
        · exact Or.inl ⟨h2, Relation.ReflTransGen.head hstT hrunT⟩
        · exact Or.inr ⟨q_mid, k', by omega,
            ⟨qe, hle, Relation.ReflTransGen.head hstT hrunT, hRe⟩, htail⟩
      · have hcm_eq : c_mid.2 = T.length := by
          have hcm_lt := movePos_inside_lt hpos hm
          simp only [List.length_append, List.length_singleton] at hcm_lt
          omega
        cases d with
        | L =>
            by_cases h0 : pos₁ = 0
            · simp only [movePos, h0, ↓reduceIte] at hm; cases hm
            · simp only [movePos, h0, ↓reduceIte, MoveResult.inside.injEq] at hm; omega
        | S =>
            simp only [movePos, MoveResult.inside.injEq] at hm; omega
        | R =>
            by_cases h1 : pos₁ + 1 < (T ++ [s]).length
            · simp only [movePos, h1, ↓reduceIte, MoveResult.inside.injEq] at hm
              have hpos_last : pos₁ = T.length - 1 := by omega
              refine Or.inr ⟨c_mid.1, k, Nat.lt_succ_self k, ?_, ?_⟩
              · refine ⟨q₁, hpos_last ▸ hlt, ?_, ?_⟩
                · subst hpos_last; exact Relation.ReflTransGen.refl
                · subst hpos_last; exact hstep
              · have hc_pair : c_mid = (c_mid.1, T.length) := Prod.ext rfl hcm_eq
                rwa [← hc_pair]
            · simp only [movePos, h1, ↓reduceIte] at hm; cases hm

/-- Completeness of `cellStep2NFA`: any `k`-step run on `T ++ [s]` from `(q, T.length)` to
`(q', T.length)` is witnessed by `ReflTransGen (cellStep2NFA (tapeSummary T) s)`. -/
theorem cellReach_complete (M : TwoWayNFA Q α) {T : List (TapeSym α)} (hT : 0 < T.length)
    (s : TapeSym α) :
    ∀ (k : ℕ) (q q' : Q), M.ReachesN (T ++ [s]) k (q, T.length) (q', T.length) →
      Relation.ReflTransGen (M.cellStep2NFA (M.tapeSummary T) s) q q' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro q q' hr
      cases k with
      | zero =>
          simp only [ReachesN, Prod.mk.injEq] at hr
          rw [hr.1]
      | succ k =>
          obtain ⟨c_mid, hst, hrest⟩ := hr
          obtain ⟨hpos, d, hstep, hm⟩ := hst
          have hget : (T ++ [s])[T.length]'hpos = s := by simp
          rw [hget] at hstep
          cases d with
          | S =>
              simp only [movePos, MoveResult.inside.injEq] at hm
              have hcell : M.cellStep2NFA (M.tapeSummary T) s q c_mid.1 := Or.inl hstep
              have hrest' : M.ReachesN (T ++ [s]) k (c_mid.1, T.length) (q', T.length) := by
                simpa [hm] using hrest
              exact Relation.ReflTransGen.head hcell (ih k (Nat.lt_succ_self k) c_mid.1 q' hrest')
          | R =>
              simp only [movePos, List.length_append, List.length_singleton] at hm
              simp at hm
          | L =>
              have hne : T.length ≠ 0 := by omega
              simp only [movePos, hne, ↓reduceIte, MoveResult.inside.injEq] at hm
              have hlt : T.length - 1 < T.length := by omega
              have hrest' : M.ReachesN (T ++ [s]) k (c_mid.1, T.length - 1) (q', T.length) := by
                simpa [hm] using hrest
              rcases reachesN_split_end M s k c_mid.1 q' (T.length - 1) T.length hlt hrest' with
                ⟨hbad, _⟩ | ⟨q_mid, k', hk', hexit, htail⟩
              · exact False.elim (Nat.lt_irrefl _ hbad)
              · have hcell : M.cellStep2NFA (M.tapeSummary T) s q q_mid :=
                  Or.inr ⟨c_mid.1, hstep, by simp [tapeSummary, hexit]⟩
                exact Relation.ReflTransGen.head hcell (ih k' (by omega) q_mid q' htail)

/-- Any run on `T ++ [s]` from `(q, T.length)` to an accepting configuration `(q_end, pos_end)`
decomposes cleanly via `reachesN_split_end`. -/
theorem accept_from_end_decomp (M : TwoWayNFA Q α) {T : List (TapeSym α)} (hT : 0 < T.length)
    (s : TapeSym α) :
    ∀ (k : ℕ) (q q_end : Q) (pos_end : ℕ) (hpos_end : pos_end < (T ++ [s]).length),
      M.ReachesN (T ++ [s]) k (q, T.length) (q_end, pos_end) →
      M.accept q_end ((T ++ [s])[pos_end]'hpos_end) = true →
        ∃ q₁, Relation.ReflTransGen (M.cellStep2NFA (M.tapeSummary T) s) q q₁ ∧
          (M.accept q₁ s = true ∨
            ∃ q₂, M.step q₁ s q₂ .L = true ∧ M.AcceptsIn T (q₂, T.length - 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro q q_end pos_end hpos_end hr hacc
      cases k with
      | zero =>
          simp only [ReachesN, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          have hget : (T ++ [s])[T.length]'hpos_end = s := by simp
          rw [hget] at hacc
          exact ⟨q, Relation.ReflTransGen.refl, Or.inl hacc⟩
      | succ k =>
          obtain ⟨c_mid, hst, hrest⟩ := hr
          obtain ⟨hpos, d, hstep, hm⟩ := hst
          have hget : (T ++ [s])[T.length]'hpos = s := by simp
          rw [hget] at hstep
          cases d with
          | S =>
              simp only [movePos, MoveResult.inside.injEq] at hm
              have hrest' : M.ReachesN (T ++ [s]) k (c_mid.1, T.length) (q_end, pos_end) := by
                simpa [hm] using hrest
              obtain ⟨q₁, hcr, hdisj⟩ := ih k (Nat.lt_succ_self k) c_mid.1 q_end pos_end hpos_end hrest' hacc
              exact ⟨q₁, Relation.ReflTransGen.head (Or.inl hstep) hcr, hdisj⟩
          | R =>
              simp only [movePos, List.length_append, List.length_singleton] at hm
              simp at hm
          | L =>
              have hne : T.length ≠ 0 := by omega
              simp only [movePos, hne, ↓reduceIte, MoveResult.inside.injEq] at hm
              have hlt : T.length - 1 < T.length := by omega
              have hrest' : M.ReachesN (T ++ [s]) k (c_mid.1, T.length - 1) (q_end, pos_end) := by
                simpa [hm] using hrest
              rcases reachesN_split_end M s k c_mid.1 q_end (T.length - 1) pos_end hlt hrest' with
                ⟨hpe_lt, hrunT⟩ | ⟨q_m, k', hk', hex, htm⟩
              · have hget_end : (T ++ [s])[pos_end]'hpos_end = T[pos_end]'hpe_lt :=
                  List.getElem_append_left hpe_lt
                rw [hget_end] at hacc
                exact ⟨q, Relation.ReflTransGen.refl,
                  Or.inr ⟨c_mid.1, hstep, q_end, pos_end, hpe_lt, hrunT, hacc⟩⟩
              · have hcell : M.cellStep2NFA (M.tapeSummary T) s q q_m :=
                  Or.inr ⟨c_mid.1, hstep, by simp [tapeSummary, hex]⟩
                obtain ⟨q₁, hcr, hdisj⟩ := ih k' (by omega) q_m q_end pos_end hpos_end htm hacc
                exact ⟨q₁, Relation.ReflTransGen.head hcell hcr, hdisj⟩

/-- Inductive compositionality of `tapeSummary` when appending one tape symbol `s` to a
nonempty tape `T`. -/
theorem tapeSummary_append_singleton [Fintype Q] (M : TwoWayNFA Q α)
    {T : List (TapeSym α)} (hT : 0 < T.length) (s : TapeSym α) :
    M.tapeSummary (T ++ [s]) = M.advanceCross2NFA (M.tapeSummary T) s := by
  classical
  have hlen : (T ++ [s]).length - 1 = T.length := by simp
  have hlt_end : T.length < (T ++ [s]).length := by simp
  have hget_end : (T ++ [s])[T.length]'hlt_end = s := by simp
  funext e
  cases e with
  | some q =>
      apply Prod.ext
      · funext q_out
        apply Bool.eq_iff_iff.mpr
        simp only [tapeSummary, advanceCross2NFA, decide_eq_true_eq]
        constructor
        · rintro ⟨q₁, hl, hreach, hR⟩
          rw [hlen] at hreach
          obtain ⟨k, hk⟩ := (M.reaches_iff_reachesN (T ++ [s]) _ _).mp hreach
          have hcr := cellReach_complete M hT s k q q₁ hk
          have hR' : M.step q₁ s q_out .R = true := by
            have : (T ++ [s])[(T ++ [s]).length - 1]'hl = s := by simp
            rwa [this] at hR
          exact ⟨q₁, hcr, hR'⟩
        · rintro ⟨q₁, hcr, hR⟩
          refine ⟨q₁, hlen.symm ▸ hlt_end, ?_, ?_⟩
          · rw [hlen]; exact cellReach_sound M hT s hcr
          · have : (T ++ [s])[(T ++ [s]).length - 1]'(hlen.symm ▸ hlt_end) = s := by simp
            rw [this]; exact hR
      · apply Bool.eq_iff_iff.mpr
        simp only [tapeSummary, advanceCross2NFA, decide_eq_true_eq]
        constructor
        · rintro ⟨q_end, pos_end, hpos_end, hreach, hacc⟩
          rw [hlen] at hreach
          obtain ⟨k, hk⟩ := (M.reaches_iff_reachesN (T ++ [s]) _ _).mp hreach
          obtain ⟨q₁, hcr, hdisj⟩ := accept_from_end_decomp M hT s k q q_end pos_end hpos_end hk hacc
          refine ⟨q₁, hcr, ?_⟩
          rcases hdisj with ha | ⟨q₂, hL, hAccT⟩
          · exact Or.inl ha
          · exact Or.inr ⟨q₂, hL, hAccT⟩
        · rintro ⟨q₁, hcr, hdisj⟩
          have hrun1 := cellReach_sound M hT s hcr
          rw [hlen]
          rcases hdisj with ha | ⟨q₂, hL, hAccT⟩
          · exact ⟨q₁, T.length, hlt_end, hrun1, by rw [hget_end]; exact ha⟩
          · obtain ⟨q_end, pos_end, hpe, hrunT, hacc⟩ := hAccT
            have hstepL : M.Step (T ++ [s]) (q₁, T.length) (q₂, T.length - 1) := by
              refine ⟨hlt_end, .L, by rw [hget_end]; exact hL, ?_⟩
              have hne : T.length ≠ 0 := by omega
              simp [movePos, hne]
            have hpe' : pos_end < (T ++ [s]).length := by simp; omega
            refine ⟨q_end, pos_end, hpe',
              hrun1.trans (Relation.ReflTransGen.head hstepL (M.reaches_append_lift T s hrunT)), ?_⟩
            rw [List.getElem_append_left hpe]; exact hacc
  | none =>
      apply Prod.ext
      · funext q_out
        apply Bool.eq_iff_iff.mpr
        simp only [tapeSummary, advanceCross2NFA, decide_eq_true_eq]
        constructor
        · rintro ⟨q_end, hl, hreach, hR⟩
          rw [hlen] at hreach
          obtain ⟨k, hk⟩ := (M.reaches_iff_reachesN (T ++ [s]) _ _).mp hreach
          rcases reachesN_split_end M s k M.start q_end 0 T.length hT hk with
            ⟨hbad, _⟩ | ⟨q₀, k', _, hexit, htail⟩
          · exact False.elim (Nat.lt_irrefl _ hbad)
          · have hcr := cellReach_complete M hT s k' q₀ q_end htail
            have hR' : M.step q_end s q_out .R = true := by
              have : (T ++ [s])[(T ++ [s]).length - 1]'hl = s := by simp
              rwa [this] at hR
            exact ⟨q₀, hexit, q_end, hcr, hR'⟩
        · rintro ⟨q₀, hexit, q₁, hcr, hR⟩
          obtain ⟨qe, hle, hrunT, hRe⟩ := hexit
          have hstepR : M.Step (T ++ [s]) (qe, T.length - 1) (q₀, T.length) := by
            have hle' : T.length - 1 < (T ++ [s]).length := by simp; omega
            refine ⟨hle', .R, by rw [List.getElem_append_left hle]; exact hRe, ?_⟩
            have heq : T.length - 1 + 1 = T.length := by omega
            simp [movePos, heq]
          have hrun2 := cellReach_sound M hT s hcr
          refine ⟨q₁, hlen.symm ▸ hlt_end, ?_, ?_⟩
          · rw [hlen]
            exact (M.reaches_append_lift T s hrunT).trans (Relation.ReflTransGen.head hstepR hrun2)
          · have : (T ++ [s])[(T ++ [s]).length - 1]'(hlen.symm ▸ hlt_end) = s := by simp
            rw [this]; exact hR
      · apply Bool.eq_iff_iff.mpr
        simp only [tapeSummary, advanceCross2NFA, decide_eq_true_eq]
        constructor
        · rintro ⟨q_end, pos_end, hpe, hreach, hacc⟩
          obtain ⟨k, hk⟩ := (M.reaches_iff_reachesN (T ++ [s]) _ _).mp hreach
          rcases reachesN_split_end M s k M.start q_end 0 pos_end hT hk with
            ⟨hpe_lt, hrunT⟩ | ⟨q₀, k', _, hexit, htail⟩
          · rw [List.getElem_append_left hpe_lt] at hacc
            exact Or.inl ⟨q_end, pos_end, hpe_lt, hrunT, hacc⟩
          · obtain ⟨q₁, hcr, hdisj⟩ := accept_from_end_decomp M hT s k' q₀ q_end pos_end hpe htail hacc
            refine Or.inr ⟨q₀, hexit, q₁, hcr, ?_⟩
            rcases hdisj with ha | ⟨q₂, hL, hAccT⟩
            · exact Or.inl ha
            · exact Or.inr ⟨q₂, hL, hAccT⟩
        · rintro (hAccT | ⟨q₀, hexit, q₁, hcr, hdisj⟩)
          · obtain ⟨q_end, pos_end, hpe, hrunT, hacc⟩ := hAccT
            have hpe' : pos_end < (T ++ [s]).length := by simp; omega
            exact ⟨q_end, pos_end, hpe', M.reaches_append_lift T s hrunT,
              by rw [List.getElem_append_left hpe]; exact hacc⟩
          · obtain ⟨qe, hle, hrunT, hRe⟩ := hexit
            have hstepR : M.Step (T ++ [s]) (qe, T.length - 1) (q₀, T.length) := by
              have hle' : T.length - 1 < (T ++ [s]).length := by simp; omega
              refine ⟨hle', .R, by rw [List.getElem_append_left hle]; exact hRe, ?_⟩
              have heq : T.length - 1 + 1 = T.length := by omega
              simp [movePos, heq]
            have hrun_to_q1 := (M.reaches_append_lift T s hrunT).trans
              (Relation.ReflTransGen.head hstepR (cellReach_sound M hT s hcr))
            rcases hdisj with ha | ⟨q₂, hL, hAccT⟩
            · exact ⟨q₁, T.length, hlt_end, hrun_to_q1, by rw [hget_end]; exact ha⟩
            · obtain ⟨q_end, pos_end, hpe, hrun2, hacc⟩ := hAccT
              have hstepL : M.Step (T ++ [s]) (q₁, T.length) (q₂, T.length - 1) := by
                refine ⟨hlt_end, .L, by rw [hget_end]; exact hL, ?_⟩
                have hne : T.length ≠ 0 := by omega
                simp [movePos, hne]
              have hpe' : pos_end < (T ++ [s]).length := by simp; omega
              exact ⟨q_end, pos_end, hpe',
                hrun_to_q1.trans (Relation.ReflTransGen.head hstepL (M.reaches_append_lift T s hrun2)),
                by rw [List.getElem_append_left hpe]; exact hacc⟩

/-- Base case: `tapeSummary M [.leftEnd]` equals `advanceCross2NFA M (emptyCross2NFA M) .leftEnd`. -/
theorem tapeSummary_leftEnd [Fintype Q] [DecidableEq Q] (M : TwoWayNFA Q α) :
    M.tapeSummary [.leftEnd] = M.advanceCross2NFA (M.emptyCross2NFA) .leftEnd := by
  classical
  have hcell_iff : ∀ a b,
      Relation.ReflTransGen (M.cellStep2NFA M.emptyCross2NFA .leftEnd) a b ↔
        M.Reaches [.leftEnd] (a, 0) (b, 0) := by
    intro a b
    constructor
    · intro h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head x y hst _ ih =>
          rcases hst with hS | ⟨_, _, hfalse⟩
          · exact Relation.ReflTransGen.head (b := (y, 0)) ⟨by simp, .S, hS, rfl⟩ ih
          · simp [emptyCross2NFA] at hfalse
    · intro h
      have hgen : ∀ c₁ c₂, M.Reaches [.leftEnd] c₁ c₂ → c₁.2 = 0 → c₂.2 = 0 →
          Relation.ReflTransGen (M.cellStep2NFA M.emptyCross2NFA .leftEnd) c₁.1 c₂.1 := by
        intro c₁ c₂ hr
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _; exact Relation.ReflTransGen.refl
        | @head x y hst _ ih =>
            intro hx hz
            obtain ⟨hpx, d, hstep, hm⟩ := hst
            have hy0 : y.2 = 0 := by
              have hylt := movePos_inside_lt hpx hm
              simp only [List.length_singleton] at hylt; omega
            cases d with
            | S =>
                have hget : ([TapeSym.leftEnd])[x.2]'hpx = .leftEnd := by simp [hx]
                rw [hget] at hstep
                exact Relation.ReflTransGen.head (Or.inl hstep) (ih hy0 hz)
            | L => simp [movePos, hx] at hm
            | R => simp [movePos, hx] at hm
      exact hgen (a, 0) (b, 0) h rfl rfl
  funext e
  cases e with
  | some q =>
      apply Prod.ext
      · funext q_out
        apply Bool.eq_iff_iff.mpr
        simp only [tapeSummary, advanceCross2NFA, decide_eq_true_eq]
        constructor
        · rintro ⟨q₁, _, hreach, hR⟩
          exact ⟨q₁, (hcell_iff q q₁).mpr hreach, hR⟩
        · rintro ⟨q₁, hcr, hR⟩
          exact ⟨q₁, by simp, (hcell_iff q q₁).mp hcr, hR⟩
      · apply Bool.eq_iff_iff.mpr
        change decide (M.AcceptsIn [.leftEnd] (q, 0)) = true ↔
          decide (∃ q₁, Relation.ReflTransGen (M.cellStep2NFA M.emptyCross2NFA .leftEnd) q q₁ ∧
            (M.accept q₁ .leftEnd = true ∨
              ∃ q₂, M.step q₁ .leftEnd q₂ .L = true ∧ false = true)) = true
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨q₁, pos, hpos, hreach, hacc⟩
          have hp0 : pos = 0 := by simp at hpos; omega
          subst hp0
          exact ⟨q₁, (hcell_iff q q₁).mpr hreach, Or.inl hacc⟩
        · rintro ⟨q₁, hcr, ha | ⟨_, _, hf⟩⟩
          · exact ⟨q₁, 0, by simp, (hcell_iff q q₁).mp hcr, ha⟩
          · exact False.elim (Bool.false_ne_true hf)
  | none =>
      apply Prod.ext
      · funext q_out
        apply Bool.eq_iff_iff.mpr
        dsimp only [tapeSummary, advanceCross2NFA, emptyCross2NFA]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨q₁, _, hreach, hR⟩
          exact ⟨M.start, rfl, q₁, (hcell_iff M.start q₁).mpr hreach, hR⟩
        · rintro ⟨q₀, rfl, q₁, hcr, hR⟩
          exact ⟨q₁, by simp, (hcell_iff M.start q₁).mp hcr, hR⟩
      · apply Bool.eq_iff_iff.mpr
        dsimp only [tapeSummary, advanceCross2NFA, emptyCross2NFA]
        simp only [decide_eq_true_eq, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨q₁, pos, hpos, hreach, hacc⟩
          have hp0 : pos = 0 := by simp at hpos; omega
          subst hp0
          exact ⟨M.start, rfl, q₁, (hcell_iff M.start q₁).mpr hreach, Or.inl hacc⟩
        · rintro ⟨q₀, rfl, q₁, hcr, ha | ⟨_, _, hf⟩⟩
          · exact ⟨q₁, 0, by simp, (hcell_iff M.start q₁).mp hcr, ha⟩
          · exact False.elim hf

/-- **Prefix Crossing-Relation `1DFA` (`crossDFA2NFA`):** determinizes any `TwoWayNFA Q α` into
an equivalent `RS59DFA (Cross2NFA Q) α` of exact state count `2^{(|Q| + 1)^2}`. -/
noncomputable def crossDFA2NFA [Fintype Q] [DecidableEq Q] (M : TwoWayNFA Q α) :
    RS59DFA (Cross2NFA Q) α where
  start := M.advanceCross2NFA M.emptyCross2NFA .leftEnd
  step σ a := M.advanceCross2NFA σ (.sym a)
  accept σ := (M.advanceCross2NFA σ .rightEnd none).2

/-- State-evolution invariant of `crossDFA2NFA M`: evaluating `u` computes
`tapeSummary M (prefixTape u)`. -/
theorem crossDFA2NFA_eval [Fintype Q] [DecidableEq Q] (M : TwoWayNFA Q α) (u : List α) :
    M.crossDFA2NFA.eval u = M.tapeSummary (TwoWayDFA.prefixTape u) := by
  induction u using List.reverseRecOn with
  | nil =>
      change M.advanceCross2NFA M.emptyCross2NFA .leftEnd = M.tapeSummary [.leftEnd]
      exact M.tapeSummary_leftEnd.symm
  | append_singleton u a ih =>
      rw [RS59DFA.eval_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      change M.advanceCross2NFA (M.crossDFA2NFA.eval u) (.sym a) = _
      rw [ih, TwoWayDFA.prefixTape_append_singleton]
      exact (M.tapeSummary_append_singleton (by simp) (.sym a)).symm

/-- **Self-Contained `2NFA -> 1DFA` Equivalence:** `crossDFA2NFA M` accepts `w` iff `M` accepts `w`. -/
theorem crossDFA2NFA_accepts [Fintype Q] [DecidableEq Q] (M : TwoWayNFA Q α) (w : List α) :
    M.crossDFA2NFA.accepts w ↔ M.accepts w := by
  classical
  unfold RS59DFA.accepts
  change (M.advanceCross2NFA (M.crossDFA2NFA.eval w) .rightEnd none).2 = true ↔ M.accepts w
  rw [M.crossDFA2NFA_eval w]
  have hfull : M.advanceCross2NFA (M.tapeSummary (TwoWayDFA.prefixTape w)) .rightEnd =
      M.tapeSummary (TwoWayDFA.fullTape w) :=
    (M.tapeSummary_append_singleton (by simp) .rightEnd).symm
  rw [hfull]
  simp only [tapeSummary, decide_eq_true_eq]
  rfl

end TwoWayNFA

/-- A Las Vegas two-way probabilistic finite automaton (`LasVegas2PFA`) over `n` states with
disjoint accepting (`accept`), rejecting (`reject`), and neutral halting probabilities, and
row-stochastic in-tape transition weights. -/
structure LasVegas2PFA (n : ℕ) (α : Type) where
  -- Initial state entered at cell `0` (`⊢`).
  start : Fin n
  -- Accepting state subset `S_A`.
  accept : Finset (Fin n)
  -- Rejecting state subset `S_R` disjoint from `S_A`.
  reject : Finset (Fin n)
  -- Disjointness of `S_A` and `S_R`.
  disjoint : Disjoint accept reject
  -- Probability of taking transition `(q, s) ↦ (q', d)`.
  transProb : Fin n → TapeSym α → Fin n → StepDir → ℝ
  -- Probability of halting immediately at `(q, s)`.
  haltProb : Fin n → TapeSym α → ℝ
  -- Nonnegativity of transition probabilities.
  trans_nonneg : ∀ q s q' d, 0 ≤ transProb q s q' d
  -- Nonnegativity of halting probabilities.
  halt_nonneg : ∀ q s, 0 ≤ haltProb q s
  -- Boundary respect: no positive transition moves left off `⊢` or right off `⊣`.
  no_exit_left : ∀ q q', transProb q .leftEnd q' .L = 0
  no_exit_right : ∀ q q', transProb q .rightEnd q' .R = 0
  -- Row stochasticity: halting probability plus all outgoing transition probabilities sum to `1`.
  row_sum_one : ∀ q s,
    haltProb q s + ∑ q' : Fin n, ∑ d : StepDir, transProb q s q' d = 1

namespace LasVegas2PFA

variable {n : ℕ} {α : Type}

/-- Running probability mass at configuration `(q, pos)` after exactly `t` steps on tape `T`. -/
def runMass (M : LasVegas2PFA n α) (T : List (TapeSym α)) : ℕ → Fin n → ℕ → ℝ
  | 0, q, pos => if q = M.start ∧ pos = 0 then 1 else 0
  | t + 1, q', pos' =>
      ∑ q : Fin n, ∑ pos : Fin T.length, ∑ d : StepDir,
        if movePos T.length pos.val d = .inside pos' then
          M.runMass T t q pos.val * M.transProb q (T[pos.val]'pos.isLt) q' d
        else 0

/-- Cumulative probability of halting in an accepting state within the first `t` steps on `T`. -/
def accMass (M : LasVegas2PFA n α) (T : List (TapeSym α)) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
      M.accMass T t +
        ∑ q ∈ M.accept, ∑ pos : Fin T.length,
          M.runMass T t q pos.val * M.haltProb q (T[pos.val]'pos.isLt)

/-- Cumulative probability of halting in a rejecting state within the first `t` steps on `T`. -/
def rejMass (M : LasVegas2PFA n α) (T : List (TapeSym α)) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
      M.rejMass T t +
        ∑ q ∈ M.reject, ∑ pos : Fin T.length,
          M.runMass T t q pos.val * M.haltProb q (T[pos.val]'pos.isLt)

/-- `runMass` is always nonnegative. -/
theorem runMass_nonneg (M : LasVegas2PFA n α) (T : List (TapeSym α)) :
    ∀ t q pos, 0 ≤ M.runMass T t q pos
  | 0, q, pos => by
      simp only [runMass]
      split_ifs <;> norm_num
  | t + 1, q', pos' => by
      simp only [runMass]
      refine Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun pos _ =>
        Finset.sum_nonneg fun d _ => ?_
      split_ifs
      · exact mul_nonneg (M.runMass_nonneg T t q pos.val) (M.trans_nonneg q _ q' d)
      · exact le_refl 0

/-- `accMass` is always nonnegative. -/
theorem accMass_nonneg (M : LasVegas2PFA n α) (T : List (TapeSym α)) :
    ∀ t, 0 ≤ M.accMass T t
  | 0 => le_refl 0
  | t + 1 =>
      add_nonneg (M.accMass_nonneg T t)
        (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun pos _ =>
          mul_nonneg (M.runMass_nonneg T t q pos.val) (M.halt_nonneg q _))

/-- A Las Vegas `2PFA` solves `P` with success probability `p ∈ (0, 1]` iff for every `w ∈ P.yes`
accepting mass approaches at least `p` while rejecting mass is identically `0`, and symmetrically
for every `w ∈ P.no`. -/
def Solves (M : LasVegas2PFA n α) (P : PromiseProblem α) (p : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧
    (∀ w, w ∈ P.yes →
      (∀ ε, 0 < ε → ∃ t, p - ε ≤ M.accMass (TwoWayDFA.fullTape w) t) ∧
      (∀ t, M.rejMass (TwoWayDFA.fullTape w) t = 0)) ∧
    (∀ w, w ∈ P.no →
      (∀ ε, 0 < ε → ∃ t, p - ε ≤ M.rejMass (TwoWayDFA.fullTape w) t) ∧
      (∀ t, M.accMass (TwoWayDFA.fullTape w) t = 0))

/-- Underlying support `2NFA` obtained by discarding probabilities and accepting at configurations
with strictly positive accepting halting probability. -/
noncomputable def support2NFA (M : LasVegas2PFA n α) : TwoWayNFA (Fin n) α where
  start := M.start
  step q s q' d := by classical exact decide (0 < M.transProb q s q' d)
  accept q s := by classical exact decide (q ∈ M.accept ∧ 0 < M.haltProb q s)

/-- Strictly positive `runMass T t q pos` is equivalent to `t`-step reachability in `support2NFA M`. -/
theorem runMass_pos_iff (M : LasVegas2PFA n α) (T : List (TapeSym α)) (hT : 0 < T.length) :
    ∀ (t : ℕ) (q : Fin n) (pos : ℕ),
      0 < M.runMass T t q pos ↔ M.support2NFA.ReachesN T t (M.start, 0) (q, pos)
  | 0, q, pos => by
      simp only [runMass, TwoWayNFA.ReachesN, Prod.mk.injEq]
      by_cases h : q = M.start ∧ pos = 0
      · simp [h]
      · simp only [h, ↓reduceIte, lt_self_iff_false, false_iff]
        intro hEq; exact h ⟨hEq.1.symm, hEq.2.symm⟩
  | t + 1, q', pos' => by
      have hreaches_snoc :
          M.support2NFA.ReachesN T (t + 1) (M.start, 0) (q', pos') ↔
            ∃ c_prev, M.support2NFA.ReachesN T t (M.start, 0) c_prev ∧
              M.support2NFA.Step T c_prev (q', pos') := by
        suffices ∀ (k : ℕ) (a b : Fin n × ℕ),
            M.support2NFA.ReachesN T (k + 1) a b ↔
              ∃ c, M.support2NFA.ReachesN T k a c ∧ M.support2NFA.Step T c b from this t _ _
        intro k
        induction k with
        | zero =>
            intro a b
            simp only [TwoWayNFA.ReachesN]
            exact ⟨fun ⟨c, hst, hc⟩ => ⟨a, rfl, hc ▸ hst⟩, fun ⟨c, hc, hst⟩ => ⟨b, hc ▸ hst, rfl⟩⟩
        | succ k ih =>
            intro a b
            constructor
            · rintro ⟨m, hst, hrest⟩
              obtain ⟨c, hrc, hstc⟩ := (ih m b).mp hrest
              exact ⟨c, ⟨m, hst, hrc⟩, hstc⟩
            · rintro ⟨c, ⟨m, hst, hrc⟩, hstc⟩
              exact ⟨m, hst, (ih m b).mpr ⟨c, hrc, hstc⟩⟩
      rw [hreaches_snoc]
      constructor
      · intro hpos
        have hex : ∃ q ∈ (Finset.univ : Finset (Fin n)),
            ∃ pos ∈ (Finset.univ : Finset (Fin T.length)),
              ∃ d ∈ (Finset.univ : Finset StepDir),
                0 < (if movePos T.length pos.val d = .inside pos' then
                  M.runMass T t q pos.val * M.transProb q (T[pos.val]'pos.isLt) q' d else 0) := by
          by_contra hall
          push Not at hall
          have hle : M.runMass T (t + 1) q' pos' ≤ 0 :=
            Finset.sum_nonpos fun q hq => Finset.sum_nonpos fun pos hpos =>
              Finset.sum_nonpos fun d hd => hall q hq pos hpos d hd
          exact not_lt.mpr hle hpos
        obtain ⟨q, _, pos, _, d, _, hterm⟩ := hex
        split_ifs at hterm with hm
        · have hrm : 0 < M.runMass T t q pos.val := by
            by_contra hle
            have hz := le_antisymm (not_lt.mp hle) (M.runMass_nonneg T t q pos.val)
            rw [hz, zero_mul] at hterm; exact lt_irrefl 0 hterm
          have htp : 0 < M.transProb q (T[pos.val]'pos.isLt) q' d := by
            by_contra hle
            have hz := le_antisymm (not_lt.mp hle) (M.trans_nonneg q _ q' d)
            rw [hz, mul_zero] at hterm; exact lt_irrefl 0 hterm
          refine ⟨(q, pos.val), (M.runMass_pos_iff T hT t q pos.val).mp hrm,
            ⟨pos.isLt, d, by simp [support2NFA, htp], hm⟩⟩
        · exact False.elim (lt_irrefl 0 hterm)
      · rintro ⟨⟨q, pos⟩, hreach, ⟨hpos, d, hstep, hm⟩⟩
        have hrm := (M.runMass_pos_iff T hT t q pos).mpr hreach
        have htp : 0 < M.transProb q (T[pos]'hpos) q' d := by simpa [support2NFA] using hstep
        have hterm : 0 < M.runMass T t q pos * M.transProb q (T[pos]'hpos) q' d := mul_pos hrm htp
        let g : Fin n → Fin T.length → StepDir → ℝ := fun q0 p d' =>
          if movePos T.length p.val d' = .inside pos' then
            M.runMass T t q0 p.val * M.transProb q0 (T[p.val]'p.isLt) q' d' else 0
        have hg_nn : ∀ q0 p d', 0 ≤ g q0 p d' := fun q0 p d' => by
          dsimp only [g]
          split_ifs
          · exact mul_nonneg (M.runMass_nonneg T t q0 p.val) (M.trans_nonneg q0 _ q' d')
          · exact le_refl 0
        have h1 : g q ⟨pos, hpos⟩ d ≤ ∑ d' : StepDir, g q ⟨pos, hpos⟩ d' :=
          Finset.single_le_sum (fun d' _ => hg_nn q ⟨pos, hpos⟩ d') (Finset.mem_univ d)
        have h2 : (∑ d' : StepDir, g q ⟨pos, hpos⟩ d') ≤
            ∑ p : Fin T.length, ∑ d' : StepDir, g q p d' :=
          Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun d' _ => hg_nn q p d')
            (Finset.mem_univ (⟨pos, hpos⟩ : Fin T.length))
        have h3 : (∑ p : Fin T.length, ∑ d' : StepDir, g q p d') ≤
            ∑ q0 : Fin n, ∑ p : Fin T.length, ∑ d' : StepDir, g q0 p d' :=
          Finset.single_le_sum
            (fun q0 _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun d' _ => hg_nn q0 p d')
            (Finset.mem_univ q)
        have hg_eq : g q ⟨pos, hpos⟩ d = M.runMass T t q pos * M.transProb q (T[pos]'hpos) q' d := by
          dsimp only [g]; simp [hm]
        change 0 < ∑ q0 : Fin n, ∑ p : Fin T.length, ∑ d' : StepDir, g q0 p d'
        linarith

/-- Positive accepting mass at some step `t` is equivalent to acceptance by `support2NFA M`. -/
theorem exists_accMass_pos_iff (M : LasVegas2PFA n α) (w : List α) :
    (∃ t, 0 < M.accMass (TwoWayDFA.fullTape w) t) ↔ M.support2NFA.accepts w := by
  set T := TwoWayDFA.fullTape w
  have hT : 0 < T.length := by simp [T]
  constructor
  · rintro ⟨t, ht⟩
    induction t with
    | zero => simp [accMass] at ht
    | succ t ih =>
        by_cases hprev : 0 < M.accMass T t
        · exact ih hprev
        · have hprev0 : M.accMass T t = 0 := le_antisymm (not_lt.mp hprev) (M.accMass_nonneg T t)
          have ht' : 0 < ∑ q ∈ M.accept, ∑ pos : Fin T.length,
              M.runMass T t q pos.val * M.haltProb q (T[pos.val]'pos.isLt) := by
            have hstep : M.accMass T (t + 1) = M.accMass T t +
                ∑ q ∈ M.accept, ∑ pos : Fin T.length,
                  M.runMass T t q pos.val * M.haltProb q (T[pos.val]'pos.isLt) := rfl
            linarith
          have hex : ∃ q ∈ M.accept, ∃ pos ∈ (Finset.univ : Finset (Fin T.length)),
              0 < M.runMass T t q pos.val * M.haltProb q (T[pos.val]'pos.isLt) := by
            by_contra hall
            push Not at hall
            have hle : ∑ q ∈ M.accept, ∑ pos : Fin T.length,
                M.runMass T t q pos.val * M.haltProb q (T[pos.val]'pos.isLt) ≤ 0 :=
              Finset.sum_nonpos fun q hq => Finset.sum_nonpos fun pos hp => hall q hq pos hp
            exact not_lt.mpr hle ht'
          obtain ⟨q, hq, pos, _, hmul⟩ := hex
          have hrm : 0 < M.runMass T t q pos.val := by
            by_contra hle
            have hz := le_antisymm (not_lt.mp hle) (M.runMass_nonneg T t q pos.val)
            rw [hz, zero_mul] at hmul; exact lt_irrefl 0 hmul
          have hhp : 0 < M.haltProb q (T[pos.val]'pos.isLt) := by
            by_contra hle
            have hz := le_antisymm (not_lt.mp hle) (M.halt_nonneg q _)
            rw [hz, mul_zero] at hmul; exact lt_irrefl 0 hmul
          have hreach := (M.support2NFA.reaches_iff_reachesN T _ _).mpr
            ⟨t, (M.runMass_pos_iff T hT t q pos.val).mp hrm⟩
          exact ⟨q, pos.val, pos.isLt, hreach, by
            simp only [support2NFA, decide_eq_true_eq]
            exact ⟨hq, hhp⟩⟩
  · rintro ⟨q, pos, hpos, hreach, hacc⟩
    obtain ⟨t, ht⟩ := (M.support2NFA.reaches_iff_reachesN T _ _).mp hreach
    have hrm := (M.runMass_pos_iff T hT t q pos).mpr ht
    have hacc' : q ∈ M.accept ∧ 0 < M.haltProb q (T[pos]'hpos) := by
      simpa [support2NFA] using hacc
    refine ⟨t + 1, ?_⟩
    let f : Fin n → Fin T.length → ℝ := fun q0 p =>
      M.runMass T t q0 p.val * M.haltProb q0 (T[p.val]'p.isLt)
    have hf_nn : ∀ q0 p, 0 ≤ f q0 p := fun q0 p =>
      mul_nonneg (M.runMass_nonneg T t q0 p.val) (M.halt_nonneg q0 _)
    have hterm : 0 < f q ⟨pos, hpos⟩ := mul_pos hrm hacc'.2
    have h1 : f q ⟨pos, hpos⟩ ≤ ∑ p : Fin T.length, f q p :=
      Finset.single_le_sum (fun p _ => hf_nn q p) (Finset.mem_univ (⟨pos, hpos⟩ : Fin T.length))
    have h2 : (∑ p : Fin T.length, f q p) ≤ ∑ q0 ∈ M.accept, ∑ p : Fin T.length, f q0 p :=
      Finset.single_le_sum (fun q0 _ => Finset.sum_nonneg fun p _ => hf_nn q0 p) hacc'.1
    have hnn := M.accMass_nonneg T t
    change 0 < M.accMass T t + ∑ q0 ∈ M.accept, ∑ p : Fin T.length, f q0 p
    linarith

/-- **Theorem 3.3 (Las Vegas `2PFA` to `1DFA`):** every `n`-state Las Vegas `2PFA` solving a
promise problem `P` with any positive success probability `p > 0` admits a `1DFA` of state count
`2^{(n+1)^2}` solving `P` (via `support2NFA` and `TwoWayNFA.crossDFA2NFA`). -/
theorem to_1dfa_solves (M : LasVegas2PFA n α) {P : PromiseProblem α} {p : ℝ}
    (hsol : M.Solves P p) :
    SolvesPromise M.support2NFA.crossDFA2NFA.accepts P ∧
      Fintype.card (TwoWayNFA.Cross2NFA (Fin n)) = 2 ^ ((n + 1) ^ 2) := by
  refine ⟨⟨?_, ?_⟩, by simpa using (TwoWayNFA.cross2NFA_card (Fin n))⟩
  · intro w hw
    rw [TwoWayNFA.crossDFA2NFA_accepts, ← M.exists_accMass_pos_iff]
    obtain ⟨t, ht⟩ := (hsol.2.2.1 w hw).1 (p / 2) (by linarith [hsol.1])
    exact ⟨t, by linarith [hsol.1]⟩
  · intro w hw hacc
    rw [TwoWayNFA.crossDFA2NFA_accepts, ← M.exists_accMass_pos_iff] at hacc
    obtain ⟨t, ht⟩ := hacc
    linarith [(hsol.2.2.2 w hw).2 t]

end LasVegas2PFA

/-! ## Section 5: Two-Way Alternating Automata (`TwoWayAFA`) and Theorem 3.1 -/

/-- Pointwise order `U ≤ V` on Boolean state predicates `Q → Bool`. -/
def BoolLe {Q : Type} (U V : Q → Bool) : Prop :=
  ∀ q, U q = true → V q = true

/-- Count of `true` states in a Boolean predicate `W : Q → Bool`. -/
def boolWeight {Q : Type} [Fintype Q] (W : Q → Bool) : ℕ :=
  (Finset.univ.filter (fun q => W q = true)).card

/-- Strictly increasing Boolean predicates strictly increase `boolWeight`. -/
theorem boolWeight_lt_of_ne {Q : Type} [Fintype Q] {U V : Q → Bool}
    (hle : BoolLe U V) (hne : U ≠ V) :
    boolWeight U < boolWeight V := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun q hq => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hle q hq, ?_⟩
  intro hEq
  apply hne
  funext q
  have hmem : (q ∈ Finset.univ.filter (fun x => U x = true)) ↔
      (q ∈ Finset.univ.filter (fun x => V x = true)) := by rw [hEq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  cases hU : U q <;> cases hV : V q <;> simp_all

/-- Kleene least fixed point of a monotone operator `f : (Q → Bool) → (Q → Bool)` obtained by
iterating `f` `|Q|` times from `fun _ => false`. -/
def kleeneLFP {Q : Type} [Fintype Q] (f : (Q → Bool) → (Q → Bool)) : Q → Bool :=
  f^[Fintype.card Q] (fun _ => false)

/-- Monotonicity of iterates `f^[k] (fun _ => false)` for any monotone `f`. -/
theorem kleene_iter_mono {Q : Type} {f : (Q → Bool) → (Q → Bool)}
    (hmono : ∀ U V, BoolLe U V → BoolLe (f U) (f V)) :
    ∀ k, BoolLe (f^[k] (fun _ => false)) (f^[k + 1] (fun _ => false))
  | 0 => fun _ h => by cases h
  | k + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono _ _ (kleene_iter_mono hmono k)

/-- If an iterate stabilizes at step `k`, it remains identical for all later steps `k + d`. -/
theorem kleene_iter_stable {Q : Type} {f : (Q → Bool) → (Q → Bool)} {k : ℕ}
    (hfix : f (f^[k] (fun _ => false)) = f^[k] (fun _ => false)) :
    ∀ d, f^[k + d] (fun _ => false) = f^[k] (fun _ => false)
  | 0 => rfl
  | d + 1 => by
      rw [Nat.add_succ, Function.iterate_succ_apply', kleene_iter_stable hfix d, hfix]

/-- `kleeneLFP f` is an exact fixed point `f (kleeneLFP f) = kleeneLFP f` for every monotone `f`. -/
theorem kleeneLFP_fixed {Q : Type} [Fintype Q] {f : (Q → Bool) → (Q → Bool)}
    (hmono : ∀ U V, BoolLe U V → BoolLe (f U) (f V)) :
    f (kleeneLFP f) = kleeneLFP f := by
  unfold kleeneLFP
  by_contra hne
  have hstrict : ∀ j ≤ Fintype.card Q,
      f^[j] (fun _ => false) ≠ f^[j + 1] (fun _ => false) := by
    intro j hj hEq
    have hfix : f (f^[j] (fun _ => false)) = f^[j] (fun _ => false) := by
      rw [← Function.iterate_succ_apply' f]; exact hEq.symm
    have h1 := kleene_iter_stable hfix (Fintype.card Q - j)
    rw [Nat.add_sub_of_le hj] at h1
    rw [h1] at hne
    exact hne hfix
  have hweight : ∀ j ≤ Fintype.card Q + 1, j ≤ boolWeight (f^[j] (fun _ => false)) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
        intro hj
        have hlt := boolWeight_lt_of_ne (kleene_iter_mono hmono j) (hstrict j (by omega))
        have hprev := ih (by omega)
        omega
  have hbig := hweight (Fintype.card Q + 1) (le_refl _)
  have hcard : boolWeight (f^[Fintype.card Q + 1] (fun _ => false)) ≤ Fintype.card Q :=
    Finset.card_le_univ _
  omega

/-- A two-way alternating finite automaton (`2AFA`) reading `⊢ w ⊣` with existential/universal
states, left/stationary/right head moves, and symbol-aware terminal acceptance. Moves attempting
to step left off `⊢` or right off `⊣` are filtered out by `validStep`. -/
structure TwoWayAFA (Q α : Type) where
  -- Initial state entered at cell `0` (`⊢`).
  start : Q
  -- Partition into universal (`true`) and existential (`false`) states.
  isUniv : Q → Bool
  -- Transition relation `q, sym ↦ (q', d)`.
  step : Q → TapeSym α → Q → StepDir → Bool
  -- Terminal accepting-configuration predicate.
  accept : Q → TapeSym α → Bool

namespace TwoWayAFA

variable {Q α : Type}

/-- Boundary-respecting transition relation: ignores `.L` on `.leftEnd` and `.R` on `.rightEnd`. -/
def validStep (M : TwoWayAFA Q α) (q : Q) (s : TapeSym α) (q' : Q) (d : StepDir) : Bool :=
  match s, d with
  | .leftEnd, .L => false
  | .rightEnd, .R => false
  | _, _ => M.step q s q' d

/-- Mirror of a `StepDir` (`L ↔ R`, `S ↦ S`). -/
def mirrorDir : StepDir → StepDir
  | .L => .R
  | .S => .S
  | .R => .L

/-- Mirror of a `TapeSym` (`leftEnd ↔ rightEnd`, `sym a ↦ sym a`). -/
def mirrorSym : TapeSym α → TapeSym α
  | .leftEnd => .rightEnd
  | .sym a => .sym a
  | .rightEnd => .leftEnd

/-- Mirror of a `TwoWayAFA` obtained by swapping `L ↔ R` and `leftEnd ↔ rightEnd`. -/
def mirror (M : TwoWayAFA Q α) : TwoWayAFA Q α where
  start := M.start
  isUniv := M.isUniv
  step q s q' d := M.step q (mirrorSym s) q' (mirrorDir d)
  accept q s := M.accept q (mirrorSym s)

/-- `mirrorDir` is an involution. -/
@[simp] theorem mirrorDir_mirrorDir (d : StepDir) : mirrorDir (mirrorDir d) = d := by
  cases d <;> rfl

/-- `mirrorSym` is an involution. -/
@[simp] theorem mirrorSym_mirrorSym (s : TapeSym α) : mirrorSym (mirrorSym s) = s := by
  cases s <;> rfl

/-- `validStep` commutes with `mirror`. -/
theorem mirror_validStep (M : TwoWayAFA Q α) (q : Q) (s : TapeSym α) (q' : Q) (d : StepDir) :
    M.mirror.validStep q s q' d = M.validStep q (mirrorSym s) q' (mirrorDir d) := by
  cases s <;> cases d <;> rfl

/-- Reversing and mirroring `fullTape w` yields `fullTape w.reverse`. -/
theorem fullTape_reverse_mirror (w : List α) :
    (TwoWayDFA.fullTape w).reverse.map mirrorSym = TwoWayDFA.fullTape w.reverse := by
  simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, mirrorSym, List.map_reverse, Function.comp_def]

/-- Inductive winning predicate `WinWith M T B q pos`: finite accepting alternating computation
tree inside tape `T` where stepping right off `T` into `q'` wins iff `B q' = true` (and stepping
left off `0` is forbidden). -/
inductive WinWith (M : TwoWayAFA Q α) (T : List (TapeSym α)) (B : Q → Bool) :
    Q → ℕ → Prop
  | accept {q : Q} {pos : ℕ} (hpos : pos < T.length)
      (hacc : M.accept q (T[pos]'hpos) = true) :
      WinWith M T B q pos
  | existMove {q q' : Q} {pos : ℕ} {d : StepDir} (hpos : pos < T.length)
      (hE : M.isUniv q = false)
      (hstep : M.validStep q (T[pos]'hpos) q' d = true)
      (hnotL : movePos T.length pos d ≠ .exitLeft)
      (hinside : ∀ pos', movePos T.length pos d = .inside pos' → WinWith M T B q' pos')
      (hexitR : movePos T.length pos d = .exitRight → B q' = true) :
      WinWith M T B q pos
  | univMove {q : Q} {pos : ℕ} (hpos : pos < T.length)
      (hU : M.isUniv q = true)
      (hnonempty : ∃ q' d, M.validStep q (T[pos]'hpos) q' d = true)
      (hnotL : ∀ q' d, M.validStep q (T[pos]'hpos) q' d = true →
        movePos T.length pos d ≠ .exitLeft)
      (hinside : ∀ q' d pos', M.validStep q (T[pos]'hpos) q' d = true →
        movePos T.length pos d = .inside pos' → WinWith M T B q' pos')
      (hexitR : ∀ q' d, M.validStep q (T[pos]'hpos) q' d = true →
        movePos T.length pos d = .exitRight → B q' = true) :
      WinWith M T B q pos

/-- `TwoWayAFA` acceptance predicate on `fullTape w` with empty right-exit oracle `fun _ => false`. -/
def accepts (M : TwoWayAFA Q α) (w : List α) : Prop :=
  M.WinWith (TwoWayDFA.fullTape w) (fun _ => false) M.start 0

/-- Monotonicity of `WinWith` in the right-boundary oracle `B`. -/
theorem winWith_mono (M : TwoWayAFA Q α) (T : List (TapeSym α)) {B₁ B₂ : Q → Bool}
    (hle : BoolLe B₁ B₂) {q : Q} {pos : ℕ} (hw : M.WinWith T B₁ q pos) :
    M.WinWith T B₂ q pos := by
  induction hw with
  | accept hpos hacc => exact WinWith.accept hpos hacc
  | existMove hpos hE hstep hnotL _ hexitR ih =>
      exact WinWith.existMove hpos hE hstep hnotL ih (fun hm => hle _ (hexitR hm))
  | univMove hpos hU hne hnotL _ hexitR ih =>
      exact WinWith.univMove hpos hU hne hnotL ih (fun q' d hst hm => hle _ (hexitR q' d hst hm))

/-- Mirror symmetry of `WinWith` on `fullTape w` with empty boundary oracle `fun _ => false`:
winning from `(q, pos)` in `M` on `fullTape w` is equivalent to winning from
`(q, w.length + 1 - pos)` in `M.mirror` on `fullTape w.reverse`! -/
theorem winWith_mirror_fullTape (M : TwoWayAFA Q α) (w : List α) :
    ∀ (q : Q) (pos : ℕ) (_hpos : pos < (TwoWayDFA.fullTape w).length),
      M.WinWith (TwoWayDFA.fullTape w) (fun _ => false) q pos →
        M.mirror.WinWith (TwoWayDFA.fullTape w.reverse) (fun _ => false) q
          ((TwoWayDFA.fullTape w).length - 1 - pos) := by
  have hlen_eq : (TwoWayDFA.fullTape w.reverse).length = (TwoWayDFA.fullTape w).length := by simp
  have hget_mirror : ∀ (pos : ℕ) (hpos : pos < (TwoWayDFA.fullTape w).length)
      (hpos' : (TwoWayDFA.fullTape w).length - 1 - pos < (TwoWayDFA.fullTape w.reverse).length),
      mirrorSym ((TwoWayDFA.fullTape w.reverse)[(TwoWayDFA.fullTape w).length - 1 - pos]'hpos') =
        (TwoWayDFA.fullTape w)[pos]'hpos := by
    intro pos hpos hpos'
    have h1 := fullTape_reverse_mirror w
    have hidx : (TwoWayDFA.fullTape w).length - 1 - pos <
        ((TwoWayDFA.fullTape w).reverse.map mirrorSym).length := by simp; omega
    have h2 : (TwoWayDFA.fullTape w.reverse)[(TwoWayDFA.fullTape w).length - 1 - pos]'hpos' =
        ((TwoWayDFA.fullTape w).reverse.map mirrorSym)[(TwoWayDFA.fullTape w).length - 1 - pos]'hidx := by
      simp [← h1]
    rw [h2, List.getElem_map, List.getElem_reverse, mirrorSym_mirrorSym]
    congr 1; omega
  have hmove_mirror : ∀ (pos : ℕ) (_hpos : pos < (TwoWayDFA.fullTape w).length) (d : StepDir),
      (movePos (TwoWayDFA.fullTape w).length pos d ≠ .exitLeft) →
      (movePos (TwoWayDFA.fullTape w).length pos d ≠ .exitRight) →
      ∃ pos₁, movePos (TwoWayDFA.fullTape w).length pos d = .inside pos₁ ∧
        movePos (TwoWayDFA.fullTape w.reverse).length
          ((TwoWayDFA.fullTape w).length - 1 - pos) (mirrorDir d) =
            .inside ((TwoWayDFA.fullTape w).length - 1 - pos₁) := by
    intro pos hpos d hnl hnr
    cases d with
    | L =>
        have hne0 : pos ≠ 0 := by intro h0; apply hnl; simp [movePos, h0]
        refine ⟨pos - 1, by simp only [movePos, hne0, ↓reduceIte], ?_⟩
        have hlt' : (TwoWayDFA.fullTape w).length - 1 - pos + 1 <
            (TwoWayDFA.fullTape w.reverse).length := by rw [hlen_eq]; omega
        have heq : (TwoWayDFA.fullTape w).length - 1 - pos + 1 =
            (TwoWayDFA.fullTape w).length - 1 - (pos - 1) := by omega
        simp only [mirrorDir, movePos, hlt', ↓reduceIte]
        rw [heq]
    | S => exact ⟨pos, rfl, rfl⟩
    | R =>
        have hlt : pos + 1 < (TwoWayDFA.fullTape w).length := by
          by_contra hnot; apply hnr; simp only [movePos, hnot, ↓reduceIte]
        refine ⟨pos + 1, by simp only [movePos, hlt, ↓reduceIte], ?_⟩
        have hne0 : (TwoWayDFA.fullTape w).length - 1 - pos ≠ 0 := by omega
        have heq : (TwoWayDFA.fullTape w).length - 1 - pos - 1 =
            (TwoWayDFA.fullTape w).length - 1 - (pos + 1) := by omega
        simp only [mirrorDir, movePos, hne0, ↓reduceIte]
        rw [heq]
  intro q pos _ hw
  induction hw with
  | @accept q pos hpos hacc =>
      have hpos' : (TwoWayDFA.fullTape w).length - 1 - pos < (TwoWayDFA.fullTape w.reverse).length := by
        rw [hlen_eq]; omega
      refine WinWith.accept hpos' ?_
      change M.accept q (mirrorSym _) = true
      rw [hget_mirror pos hpos hpos']; exact hacc
  | @existMove q q' pos d hpos hE hst hnotL _ hexitR ih =>
      have hpos' : (TwoWayDFA.fullTape w).length - 1 - pos < (TwoWayDFA.fullTape w.reverse).length := by
        rw [hlen_eq]; omega
      have hst' : M.mirror.validStep q
          ((TwoWayDFA.fullTape w.reverse)[(TwoWayDFA.fullTape w).length - 1 - pos]'hpos')
          q' (mirrorDir d) = true := by
        rw [mirror_validStep, hget_mirror pos hpos hpos', mirrorDir_mirrorDir]; exact hst
      have hnr : movePos (TwoWayDFA.fullTape w).length pos d ≠ .exitRight := by
        intro h; exact Bool.false_ne_true (hexitR h)
      obtain ⟨pos₁, hm1, hm2⟩ := hmove_mirror pos hpos d hnotL hnr
      refine WinWith.existMove hpos' hE hst' (by rw [hm2]; simp) ?_ (by rw [hm2]; simp)
      intro pos' hmp
      rw [hm2] at hmp
      simp only [MoveResult.inside.injEq] at hmp
      rw [← hmp]
      exact ih pos₁ hm1 (movePos_inside_lt hpos hm1)
  | @univMove q pos hpos hU hne hnotL _ hexitR ih =>
      have hpos' : (TwoWayDFA.fullTape w).length - 1 - pos < (TwoWayDFA.fullTape w.reverse).length := by
        rw [hlen_eq]; omega
      have hne' : ∃ q₀ d₀, M.mirror.validStep q
          ((TwoWayDFA.fullTape w.reverse)[(TwoWayDFA.fullTape w).length - 1 - pos]'hpos')
          q₀ d₀ = true := by
        obtain ⟨q₀, d₀, hst₀⟩ := hne
        exact ⟨q₀, mirrorDir d₀, by rw [mirror_validStep, hget_mirror pos hpos hpos', mirrorDir_mirrorDir]; exact hst₀⟩
      have hback : ∀ q' d,
          M.mirror.validStep q
            ((TwoWayDFA.fullTape w.reverse)[(TwoWayDFA.fullTape w).length - 1 - pos]'hpos') q' d = true →
          ∃ pos₁, movePos (TwoWayDFA.fullTape w).length pos (mirrorDir d) = .inside pos₁ ∧
            movePos (TwoWayDFA.fullTape w.reverse).length
              ((TwoWayDFA.fullTape w).length - 1 - pos) d =
                .inside ((TwoWayDFA.fullTape w).length - 1 - pos₁) ∧
            M.validStep q ((TwoWayDFA.fullTape w)[pos]'hpos) q' (mirrorDir d) = true := by
        intro q' d hst'
        have hst : M.validStep q ((TwoWayDFA.fullTape w)[pos]'hpos) q' (mirrorDir d) = true := by
          rw [mirror_validStep, hget_mirror pos hpos hpos'] at hst'; exact hst'
        have hnr : movePos (TwoWayDFA.fullTape w).length pos (mirrorDir d) ≠ .exitRight := by
          intro h; exact Bool.false_ne_true (hexitR q' (mirrorDir d) hst h)
        obtain ⟨pos₁, hm1, hm2⟩ := hmove_mirror pos hpos (mirrorDir d) (hnotL q' (mirrorDir d) hst) hnr
        rw [mirrorDir_mirrorDir] at hm2
        exact ⟨pos₁, hm1, hm2, hst⟩
      refine WinWith.univMove hpos' hU hne'
        (fun q' d hst' => by obtain ⟨_, _, hm2, _⟩ := hback q' d hst'; rw [hm2]; simp)
        (fun q' d pos' hst' hmp => by
          obtain ⟨pos₁, hm1, hm2, hst⟩ := hback q' d hst'
          rw [hm2] at hmp; simp only [MoveResult.inside.injEq] at hmp; rw [← hmp]
          exact ih q' (mirrorDir d) pos₁ hst hm1 (movePos_inside_lt hpos hm1))
        (fun q' d hst' hmp => by obtain ⟨_, _, hm2, _⟩ := hback q' d hst'; rw [hm2] at hmp; cases hmp)

/-- Exact mirror-acceptance equivalence: `M` accepts `u.reverse` iff `M.mirror` wins at the
rightmost cell of `fullTape u` starting in `M.start`. -/
theorem mirror_accepts_iff (M : TwoWayAFA Q α) (u : List α) :
    M.mirror.WinWith (TwoWayDFA.fullTape u) (fun _ => false) M.start
      ((TwoWayDFA.fullTape u).length - 1) ↔ M.accepts u.reverse := by
  constructor
  · intro hw
    have h1 := winWith_mirror_fullTape M.mirror u M.start ((TwoWayDFA.fullTape u).length - 1)
      (by simp) hw
    have hm : M.mirror.mirror = M := by
      cases M
      simp only [mirror]
      congr <;> funext <;> simp [mirrorSym_mirrorSym, mirrorDir_mirrorDir]
    have hsub : (TwoWayDFA.fullTape u).length - 1 - ((TwoWayDFA.fullTape u).length - 1) = 0 := by
      omega
    rw [hm, hsub] at h1
    exact h1
  · intro hw
    have h1 := winWith_mirror_fullTape M u.reverse M.start 0 (by simp) hw
    have hlen : (TwoWayDFA.fullTape u.reverse).length - 1 - 0 = (TwoWayDFA.fullTape u).length - 1 := by
      simp
    rw [List.reverse_reverse, hlen] at h1
    exact h1

/-- Exact-state-count embedding of `OneWayAFA Q α` into `TwoWayAFA Q α`. -/
def ofOneWayAFA [DecidableEq Q] (M : OneWayAFA Q α) : TwoWayAFA Q α where
  start := M.start
  isUniv := M.isUniv
  step q s q' d := match s with
    | .leftEnd => decide (q' = q ∧ d = .R)
    | .sym a => decide (M.step q a q' = true ∧ d = .R)
    | .rightEnd => false
  accept q s := match s with
    | .rightEnd => M.accept q
    | _ => false

/-- `ofOneWayAFA M` winning from `(q, u.length + 1)` on `fullTape (u ++ v)` matches
`M.winsFrom q v`. -/
theorem ofOneWayAFA_win_iff [DecidableEq Q] (M : OneWayAFA Q α) (w : List α) :
    ∀ (u v : List α) (q : Q), w = u ++ v →
      ((ofOneWayAFA M).WinWith (TwoWayDFA.fullTape w) (fun _ => false) q (u.length + 1) ↔
        M.winsFrom q v) := by
  intro u v
  induction v generalizing u with
  | nil =>
      intro q hw
      simp only [List.append_nil] at hw
      have hpos : u.length + 1 < (TwoWayDFA.fullTape w).length := by simp [hw]
      have hget : (TwoWayDFA.fullTape w)[u.length + 1]'hpos = .rightEnd := by
        subst hw
        simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
        rw [List.getElem_append_right (by simp)]
        simp
      constructor
      · intro hwin
        cases hwin with
        | accept _ hacc => rw [hget] at hacc; exact hacc
        | existMove _ _ hst _ _ _ =>
            rw [hget] at hst; cases ‹StepDir› <;> simp [validStep, ofOneWayAFA] at hst
        | univMove _ _ hne _ _ _ =>
            obtain ⟨_, d, hst⟩ := hne
            rw [hget] at hst; cases d <;> simp [validStep, ofOneWayAFA] at hst
      · intro hacc
        exact WinWith.accept hpos (by rw [hget]; exact hacc)
  | cons a v ih =>
      intro q hw
      have hpos : u.length + 1 < (TwoWayDFA.fullTape w).length := by
        simp only [TwoWayDFA.fullTape_length, hw, List.length_append, List.length_cons]; omega
      have hget : (TwoWayDFA.fullTape w)[u.length + 1]'hpos = .sym a := by
        subst hw
        simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
        rw [List.getElem_append_left (by simp)]
        simp
      have hlt : u.length + 1 + 1 < (TwoWayDFA.fullTape w).length := by
        simp only [TwoWayDFA.fullTape_length, hw, List.length_append, List.length_cons]; omega
      have hnext : (u ++ [a]).length + 1 = u.length + 1 + 1 := by simp
      have hmoveR : movePos (TwoWayDFA.fullTape w).length (u.length + 1) .R =
          .inside ((u ++ [a]).length + 1) := by
        simp only [movePos, hlt, ↓reduceIte, hnext]
      constructor
      · intro hwin
        cases hwin with
        | accept _ hacc => rw [hget] at hacc; simp [ofOneWayAFA] at hacc
        | existMove _ hE hst _ hinside _ =>
            rw [hget] at hst
            simp only [validStep, ofOneWayAFA, decide_eq_true_eq] at hst hE
            obtain ⟨hMs, rfl⟩ := hst
            unfold OneWayAFA.winsFrom
            simp only [hE, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, hMs, (ih (u ++ [a]) _ (by simp [hw])).mp (hinside _ hmoveR)⟩
        | univMove _ hU hne _ hinside _ =>
            simp only [ofOneWayAFA] at hU
            unfold OneWayAFA.winsFrom
            simp only [hU, ↓reduceIte]
            constructor
            · obtain ⟨q', _, hst⟩ := hne
              rw [hget] at hst; simp only [validStep, ofOneWayAFA, decide_eq_true_eq] at hst
              exact ⟨q', hst.1⟩
            · intro q' hMs
              have hsub := hinside q' .R _ (by rw [hget]; simp [validStep, ofOneWayAFA, hMs]) hmoveR
              exact (ih (u ++ [a]) q' (by simp [hw])).mp hsub
      · intro hwin
        unfold OneWayAFA.winsFrom at hwin
        by_cases hU : M.isUniv q = true
        · simp only [hU, ↓reduceIte] at hwin
          obtain ⟨⟨q₀, hq₀⟩, hall⟩ := hwin
          refine WinWith.univMove hpos hU
            ⟨q₀, .R, by rw [hget]; simp [validStep, ofOneWayAFA, hq₀]⟩ ?_ ?_ ?_
          · intro q' d hst
            rw [hget] at hst; simp only [validStep, ofOneWayAFA, decide_eq_true_eq] at hst
            rw [hst.2, hmoveR]; simp
          · intro q' d pos' hst hmp
            rw [hget] at hst; simp only [validStep, ofOneWayAFA, decide_eq_true_eq] at hst
            obtain ⟨hMs, rfl⟩ := hst
            rw [hmoveR] at hmp; simp only [MoveResult.inside.injEq] at hmp; rw [← hmp]
            exact (ih (u ++ [a]) q' (by simp [hw])).mpr (hall q' hMs)
          · intro q' d hst hmp
            rw [hget] at hst; simp only [validStep, ofOneWayAFA, decide_eq_true_eq] at hst
            rw [hst.2, hmoveR] at hmp; cases hmp
        · have hE : M.isUniv q = false := Bool.eq_false_iff.mpr hU
          simp only [hE, Bool.false_eq_true, ↓reduceIte] at hwin
          obtain ⟨q', hMs, hsub⟩ := hwin
          refine WinWith.existMove hpos hE (q' := q') (d := .R)
            (by rw [hget]; simp [validStep, ofOneWayAFA, hMs])
            (by rw [hmoveR]; simp) ?_ (by rw [hmoveR]; simp)
          intro pos' hmp
          rw [hmoveR] at hmp; simp only [MoveResult.inside.injEq] at hmp; rw [← hmp]
          exact (ih (u ++ [a]) q' (by simp [hw])).mpr hsub

/-- `ofOneWayAFA M` accepts the exact same language as `M` using the exact same state type `Q`. -/
theorem ofOneWayAFA_accepts [DecidableEq Q] (M : OneWayAFA Q α) (w : List α) :
    (ofOneWayAFA M).accepts w ↔ M.accepts w := by
  have h0 : 0 < (TwoWayDFA.fullTape w).length := by simp
  have hget0 : (TwoWayDFA.fullTape w)[0]'h0 = .leftEnd := by
    simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
  have hlt1 : 1 < (TwoWayDFA.fullTape w).length := by simp
  have hmove1 : movePos (TwoWayDFA.fullTape w).length 0 .R = .inside 1 := by
    simp only [movePos, hlt1, ↓reduceIte]
  have hstep_iff :
      (ofOneWayAFA M).WinWith (TwoWayDFA.fullTape w) (fun _ => false) M.start 0 ↔
        (ofOneWayAFA M).WinWith (TwoWayDFA.fullTape w) (fun _ => false) M.start 1 := by
    constructor
    · intro hw
      cases hw with
      | accept _ hacc => rw [hget0] at hacc; simp [ofOneWayAFA] at hacc
      | existMove _ _ hst _ hinside _ =>
          rw [hget0] at hst
          cases ‹StepDir› with
          | L => simp [validStep] at hst
          | S => simp [validStep, ofOneWayAFA] at hst
          | R =>
              simp only [validStep, ofOneWayAFA, decide_eq_true_eq] at hst
              obtain ⟨rfl, _⟩ := hst
              exact hinside 1 hmove1
      | univMove _ _ _ _ hinside _ =>
          exact hinside M.start .R 1 (by rw [hget0]; simp [validStep, ofOneWayAFA]) hmove1
    · intro hw1
      by_cases hU : M.isUniv M.start = true
      · refine WinWith.univMove h0 hU
          ⟨M.start, .R, by rw [hget0]; simp [validStep, ofOneWayAFA]⟩ ?_ ?_ ?_
        · intro q' d hst
          rw [hget0] at hst
          cases d with
          | L => simp [validStep] at hst
          | S => simp [validStep, ofOneWayAFA] at hst
          | R => rw [hmove1]; simp
        · intro q' d pos' hst hmp
          rw [hget0] at hst
          cases d with
          | L => simp [validStep] at hst
          | S => simp [validStep, ofOneWayAFA] at hst
          | R =>
              simp only [validStep, ofOneWayAFA, decide_eq_true_eq] at hst
              obtain ⟨rfl, _⟩ := hst
              rw [hmove1] at hmp; simp only [MoveResult.inside.injEq] at hmp; rw [← hmp]; exact hw1
        · intro q' d hst hmp
          rw [hget0] at hst
          cases d with
          | L => simp [validStep] at hst
          | S => simp [validStep, ofOneWayAFA] at hst
          | R => rw [hmove1] at hmp; cases hmp
      · refine WinWith.existMove h0 (Bool.eq_false_iff.mpr hU) (q' := M.start) (d := .R)
          (by rw [hget0]; simp [validStep, ofOneWayAFA])
          (by rw [hmove1]; simp) ?_ (by rw [hmove1]; simp)
        intro pos' hmp
        rw [hmove1] at hmp; simp only [MoveResult.inside.injEq] at hmp; rw [← hmp]; exact hw1
  change (ofOneWayAFA M).WinWith (TwoWayDFA.fullTape w) (fun _ => false) M.start 0 ↔
    M.winsFrom M.start w
  rw [hstep_iff]
  exact ofOneWayAFA_win_iff M w [] w M.start rfl

/-- Exact-state-count embedding of `TwoWayNFA Q α` into `TwoWayAFA Q α` (all states existential). -/
def ofTwoWayNFA (M : TwoWayNFA Q α) : TwoWayAFA Q α where
  start := M.start
  isUniv _ := false
  step := M.step
  accept := M.accept

/-- `ofTwoWayNFA M` accepts the exact same language as `M`. -/
theorem ofTwoWayNFA_accepts (M : TwoWayNFA Q α) (w : List α) :
    (ofTwoWayNFA M).accepts w ↔ M.accepts w := by
  let T := TwoWayDFA.fullTape w
  have hvalid_inside : ∀ (q q' : Q) (pos pos' : ℕ) (hpos : pos < T.length) (d : StepDir),
      movePos T.length pos d = .inside pos' →
        (ofTwoWayNFA M).validStep q (T[pos]'hpos) q' d = M.step q (T[pos]'hpos) q' d := by
    intro q q' pos pos' hpos d hm
    cases hs : T[pos]'hpos <;> cases d <;> simp [validStep, ofTwoWayNFA]
    · have hp0 : pos = 0 := by
        by_contra hne
        cases pos with
        | zero => exact hne rfl
        | succ p =>
            by_cases hlt : p + 1 < (TwoWayDFA.prefixTape w).length
            · have h1 : T[p + 1]'hpos = (TwoWayDFA.prefixTape w)[p + 1]'hlt :=
                List.getElem_append_left hlt
              rw [h1] at hs; simp [TwoWayDFA.prefixTape] at hs
            · have h1 : T[p + 1]'hpos = .rightEnd := by
                have heq : p + 1 = (TwoWayDFA.prefixTape w).length := by
                  simp only [T, TwoWayDFA.fullTape_length, TwoWayDFA.prefixTape_length] at hpos hlt ⊢
                  omega
                simp only [T, TwoWayDFA.fullTape, heq]
                rw [List.getElem_append_right (le_refl _)]; simp
              rw [h1] at hs; cases hs
      simp [movePos, hp0] at hm
    · have hpend : pos + 1 = T.length := by
        by_contra hne
        have hlt : pos < (TwoWayDFA.prefixTape w).length := by
          simp only [T, TwoWayDFA.fullTape_length, TwoWayDFA.prefixTape_length] at hpos hne ⊢; omega
        have h1 : T[pos]'hpos = (TwoWayDFA.prefixTape w)[pos]'hlt := List.getElem_append_left hlt
        rw [h1] at hs
        cases pos <;> simp [TwoWayDFA.prefixTape] at hs
      have hnot : ¬ pos + 1 < T.length := by omega
      simp [movePos, hnot] at hm
  have hiff : ∀ q pos,
      (ofTwoWayNFA M).WinWith T (fun _ => false) q pos ↔
        ∃ (q' : Q) (pos' : ℕ) (h : pos' < T.length), M.Reaches T (q, pos) (q', pos') ∧
          M.accept q' (T[pos']'h) = true := by
    intro q pos
    constructor
    · intro hw
      induction hw with
      | accept hpos hacc => exact ⟨_, _, hpos, Relation.ReflTransGen.refl, hacc⟩
      | @existMove q q' pos d hpos _ hst hnotL _ hexitR ih =>
          cases hm : movePos T.length pos d with
          | exitLeft => exact False.elim (hnotL hm)
          | exitRight => exact False.elim (Bool.false_ne_true (hexitR hm))
          | inside pos' =>
              obtain ⟨qf, pf, hpf, hreach, hacc⟩ := ih pos' hm
              rw [hvalid_inside q q' pos pos' hpos d hm] at hst
              exact ⟨qf, pf, hpf, Relation.ReflTransGen.head ⟨hpos, d, hst, hm⟩ hreach, hacc⟩
      | univMove _ hU _ _ _ _ => simp [ofTwoWayNFA] at hU
    · rintro ⟨qf, pf, hpf, hreach, hacc⟩
      have hgen : ∀ c₁ c₂, M.Reaches T c₁ c₂ →
          (∃ h : c₂.2 < T.length, M.accept c₂.1 (T[c₂.2]'h) = true) →
          (ofTwoWayNFA M).WinWith T (fun _ => false) c₁.1 c₁.2 := by
        intro c₁ c₂ hr
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => rintro ⟨h, ha⟩; exact WinWith.accept h ha
        | @head a b hst _ ih =>
            intro hfin
            obtain ⟨hpa, d, hstep, hm⟩ := hst
            refine WinWith.existMove hpa rfl
              (by rw [hvalid_inside a.1 b.1 a.2 b.2 hpa d hm]; exact hstep)
              (by rw [hm]; simp)
              (fun pos' hmp => by
                rw [hm] at hmp; simp only [MoveResult.inside.injEq] at hmp; rw [← hmp]; exact ih hfin)
              (by rw [hm]; simp)
      exact hgen (q, pos) (qf, pf) hreach ⟨hpf, hacc⟩
  exact hiff M.start 0

/-! ### Unified Kleene Response-Function Engine (`2^{(n+1)·2^n}` general & `2^{n·2^n}` unary) -/

/-- Right-edge response function `exitResp : (Q → Bool) → (Q → Bool)` of cardinality `2^{n · 2^n}`. -/
abbrev ExitResp2AFA (Q : Type) := (Q → Bool) → (Q → Bool)

/-- Full prefix response function `(exitResp, startResp)` of cardinality `2^{(n + 1) · 2^n}`. -/
abbrev Resp2AFA (Q : Type) := (Q → Bool) → (Q → Bool) × Bool

/-- Exact state count of `ExitResp2AFA Q`: `2^{|Q| · 2^{|Q|}}`. -/
theorem exitResp2AFA_card (Q : Type) [Fintype Q] [DecidableEq Q] :
    Fintype.card (ExitResp2AFA Q) = 2 ^ (Fintype.card Q * 2 ^ Fintype.card Q) := by
  simp only [ExitResp2AFA, Fintype.card_fun, Fintype.card_bool]
  rw [← pow_mul]

/-- Exact state count of `Resp2AFA Q`: `2^{(|Q| + 1) · 2^{|Q|}}`. -/
theorem resp2AFA_card (Q : Type) [Fintype Q] [DecidableEq Q] :
    Fintype.card (Resp2AFA Q) = 2 ^ ((Fintype.card Q + 1) * 2 ^ Fintype.card Q) := by
  simp only [Resp2AFA, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
  rw [← pow_succ, ← pow_mul]

/-- Exact semantic right-edge response of a nonempty tape `T`. -/
noncomputable def exitResp (M : TwoWayAFA Q α) (T : List (TapeSym α)) : ExitResp2AFA Q :=
  fun B q => by classical exact decide (M.WinWith T B q (T.length - 1))

/-- Exact semantic prefix response `(exitResp, startResp)` of a nonempty tape `T`. -/
noncomputable def prefixResp (M : TwoWayAFA Q α) (T : List (TapeSym α)) : Resp2AFA Q :=
  fun B => by
    classical
    exact (M.exitResp T B, decide (M.WinWith T B M.start 0))

/-- Monotone step operator on the rightmost cell holding symbol `s` given previous right-edge
response `ρ : ExitResp2AFA Q` and right-boundary oracle `B : Q → Bool`. -/
def cellOp2AFA [Fintype Q] (M : TwoWayAFA Q α) (ρ : ExitResp2AFA Q)
    (s : TapeSym α) (B W : Q → Bool) : Q → Bool := fun q =>
  let evalMove (q' : Q) : StepDir → Bool
    | .L => ρ W q'
    | .S => W q'
    | .R => B q'
  if M.accept q s = true then true
  else if M.isUniv q = true then
    decide ((∃ q' d, M.validStep q s q' d = true) ∧
      ∀ q' d, M.validStep q s q' d = true → evalMove q' d = true)
  else
    decide (∃ q' d, M.validStep q s q' d = true ∧ evalMove q' d = true)

/-- Monotonicity of `cellOp2AFA` whenever `ρ` is monotone. -/
theorem cellOp2AFA_mono [Fintype Q] (M : TwoWayAFA Q α) {ρ : ExitResp2AFA Q}
    (hmono : ∀ U V, BoolLe U V → BoolLe (ρ U) (ρ V)) (s : TapeSym α) (B : Q → Bool) :
    ∀ U V, BoolLe U V → BoolLe (M.cellOp2AFA ρ s B U) (M.cellOp2AFA ρ s B V) := by
  intro U V hle q hq
  dsimp only [cellOp2AFA] at hq ⊢
  cases ha : M.accept q s with
  | true => simp
  | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hq ⊢
      cases hu : M.isUniv q with
      | true =>
          simp only [hu, ↓reduceIte, decide_eq_true_eq] at hq ⊢
          refine ⟨hq.1, fun q' d hst => ?_⟩
          have h1 := hq.2 q' d hst
          cases d with
          | L => exact hmono U V hle q' h1
          | S => exact hle q' h1
          | R => exact h1
      | false =>
          simp only [hu, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hq ⊢
          obtain ⟨q', d, hst, hm⟩ := hq
          refine ⟨q', d, hst, ?_⟩
          cases d with
          | L => exact hmono U V hle q' hm
          | S => exact hle q' hm
          | R => exact hm

/-- Finite update of an `ExitResp2AFA` upon appending symbol `s`. -/
def advanceExitResp [Fintype Q] (M : TwoWayAFA Q α) (ρ : ExitResp2AFA Q) (s : TapeSym α) :
    ExitResp2AFA Q := fun B =>
  kleeneLFP (M.cellOp2AFA ρ s B)

/-- Finite update of a `Resp2AFA` upon appending symbol `s`. -/
def advanceResp2AFA [Fintype Q] (M : TwoWayAFA Q α) (ρ : Resp2AFA Q) (s : TapeSym α) :
    Resp2AFA Q := fun B =>
  let Wstar := M.advanceExitResp (fun W => (ρ W).1) s B
  (Wstar, (ρ Wstar).2)

/-- Gluing lemma for `WinWith`: if `M.WinWith T W q pos` and every `q'` with `W q' = true` wins
at cell `T.length` in `T ++ [s]`, then `(q, pos)` wins in `T ++ [s]`. -/
theorem winWith_glue (M : TwoWayAFA Q α) {T : List (TapeSym α)} (s : TapeSym α)
    {B W : Q → Bool} (hglue : ∀ q', W q' = true → M.WinWith (T ++ [s]) B q' T.length)
    {q : Q} {pos : ℕ} (hw : M.WinWith T W q pos) :
    M.WinWith (T ++ [s]) B q pos := by
  have hlift : ∀ {pos : ℕ} (hpos : pos < T.length) (d : StepDir),
      (movePos T.length pos d ≠ .exitLeft → movePos (T ++ [s]).length pos d ≠ .exitLeft) ∧
      (∀ pos', movePos (T ++ [s]).length pos d = .inside pos' →
        movePos T.length pos d = .inside pos' ∨
          (movePos T.length pos d = .exitRight ∧ pos' = T.length)) ∧
      (movePos (T ++ [s]).length pos d ≠ .exitRight) := by
    intro pos hpos d
    cases d with
    | L =>
        refine ⟨fun h => by simpa [movePos] using h, fun pos' hm => Or.inl (by simpa [movePos] using hm), ?_⟩
        by_cases h0 : pos = 0 <;> simp [movePos, h0]
    | S => exact ⟨by simp [movePos], fun pos' hm => Or.inl hm, by simp [movePos]⟩
    | R =>
        have hlt' : pos + 1 < (T ++ [s]).length := by simp; omega
        refine ⟨fun _ => by simp only [movePos, hlt', ↓reduceIte]; simp, fun pos' hm => ?_,
          by simp only [movePos, hlt', ↓reduceIte]; simp⟩
        simp only [movePos, hlt', ↓reduceIte, MoveResult.inside.injEq] at hm
        by_cases h1 : pos + 1 < T.length
        · exact Or.inl (by simp only [movePos, h1, ↓reduceIte]; rw [hm])
        · exact Or.inr ⟨by simp only [movePos, h1, ↓reduceIte], by omega⟩
  induction hw with
  | @accept q pos hpos hacc =>
      have hpos' : pos < (T ++ [s]).length := by simp; omega
      exact WinWith.accept hpos' (by rw [List.getElem_append_left hpos]; exact hacc)
  | @existMove q q' pos d hpos hE hst hnotL _ hexitR ih =>
      have hpos' : pos < (T ++ [s]).length := by simp; omega
      obtain ⟨hnl, hins, hnr⟩ := hlift hpos d
      refine WinWith.existMove hpos' hE (by rw [List.getElem_append_left hpos]; exact hst)
        (hnl hnotL) (fun pos' hm => ?_) (fun hm => False.elim (hnr hm))
      rcases hins pos' hm with h1 | ⟨h1, rfl⟩
      · exact ih pos' h1
      · exact hglue q' (hexitR h1)
  | @univMove q pos hpos hU hne hnotL _ hexitR ih =>
      have hpos' : pos < (T ++ [s]).length := by simp; omega
      refine WinWith.univMove hpos' hU (by rwa [List.getElem_append_left hpos])
        (fun q' d hst => (hlift hpos d).1 (hnotL q' d (by rwa [List.getElem_append_left hpos] at hst)))
        (fun q' d pos' hst hm => by
          rw [List.getElem_append_left hpos] at hst
          rcases (hlift hpos d).2.1 pos' hm with h1 | ⟨h1, rfl⟩
          · exact ih q' d pos' hst h1
          · exact hglue q' (hexitR q' d hst h1))
        (fun q' d _ hm => False.elim ((hlift hpos d).2.2 hm))

/-- Unified inductive compositionality for BOTH `exitResp` AND `prefixResp` on `T ++ [s]`. -/
theorem prefixResp_append_singleton [Fintype Q] (M : TwoWayAFA Q α)
    {T : List (TapeSym α)} (hT : 0 < T.length) (s : TapeSym α) :
    M.prefixResp (T ++ [s]) = M.advanceResp2AFA (M.prefixResp T) s := by
  classical
  funext B
  set op := M.cellOp2AFA (M.exitResp T) s B
  have hmono_exit : ∀ U V, BoolLe U V → BoolLe (M.exitResp T U) (M.exitResp T V) := by
    intro U V hle q hq
    simp only [exitResp, decide_eq_true_eq] at hq ⊢
    exact M.winWith_mono T hle hq
  have hmono_op := M.cellOp2AFA_mono hmono_exit s B
  set Wstar := kleeneLFP op
  have hfix : op Wstar = Wstar := kleeneLFP_fixed hmono_op
  have hlt_end : T.length < (T ++ [s]).length := by simp
  have hget_end : (T ++ [s])[T.length]'hlt_end = s := by simp
  have hne_len : T.length ≠ 0 := by omega
  have hnot_R : ¬ T.length + 1 < (T ++ [s]).length := by simp
  have hsound : ∀ k q, (op^[k] (fun _ => false)) q = true → M.WinWith (T ++ [s]) B q T.length := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
        intro q hq
        rw [Function.iterate_succ_apply' op] at hq
        dsimp only [op, cellOp2AFA] at hq
        cases ha : M.accept q s with
        | true => exact WinWith.accept hlt_end (by rw [hget_end]; exact ha)
        | false =>
            simp only [ha, Bool.false_eq_true, ↓reduceIte] at hq
            cases hu : M.isUniv q with
            | true =>
                simp only [hu, ↓reduceIte, decide_eq_true_eq] at hq
                refine WinWith.univMove hlt_end hu (by rw [hget_end]; exact hq.1)
                  (fun q' d _ => by
                    cases d with
                    | L => simp [movePos, hne_len]
                    | S => simp [movePos]
                    | R => simp only [movePos, hnot_R, ↓reduceIte]; simp)
                  (fun q' d pos' hst hm => by
                    rw [hget_end] at hst
                    have h1 := hq.2 q' d hst
                    cases d with
                    | L =>
                        simp only [movePos, hne_len, ↓reduceIte, MoveResult.inside.injEq] at hm
                        rw [← hm]
                        simp only [exitResp, decide_eq_true_eq] at h1
                        exact M.winWith_glue s ih h1
                    | S =>
                        simp only [movePos, MoveResult.inside.injEq] at hm
                        rw [← hm]; exact ih q' h1
                    | R => simp only [movePos, hnot_R, ↓reduceIte] at hm; cases hm)
                  (fun q' d hst hm => by
                    rw [hget_end] at hst
                    have h1 := hq.2 q' d hst
                    cases d with
                    | L => simp [movePos, hne_len] at hm
                    | S => simp [movePos] at hm
                    | R => exact h1)
            | false =>
                simp only [hu, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hq
                obtain ⟨q', d, hst, hm⟩ := hq
                refine WinWith.existMove hlt_end hu (q' := q') (d := d)
                  (by rw [hget_end]; exact hst)
                  (by
                    cases d with
                    | L => simp [movePos, hne_len]
                    | S => simp [movePos]
                    | R => simp only [movePos, hnot_R, ↓reduceIte]; simp)
                  (fun pos' hmp => by
                    cases d with
                    | L =>
                        simp only [movePos, hne_len, ↓reduceIte, MoveResult.inside.injEq] at hmp
                        rw [← hmp]
                        simp only [exitResp, decide_eq_true_eq] at hm
                        exact M.winWith_glue s ih hm
                    | S =>
                        simp only [movePos, MoveResult.inside.injEq] at hmp
                        rw [← hmp]; exact ih q' hm
                    | R => simp only [movePos, hnot_R, ↓reduceIte] at hmp; cases hmp)
                  (fun hmp => by
                    cases d with
                    | L => simp [movePos, hne_len] at hmp
                    | S => simp [movePos] at hmp
                    | R => exact hm)
  have hcomp : ∀ q pos, M.WinWith (T ++ [s]) B q pos →
      if pos < T.length then M.WinWith T Wstar q pos else Wstar q = true := by
    intro q pos hw
    induction hw with
    | @accept q pos hpos hacc =>
        split_ifs with hlt
        · exact WinWith.accept hlt (by rwa [List.getElem_append_left hlt] at hacc)
        · have hpeq : pos = T.length := by
            simp only [List.length_append, List.length_singleton] at hpos; omega
          subst hpeq
          rw [hget_end] at hacc
          rw [← hfix]; simp [op, cellOp2AFA, hacc]
    | @existMove q q' pos d hpos hE hst hnotL _ hexitR ih =>
        split_ifs with hlt
        · rw [List.getElem_append_left hlt] at hst
          have hnl' : movePos T.length pos d ≠ .exitLeft := by
            cases d with
            | L => simpa [movePos] using hnotL
            | S => simp [movePos]
            | R => by_cases h1 : pos + 1 < T.length <;> simp [movePos, h1]
          refine WinWith.existMove hlt hE hst hnl' (fun pos' hm => ?_) (fun hm => ?_)
          · have hm' : movePos (T ++ [s]).length pos d = .inside pos' := by
              cases d with
              | L => simpa [movePos] using hm
              | S => simpa [movePos] using hm
              | R =>
                  have hlt1 : pos + 1 < (T ++ [s]).length := by simp; omega
                  by_cases h1 : pos + 1 < T.length
                  · simp only [movePos, h1, ↓reduceIte, MoveResult.inside.injEq] at hm
                    simp only [movePos, hlt1, ↓reduceIte]
                    rw [hm]
                  · simp only [movePos, h1, ↓reduceIte] at hm; cases hm
            have hlt' : pos' < T.length := movePos_inside_lt hlt hm
            simpa [hlt'] using ih pos' hm'
          · cases d with
            | L => by_cases h0 : pos = 0 <;> simp [movePos, h0] at hm
            | S => simp [movePos] at hm
            | R =>
                have hlt1 : pos + 1 < (T ++ [s]).length := by simp; omega
                have hnot1 : ¬ pos + 1 < T.length := by
                  by_contra h1; simp [movePos, h1] at hm
                have heq : pos + 1 = T.length := by omega
                have hih := ih T.length (by simp only [movePos, hlt1, ↓reduceIte]; rw [heq])
                have hnl : ¬ T.length < T.length := Nat.lt_irrefl _
                simpa [hnl] using hih
        · have hpeq : pos = T.length := by
            simp only [List.length_append, List.length_singleton] at hpos; omega
          subst hpeq
          rw [hget_end] at hst
          rw [← hfix]; dsimp only [op, cellOp2AFA]
          cases ha : M.accept q s with
          | true => simp
          | false =>
              simp only [hE, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
              refine ⟨q', d, hst, ?_⟩
              cases d with
              | L =>
                  have hih := ih (T.length - 1) (by simp only [movePos, hne_len, ↓reduceIte])
                  have hlt' : T.length - 1 < T.length := by omega
                  simp only [hlt', ↓reduceIte] at hih
                  simp [exitResp, hih]
              | S =>
                  have hih := ih T.length rfl
                  have hnl : ¬ T.length < T.length := Nat.lt_irrefl _
                  simpa [hnl] using hih
              | R => exact hexitR (by simp only [movePos, hnot_R, ↓reduceIte])
    | @univMove q pos hpos hU hne hnotL _ hexitR ih =>
        split_ifs with hlt
        · rw [List.getElem_append_left hlt] at hne
          refine WinWith.univMove hlt hU hne
            (fun q' d hst => by
              have hnl := hnotL q' d (by rwa [List.getElem_append_left hlt])
              cases d with
              | L => simpa [movePos] using hnl
              | S => simp [movePos]
              | R => by_cases h1 : pos + 1 < T.length <;> simp [movePos, h1])
            (fun q' d pos' hst hm => by
              have hst' : M.validStep q ((T ++ [s])[pos]'hpos) q' d = true := by
                rwa [List.getElem_append_left hlt]
              have hm' : movePos (T ++ [s]).length pos d = .inside pos' := by
                cases d with
                | L => simpa [movePos] using hm
                | S => simpa [movePos] using hm
                | R =>
                    have hlt1 : pos + 1 < (T ++ [s]).length := by simp; omega
                    by_cases h1 : pos + 1 < T.length
                    · simp only [movePos, h1, ↓reduceIte, MoveResult.inside.injEq] at hm
                      simp only [movePos, hlt1, ↓reduceIte]
                      rw [hm]
                    · simp only [movePos, h1, ↓reduceIte] at hm; cases hm
              have hlt' : pos' < T.length := movePos_inside_lt hlt hm
              simpa [hlt'] using ih q' d pos' hst' hm')
            (fun q' d hst hm => by
              have hst' : M.validStep q ((T ++ [s])[pos]'hpos) q' d = true := by
                rwa [List.getElem_append_left hlt]
              cases d with
              | L => by_cases h0 : pos = 0 <;> simp [movePos, h0] at hm
              | S => simp [movePos] at hm
              | R =>
                  have hlt1 : pos + 1 < (T ++ [s]).length := by simp; omega
                  have hnot1 : ¬ pos + 1 < T.length := by
                    by_contra h1; simp [movePos, h1] at hm
                  have heq : pos + 1 = T.length := by omega
                  have hih := ih q' .R T.length hst' (by simp only [movePos, hlt1, ↓reduceIte]; rw [heq])
                  have hnl : ¬ T.length < T.length := Nat.lt_irrefl _
                  simpa [hnl] using hih)
        · have hpeq : pos = T.length := by
            simp only [List.length_append, List.length_singleton] at hpos; omega
          subst hpeq
          rw [hget_end] at hne
          rw [← hfix]; dsimp only [op, cellOp2AFA]
          cases ha : M.accept q s with
          | true => simp
          | false =>
              simp only [hU, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
              refine ⟨hne, fun q' d hst => ?_⟩
              have hst' : M.validStep q ((T ++ [s])[T.length]'hpos) q' d = true := by
                rwa [hget_end]
              cases d with
              | L =>
                  have hih := ih q' .L (T.length - 1) hst' (by simp only [movePos, hne_len, ↓reduceIte])
                  have hlt' : T.length - 1 < T.length := by omega
                  simp only [hlt', ↓reduceIte] at hih
                  simp [exitResp, hih]
              | S =>
                  have hih := ih q' .S T.length hst' rfl
                  have hnl : ¬ T.length < T.length := Nat.lt_irrefl _
                  simpa [hnl] using hih
              | R => exact hexitR q' .R hst' (by simp only [movePos, hnot_R, ↓reduceIte])
  have hWstar_iff : ∀ q, M.WinWith (T ++ [s]) B q T.length ↔ Wstar q = true := by
    intro q
    constructor
    · intro hw
      have hc := hcomp q T.length hw
      have hnl : ¬ T.length < T.length := Nat.lt_irrefl _
      simpa [hnl] using hc
    · exact hsound (Fintype.card Q) q
  apply Prod.ext
  · funext q
    apply Bool.eq_iff_iff.mpr
    simp only [prefixResp, exitResp, advanceResp2AFA, advanceExitResp, decide_eq_true_eq]
    have hlen : (T ++ [s]).length - 1 = T.length := by simp
    rw [hlen]
    exact hWstar_iff q
  · apply Bool.eq_iff_iff.mpr
    change decide (M.WinWith (T ++ [s]) B M.start 0) = true ↔
      decide (M.WinWith T Wstar M.start 0) = true
    simp only [decide_eq_true_eq]
    constructor
    · intro hw
      have hc := hcomp M.start 0 hw
      simpa [hT] using hc
    · intro hwT
      exact M.winWith_glue s (fun q' hq' => (hWstar_iff q').mpr hq') hwT

/-- Corollary: inductive compositionality of `exitResp` alone on `T ++ [s]`. -/
theorem exitResp_append_singleton [Fintype Q] (M : TwoWayAFA Q α)
    {T : List (TapeSym α)} (hT : 0 < T.length) (s : TapeSym α) :
    M.exitResp (T ++ [s]) = M.advanceExitResp (M.exitResp T) s := by
  funext B
  exact congrArg Prod.fst (congrFun (M.prefixResp_append_singleton hT s) B)

/-- Initial right-edge response for `[.leftEnd]`, computed via `advanceExitResp` on
`fun _ _ => false`. -/
def initExitResp2AFA [Fintype Q] (M : TwoWayAFA Q α) : ExitResp2AFA Q :=
  M.advanceExitResp (fun _ _ => false) .leftEnd

/-- Initial prefix response for `[.leftEnd]`. -/
def initResp2AFA [Fintype Q] (M : TwoWayAFA Q α) : Resp2AFA Q := fun B =>
  let Wstar := M.initExitResp2AFA B
  (Wstar, Wstar M.start)

/-- Base case: `exitResp M [.leftEnd]` equals `initExitResp2AFA M`. -/
theorem exitResp_leftEnd [Fintype Q] (M : TwoWayAFA Q α) :
    M.exitResp [.leftEnd] = M.initExitResp2AFA := by
  classical
  funext B
  set op := M.cellOp2AFA (fun _ _ => false) .leftEnd B
  have hmono : ∀ U V, BoolLe U V → BoolLe (op U) (op V) :=
    M.cellOp2AFA_mono (fun _ _ _ _ h => by cases h) .leftEnd B
  set Wstar := kleeneLFP op
  have hfix : op Wstar = Wstar := kleeneLFP_fixed hmono
  have hsound : ∀ k q, (op^[k] (fun _ => false)) q = true → M.WinWith [.leftEnd] B q 0 := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
        intro q hq
        rw [Function.iterate_succ_apply' op] at hq
        dsimp only [op, cellOp2AFA] at hq
        cases ha : M.accept q .leftEnd with
        | true => exact WinWith.accept (by simp) ha
        | false =>
            simp only [ha, Bool.false_eq_true, ↓reduceIte] at hq
            cases hu : M.isUniv q with
            | true =>
                simp only [hu, ↓reduceIte, decide_eq_true_eq] at hq
                refine WinWith.univMove (by simp) hu hq.1
                  (fun q' d hst => by
                    cases d with
                    | L => simp [validStep] at hst
                    | S => simp [movePos]
                    | R => simp [movePos])
                  (fun q' d pos' hst hm => by
                    cases d with
                    | L => simp [validStep] at hst
                    | S =>
                        simp only [movePos, MoveResult.inside.injEq] at hm
                        rw [← hm]; exact ih q' (hq.2 q' .S hst)
                    | R => simp [movePos] at hm)
                  (fun q' d hst hm => by
                    cases d with
                    | L => simp [validStep] at hst
                    | S => simp [movePos] at hm
                    | R => exact hq.2 q' .R hst)
            | false =>
                simp only [hu, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hq
                obtain ⟨q', d, hst, hm⟩ := hq
                refine WinWith.existMove (by simp) hu (q' := q') (d := d) hst
                  (by
                    cases d with
                    | L => simp [validStep] at hst
                    | S => simp [movePos]
                    | R => simp [movePos])
                  (fun pos' hmp => by
                    cases d with
                    | L => simp [validStep] at hst
                    | S =>
                        simp only [movePos, MoveResult.inside.injEq] at hmp
                        rw [← hmp]; exact ih q' hm
                    | R => simp [movePos] at hmp)
                  (fun hmp => by
                    cases d with
                    | L => simp [validStep] at hst
                    | S => simp [movePos] at hmp
                    | R => exact hm)
  have hcomp : ∀ q pos, M.WinWith [.leftEnd] B q pos → Wstar q = true := by
    intro q pos hw
    induction hw with
    | @accept q pos hpos hacc =>
        have hp0 : pos = 0 := by simp at hpos; omega
        subst hp0
        simp only [List.getElem_cons_zero] at hacc
        rw [← hfix]; simp [op, cellOp2AFA, hacc]
    | @existMove q q' pos d hpos hE hst hnotL _ hexitR ih =>
        have hp0 : pos = 0 := by simp at hpos; omega
        subst hp0; rw [← hfix]; dsimp only [op, cellOp2AFA]
        cases ha : M.accept q .leftEnd with
        | true => simp
        | false =>
            simp only [hE, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            refine ⟨q', d, hst, ?_⟩
            cases d with
            | L => exact False.elim (hnotL (by simp [movePos]))
            | S => exact ih 0 rfl
            | R => exact hexitR (by simp [movePos])
    | @univMove q pos hpos hU hne _ _ hexitR ih =>
        have hp0 : pos = 0 := by simp at hpos; omega
        subst hp0; rw [← hfix]; dsimp only [op, cellOp2AFA]
        cases ha : M.accept q .leftEnd with
        | true => simp
        | false =>
            simp only [hU, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            refine ⟨hne, fun q' d hst => ?_⟩
            cases d with
            | L => simp [validStep] at hst
            | S => exact ih q' .S 0 hst rfl
            | R => exact hexitR q' .R hst (by simp [movePos])
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [exitResp, initExitResp2AFA, advanceExitResp, decide_eq_true_eq]
  exact ⟨hcomp q 0, hsound (Fintype.card Q) q⟩

/-- Base case: `prefixResp M [.leftEnd]` equals `initResp2AFA M`. -/
theorem prefixResp_leftEnd [Fintype Q] (M : TwoWayAFA Q α) :
    M.prefixResp [.leftEnd] = M.initResp2AFA := by
  classical
  funext B
  apply Prod.ext
  · exact congrFun M.exitResp_leftEnd B
  · have h := congrFun (congrFun M.exitResp_leftEnd B) M.start
    simpa [prefixResp, exitResp, initResp2AFA] using h

/-- **General Prefix Response-Function `1DFA` (`respDFA2AFA`):** determinizes any `TwoWayAFA Q α`
into an equivalent `RS59DFA (Resp2AFA Q) α` of exact state count `2^{(|Q| + 1) · 2^{|Q|}}`. -/
def respDFA2AFA [Fintype Q] (M : TwoWayAFA Q α) : RS59DFA (Resp2AFA Q) α where
  start := M.initResp2AFA
  step ρ a := M.advanceResp2AFA ρ (.sym a)
  accept ρ := (M.advanceResp2AFA ρ .rightEnd (fun _ => false)).2

/-- State-evolution invariant of `respDFA2AFA M`. -/
theorem respDFA2AFA_eval [Fintype Q] (M : TwoWayAFA Q α) (u : List α) :
    M.respDFA2AFA.eval u = M.prefixResp (TwoWayDFA.prefixTape u) := by
  induction u using List.reverseRecOn with
  | nil => exact M.prefixResp_leftEnd.symm
  | append_singleton u a ih =>
      rw [RS59DFA.eval_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      change M.advanceResp2AFA (M.respDFA2AFA.eval u) (.sym a) = _
      rw [ih, TwoWayDFA.prefixTape_append_singleton]
      exact (M.prefixResp_append_singleton (by simp) (.sym a)).symm

/-- **Theorem 3.1 (General `2AFA -> 1DFA` Equivalence):** `respDFA2AFA M` accepts `w` iff `M`
accepts `w`, using exact state count `2^{(|Q| + 1) · 2^{|Q|}}`. -/
theorem respDFA2AFA_accepts [Fintype Q] (M : TwoWayAFA Q α) (w : List α) :
    M.respDFA2AFA.accepts w ↔ M.accepts w := by
  unfold RS59DFA.accepts
  change (M.advanceResp2AFA (M.respDFA2AFA.eval w) .rightEnd (fun _ => false)).2 = true ↔ M.accepts w
  rw [M.respDFA2AFA_eval w]
  have hfull := (M.prefixResp_append_singleton (T := TwoWayDFA.prefixTape w) (by simp) .rightEnd).symm
  change (M.advanceResp2AFA (M.prefixResp (TwoWayDFA.prefixTape w)) .rightEnd (fun _ => false)).2 = true ↔ _
  rw [hfull]
  simp [prefixResp, TwoWayDFA.fullTape, accepts]

/-- **Theorem 3.1 (General Promise-Problem Transfer):** any `n`-state `2AFA` solving a promise
problem `P` admits an equivalent `1DFA` of state count `2^{(n + 1) · 2^n}` solving `P`. -/
theorem to_1dfa_solves_general [Fintype Q] [DecidableEq Q] (M : TwoWayAFA Q α)
    {P : PromiseProblem α} (hsol : SolvesPromise M.accepts P) :
    SolvesPromise M.respDFA2AFA.accepts P ∧
      Fintype.card (Resp2AFA Q) = 2 ^ ((Fintype.card Q + 1) * 2 ^ Fintype.card Q) :=
  ⟨solvesPromise_of_iff hsol M.respDFA2AFA_accepts, resp2AFA_card Q⟩

/-- **Mirror-Based Reversal `1DFA` (`revRespDFA2AFA`):** tracks `exitResp` of `M.mirror` on
`prefixTape u`, recognizing `L(M)^R` in exact state count `2^{|Q| · 2^{|Q|}}`. -/
def revRespDFA2AFA [Fintype Q] (M : TwoWayAFA Q α) : RS59DFA (ExitResp2AFA Q) α where
  start := M.mirror.initExitResp2AFA
  step ρ a := M.mirror.advanceExitResp ρ (.sym a)
  accept ρ := M.mirror.advanceExitResp ρ .rightEnd (fun _ => false) M.start

/-- State-evolution invariant of `revRespDFA2AFA M`. -/
theorem revRespDFA2AFA_eval [Fintype Q] (M : TwoWayAFA Q α) (u : List α) :
    M.revRespDFA2AFA.eval u = M.mirror.exitResp (TwoWayDFA.prefixTape u) := by
  induction u using List.reverseRecOn with
  | nil => exact M.mirror.exitResp_leftEnd.symm
  | append_singleton u a ih =>
      rw [RS59DFA.eval_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      change M.mirror.advanceExitResp (M.revRespDFA2AFA.eval u) (.sym a) = _
      rw [ih, TwoWayDFA.prefixTape_append_singleton]
      exact (M.mirror.exitResp_append_singleton (by simp) (.sym a)).symm

/-- `revRespDFA2AFA M` accepts `u` iff `M` accepts `u.reverse`. -/
theorem revRespDFA2AFA_accepts_iff [Fintype Q] (M : TwoWayAFA Q α) (u : List α) :
    M.revRespDFA2AFA.accepts u ↔ M.accepts u.reverse := by
  unfold RS59DFA.accepts
  change M.mirror.advanceExitResp (M.revRespDFA2AFA.eval u) .rightEnd (fun _ => false) M.start = true ↔ _
  rw [M.revRespDFA2AFA_eval u]
  have hfull := (M.mirror.exitResp_append_singleton (T := TwoWayDFA.prefixTape u) (by simp) .rightEnd).symm
  change M.mirror.advanceExitResp (M.mirror.exitResp (TwoWayDFA.prefixTape u))
      .rightEnd (fun _ => false) M.start = true ↔ _
  rw [hfull]
  simp only [exitResp, decide_eq_true_eq]
  exact M.mirror_accepts_iff u

/-- **Theorem 3.1 (Exact Unary `2AFA -> 1DFA` Bound):** every `n`-state unary `2AFA` solving a
promise problem `P` admits an equivalent `1DFA` of exact state count `2^{n · 2^n}` solving `P`. -/
theorem unary_to_1dfa_solves [Fintype Q] [DecidableEq Q] (M : TwoWayAFA Q Unit)
    {P : PromiseProblem Unit} (hsol : SolvesPromise M.accepts P) :
    SolvesPromise M.revRespDFA2AFA.accepts P ∧
      Fintype.card (ExitResp2AFA Q) = 2 ^ (Fintype.card Q * 2 ^ Fintype.card Q) := by
  refine ⟨solvesPromise_of_iff hsol (fun w => ?_), exitResp2AFA_card Q⟩
  rw [M.revRespDFA2AFA_accepts_iff, OneWayAFA.unary_reverse_eq]

end TwoWayAFA

end PNP.GY15PromiseAutomataModelCore
