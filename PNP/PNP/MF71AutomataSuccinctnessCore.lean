/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Computability.RegularExpressions
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring

/-!
# Meyer–Fischer (`1971`) Automata and Grammar Succinctness Core

This module establishes the concrete description-size measures and tight exponential succinctness
results from A. R. Meyer and M. J. Fischer, *Economy of description by automata, grammars, and
formal systems*, 12th Annual Symposium on Switching and Automata Theory (SWAT 1971), pp. 188–191,
`doi:10.1109/swat.1971.11`, together with the companion exponential lower bounds for DFA
intersection, DFA reversal, regular expressions, and finite-language CFGs.

## Main Definitions and Theorems

1. **Description-size measures (`dfaSize`, `nfaSize`, `regexSize`, `cfgSize`):** state counts for
   finite `DFA` and `NFA`, AST node count for `RegularExpression`, and total symbol length for
   `ContextFreeGrammar`, plus the Myhill–Nerode pairwise distinguishability lower bound
   (`myhill_nerode_dfa_lower_bound`) and powerset upper bound (`powerset_dfa_size_upper_bound`).
2. **Exact `2^n` NFA-to-DFA blowup (`mf71_nfa_dfa_exact_2_pow_n`):** for every `n ≥ 1`, the binary
   `n`-state shift-register NFA `shiftRegisterNFA n` reaches all `2^n` subsets of `Fin n` and has
   every pair of subsets right-distinguished by a unary `false`-suffix, so every equivalent DFA
   requires at least `2^n` states while powerset determinization achieves exactly `2^n`. We also
   formalize the classic `(n + 1)`-state witness `nthFromLastNFA n` for the `n`-th-from-last bit
   language (`nthFromLast_dfa_lower_bound`).
3. **Regular-expression-to-DFA `2^{O(n)}` upper and `2^n` lower bounds (`regexToNFA_correct`,
   `regex_to_dfa_upper_bound`, `regex_to_dfa_exp_lower_bound`):** an explicit ε-free NFA compiler
   with at most `2 * regexSize r` states paired with the linear-size expression for
   `nthFromLastLang n`.
4. **`k`-DFA intersection (`dfa_intersection_product_lower_bound`), exact `2^n` DFA reversal
   (`mf71_dfa_reversal_exact_2_pow_n`), and exponential CFG-to-DFA succinctness on singletons
   (`pow2CFG_succinctness`):** `k` pairwise-coprime modular DFAs require `∏ m_i` DFA states for
   their intersection; for every `n ≥ 2` an `n`-state 3-symbol DFA (`leissRevDFA n`) has reversal
   requiring exactly `2^n` DFA states; and the `(4k + 3)`-size grammar `pow2CFG k` generates
   `{true^{2^k}}`, requiring at least `2^k + 2` DFA states.
5. **Generic CFG combinators (`cfgUnion`, `dfaToCFG`, `startPrefixDFA`, `wrapSubstringCFG`):**
   explicit size-bounded grammar union, DFA-to-right-linear-CFG compilation, prefix-matching DFA,
   and delimited substring-wrapper grammar used by the non-recursive tradeoff construction.
-/

namespace PNP.MF71AutomataSuccinctnessCore

open scoped Computability

/-! ## Section 1: Description-Size Measures and Myhill–Nerode Lower Bound -/

/-- State-count description size of a finite deterministic automaton. -/
def dfaSize {α Q : Type*} [Fintype Q] (_M : DFA α Q) : ℕ :=
  Fintype.card Q

/-- State-count description size of a finite nondeterministic automaton. -/
def nfaSize {α Q : Type*} [Fintype Q] (_M : NFA α Q) : ℕ :=
  Fintype.card Q

/-- Structural AST node count of a regular expression. -/
def regexSize {α : Type*} : RegularExpression α → ℕ
  | .zero => 1
  | .epsilon => 1
  | .char _ => 1
  | .plus r₁ r₂ => 1 + regexSize r₁ + regexSize r₂
  | .comp r₁ r₂ => 1 + regexSize r₁ + regexSize r₂
  | .star r => 1 + regexSize r

/-- Every regular expression has positive AST size. -/
theorem regexSize_pos {α : Type*} (r : RegularExpression α) : 1 ≤ regexSize r := by
  cases r <;> simp only [regexSize] <;> omega

/-- Number of production rules in a context-free grammar. -/
def cfgRuleCount {α : Type*} (G : ContextFreeGrammar α) : ℕ :=
  G.rules.card

/-- Total symbol-length description size of a context-free grammar: each production `A → β`
contributes `|β| + 2` symbols (for `A`, `→`, and the right-hand side `β`). -/
def cfgSize {α : Type*} (G : ContextFreeGrammar α) : ℕ :=
  ∑ r ∈ G.rules, (r.output.length + 2)

/-- **Myhill–Nerode Pairwise Distinguishability Lower Bound:** if `m` words `w : Fin m → List α`
are pairwise right-distinguishable with respect to `L`, then every finite DFA accepting `L` has at
least `m` states. -/
theorem myhill_nerode_dfa_lower_bound {α Q : Type*} [Fintype Q]
    (L : Language α) (D : DFA α Q) (hD : D.accepts = L)
    (m : ℕ) (w : Fin m → List α)
    (hdist : ∀ i j : Fin m, i ≠ j →
      ∃ z : List α, (w i ++ z ∈ L) ↔ (w j ++ z ∉ L)) :
    m ≤ dfaSize D := by
  have hinj : Function.Injective (fun i : Fin m => D.eval (w i)) := by
    intro i j hij
    by_contra hne
    obtain ⟨z, hz⟩ := hdist i j hne
    have heval : D.eval (w i ++ z) = D.eval (w j ++ z) := by
      simp only [DFA.eval, DFA.evalFrom_of_append]
      exact congrArg (fun s => D.evalFrom s z) hij
    have hmem : (w i ++ z ∈ L) ↔ (w j ++ z ∈ L) := by
      rw [← hD]
      simp only [DFA.mem_accepts, heval]
    by_cases h1 : w j ++ z ∈ L
    · exact hz.mp (hmem.mpr h1) h1
    · exact h1 (hmem.mp (hz.mpr h1))
  simpa [dfaSize] using Fintype.card_le_of_injective (fun i : Fin m => D.eval (w i)) hinj

/-- Finite-index Myhill–Nerode lower bound indexed by an arbitrary finite type `ι`. -/
theorem myhill_nerode_dfa_card_lower_bound {α Q ι : Type*} [Fintype Q] [Fintype ι]
    (L : Language α) (D : DFA α Q) (hD : D.accepts = L)
    (w : ι → List α)
    (hdist : ∀ i j : ι, i ≠ j →
      ∃ z : List α, (w i ++ z ∈ L) ↔ (w j ++ z ∉ L)) :
    Fintype.card ι ≤ dfaSize D := by
  let e := Fintype.equivFin ι
  exact myhill_nerode_dfa_lower_bound L D hD (Fintype.card ι) (fun k => w (e.symm k))
    (fun i j hij => hdist (e.symm i) (e.symm j) (fun heq => hij (e.symm.injective heq)))

/-- Powerset determinization upper bound: every `n`-state NFA has an equivalent DFA of size `2^n`. -/
theorem powerset_dfa_size_upper_bound {α : Type*} {Q : Type} [Fintype Q] (M : NFA α Q) :
    ∃ (Q' : Type) (_ : Fintype Q') (D : DFA α Q'),
      D.accepts = M.accepts ∧ dfaSize D = 2 ^ nfaSize M := by
  classical
  refine ⟨Set Q, inferInstance, M.toDFA, M.toDFA_correct, ?_⟩
  simp [dfaSize, nfaSize]

/-- Complement of a DFA swaps accepting and rejecting states without changing state count. -/
def dfaCompl {α Q : Type*} (D : DFA α Q) : DFA α Q where
  step := D.step
  start := D.start
  accept := D.acceptᶜ

/-- `dfaCompl D` accepts the set-theoretic complement of `D.accepts`. -/
theorem dfaCompl_accepts {α Q : Type*} (D : DFA α Q) (w : List α) :
    w ∈ (dfaCompl D).accepts ↔ w ∉ D.accepts := by
  change (dfaCompl D).eval w ∈ D.acceptᶜ ↔ D.eval w ∉ D.accept
  rfl

/-- Complementing a DFA preserves its state count. -/
theorem dfaCompl_size {α Q : Type*} [Fintype Q] (D : DFA α Q) :
    dfaSize (dfaCompl D) = dfaSize D :=
  rfl

/-- Any finite DFA recognizing the singleton `{u}` requires at least `u.length + 2` states
(when the alphabet has at least two distinct symbols). -/
theorem singleton_dfa_lower_bound {α Q : Type*} [Fintype Q]
    (a b : α) (_hab : a ≠ b) (u : List α)
    (D : DFA α Q) (hD : D.accepts = ({u} : Language α)) :
    u.length + 2 ≤ dfaSize D := by
  let wrong : List α := u ++ [a]
  let w : Fin (u.length + 2) → List α := fun k =>
    if _h : k.val ≤ u.length then u.take k.val else wrong
  refine myhill_nerode_dfa_lower_bound ({u} : Language α) D hD (u.length + 2) w ?_
  intro i j hij
  by_cases hi : i.val ≤ u.length <;> by_cases hj : j.val ≤ u.length
  · refine ⟨u.drop i.val, ?_⟩
    change (w i ++ u.drop i.val = u) ↔ (w j ++ u.drop i.val ≠ u)
    simp only [w, hi, hj, ↓reduceDIte, List.take_append_drop, true_iff]
    intro hlen
    have h1 := congrArg List.length hlen
    simp only [List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left hj] at h1
    exact hij (Fin.ext (by omega))
  · refine ⟨u.drop i.val, ?_⟩
    change (w i ++ u.drop i.val = u) ↔ (w j ++ u.drop i.val ≠ u)
    simp only [w, hi, hj, ↓reduceDIte, List.take_append_drop, true_iff]
    intro hlen
    have h1 := congrArg List.length hlen
    simp only [wrong, List.length_append, List.length_singleton, List.length_drop] at h1
    omega
  · refine ⟨u.drop j.val, ?_⟩
    change (w i ++ u.drop j.val = u) ↔ (w j ++ u.drop j.val ≠ u)
    simp only [w, hi, hj, ↓reduceDIte, List.take_append_drop, ne_eq, not_true_eq_false, iff_false]
    intro hlen
    have h1 := congrArg List.length hlen
    simp only [wrong, List.length_append, List.length_singleton, List.length_drop] at h1
    omega
  · exfalso
    exact hij (Fin.ext (by omega))

/-- Any finite DFA recognizing the co-singleton `Set.univ \ {u}` requires at least `u.length + 2`
states (whenever the alphabet has at least two distinct symbols). -/
theorem cosingleton_dfa_lower_bound {α Q : Type*} [Fintype Q]
    (a b : α) (hab : a ≠ b) (u : List α)
    (D : DFA α Q) (hD : D.accepts = ((Set.univ \ {u} : Set (List α)) : Language α)) :
    u.length + 2 ≤ dfaSize D := by
  have hcomp : (dfaCompl D).accepts = ({u} : Language α) := by
    ext x
    rw [dfaCompl_accepts, hD]
    change ¬ (x ∈ (Set.univ : Set (List α)) ∧ x ≠ u) ↔ x = u
    simp
  rw [← dfaCompl_size D]
  exact singleton_dfa_lower_bound a b hab u (dfaCompl D) hcomp

/-! ## Section 2: Exact `2^n` NFA-to-DFA Blowup (Meyer–Fischer 1971) -/

/-- Exact `n`-state binary shift-register NFA (`n ≥ 1`):
- State space: `Fin n`, start state `{0}`, accept state `{n - 1}`.
- On `false`: shifts every state `i ↦ i + 1` (dropping `n - 1`).
- On `true`: shifts every state `i ↦ i + 1` (dropping `n - 1`) and also enters `0`.
Starting from `{0}`, every one of the `2^n` subsets of `Fin n` is reachable and pairwise
right-distinguished by a suffix of `false`s. -/
def shiftRegisterNFA (n : ℕ) (hn : 1 ≤ n) : NFA Bool (Fin n) where
  step i b :=
    match b with
    | false => if h : i.val + 1 < n then {⟨i.val + 1, h⟩} else ∅
    | true => {⟨0, hn⟩} ∪ (if h : i.val + 1 < n then {⟨i.val + 1, h⟩} else ∅)
  start := {⟨0, hn⟩}
  accept := {⟨n - 1, by omega⟩}

/-- One `false`-step in `shiftRegisterNFA n` shifts every state index up by 1. -/
theorem shiftRegisterNFA_stepSet_false {n : ℕ} (hn : 1 ≤ n) (S : Set (Fin n)) (j : Fin n) :
    j ∈ (shiftRegisterNFA n hn).stepSet S false ↔
      ∃ h : 0 < j.val, ⟨j.val - 1, by omega⟩ ∈ S := by
  simp only [NFA.mem_stepSet, shiftRegisterNFA]
  constructor
  · rintro ⟨i, hi, hj⟩
    split_ifs at hj with hlt
    · simp only [Set.mem_singleton_iff] at hj
      subst hj
      exact ⟨Nat.succ_pos _, by simpa using hi⟩
    · exact False.elim hj
  · rintro ⟨hpos, hmem⟩
    refine ⟨⟨j.val - 1, by omega⟩, hmem, ?_⟩
    have hlt : j.val - 1 + 1 < n := by omega
    simp only [hlt, ↓reduceDIte, Set.mem_singleton_iff]
    exact Fin.ext (by dsimp; omega)

/-- One `true`-step in `shiftRegisterNFA n` from a nonempty set inserts `0` and shifts up by 1. -/
theorem shiftRegisterNFA_stepSet_true {n : ℕ} (hn : 1 ≤ n) {S : Set (Fin n)} (hS : S.Nonempty)
    (j : Fin n) :
    j ∈ (shiftRegisterNFA n hn).stepSet S true ↔
      j.val = 0 ∨ ∃ h : 0 < j.val, ⟨j.val - 1, by omega⟩ ∈ S := by
  simp only [NFA.mem_stepSet, shiftRegisterNFA]
  constructor
  · rintro ⟨i, hi, hj⟩
    rcases hj with hj0 | hjs
    · simp only [Set.mem_singleton_iff] at hj0
      left
      exact congrArg Fin.val hj0
    · split_ifs at hjs with hlt
      · simp only [Set.mem_singleton_iff] at hjs
        subst hjs
        right
        exact ⟨Nat.succ_pos _, by simpa using hi⟩
      · exact False.elim hjs
  · rintro (hj0 | ⟨hpos, hmem⟩)
    · obtain ⟨i, hi⟩ := hS
      refine ⟨i, hi, Or.inl ?_⟩
      simp only [Set.mem_singleton_iff]
      exact Fin.ext hj0
    · refine ⟨⟨j.val - 1, by omega⟩, hmem, Or.inr ?_⟩
      have hlt : j.val - 1 + 1 < n := by omega
      simp only [hlt, ↓reduceDIte, Set.mem_singleton_iff]
      exact Fin.ext (by dsimp; omega)

/-- Evaluating `d` copies of `false` in `shiftRegisterNFA n` shifts every state index up by `d`. -/
theorem shiftRegisterNFA_evalFrom_replicate_false {n : ℕ} (hn : 1 ≤ n) (S : Set (Fin n))
    (d : ℕ) (j : Fin n) :
    j ∈ (shiftRegisterNFA n hn).evalFrom S (List.replicate d false) ↔
      ∃ h : d ≤ j.val, ⟨j.val - d, by omega⟩ ∈ S := by
  induction d generalizing S j with
  | zero =>
    simp only [List.replicate_zero, NFA.evalFrom_nil, Nat.zero_le, Nat.sub_zero, exists_true_left]
  | succ d ih =>
    rw [List.replicate_succ, NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨hd, hmem⟩
      rw [shiftRegisterNFA_stepSet_false] at hmem
      obtain ⟨hpos, hS⟩ := hmem
      dsimp at hpos
      refine ⟨by omega, ?_⟩
      convert hS using 1
    · rintro ⟨hd, hS⟩
      refine ⟨by omega, ?_⟩
      rw [shiftRegisterNFA_stepSet_false]
      refine ⟨by dsimp; omega, ?_⟩
      convert hS using 1

/-- Reading `false^n` from any state set clears `shiftRegisterNFA n` to the empty set `∅`. -/
theorem shiftRegisterNFA_evalFrom_empty {n : ℕ} (hn : 1 ≤ n) (S : Set (Fin n)) :
    (shiftRegisterNFA n hn).evalFrom S (List.replicate n false) = ∅ := by
  ext j
  rw [shiftRegisterNFA_evalFrom_replicate_false]
  simp only [Set.mem_empty_iff_false, iff_false, not_exists]
  intro hle
  omega

/-- Suffix `false^(n - 1 - k)` tests exactly whether `k ∈ S` in `shiftRegisterNFA n`. -/
theorem shiftRegisterNFA_acceptsFrom_suffix {n : ℕ} (hn : 1 ≤ n) (S : Set (Fin n)) (k : Fin n) :
    List.replicate (n - 1 - k.val) false ∈ (shiftRegisterNFA n hn).acceptsFrom S ↔ k ∈ S := by
  change (∃ s ∈ ({⟨n - 1, by omega⟩} : Set (Fin n)),
      s ∈ (shiftRegisterNFA n hn).evalFrom S (List.replicate (n - 1 - k.val) false)) ↔ k ∈ S
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rw [shiftRegisterNFA_evalFrom_replicate_false]
  constructor
  · rintro ⟨_, hmem⟩
    convert hmem using 1
    exact Fin.ext (by dsimp; omega)
  · intro hk
    refine ⟨by dsimp; omega, ?_⟩
    convert hk using 1
    exact Fin.ext (by dsimp; omega)

/-- Driving word from `{0}` to a nonempty subset `T` whose maximum element is `m`: after `t`
steps it has emitted bits `m - 1, m - 2, ..., m - t` of `T`. -/
def shiftRegisterDrive {n : ℕ} (T : Finset (Fin n)) (m : ℕ) : ℕ → List Bool
  | 0 => []
  | t + 1 =>
      shiftRegisterDrive T m t ++ [decide (∃ h : m - (t + 1) < n, ⟨m - (t + 1), h⟩ ∈ T)]

/-- Invariant of `shiftRegisterDrive`: after `t ≤ m` steps (starting from `{0}` where `m ∈ T`),
the active set consists of all `i ≤ t` such that `m - t + i ∈ T`. -/
theorem shiftRegisterNFA_eval_drive {n : ℕ} (hn : 1 ≤ n) (T : Finset (Fin n))
    (m : Fin n) (hm : m ∈ T) :
    ∀ t : ℕ, t ≤ m.val →
      (shiftRegisterNFA n hn).eval (shiftRegisterDrive T m.val t) =
        {i : Fin n | i.val ≤ t ∧ ∃ h : m.val - t + i.val < n, ⟨m.val - t + i.val, h⟩ ∈ T} := by
  intro t ht
  induction t with
  | zero =>
    ext i
    change i ∈ ({⟨0, hn⟩} : Set (Fin n)) ↔
      i.val ≤ 0 ∧ ∃ h : m.val - 0 + i.val < n, ⟨m.val - 0 + i.val, h⟩ ∈ T
    simp only [Set.mem_singleton_iff, Nat.le_zero, Nat.sub_zero]
    constructor
    · intro hi
      subst hi
      exact ⟨rfl, m.isLt, hm⟩
    · rintro ⟨hi0, _, _⟩
      exact Fin.ext hi0
  | succ t ih =>
    have ht' : t ≤ m.val := by omega
    have hprev := ih ht'
    have hnonempty : ((shiftRegisterNFA n hn).eval (shiftRegisterDrive T m.val t)).Nonempty := by
      rw [hprev]
      refine ⟨⟨t, by omega⟩, le_rfl, by dsimp; omega, ?_⟩
      convert hm using 1
      exact Fin.ext (by dsimp; omega)
    rw [shiftRegisterDrive, NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton]
    change (shiftRegisterNFA n hn).stepSet
        ((shiftRegisterNFA n hn).eval (shiftRegisterDrive T m.val t))
        (decide (∃ h : m.val - (t + 1) < n, ⟨m.val - (t + 1), h⟩ ∈ T)) = _
    by_cases hbit : ∃ h : m.val - (t + 1) < n, ⟨m.val - (t + 1), h⟩ ∈ T
    · rw [decide_eq_true hbit]
      ext j
      rw [shiftRegisterNFA_stepSet_true hn hnonempty, hprev]
      change j.val = 0 ∨ (∃ _ : 0 < j.val, j.val - 1 ≤ t ∧
          ∃ h : m.val - t + (j.val - 1) < n, ⟨m.val - t + (j.val - 1), h⟩ ∈ T) ↔
        j.val ≤ t + 1 ∧ ∃ h : m.val - (t + 1) + j.val < n, ⟨m.val - (t + 1) + j.val, h⟩ ∈ T
      constructor
      · rintro (hj0 | ⟨hpos, hle, hlt, hmem⟩)
        · refine ⟨by omega, by omega, ?_⟩
          obtain ⟨_, hm0⟩ := hbit
          convert hm0 using 1
          exact Fin.ext (by dsimp; omega)
        · refine ⟨by omega, by omega, ?_⟩
          convert hmem using 1
          exact Fin.ext (by dsimp; omega)
      · rintro ⟨hle, hlt, hmem⟩
        rcases Nat.eq_zero_or_pos j.val with hj0 | hpos
        · exact Or.inl hj0
        · right
          refine ⟨hpos, by omega, by omega, ?_⟩
          convert hmem using 1
          exact Fin.ext (by dsimp; omega)
    · rw [decide_eq_false hbit]
      ext j
      rw [shiftRegisterNFA_stepSet_false hn, hprev]
      change (∃ _ : 0 < j.val, j.val - 1 ≤ t ∧
          ∃ h : m.val - t + (j.val - 1) < n, ⟨m.val - t + (j.val - 1), h⟩ ∈ T) ↔
        j.val ≤ t + 1 ∧ ∃ h : m.val - (t + 1) + j.val < n, ⟨m.val - (t + 1) + j.val, h⟩ ∈ T
      constructor
      · rintro ⟨hpos, hle, hlt, hmem⟩
        refine ⟨by omega, by omega, ?_⟩
        convert hmem using 1
        exact Fin.ext (by dsimp; omega)
      · rintro ⟨hle, hlt, hmem⟩
        have hpos : 0 < j.val := by
          by_contra h0
          have hj0 : j.val = 0 := by omega
          apply hbit
          refine ⟨by omega, ?_⟩
          convert hmem using 1
          exact Fin.ext (by dsimp; omega)
        refine ⟨hpos, by omega, by omega, ?_⟩
        convert hmem using 1
        exact Fin.ext (by dsimp; omega)

/-- Every subset `T : Finset (Fin n)` is reachable from `{0}` in `shiftRegisterNFA n`. -/
theorem shiftRegisterNFA_all_subsets_reachable {n : ℕ} (hn : 1 ≤ n) (T : Finset (Fin n)) :
    ∃ w : List Bool, (shiftRegisterNFA n hn).eval w = (T : Set (Fin n)) := by
  by_cases hne : T.Nonempty
  · let m : Fin n := T.max' hne
    have hm : m ∈ T := Finset.max'_mem T hne
    refine ⟨shiftRegisterDrive T m.val m.val, ?_⟩
    rw [shiftRegisterNFA_eval_drive hn T m hm m.val le_rfl]
    ext i
    change (i.val ≤ m.val ∧ ∃ h : m.val - m.val + i.val < n, ⟨m.val - m.val + i.val, h⟩ ∈ T) ↔
      i ∈ T
    simp only [Nat.sub_self, zero_add]
    constructor
    · rintro ⟨_, _, hi⟩
      exact hi
    · intro hi
      exact ⟨Finset.le_max' T i hi, i.isLt, hi⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨List.replicate n false, ?_⟩
    simpa [NFA.eval] using shiftRegisterNFA_evalFrom_empty hn (shiftRegisterNFA n hn).start

/-- **Meyer–Fischer (`1971`) Exact `2^n` NFA-to-DFA Blowup Theorem:** for every `n ≥ 1`,
`shiftRegisterNFA n` has exactly `n` states, every equivalent finite DFA has at least `2^n` states,
and the powerset DFA achieves exactly `2^n` states. -/
theorem mf71_nfa_dfa_exact_2_pow_n (n : ℕ) (hn : 1 ≤ n) :
    nfaSize (shiftRegisterNFA n hn) = n ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA n hn).accepts → 2 ^ n ≤ dfaSize D) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA n hn).accepts ∧ dfaSize D = 2 ^ n) := by
  classical
  refine ⟨by simp [nfaSize], ?_, ?_⟩
  · intro Q _ D hD
    choose w hw using shiftRegisterNFA_all_subsets_reachable hn
    have hcard : Fintype.card (Finset (Fin n)) ≤ dfaSize D := by
      refine myhill_nerode_dfa_card_lower_bound (shiftRegisterNFA n hn).accepts D hD w ?_
      intro T₁ T₂ hne
      have hdiff : ∃ k : Fin n, (k ∈ T₁) ↔ (k ∉ T₂) := by
        by_contra hall
        apply hne
        ext k
        by_cases h1 : k ∈ T₁
        · exact ⟨fun _ => by by_contra h2; exact hall ⟨k, ⟨fun _ => h2, fun _ => h1⟩⟩,
            fun _ => h1⟩
        · exact ⟨fun hk => absurd hk h1,
            fun h2 => by exfalso; exact hall ⟨k, ⟨fun hk => absurd hk h1, fun hn2 => absurd h2 hn2⟩⟩⟩
      obtain ⟨k, hk⟩ := hdiff
      refine ⟨List.replicate (n - 1 - k.val) false, ?_⟩
      have ha : ∀ T : Finset (Fin n),
          w T ++ List.replicate (n - 1 - k.val) false ∈ (shiftRegisterNFA n hn).accepts ↔ k ∈ T := by
        intro T
        have h1 : w T ++ List.replicate (n - 1 - k.val) false ∈ (shiftRegisterNFA n hn).accepts ↔
            List.replicate (n - 1 - k.val) false ∈
              (shiftRegisterNFA n hn).acceptsFrom ((shiftRegisterNFA n hn).eval (w T)) := by
          change (∃ s ∈ (shiftRegisterNFA n hn).accept,
              s ∈ (shiftRegisterNFA n hn).evalFrom (shiftRegisterNFA n hn).start
                (w T ++ List.replicate (n - 1 - k.val) false)) ↔
            (∃ s ∈ (shiftRegisterNFA n hn).accept,
              s ∈ (shiftRegisterNFA n hn).evalFrom
                ((shiftRegisterNFA n hn).evalFrom (shiftRegisterNFA n hn).start (w T))
                (List.replicate (n - 1 - k.val) false))
          rw [NFA.evalFrom_append]
        rw [h1, hw T, shiftRegisterNFA_acceptsFrom_suffix]
        rfl
      rw [ha T₁, ha T₂]
      exact hk
    simpa [Fintype.card_finset, Fintype.card_fin] using hcard
  · obtain ⟨Q, hQ, D, hacc, hsz⟩ := powerset_dfa_size_upper_bound (shiftRegisterNFA n hn)
    exact ⟨Q, hQ, D, hacc, by simpa [nfaSize] using hsz⟩

/-! ### Classic `(n + 1)`-State Witness: `n`-th Symbol From Last Is `true` -/

/-- Classic `n`-th-from-last language `L_n = { w ∈ {0,1}* | |w| ≥ n ∧ w[|w| - n] = true }`. -/
def nthFromLastLang (n : ℕ) : Language Bool :=
  { w : List Bool | n ≤ w.length ∧ w[w.length - n]? = some true }

/-- Standard `(n + 1)`-state NFA recognizing `nthFromLastLang n` (`n ≥ 1`). -/
def nthFromLastNFA (n : ℕ) : NFA Bool (Fin (n + 1)) where
  step i b :=
    if i.val = 0 then
      match b with
      | false => {⟨0, Nat.succ_pos n⟩}
      | true =>
          if h : 1 ≤ n then {⟨0, Nat.succ_pos n⟩, ⟨1, by omega⟩}
          else {⟨0, Nat.succ_pos n⟩}
    else if h : i.val + 1 ≤ n then {⟨i.val + 1, by omega⟩} else ∅
  start := {⟨0, Nat.succ_pos n⟩}
  accept := {⟨n, Nat.lt_succ_self n⟩}

/-- State `0` is always reachable after reading any word in `nthFromLastNFA n`. -/
theorem nthFromLastNFA_zero_mem (n : ℕ) (w : List Bool) :
    (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ (nthFromLastNFA n).eval w := by
  induction w using List.reverseRecOn with
  | nil => simp [NFA.eval, nthFromLastNFA]
  | append_singleton w b ih =>
    rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    refine ⟨⟨0, Nat.succ_pos n⟩, ih, ?_⟩
    cases b <;> simp [nthFromLastNFA]
    split_ifs <;> simp

/-- Exact characterization of `eval` for `nthFromLastNFA n`: for `1 ≤ k ≤ n`, state `k` is
reachable on `w` iff `k ≤ w.length` and `w[w.length - k]? = some true`. -/
theorem nthFromLastNFA_mem_eval (n : ℕ) (w : List Bool) (k : Fin (n + 1)) (hk : 1 ≤ k.val) :
    k ∈ (nthFromLastNFA n).eval w ↔ k.val ≤ w.length ∧ w[w.length - k.val]? = some true := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    simp only [NFA.eval, NFA.evalFrom_nil, nthFromLastNFA, Set.mem_singleton_iff, List.length_nil]
    constructor
    · intro h
      have h0 : k.val = 0 := congrArg Fin.val h
      omega
    · rintro ⟨hle, _⟩
      omega
  | append_singleton w b ih =>
    rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    by_cases hk1 : k.val = 1
    · have h1n : 1 ≤ n := by have := k.isLt; omega
      have hkw : (w ++ [b]).length = w.length + 1 := by simp
      have hidx : (w ++ [b]).length - k.val = w.length := by omega
      rw [hidx, List.getElem?_append_right (le_refl w.length), Nat.sub_self, List.getElem?_cons_zero]
      constructor
      · rintro ⟨t, ht, hstep⟩
        simp only [nthFromLastNFA] at hstep
        by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte] at hstep
          cases b with
          | false =>
            simp only [Set.mem_singleton_iff] at hstep
            have hv := congrArg Fin.val hstep
            dsimp at hv
            omega
          | true =>
            exact ⟨by omega, rfl⟩
        · simp only [ht0, ↓reduceIte] at hstep
          split_ifs at hstep with hlt
          · simp only [Set.mem_singleton_iff] at hstep
            have hv := congrArg Fin.val hstep
            dsimp at hv
            omega
          · exact False.elim hstep
      · rintro ⟨_, hb⟩
        cases b with
        | false => cases hb
        | true =>
          refine ⟨⟨0, Nat.succ_pos n⟩, nthFromLastNFA_zero_mem n w, ?_⟩
          simp only [nthFromLastNFA, ite_true, h1n, ↓reduceDIte,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inr (Fin.ext (by dsimp; exact hk1))
    · have hk2 : 2 ≤ k.val := by omega
      have hklt : k.val < n + 1 := k.isLt
      have hpred : (⟨k.val - 1, by omega⟩ : Fin (n + 1)) ∈ (nthFromLastNFA n).eval w ↔
          k.val - 1 ≤ w.length ∧ w[w.length - (k.val - 1)]? = some true :=
        ih ⟨k.val - 1, by omega⟩ (by dsimp; omega)
      constructor
      · rintro ⟨t, ht, hstep⟩
        simp only [nthFromLastNFA] at hstep
        by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte] at hstep
          cases b with
          | false =>
            simp only [Set.mem_singleton_iff] at hstep
            have hv := congrArg Fin.val hstep
            dsimp at hv
            omega
          | true =>
            split_ifs at hstep with h1n
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
              rcases hstep with h0 | h1
              · have hv := congrArg Fin.val h0; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
            · simp only [Set.mem_singleton_iff] at hstep
              have hv := congrArg Fin.val hstep; dsimp at hv; omega
        · simp only [ht0, ↓reduceIte] at hstep
          split_ifs at hstep with hlt
          · simp only [Set.mem_singleton_iff] at hstep
            have hv := congrArg Fin.val hstep
            dsimp at hv
            have hteq : t = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hteq] at ht
            obtain ⟨hlen, hget⟩ := hpred.mp ht
            refine ⟨by simp; omega, ?_⟩
            have hidx : w.length + 1 - k.val < w.length := by omega
            have hidx_eq : w.length + 1 - k.val = w.length - (k.val - 1) := by omega
            rw [List.length_append, List.length_singleton, List.getElem?_append_left hidx, hidx_eq]
            exact hget
          · exact False.elim hstep
      · rintro ⟨hlen, hget⟩
        simp only [List.length_append, List.length_singleton] at hlen hget
        have hidx : w.length + 1 - k.val < w.length := by omega
        have hidx_eq : w.length + 1 - k.val = w.length - (k.val - 1) := by omega
        rw [List.getElem?_append_left hidx, hidx_eq] at hget
        have ht : (⟨k.val - 1, by omega⟩ : Fin (n + 1)) ∈ (nthFromLastNFA n).eval w :=
          hpred.mpr ⟨by omega, hget⟩
        refine ⟨⟨k.val - 1, by omega⟩, ht, ?_⟩
        simp only [nthFromLastNFA]
        have hne0 : ¬ ((⟨k.val - 1, by omega⟩ : Fin (n + 1)).val = 0) := by dsimp; omega
        have hle : (⟨k.val - 1, by omega⟩ : Fin (n + 1)).val + 1 ≤ n := by dsimp; omega
        simp only [hne0, ↓reduceIte, hle, ↓reduceDIte, Set.mem_singleton_iff]
        exact Fin.ext (by dsimp; omega)

/-- `nthFromLastNFA n` recognizes `nthFromLastLang n` for every `n ≥ 1`. -/
theorem nthFromLastNFA_accepts (n : ℕ) (hn : 1 ≤ n) :
    (nthFromLastNFA n).accepts = nthFromLastLang n := by
  ext w
  change (∃ s ∈ ({⟨n, Nat.lt_succ_self n⟩} : Set (Fin (n + 1))), s ∈ (nthFromLastNFA n).eval w) ↔
    n ≤ w.length ∧ w[w.length - n]? = some true
  simp only [Set.mem_singleton_iff, exists_eq_left]
  exact nthFromLastNFA_mem_eval n w ⟨n, Nat.lt_succ_self n⟩ hn

/-- Convert a Boolean function `f : Fin n → Bool` to its length-`n` list of bits. -/
def bitsOfFn {n : ℕ} (f : Fin n → Bool) : List Bool :=
  List.ofFn f

/-- Every finite DFA accepting `nthFromLastLang n` (`n ≥ 1`) requires at least `2^n` states,
whereas `nthFromLastNFA n` has `n + 1` states. -/
theorem nthFromLast_dfa_lower_bound (n : ℕ) (_hn : 1 ≤ n)
    {Q : Type*} [Fintype Q] (D : DFA Bool Q) (hD : D.accepts = nthFromLastLang n) :
    2 ^ n ≤ dfaSize D := by
  have hcard : Fintype.card (Fin n → Bool) ≤ dfaSize D := by
    refine myhill_nerode_dfa_card_lower_bound (nthFromLastLang n) D hD bitsOfFn ?_
    intro f g hne
    have hex : ∃ i : Fin n, f i ≠ g i := by
      by_contra hall
      apply hne
      funext i
      by_contra hfg
      exact hall ⟨i, hfg⟩
    obtain ⟨i, hi⟩ := hex
    refine ⟨List.replicate i.val false, ?_⟩
    have hmem : ∀ h : Fin n → Bool,
        bitsOfFn h ++ List.replicate i.val false ∈ nthFromLastLang n ↔ h i = true := by
      intro h
      change n ≤ (bitsOfFn h ++ List.replicate i.val false).length ∧
          (bitsOfFn h ++ List.replicate i.val false)[
            (bitsOfFn h ++ List.replicate i.val false).length - n]? = some true ↔ h i = true
      simp only [bitsOfFn, List.length_append, List.length_ofFn, List.length_replicate]
      have hlen : n ≤ n + i.val := Nat.le_add_right _ _
      have hsub : n + i.val - n = i.val := Nat.add_sub_cancel_left n i.val
      rw [hsub, List.getElem?_append_left (by simp [i.isLt]), List.getElem?_ofFn]
      simp [hlen, i.isLt]
    rw [hmem f, hmem g]
    cases hf : f i <;> cases hg : g i <;> simp_all
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard

/-! ## Section 3: Regular-Expression-to-DFA `2^{O(n)}` Upper and `2^n` Lower Bounds -/

/-- State type of the ε-free NFA compiled from a regular expression. -/
def RegexState {α : Type*} : RegularExpression α → Type
  | .zero => Empty
  | .epsilon => Unit
  | .char _ => Bool
  | .plus r₁ r₂ => RegexState r₁ ⊕ RegexState r₂
  | .comp r₁ r₂ => RegexState r₁ ⊕ RegexState r₂
  | .star r => Option (RegexState r)

/-- `Fintype` instance for `RegexState r`. -/
instance regexStateFintype {α : Type*} : (r : RegularExpression α) → Fintype (RegexState r)
  | .zero => inferInstanceAs (Fintype Empty)
  | .epsilon => inferInstanceAs (Fintype Unit)
  | .char _ => inferInstanceAs (Fintype Bool)
  | .plus r₁ r₂ =>
      letI := regexStateFintype r₁
      letI := regexStateFintype r₂
      inferInstanceAs (Fintype (RegexState r₁ ⊕ RegexState r₂))
  | .comp r₁ r₂ =>
      letI := regexStateFintype r₁
      letI := regexStateFintype r₂
      inferInstanceAs (Fintype (RegexState r₁ ⊕ RegexState r₂))
  | .star r =>
      letI := regexStateFintype r
      inferInstanceAs (Fintype (Option (RegexState r)))

/-- State count of `RegexState r` is at most `2 * regexSize r`. -/
theorem regexState_card_le {α : Type*} (r : RegularExpression α) :
    Fintype.card (RegexState r) ≤ 2 * regexSize r := by
  induction r with
  | zero =>
      change Fintype.card Empty ≤ 2 * 1
      simp
  | epsilon =>
      change Fintype.card Unit ≤ 2 * 1
      simp
  | char _ =>
      change Fintype.card Bool ≤ 2 * 1
      simp
  | plus r₁ r₂ ih₁ ih₂ =>
      change Fintype.card (RegexState r₁ ⊕ RegexState r₂) ≤ _
      rw [Fintype.card_sum]
      simp only [regexSize]
      omega
  | comp r₁ r₂ ih₁ ih₂ =>
      change Fintype.card (RegexState r₁ ⊕ RegexState r₂) ≤ _
      rw [Fintype.card_sum]
      simp only [regexSize]
      omega
  | star r ih =>
      change Fintype.card (Option (RegexState r)) ≤ _
      rw [Fintype.card_option]
      simp only [regexSize]
      omega

/-- Helper: evaluating any NFA from the empty state set yields `∅`. -/
theorem nfa_evalFrom_empty {α Q : Type*} (M : NFA α Q) (w : List α) :
    M.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [NFA.evalFrom_cons, NFA.stepSet_empty, ih]

/-- Disjoint union of two NFAs accepting the sum `M₁.accepts + M₂.accepts`. -/
def nfaUnion {α Q₁ Q₂ : Type*} (M₁ : NFA α Q₁) (M₂ : NFA α Q₂) : NFA α (Q₁ ⊕ Q₂) where
  step s a :=
    match s with
    | .inl q => Sum.inl '' M₁.step q a
    | .inr q => Sum.inr '' M₂.step q a
  start := Sum.inl '' M₁.start ∪ Sum.inr '' M₂.start
  accept := Sum.inl '' M₁.accept ∪ Sum.inr '' M₂.accept

/-- `nfaUnion` preserves `evalFrom` on left states. -/
theorem nfaUnion_evalFrom_inl {α Q₁ Q₂ : Type*} (M₁ : NFA α Q₁) (M₂ : NFA α Q₂)
    (S : Set Q₁) (w : List α) :
    (nfaUnion M₁ M₂).evalFrom (Sum.inl '' S) w = Sum.inl '' M₁.evalFrom S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons, ← ih]
    congr 1
    ext x
    simp only [NFA.mem_stepSet, nfaUnion, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, ⟨t, ht, rfl⟩⟩
      exact ⟨t, ⟨q, hq, ht⟩, rfl⟩
    · rintro ⟨t, ⟨q, hq, ht⟩, rfl⟩
      exact ⟨Sum.inl q, ⟨q, hq, rfl⟩, ⟨t, ht, rfl⟩⟩

/-- `nfaUnion` preserves `evalFrom` on right states. -/
theorem nfaUnion_evalFrom_inr {α Q₁ Q₂ : Type*} (M₁ : NFA α Q₁) (M₂ : NFA α Q₂)
    (S : Set Q₂) (w : List α) :
    (nfaUnion M₁ M₂).evalFrom (Sum.inr '' S) w = Sum.inr '' M₂.evalFrom S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons, ← ih]
    congr 1
    ext x
    simp only [NFA.mem_stepSet, nfaUnion, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, ⟨t, ht, rfl⟩⟩
      exact ⟨t, ⟨q, hq, ht⟩, rfl⟩
    · rintro ⟨t, ⟨q, hq, ht⟩, rfl⟩
      exact ⟨Sum.inr q, ⟨q, hq, rfl⟩, ⟨t, ht, rfl⟩⟩

/-- `nfaUnion M₁ M₂` accepts `M₁.accepts + M₂.accepts`. -/
theorem nfaUnion_accepts {α Q₁ Q₂ : Type*} (M₁ : NFA α Q₁) (M₂ : NFA α Q₂) :
    (nfaUnion M₁ M₂).accepts = M₁.accepts + M₂.accepts := by
  ext w
  have hev : (nfaUnion M₁ M₂).eval w = Sum.inl '' M₁.eval w ∪ Sum.inr '' M₂.eval w := by
    change (nfaUnion M₁ M₂).evalFrom (Sum.inl '' M₁.start ∪ Sum.inr '' M₂.start) w = _
    rw [NFA.evalFrom_union, nfaUnion_evalFrom_inl, nfaUnion_evalFrom_inr]
    rfl
  change (∃ s ∈ Sum.inl '' M₁.accept ∪ Sum.inr '' M₂.accept, s ∈ (nfaUnion M₁ M₂).eval w) ↔
    w ∈ M₁.accepts ∨ w ∈ M₂.accepts
  rw [hev]
  constructor
  · rintro ⟨s, (⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩), hmem⟩
    · rcases hmem with ⟨t₁, ht₁, hEq⟩ | ⟨_, _, hEq⟩
      · exact Or.inl ⟨q₁, hq₁, Sum.inl.inj hEq ▸ ht₁⟩
      · cases hEq
    · rcases hmem with ⟨_, _, hEq⟩ | ⟨t₂, ht₂, hEq⟩
      · cases hEq
      · exact Or.inr ⟨q₂, hq₂, Sum.inr.inj hEq ▸ ht₂⟩
  · rintro (⟨q₁, hq₁, hm₁⟩ | ⟨q₂, hq₂, hm₂⟩)
    · exact ⟨Sum.inl q₁, Or.inl ⟨q₁, hq₁, rfl⟩, Or.inl ⟨q₁, hm₁, rfl⟩⟩
    · exact ⟨Sum.inr q₂, Or.inr ⟨q₂, hq₂, rfl⟩, Or.inr ⟨q₂, hm₂, rfl⟩⟩

/-- ε-free concatenation of two NFAs accepting `M₁.accepts * M₂.accepts`. -/
def nfaComp {α Q₁ Q₂ : Type*} (M₁ : NFA α Q₁) (M₂ : NFA α Q₂) : NFA α (Q₁ ⊕ Q₂) where
  step s a :=
    match s with
    | .inl q =>
        Sum.inl '' M₁.step q a ∪
          { x | (∃ t ∈ M₁.step q a, t ∈ M₁.accept) ∧ ∃ r ∈ M₂.start, x = Sum.inr r }
    | .inr q => Sum.inr '' M₂.step q a
  start := Sum.inl '' M₁.start ∪ { x | [] ∈ M₁.accepts ∧ ∃ r ∈ M₂.start, x = Sum.inr r }
  accept := Sum.inr '' M₂.accept ∪ { x | [] ∈ M₂.accepts ∧ ∃ q ∈ M₁.accept, x = Sum.inl q }

/-- Right states in `nfaComp M₁ M₂` stay on the right and evolve as `M₂`. -/
theorem nfaComp_evalFrom_inr {α Q₁ Q₂ : Type*} (M₁ : NFA α Q₁) (M₂ : NFA α Q₂)
    (S : Set Q₂) (w : List α) :
    (nfaComp M₁ M₂).evalFrom (Sum.inr '' S) w = Sum.inr '' M₂.evalFrom S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons, ← ih]
    congr 1
    ext x
    simp only [NFA.mem_stepSet, nfaComp, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, ⟨t, ht, rfl⟩⟩
      exact ⟨t, ⟨q, hq, ht⟩, rfl⟩
    · rintro ⟨t, ⟨q, hq, ht⟩, rfl⟩
      exact ⟨Sum.inr q, ⟨q, hq, rfl⟩, ⟨t, ht, rfl⟩⟩

/-- Left states in `nfaComp M₁ M₂` track `M₁` on the left and jump to `M₂.start` whenever `M₁`
reaches an accepting state on a nonempty prefix. -/
theorem nfaComp_evalFrom_inl {α Q₁ Q₂ : Type*} (M₁ : NFA α Q₁) (M₂ : NFA α Q₂)
    (S : Set Q₁) (w : List α) :
    (nfaComp M₁ M₂).evalFrom (Sum.inl '' S) w =
      Sum.inl '' M₁.evalFrom S w ∪
        { x | ∃ u v : List α, u ++ v = w ∧ u ≠ [] ∧
          u ∈ M₁.acceptsFrom S ∧ ∃ q ∈ M₂.eval v, x = Sum.inr q } := by
  induction w generalizing S with
  | nil =>
    ext x
    simp only [NFA.evalFrom_nil, Set.mem_union]
    constructor
    · exact Or.inl
    · rintro (h | ⟨u, v, huv, hne, _⟩)
      · exact h
      · exact False.elim (hne (List.append_eq_nil_iff.mp huv).1)
  | cons a w ih =>
    have hstep : (nfaComp M₁ M₂).stepSet (Sum.inl '' S) a =
        Sum.inl '' M₁.stepSet S a ∪
          { x | (∃ t ∈ M₁.stepSet S a, t ∈ M₁.accept) ∧ ∃ r ∈ M₂.start, x = Sum.inr r } := by
      ext x
      simp only [NFA.mem_stepSet, nfaComp, Set.mem_union, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, (⟨t, ht, rfl⟩ | ⟨⟨t, ht, hacc⟩, r, hr, rfl⟩)⟩
        · exact Or.inl ⟨t, ⟨q, hq, ht⟩, rfl⟩
        · exact Or.inr ⟨⟨t, ⟨q, hq, ht⟩, hacc⟩, r, hr, rfl⟩
      · rintro (⟨t, ⟨q, hq, ht⟩, rfl⟩ | ⟨⟨t, ⟨q, hq, ht⟩, hacc⟩, r, hr, rfl⟩)
        · exact ⟨Sum.inl q, ⟨q, hq, rfl⟩, Or.inl ⟨t, ht, rfl⟩⟩
        · exact ⟨Sum.inl q, ⟨q, hq, rfl⟩, Or.inr ⟨⟨t, ht, hacc⟩, r, hr, rfl⟩⟩
    rw [NFA.evalFrom_cons, hstep, NFA.evalFrom_union, ih]
    have hright : (nfaComp M₁ M₂).evalFrom
        { x | (∃ t ∈ M₁.stepSet S a, t ∈ M₁.accept) ∧ ∃ r ∈ M₂.start, x = Sum.inr r } w =
        { x | (∃ t ∈ M₁.stepSet S a, t ∈ M₁.accept) ∧ ∃ q ∈ M₂.eval w, x = Sum.inr q } := by
      by_cases hacc : ∃ t ∈ M₁.stepSet S a, t ∈ M₁.accept
      · have heq : { x : Q₁ ⊕ Q₂ | (∃ t ∈ M₁.stepSet S a, t ∈ M₁.accept) ∧
            ∃ r ∈ M₂.start, x = Sum.inr r } = Sum.inr '' M₂.start := by
          ext x; simp [hacc, eq_comm]
        rw [heq, nfaComp_evalFrom_inr]
        ext x; simp [hacc, NFA.eval, eq_comm]
      · have heq : { x : Q₁ ⊕ Q₂ | (∃ t ∈ M₁.stepSet S a, t ∈ M₁.accept) ∧
            ∃ r ∈ M₂.start, x = Sum.inr r } = ∅ := by
          ext x; simp [hacc]
        rw [heq, nfa_evalFrom_empty]
        ext x; simp [hacc]
    rw [hright]
    ext x
    simp only [NFA.evalFrom_cons, Set.mem_union]
    constructor
    · rintro ((hL | ⟨u, v, huv, _, hu, q, hq, rfl⟩) | ⟨⟨t, ht, hacc⟩, q, hq, rfl⟩)
      · exact Or.inl hL
      · exact Or.inr ⟨a :: u, v, by simp [huv], List.cons_ne_nil _ _, hu, q, hq, rfl⟩
      · exact Or.inr ⟨[a], w, rfl, List.cons_ne_nil _ _, ⟨t, hacc, ht⟩, q, hq, rfl⟩
    · rintro (hL | ⟨u, v, huv, hne, hu, q, hq, rfl⟩)
      · exact Or.inl (Or.inl hL)
      · cases u with
        | nil => exact False.elim (hne rfl)
        | cons b u' =>
          simp only [List.cons_append, List.cons.injEq] at huv
          obtain ⟨rfl, rfl⟩ := huv
          cases u' with
          | nil =>
            obtain ⟨t, hacc, ht⟩ := hu
            exact Or.inr ⟨⟨t, ht, hacc⟩, q, hq, rfl⟩
          | cons c u'' =>
            exact Or.inl (Or.inr ⟨c :: u'', v, rfl, List.cons_ne_nil _ _, hu, q, hq, rfl⟩)

/-- `nfaComp M₁ M₂` accepts exactly `M₁.accepts * M₂.accepts`. -/
theorem nfaComp_accepts {α Q₁ Q₂ : Type*} (M₁ : NFA α Q₁) (M₂ : NFA α Q₂) :
    (nfaComp M₁ M₂).accepts = M₁.accepts * M₂.accepts := by
  ext w
  have hev : (nfaComp M₁ M₂).eval w =
      Sum.inl '' M₁.eval w ∪
        { x | ∃ u v : List α, u ++ v = w ∧ u ∈ M₁.accepts ∧ ∃ q ∈ M₂.eval v, x = Sum.inr q } := by
    change (nfaComp M₁ M₂).evalFrom
        (Sum.inl '' M₁.start ∪ { x | [] ∈ M₁.accepts ∧ ∃ r ∈ M₂.start, x = Sum.inr r }) w = _
    rw [NFA.evalFrom_union, nfaComp_evalFrom_inl]
    have hR : (nfaComp M₁ M₂).evalFrom
        { x | [] ∈ M₁.accepts ∧ ∃ r ∈ M₂.start, x = Sum.inr r } w =
        { x | [] ∈ M₁.accepts ∧ ∃ q ∈ M₂.eval w, x = Sum.inr q } := by
      by_cases h0 : [] ∈ M₁.accepts
      · have heq : { x : Q₁ ⊕ Q₂ | [] ∈ M₁.accepts ∧ ∃ r ∈ M₂.start, x = Sum.inr r } =
            Sum.inr '' M₂.start := by
          ext x; simp [h0, eq_comm]
        rw [heq, nfaComp_evalFrom_inr]
        ext x; simp [h0, NFA.eval, eq_comm]
      · have heq : { x : Q₁ ⊕ Q₂ | [] ∈ M₁.accepts ∧ ∃ r ∈ M₂.start, x = Sum.inr r } = ∅ := by
          ext x; simp [h0]
        rw [heq, nfa_evalFrom_empty]
        ext x; simp [h0]
    rw [hR]
    ext x
    simp only [Set.mem_union]
    constructor
    · rintro ((hL | ⟨u, v, huv, _, hu, q, hq, rfl⟩) | ⟨h0, q, hq, rfl⟩)
      · exact Or.inl hL
      · exact Or.inr ⟨u, v, huv, hu, q, hq, rfl⟩
      · exact Or.inr ⟨[], w, rfl, h0, q, hq, rfl⟩
    · rintro (hL | ⟨u, v, huv, hu, q, hq, rfl⟩)
      · exact Or.inl (Or.inl hL)
      · by_cases hu0 : u = []
        · subst hu0
          simp only [List.nil_append] at huv
          subst huv
          exact Or.inr ⟨hu, q, hq, rfl⟩
        · exact Or.inl (Or.inr ⟨u, v, huv, hu0, hu, q, hq, rfl⟩)
  change (∃ s ∈ Sum.inr '' M₂.accept ∪ { x | [] ∈ M₂.accepts ∧ ∃ q ∈ M₁.accept, x = Sum.inl q },
      s ∈ (nfaComp M₁ M₂).eval w) ↔ w ∈ M₁.accepts * M₂.accepts
  rw [hev, Language.mem_mul]
  constructor
  · rintro ⟨s, (⟨q₂, hq₂, rfl⟩ | ⟨h20, q₁, hq₁, rfl⟩), hmem⟩
    · rcases hmem with ⟨_, _, hEq⟩ | ⟨u, v, huv, hu, q, hq, hEq⟩
      · cases hEq
      · exact ⟨u, hu, v, ⟨q₂, hq₂, Sum.inr.inj hEq ▸ hq⟩, huv⟩
    · rcases hmem with ⟨t₁, ht₁, hEq⟩ | ⟨_, _, _, _, _, _, hEq⟩
      · exact ⟨w, ⟨q₁, hq₁, Sum.inl.inj hEq ▸ ht₁⟩, [], h20, List.append_nil w⟩
      · cases hEq
  · rintro ⟨u, hu, v, hv, rfl⟩
    by_cases hv0 : v = []
    · subst hv0
      obtain ⟨q₁, hq₁, hm₁⟩ := hu
      refine ⟨Sum.inl q₁, Or.inr ⟨hv, q₁, hq₁, rfl⟩, Or.inl ⟨q₁, ?_, rfl⟩⟩
      simpa using hm₁
    · obtain ⟨q₂, hq₂, hm₂⟩ := hv
      exact ⟨Sum.inr q₂, Or.inl ⟨q₂, hq₂, rfl⟩, Or.inr ⟨u, v, rfl, hu, q₂, hm₂, rfl⟩⟩

/-- ε-free Kleene star of an NFA using one fresh initial/accepting state `none`. -/
def nfaStar {α Q : Type*} (M : NFA α Q) : NFA α (Option Q) where
  step s a :=
    match s with
    | none => Option.some '' M.stepSet M.start a
    | some q =>
        Option.some '' M.step q a ∪
          { x | q ∈ M.accept ∧ ∃ t ∈ M.stepSet M.start a, x = some t }
  start := {none}
  accept := {none} ∪ Option.some '' M.accept

/-- Exact reachability characterization for `nfaStar M` on nonempty words. -/
theorem nfaStar_eval_cons {α Q : Type*} (M : NFA α Q) (a : α) (w : List α) :
    (nfaStar M).eval (a :: w) =
      Option.some '' { q | ∃ L : List (List α), (∀ u ∈ L, u ∈ M.accepts) ∧
        ∃ v : List α, v ≠ [] ∧ L.flatten ++ v = a :: w ∧ q ∈ M.eval v } := by
  induction w using List.reverseRecOn with
  | nil =>
    ext x
    rw [NFA.eval, NFA.evalFrom_singleton]
    have hstep0 : (nfaStar M).stepSet (nfaStar M).start a =
        Option.some '' M.stepSet M.start a := by
      simp [nfaStar]
    rw [hstep0]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, ⟨[], by simp, [a], List.cons_ne_nil _ _, rfl, hq⟩, rfl⟩
    · rintro ⟨q, ⟨L, _, v, hv, hflat, hqv⟩, rfl⟩
      have hlen := congrArg List.length hflat
      simp only [List.length_append, List.length_singleton] at hlen
      have hvpos : 1 ≤ v.length := by
        cases v with
        | nil => exact False.elim (hv rfl)
        | cons _ _ => simp
      have hL0 : L.flatten.length = 0 := by omega
      have hLf : L.flatten = [] := List.eq_nil_of_length_eq_zero hL0
      rw [hLf, List.nil_append] at hflat
      subst hflat
      exact ⟨q, hqv, rfl⟩
  | append_singleton w b ih =>
    have hcons : a :: (w ++ [b]) = (a :: w) ++ [b] := rfl
    rw [hcons, NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton]
    change (nfaStar M).stepSet ((nfaStar M).eval (a :: w)) b = _
    rw [ih]
    ext x
    simp only [NFA.mem_stepSet, nfaStar, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, ⟨L, hL, v, _, hflat, hqv⟩, rfl⟩,
          (⟨r, hr, rfl⟩ | ⟨hqacc, r, hr, rfl⟩)⟩
      · refine ⟨r, ⟨L, hL, v ++ [b], List.append_ne_nil_of_right_ne_nil v (List.cons_ne_nil _ _),
          by rw [← List.append_assoc, hflat], ?_⟩, rfl⟩
        rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
        exact ⟨q, hqv, hr⟩
      · refine ⟨r, ⟨L ++ [v], ?_, [b], List.cons_ne_nil _ _, ?_, ?_⟩, rfl⟩
        · intro u hu
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with huL | rfl
          · exact hL u huL
          · exact ⟨q, hqacc, hqv⟩
        · simp [List.flatten_append, hflat]
        · exact NFA.mem_stepSet.mpr hr
    · rintro ⟨r, ⟨L, hL, v, hv, hflat, hrv⟩, rfl⟩
      cases v using List.reverseRecOn with
      | nil => exact False.elim (hv rfl)
      | append_singleton v' c =>
        have h1 : (L.flatten ++ v') ++ [c] = (a :: w) ++ [b] := by
          simpa [List.append_assoc] using hflat
        have hc : c = b := by
          have := List.append_inj_right' h1 rfl
          exact (List.cons.inj this).1
        have hflat' : L.flatten ++ v' = a :: w := List.append_inj_left' h1 rfl
        subst hc
        cases v' with
        | nil =>
          simp only [List.append_nil] at hflat'
          have hrv' : r ∈ M.stepSet M.start c := by
            simpa [NFA.eval, NFA.evalFrom_singleton] using hrv
          have hex : ∀ (L₀ : List (List α)), (∀ z ∈ L₀, z ∈ M.accepts) → L₀.flatten = a :: w →
              ∃ (L₁ : List (List α)) (u : List α),
                (∀ z ∈ L₁, z ∈ M.accepts) ∧ u ∈ M.accepts ∧ u ≠ [] ∧
                L₁.flatten ++ u = a :: w := by
            intro L₀
            induction L₀ using List.reverseRecOn with
            | nil => intro _ hf; simp at hf
            | append_singleton L₁ u ihL =>
              intro hL₀ hf
              by_cases hu : u = []
              · subst hu
                simp only [List.flatten_append, List.flatten_singleton, List.append_nil] at hf
                exact ihL (fun z hz => hL₀ z (List.mem_append_left _ hz)) hf
              · refine ⟨L₁, u, fun z hz => hL₀ z (List.mem_append_left _ hz),
                  hL₀ u (by simp), hu, ?_⟩
                simpa [List.flatten_append] using hf
          obtain ⟨L₁, u, hL₁, ⟨q', hq'acc, hq'u⟩, hune, huflat⟩ := hex L hL hflat'
          exact ⟨some q', ⟨q', ⟨L₁, hL₁, u, hune, huflat, hq'u⟩, rfl⟩,
            Or.inr ⟨hq'acc, r, NFA.mem_stepSet.mp hrv', rfl⟩⟩
        | cons d v'' =>
          rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet] at hrv
          obtain ⟨q, hq, hr⟩ := hrv
          exact ⟨some q, ⟨q, ⟨L, hL, d :: v'', List.cons_ne_nil _ _, hflat', hq⟩, rfl⟩,
            Or.inl ⟨r, hr, rfl⟩⟩

/-- `nfaStar M` accepts exactly `(M.accepts)∗`. -/
theorem nfaStar_accepts {α Q : Type*} (M : NFA α Q) :
    (nfaStar M).accepts = (M.accepts)∗ := by
  ext w
  cases w with
  | nil =>
    change (∃ s ∈ ({none} ∪ Option.some '' M.accept : Set (Option Q)),
        s ∈ ({none} : Set (Option Q))) ↔ [] ∈ (M.accepts)∗
    exact ⟨fun _ => Language.mem_kstar.mpr ⟨[], rfl, by simp⟩,
      fun _ => ⟨none, Or.inl rfl, rfl⟩⟩
  | cons a w =>
    change (∃ s ∈ ({none} ∪ Option.some '' M.accept : Set (Option Q)),
        s ∈ (nfaStar M).eval (a :: w)) ↔ a :: w ∈ (M.accepts)∗
    rw [nfaStar_eval_cons, Language.mem_kstar]
    constructor
    · rintro ⟨s, hsacc, ⟨q, ⟨L, hL, v, _, hflat, hqv⟩, rfl⟩⟩
      rcases hsacc with hnone | ⟨q', hq'acc, hEq⟩
      · simp at hnone
      · have hqq : q = q' := Option.some.inj hEq.symm
        subst hqq
        refine ⟨L ++ [v], by simp [List.flatten_append, hflat], ?_⟩
        intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with huL | rfl
        · exact hL u huL
        · exact ⟨q, hq'acc, hqv⟩
    · rintro ⟨L, hflat, hL⟩
      have hex : ∀ (L₀ : List (List α)), (∀ u ∈ L₀, u ∈ M.accepts) → a :: w = L₀.flatten →
          ∃ (L₁ : List (List α)) (v : List α),
            (∀ u ∈ L₁, u ∈ M.accepts) ∧ v ∈ M.accepts ∧ v ≠ [] ∧ L₁.flatten ++ v = a :: w := by
        intro L₀
        induction L₀ using List.reverseRecOn with
        | nil => intro _ hf; simp at hf
        | append_singleton L₁ v ihL =>
          intro hL₀ hf
          by_cases hv : v = []
          · subst hv
            simp only [List.flatten_append, List.flatten_singleton, List.append_nil] at hf
            exact ihL (fun u hu => hL₀ u (List.mem_append_left _ hu)) hf
          · refine ⟨L₁, v, fun u hu => hL₀ u (List.mem_append_left _ hu),
              hL₀ v (by simp), hv, ?_⟩
            simpa [List.flatten_append] using hf.symm
      obtain ⟨L₁, v, hL₁, ⟨q, hqacc, hqv⟩, hvne, hflat'⟩ := hex L hL hflat
      exact ⟨some q, Or.inr ⟨q, hqacc, rfl⟩, ⟨q, ⟨L₁, hL₁, v, hvne, hflat', hqv⟩, rfl⟩⟩

/-- ε-free NFA compiled structurally from a regular expression `r`. -/
def regexToNFA {α : Type*} [DecidableEq α] : (r : RegularExpression α) → NFA α (RegexState r)
  | .zero => { step := fun s _ => Empty.elim s, start := ∅, accept := ∅ }
  | .epsilon => { step := fun _ _ => ∅, start := {()}, accept := {()} }
  | .char a =>
      { step := fun (s : Bool) b => if s = false ∧ b = a then {true} else ∅,
        start := {false},
        accept := {true} }
  | .plus r₁ r₂ => nfaUnion (regexToNFA r₁) (regexToNFA r₂)
  | .comp r₁ r₂ => nfaComp (regexToNFA r₁) (regexToNFA r₂)
  | .star r => nfaStar (regexToNFA r)

/-- Soundness and completeness of `regexToNFA`: `(regexToNFA r).accepts = r.matches'`. -/
theorem regexToNFA_correct {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    (regexToNFA r).accepts = r.matches' := by
  induction r with
  | zero =>
    ext w
    change (∃ s ∈ (∅ : Set Empty), s ∈ (regexToNFA .zero).eval w) ↔ False
    simp
  | epsilon =>
    ext w
    cases w with
    | nil =>
      change (∃ s ∈ ({()} : Set Unit), s ∈ ({()} : Set Unit)) ↔ ([] : List α) ∈ (1 : Language α)
      simp [Language.mem_one]
    | cons a w =>
      change (∃ s ∈ ({()} : Set Unit),
          s ∈ (regexToNFA (.epsilon : RegularExpression α)).evalFrom
            ((regexToNFA (.epsilon : RegularExpression α)).stepSet {()} a) w) ↔
        a :: w ∈ (1 : Language α)
      have h0 : (regexToNFA (.epsilon : RegularExpression α)).stepSet {()} a = ∅ := by
        ext s; simp [NFA.mem_stepSet, regexToNFA]
      rw [h0, nfa_evalFrom_empty]
      simp only [Language.mem_one, List.cons_ne_nil, iff_false, not_exists, not_and]
      intro _ _ hmem
      exact hmem
  | char a =>
    ext w
    cases w with
    | nil =>
      change (∃ s ∈ ({true} : Set Bool), s ∈ ({false} : Set Bool)) ↔ ([] : List α) = [a]
      simp
    | cons b w =>
      cases w with
      | nil =>
        let M : NFA α Bool := regexToNFA (.char a)
        change (∃ s ∈ ({true} : Set Bool), s ∈ M.stepSet {false} b) ↔ [b] = [a]
        simp only [Set.mem_singleton_iff, exists_eq_left, List.cons.injEq, and_true]
        rw [NFA.mem_stepSet]
        simp only [Set.mem_singleton_iff, exists_eq_left, M, regexToNFA, true_and]
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte, iff_true]
          rfl
        · simp only [hba, ↓reduceIte, iff_false]
          intro hmem; exact hmem
      | cons c w =>
        have hstep : (regexToNFA (.char a)).stepSet
            ((regexToNFA (.char a)).stepSet {false} b) c = ∅ := by
          ext s
          change s ∈ (regexToNFA (.char a)).stepSet
              ((regexToNFA (.char a)).stepSet {false} b) c ↔ False
          rw [NFA.mem_stepSet]
          simp only [iff_false, not_exists, not_and]
          intro t ht
          rw [NFA.mem_stepSet] at ht
          obtain ⟨u, hu, ht⟩ := ht
          have hu' : u = false := hu
          subst hu'
          change t ∈ (if false = false ∧ b = a then ({true} : Set Bool) else ∅) at ht
          split_ifs at ht with hba
          · have ht' : t = true := ht
            subst ht'
            change ¬ (s ∈ (if true = false ∧ c = a then ({true} : Set Bool) else ∅))
            simp only [Bool.true_eq_false, false_and, ↓reduceIte]
            intro hmem; exact hmem
          · exact False.elim ht
        change (∃ s ∈ ({true} : Set Bool),
            s ∈ (regexToNFA (.char a)).evalFrom
              ((regexToNFA (.char a)).stepSet ((regexToNFA (.char a)).stepSet {false} b) c) w) ↔
          b :: c :: w = [a]
        rw [hstep, nfa_evalFrom_empty]
        simp only [Set.mem_singleton_iff, exists_eq_left, List.cons.injEq, List.cons_ne_nil,
          and_false, iff_false]
        intro hmem; exact hmem
  | plus r₁ r₂ ih₁ ih₂ =>
    change (nfaUnion (regexToNFA r₁) (regexToNFA r₂)).accepts = _
    rw [nfaUnion_accepts, ih₁, ih₂]
    rfl
  | comp r₁ r₂ ih₁ ih₂ =>
    change (nfaComp (regexToNFA r₁) (regexToNFA r₂)).accepts = _
    rw [nfaComp_accepts, ih₁, ih₂]
    rfl
  | star r ih =>
    change (nfaStar (regexToNFA r)).accepts = _
    rw [nfaStar_accepts, ih]
    rfl

/-- **`RegExp → DFA` `2^{O(n)}` Upper Bound:** every regular expression `r` has an equivalent DFA
with at most `2 ^ (2 * regexSize r)` states. -/
theorem regex_to_dfa_upper_bound {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q),
      D.accepts = r.matches' ∧ dfaSize D ≤ 2 ^ (2 * regexSize r) := by
  obtain ⟨Q, hQ, D, hacc, hsz⟩ := powerset_dfa_size_upper_bound (regexToNFA r)
  refine ⟨Q, hQ, D, hacc.trans (regexToNFA_correct r), ?_⟩
  rw [hsz]
  exact Nat.pow_le_pow_right (by omega) (regexState_card_le r)

/-- Any-bit regular expression `(false + true)`. -/
def anyBitRegex : RegularExpression Bool :=
  .plus (.char false) (.char true)

/-- Regular expression for `anyBit^k` (`k` arbitrary Boolean symbols). -/
def anyBitPowRegex : ℕ → RegularExpression Bool
  | 0 => .epsilon
  | k + 1 => .comp anyBitRegex (anyBitPowRegex k)

/-- Exact language of `anyBitPowRegex k`: all bitstrings of length `k`. -/
theorem anyBitPowRegex_matches (k : ℕ) :
    (anyBitPowRegex k).matches' = ({ w : List Bool | w.length = k } : Language Bool) := by
  induction k with
  | zero =>
    ext w
    change w ∈ (1 : Language Bool) ↔ w.length = 0
    simp [Language.mem_one]
  | succ k ih =>
    ext w
    change w ∈ anyBitRegex.matches' * (anyBitPowRegex k).matches' ↔ w.length = k + 1
    rw [Language.mem_mul, ih]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      change u = [false] ∨ u = [true] at hu
      change v.length = k at hv
      rcases hu with rfl | rfl <;> simp [hv]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b bs =>
        have hbs : bs.length = k := by simpa using hlen
        cases b
        · exact ⟨[false], Or.inl rfl, bs, hbs, rfl⟩
        · exact ⟨[true], Or.inr rfl, bs, hbs, rfl⟩

/-- Regular expression `(false + true)* · true · (false + true)^(n - 1)` for `nthFromLastLang n`. -/
def nthFromLastRegex (n : ℕ) : RegularExpression Bool :=
  .comp (.star anyBitRegex) (.comp (.char true) (anyBitPowRegex (n - 1)))

/-- `nthFromLastRegex n` has linear AST size `4 * n + 4` (for `n ≥ 1`). -/
theorem nthFromLastRegex_size (n : ℕ) (hn : 1 ≤ n) :
    regexSize (nthFromLastRegex n) = 4 * n + 4 := by
  have hpow : ∀ k : ℕ, regexSize (anyBitPowRegex k) = 4 * k + 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [anyBitPowRegex, regexSize, anyBitRegex]
      omega
  have h1 : regexSize (nthFromLastRegex n) = 1 + (1 + 3) + (1 + 1 + (4 * (n - 1) + 1)) := by
    simp only [nthFromLastRegex, regexSize, anyBitRegex, hpow]
  rw [h1]
  omega

/-- `nthFromLastRegex n` matches exactly `nthFromLastLang n` for `n ≥ 1`. -/
theorem nthFromLastRegex_matches (n : ℕ) (hn : 1 ≤ n) :
    (nthFromLastRegex n).matches' = nthFromLastLang n := by
  have hstar : (RegularExpression.star anyBitRegex).matches' = (Set.univ : Language Bool) := by
    ext w
    change w ∈ (anyBitRegex.matches')∗ ↔ True
    rw [Language.mem_kstar, iff_true]
    refine ⟨w.map (fun b => [b]), ?_, ?_⟩
    · induction w with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons, List.flatten_cons, List.singleton_append]
        exact congrArg (b :: ·) ih
    · intro u hu
      simp only [List.mem_map] at hu
      obtain ⟨b, _, rfl⟩ := hu
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
  ext w
  change w ∈ (RegularExpression.star anyBitRegex).matches' *
      ((RegularExpression.char true).matches' * (anyBitPowRegex (n - 1)).matches') ↔
    n ≤ w.length ∧ w[w.length - n]? = some true
  rw [Language.mem_mul, hstar]
  constructor
  · rintro ⟨u, _, v, hv, rfl⟩
    rw [Language.mem_mul, anyBitPowRegex_matches] at hv
    obtain ⟨t, ht, z, hz, rfl⟩ := hv
    change t = [true] at ht
    change z.length = n - 1 at hz
    subst ht
    simp only [List.singleton_append]
    refine ⟨by simp [hz]; omega, ?_⟩
    have hidx : (u ++ true :: z).length - n = u.length := by simp [hz]; omega
    rw [hidx]
    simp
  · rintro ⟨hlen, hget⟩
    let u := w.take (w.length - n)
    let z := w.drop (w.length - n + 1)
    have hlt : w.length - n < w.length := by omega
    have hw : w = u ++ true :: z := by
      have h1 := (List.take_append_drop (w.length - n) w).symm
      have h2 : w.drop (w.length - n) = w[w.length - n] :: w.drop (w.length - n + 1) :=
        List.drop_eq_getElem_cons hlt
      have h3 : w[w.length - n] = true := by
        rw [List.getElem?_eq_getElem hlt] at hget
        exact Option.some.inj hget
      rw [h2, h3] at h1
      exact h1
    refine ⟨u, trivial, true :: z, ?_, hw.symm⟩
    rw [Language.mem_mul, anyBitPowRegex_matches]
    refine ⟨[true], rfl, z, ?_, rfl⟩
    change z.length = n - 1
    simp only [z, List.length_drop]
    omega

/-- **Exponential `RegExp → DFA` Lower Bound:** `nthFromLastRegex n` has linear size `4n + 4` yet
every equivalent DFA requires at least `2^n` states. -/
theorem regex_to_dfa_exp_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    regexSize (nthFromLastRegex n) = 4 * n + 4 ∧
    ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (nthFromLastRegex n).matches' → 2 ^ n ≤ dfaSize D := by
  refine ⟨nthFromLastRegex_size n hn, fun Q _ D hD => ?_⟩
  exact nthFromLast_dfa_lower_bound n hn D (hD.trans (nthFromLastRegex_matches n hn))

/-! ## Section 4: `k`-DFA Intersection, Exact `2^n` Reversal, and Exponential `CFG → DFA` -/

/-- Unary-length modular DFA with `m` states (`m ≥ 1`) accepting `{ w | m ∣ w.length }`. -/
def modLenDFA (m : ℕ) (hm : 1 ≤ m) : DFA Bool (Fin m) where
  step q _ := ⟨(q.val + 1) % m, Nat.mod_lt _ hm⟩
  start := ⟨0, hm⟩
  accept := {⟨0, hm⟩}

/-- Evaluation of `modLenDFA m` tracks `w.length % m`. -/
theorem modLenDFA_evalFrom (m : ℕ) (hm : 1 ≤ m) (s : Fin m) (w : List Bool) :
    ((modLenDFA m hm).evalFrom s w).val = (s.val + w.length) % m := by
  induction w generalizing s with
  | nil => simp [Nat.mod_eq_of_lt s.isLt]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih]
    simp only [modLenDFA, List.length_cons, Nat.mod_add_mod]
    congr 1
    omega

/-- `modLenDFA m` accepts exactly `{ w : List Bool | m ∣ w.length }`. -/
theorem modLenDFA_accepts (m : ℕ) (hm : 1 ≤ m) (w : List Bool) :
    w ∈ (modLenDFA m hm).accepts ↔ m ∣ w.length := by
  change (modLenDFA m hm).evalFrom ⟨0, hm⟩ w = ⟨0, hm⟩ ↔ m ∣ w.length
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [modLenDFA_evalFrom] at hv
    simp only [zero_add] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  · intro hdvd
    apply Fin.ext
    rw [modLenDFA_evalFrom]
    simpa using Nat.mod_eq_zero_of_dvd hdvd

/-- Any finite DFA accepting `{ w : List Bool | M ∣ w.length }` (`M ≥ 1`) requires at least `M`
states. -/
theorem modLen_dfa_lower_bound (M : ℕ) (_hM : 1 ≤ M)
    {Q : Type*} [Fintype Q] (D : DFA Bool Q)
    (hD : D.accepts = ({ w : List Bool | M ∣ w.length } : Language Bool)) :
    M ≤ dfaSize D := by
  refine myhill_nerode_dfa_lower_bound { w : List Bool | M ∣ w.length } D hD M
    (fun i : Fin M => List.replicate i.val true) ?_
  intro i j hij
  refine ⟨List.replicate (M - i.val) true, ?_⟩
  change (M ∣ (List.replicate i.val true ++ List.replicate (M - i.val) true).length) ↔
    ¬ (M ∣ (List.replicate j.val true ++ List.replicate (M - i.val) true).length)
  simp only [List.length_append, List.length_replicate]
  have h1 : M ∣ i.val + (M - i.val) := by
    rw [Nat.add_sub_of_le (le_of_lt i.isLt)]
  simp only [h1, true_iff]
  intro h2
  have hmod2 : (j.val + (M - i.val)) % M = 0 := Nat.mod_eq_zero_of_dvd h2
  have hlti := i.isLt
  have hltj := j.isLt
  rcases Nat.lt_or_ge (j.val + (M - i.val)) M with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hmod2
    omega
  · have hlt' : j.val + (M - i.val) - M < M := by omega
    have hrem : (j.val + (M - i.val)) % M = j.val + (M - i.val) - M := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']
    rw [hrem] at hmod2
    exact hij (Fin.ext (by omega))

/-- **`k`-DFA Intersection Product Lower Bound (`∏ m_i`):** given `k` pairwise-coprime positive
moduli `m : Fin k → ℕ`, the `k` automata `modLenDFA (m i)` have individual sizes `m i`, while
every finite DFA recognizing their intersection `⋂ i, (modLenDFA (m i)).accepts` requires at least
`∏ i, m i` states. -/
theorem dfa_intersection_product_lower_bound {k : ℕ} (m : Fin k → ℕ)
    (hpos : ∀ i, 1 ≤ m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    {Q : Type*} [Fintype Q] (D : DFA Bool Q)
    (hD : D.accepts = ((⋂ i : Fin k, ((modLenDFA (m i) (hpos i)).accepts : Set (List Bool))) :
      Language Bool)) :
    ∏ i : Fin k, m i ≤ dfaSize D := by
  have hprod_pos : 1 ≤ ∏ i : Fin k, m i := by
    have hge : ∀ s : Finset (Fin k), 1 ≤ ∏ i ∈ s, m i := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        exact Nat.mul_pos (hpos a) ih
    exact hge Finset.univ
  have hlang : ((⋂ i : Fin k, ((modLenDFA (m i) (hpos i)).accepts : Set (List Bool))) :
      Language Bool) = { w : List Bool | (∏ i : Fin k, m i) ∣ w.length } := by
    ext w
    have hi : w ∈ (⋂ i : Fin k, ((modLenDFA (m i) (hpos i)).accepts : Set (List Bool))) ↔
        ∀ i : Fin k, w ∈ (modLenDFA (m i) (hpos i)).accepts := Set.mem_iInter
    change w ∈ (⋂ i : Fin k, ((modLenDFA (m i) (hpos i)).accepts : Set (List Bool))) ↔
      (∏ i : Fin k, m i) ∣ w.length
    rw [hi]
    simp only [modLenDFA_accepts]
    constructor
    · intro hall
      have hprod_dvd : ∀ s : Finset (Fin k),
          (∀ i ∈ s, m i ∣ w.length) → (∏ i ∈ s, m i) ∣ w.length := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro _; simp
        | cons a s ha ih =>
          intro hs
          rw [Finset.prod_cons]
          have hca : Nat.Coprime (m a) (∏ i ∈ s, m i) :=
            Nat.Coprime.prod_right (fun i hi => hcop (fun hEq => ha (hEq ▸ hi)))
          exact hca.mul_dvd_of_dvd_of_dvd (hs a (Finset.mem_cons_self a s))
            (ih (fun i hi => hs i (Finset.mem_cons.mpr (Or.inr hi))))
      exact hprod_dvd Finset.univ (fun i _ => hall i)
    · intro hprod i
      exact dvd_trans (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) hprod
  exact modLen_dfa_lower_bound (∏ i : Fin k, m i) hprod_pos D (hD.trans hlang)

/-! ### Exact `2^n` DFA Reversal Blowup (`n ≥ 2`) -/

/-- Reversal of a language `L^R = { w | w.reverse ∈ L }`. -/
def langReverse {α : Type*} (L : Language α) : Language α :=
  { w : List α | w.reverse ∈ L }

/-- Reverse NFA of a DFA: reverses every transition, starts at `D.accept`, accepts `{D.start}`. -/
def dfaReverseNFA {α Q : Type*} (D : DFA α Q) : NFA α Q where
  step s a := { t : Q | D.step t a = s }
  start := D.accept
  accept := {D.start}

/-- Reachability in `dfaReverseNFA D` reverses `DFA.evalFrom`. -/
theorem dfaReverseNFA_mem_evalFrom {α Q : Type*} (D : DFA α Q) (S : Set Q) (w : List α) (t : Q) :
    t ∈ (dfaReverseNFA D).evalFrom S w ↔ D.evalFrom t w.reverse ∈ S := by
  induction w generalizing S t with
  | nil => simp
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih, List.reverse_cons, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    simp [NFA.mem_stepSet, dfaReverseNFA]

/-- `dfaReverseNFA D` accepts exactly `langReverse D.accepts`. -/
theorem dfaReverseNFA_accepts {α Q : Type*} (D : DFA α Q) :
    (dfaReverseNFA D).accepts = langReverse D.accepts := by
  ext w
  change (∃ s ∈ ({D.start} : Set Q), s ∈ (dfaReverseNFA D).eval w) ↔ w.reverse ∈ D.accepts
  simp only [Set.mem_singleton_iff, exists_eq_left, NFA.eval]
  rw [dfaReverseNFA_mem_evalFrom]
  rfl

/-- Three-symbol alphabet for the exact `n → 2^n` DFA reversal witness (`n ≥ 2`):
`rot` = cyclic shift, `swap` = transposition `(0 1)`, `merge` = collapse `0 ↦ 1`. -/
inductive RevSym : Type
  | rot : RevSym
  | swap : RevSym
  | merge : RevSym
deriving DecidableEq, Repr

/-- Exact `n`-state DFA (`n ≥ 2`) whose reversal requires `2^n` DFA states (Leiss 1981 /
Meyer–Fischer 1971 tight reversal bound). -/
def leissRevDFA (n : ℕ) (hn : 2 ≤ n) : DFA RevSym (Fin n) where
  step q a :=
    match a with
    | .rot => ⟨(q.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    | .swap =>
        if q.val = 0 then ⟨1, by omega⟩
        else if q.val = 1 then ⟨0, by omega⟩
        else q
    | .merge =>
        if q.val = 0 then ⟨1, by omega⟩ else q
  start := ⟨0, by omega⟩
  accept := {⟨0, by omega⟩}

/-- Bijection `rot⁻¹`: `i ↦ (i + n - 1) % n` on `Fin n`. -/
def revRotFn (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Bijection `rot`: `i ↦ (i + 1) % n` on `Fin n`. -/
def fwdRotFn (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Involution `swap`: exchanges `0` and `1`, fixing all `i ≥ 2`. -/
def swapFn (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1, by omega⟩
  else if i.val = 1 then ⟨0, by omega⟩
  else i

/-- `revRotFn` is the right inverse of `fwdRotFn`. -/
theorem fwdRotFn_revRotFn {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    fwdRotFn n hn (revRotFn n hn i) = i := by
  apply Fin.ext
  simp only [fwdRotFn, revRotFn]
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · rw [h0]
    have h0n : 0 + n - 1 = n - 1 := by omega
    have hlt1 : n - 1 < n := by omega
    rw [h0n, Nat.mod_eq_of_lt hlt1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have hlt_i : i.val < n := i.isLt
    have hlt_pred : i.val - 1 < n := by omega
    have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have heq : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_pred]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hlt_i]

/-- `revRotFn` is the left inverse of `fwdRotFn`. -/
theorem revRotFn_fwdRotFn {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    revRotFn n hn (fwdRotFn n hn i) = i := by
  apply Fin.ext
  simp only [fwdRotFn, revRotFn]
  have hlt_i : i.val < n := i.isLt
  by_cases htop : i.val + 1 = n
  · rw [htop, Nat.mod_self]
    have hlt_top : n - 1 < n := by omega
    have h1 : 0 + n - 1 = n - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt hlt_top]
    omega
  · have hlt : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : i.val + 1 + n - 1 = i.val + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_i]

/-- `swapFn` is an involution. -/
theorem swapFn_swapFn {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    swapFn n hn (swapFn n hn i) = i := by
  apply Fin.ext
  simp only [swapFn]
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases h1 : i.val = 1
    · simp [h1]
    · simp [h0, h1]

/-- Action of `RevSym.rot` in `dfaReverseNFA (leissRevDFA n hn)` is the bijection `revRotFn`. -/
theorem leissRevNFA_stepSet_rot {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n)) :
    (dfaReverseNFA (leissRevDFA n hn)).stepSet S .rot = revRotFn n hn '' S := by
  ext t
  simp only [NFA.mem_stepSet, dfaReverseNFA, leissRevDFA, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hstep⟩
    refine ⟨s, hs, ?_⟩
    have hf : fwdRotFn n hn t = s := hstep
    rw [← hf, revRotFn_fwdRotFn]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, fwdRotFn_revRotFn hn s⟩

/-- Action of `RevSym.swap` in `dfaReverseNFA (leissRevDFA n hn)` is the involution `swapFn`. -/
theorem leissRevNFA_stepSet_swap {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n)) :
    (dfaReverseNFA (leissRevDFA n hn)).stepSet S .swap = swapFn n hn '' S := by
  ext t
  simp only [NFA.mem_stepSet, dfaReverseNFA, leissRevDFA, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hstep⟩
    refine ⟨s, hs, ?_⟩
    have hf : swapFn n hn t = s := hstep
    rw [← hf, swapFn_swapFn]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, swapFn_swapFn hn s⟩

/-- Action of `RevSym.merge` in `dfaReverseNFA (leissRevDFA n hn)`: drops `0`, duplicates `1` into
`{0, 1}`, and fixes all `i ≥ 2`. -/
theorem leissRevNFA_stepSet_merge {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n)) (t : Fin n) :
    t ∈ (dfaReverseNFA (leissRevDFA n hn)).stepSet S .merge ↔
      (t.val = 0 ∧ (⟨1, by omega⟩ : Fin n) ∈ S) ∨ (t.val ≠ 0 ∧ t ∈ S) := by
  simp only [NFA.mem_stepSet, dfaReverseNFA, leissRevDFA]
  constructor
  · rintro ⟨s, hs, hstep⟩
    change (if t.val = 0 then (⟨1, by omega⟩ : Fin n) else t) = s at hstep
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte] at hstep
      exact Or.inl ⟨ht0, hstep ▸ hs⟩
    · simp only [ht0, ↓reduceIte] at hstep
      exact Or.inr ⟨ht0, hstep ▸ hs⟩
  · rintro (⟨ht0, h1⟩ | ⟨ht0, ht⟩)
    · refine ⟨⟨1, by omega⟩, h1, ?_⟩
      change (if t.val = 0 then (⟨1, by omega⟩ : Fin n) else t) = ⟨1, by omega⟩
      simp [ht0]
    · refine ⟨t, ht, ?_⟩
      change (if t.val = 0 then (⟨1, by omega⟩ : Fin n) else t) = t
      simp [ht0]

/-- Applying `rot` `k` times shifts every element by `-k mod n` in `dfaReverseNFA`. -/
theorem leissRevNFA_evalFrom_rot_pow {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n)) (k : ℕ) :
    (dfaReverseNFA (leissRevDFA n hn)).evalFrom S (List.replicate k .rot) =
      (revRotFn n hn)^[k] '' S := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, NFA.evalFrom_cons, leissRevNFA_stepSet_rot, ih,
      ← Set.image_comp, Function.iterate_succ]

/-- Iterating `fwdRotFn` `k` times adds `k mod n`. -/
theorem fwdRotFn_iterate {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (i : Fin n) :
    ((fwdRotFn n hn)^[k] i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdRotFn]
    simp only [ih, Nat.mod_add_mod]
    congr 1

/-- Iterating `revRotFn` `n - 1` times equals `fwdRotFn`. -/
theorem revRotFn_iter_pred {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (revRotFn n hn)^[n - 1] i = fwdRotFn n hn i := by
  have hlr : Function.LeftInverse ((fwdRotFn n hn)^[n - 1]) ((revRotFn n hn)^[n - 1]) :=
    Function.LeftInverse.iterate (fwdRotFn_revRotFn hn) (n - 1)
  have hrl : Function.LeftInverse ((revRotFn n hn)^[n - 1]) ((fwdRotFn n hn)^[n - 1]) :=
    Function.LeftInverse.iterate (revRotFn_fwdRotFn hn) (n - 1)
  have hn_id : (fwdRotFn n hn)^[n] i = i := by
    apply Fin.ext
    rw [fwdRotFn_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have h1 : (fwdRotFn n hn)^[n - 1] (fwdRotFn n hn i) = i := by
    have : (fwdRotFn n hn)^[n - 1 + 1] i = i := by
      have heq : n - 1 + 1 = n := by omega
      rw [heq]; exact hn_id
    simpa [Function.iterate_succ_apply] using this
  exact hrl.injective ((hlr i).trans h1.symm)

/-- The word `rot^(n - 1)` acts on subsets as the forward cyclic shift `fwdRotFn`. -/
def fwdRotWord (n : ℕ) : List RevSym :=
  List.replicate (n - 1) .rot

/-- Action of `fwdRotWord n` in `dfaReverseNFA (leissRevDFA n hn)` is `fwdRotFn`. -/
theorem leissRevNFA_evalFrom_fwdRotWord {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n)) :
    (dfaReverseNFA (leissRevDFA n hn)).evalFrom S (fwdRotWord n) = fwdRotFn n hn '' S := by
  rw [fwdRotWord, leissRevNFA_evalFrom_rot_pow]
  have hfn : (revRotFn n hn)^[n - 1] = fwdRotFn n hn := funext (revRotFn_iter_pred hn)
  rw [hfn]

/-- Cycle generator `swap ∘ fwdRotFn` fixing `0` and cycling `{1, ..., n - 1}`. -/
def fixZeroCycleFn (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  swapFn n hn (fwdRotFn n hn i)

/-- Word `fwdRotWord n ++ [swap]` implementing `fixZeroCycleFn`. -/
def fixZeroCycleWord (n : ℕ) : List RevSym :=
  fwdRotWord n ++ [.swap]

/-- Action of `fixZeroCycleWord n` in `dfaReverseNFA` is `fixZeroCycleFn`. -/
theorem leissRevNFA_evalFrom_fixZeroCycle {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n)) :
    (dfaReverseNFA (leissRevDFA n hn)).evalFrom S (fixZeroCycleWord n) =
      fixZeroCycleFn n hn '' S := by
  rw [fixZeroCycleWord, NFA.evalFrom_append, leissRevNFA_evalFrom_fwdRotWord,
    NFA.evalFrom_singleton, leissRevNFA_stepSet_swap, ← Set.image_comp]
  rfl

/-- `fixZeroCycleFn` fixes `0`. -/
theorem fixZeroCycleFn_zero {n : ℕ} (hn : 2 ≤ n) :
    fixZeroCycleFn n hn ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [fixZeroCycleFn, fwdRotFn, swapFn, Nat.mod_eq_of_lt (by omega : 1 < n)]

/-- `fixZeroCycleFn` advances any `1 ≤ j < n - 1` to `j + 1`. -/
theorem fixZeroCycleFn_step {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 < n) :
    fixZeroCycleFn n hn ⟨j, by omega⟩ = ⟨j + 1, hjn⟩ := by
  apply Fin.ext
  have hmod : (j + 1) % n = j + 1 := Nat.mod_eq_of_lt hjn
  have hjne0 : j ≠ 0 := by omega
  simp [fixZeroCycleFn, fwdRotFn, swapFn, hmod, hjne0]

/-- Iterating `fixZeroCycleFn` `d` times (`d < n - 1`) sends `1` to `d + 1` and fixes `0`. -/
theorem fixZeroCycleFn_iter_one {n : ℕ} (hn : 2 ≤ n) :
    ∀ d : ℕ, (hd : d + 1 < n) →
      (fixZeroCycleFn n hn)^[d] ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      (fixZeroCycleFn n hn)^[d] ⟨1, by omega⟩ = ⟨d + 1, hd⟩ := by
  intro d hd
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply', h0, fixZeroCycleFn_zero]
    · rw [Function.iterate_succ_apply', h1]
      exact fixZeroCycleFn_step hn (by omega) hd

/-- `fixZeroCycleFn` is a bijection on `Fin n` (as composition of two bijections). -/
theorem fixZeroCycleFn_bijective {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (fixZeroCycleFn n hn) := by
  have hswap : Function.Bijective (swapFn n hn) :=
    Function.Involutive.bijective (swapFn_swapFn hn)
  have hrot : Function.Bijective (fwdRotFn n hn) :=
    Function.bijective_iff_has_inverse.mpr ⟨revRotFn n hn, revRotFn_fwdRotFn hn,
      fwdRotFn_revRotFn hn⟩
  exact hswap.comp hrot

/-- For any two distinct elements `x ≠ y` in `Fin n` (`n ≥ 2`), there exists a word `w` over
`{rot, swap}` whose NFA action is a bijection `π : Fin n → Fin n` with `π 0 = x` and `π 1 = y`. -/
theorem leissRevNFA_two_transitive {n : ℕ} (hn : 2 ≤ n) (x y : Fin n) (hxy : x ≠ y) :
    ∃ (w : List RevSym) (π : Fin n → Fin n),
      Function.Bijective π ∧
      (∀ S : Set (Fin n), (dfaReverseNFA (leissRevDFA n hn)).evalFrom S w = π '' S) ∧
      π ⟨0, by omega⟩ = x ∧ π ⟨1, by omega⟩ = y := by
  let z : ℕ := (y.val + n - x.val) % n
  have hz_lt : z < n := Nat.mod_lt _ (by omega)
  have hz_pos : 1 ≤ z := by
    by_contra h0
    have hz0 : z = 0 := by omega
    have hxlt := x.isLt
    have hylt := y.isLt
    by_cases hle : x.val ≤ y.val
    · have h1 : y.val + n - x.val = (y.val - x.val) + n := by omega
      rw [show z = (y.val + n - x.val) % n from rfl, h1, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hz0
      exact hxy (Fin.ext (by omega))
    · have h1 : y.val + n - x.val < n := by omega
      rw [show z = (y.val + n - x.val) % n from rfl, Nat.mod_eq_of_lt h1] at hz0
      omega
  let d : ℕ := z - 1
  have hd : d + 1 < n := by omega
  let w₁ : List RevSym := (List.replicate d (fixZeroCycleWord n)).flatten
  let w₂ : List RevSym := (List.replicate x.val (fwdRotWord n)).flatten
  have hw₁ : ∀ S : Set (Fin n),
      (dfaReverseNFA (leissRevDFA n hn)).evalFrom S w₁ = (fixZeroCycleFn n hn)^[d] '' S := by
    intro S
    have hgen : ∀ k S,
        (dfaReverseNFA (leissRevDFA n hn)).evalFrom S
          ((List.replicate k (fixZeroCycleWord n)).flatten) = (fixZeroCycleFn n hn)^[k] '' S := by
      intro k
      induction k with
      | zero => intro S; simp
      | succ k ih =>
        intro S
        simp only [List.replicate_succ, List.flatten_cons, NFA.evalFrom_append,
          leissRevNFA_evalFrom_fixZeroCycle]
        rw [ih, ← Set.image_comp, Function.iterate_succ]
    exact hgen d S
  have hw₂ : ∀ S : Set (Fin n),
      (dfaReverseNFA (leissRevDFA n hn)).evalFrom S w₂ = (fwdRotFn n hn)^[x.val] '' S := by
    intro S
    have hgen : ∀ k S,
        (dfaReverseNFA (leissRevDFA n hn)).evalFrom S ((List.replicate k (fwdRotWord n)).flatten) =
          (fwdRotFn n hn)^[k] '' S := by
      intro k
      induction k with
      | zero => intro S; simp
      | succ k ih =>
        intro S
        simp only [List.replicate_succ, List.flatten_cons, NFA.evalFrom_append,
          leissRevNFA_evalFrom_fwdRotWord]
        rw [ih, ← Set.image_comp, Function.iterate_succ]
    exact hgen x.val S
  let π : Fin n → Fin n := (fwdRotFn n hn)^[x.val] ∘ (fixZeroCycleFn n hn)^[d]
  have hbij_rot : Function.Bijective (fwdRotFn n hn) :=
    Function.bijective_iff_has_inverse.mpr ⟨revRotFn n hn, revRotFn_fwdRotFn hn,
      fwdRotFn_revRotFn hn⟩
  have hbij : Function.Bijective π :=
    (hbij_rot.iterate x.val).comp ((fixZeroCycleFn_bijective hn).iterate d)
  refine ⟨w₁ ++ w₂, π, hbij, ?_, ?_, ?_⟩
  · intro S
    rw [NFA.evalFrom_append, hw₁, hw₂, ← Set.image_comp]
  · simp only [π, Function.comp_apply]
    rw [(fixZeroCycleFn_iter_one hn d hd).1]
    apply Fin.ext
    rw [fwdRotFn_iterate]
    simp [Nat.mod_eq_of_lt x.isLt]
  · simp only [π, Function.comp_apply]
    rw [(fixZeroCycleFn_iter_one hn d hd).2]
    apply Fin.ext
    rw [fwdRotFn_iterate]
    dsimp only
    have hd1 : d + 1 = z := by omega
    rw [hd1]
    have hxlt := x.isLt
    have hylt := y.isLt
    by_cases hle : x.val ≤ y.val
    · have hz_eq : z = y.val - x.val := by
        have h1 : y.val + n - x.val = (y.val - x.val) + n := by omega
        have hlt_sub : y.val - x.val < n := by omega
        simp only [z, h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hlt_sub
      rw [hz_eq]
      have heq : y.val - x.val + x.val = y.val := by omega
      rw [heq, Nat.mod_eq_of_lt hylt]
    · have hz_eq : z = y.val + n - x.val := by
        simp only [z, Nat.mod_eq_of_lt (by omega : y.val + n - x.val < n)]
      rw [hz_eq]
      have heq : y.val + n - x.val + x.val = y.val + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]

/-- Every subset `T : Finset (Fin n)` is reachable from `{0}` in `dfaReverseNFA (leissRevDFA n)`. -/
theorem leissRevNFA_all_subsets_reachable {n : ℕ} (hn : 2 ≤ n) (T : Finset (Fin n)) :
    ∃ w : List RevSym, (dfaReverseNFA (leissRevDFA n hn)).eval w = (T : Set (Fin n)) := by
  classical
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | h k ih =>
    rcases k with _ | _ | k
    · have hT : T = ∅ := Finset.card_eq_zero.mp hcard
      subst hT
      refine ⟨[.merge], ?_⟩
      ext t
      rw [NFA.eval, NFA.evalFrom_singleton]
      simp only [Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
      rw [show (dfaReverseNFA (leissRevDFA n hn)).start = {⟨0, by omega⟩} from rfl,
        leissRevNFA_stepSet_merge]
      simp only [Set.mem_singleton_iff, not_or, not_and]
      refine ⟨fun _ h1 => by have hv := congrArg Fin.val h1; dsimp at hv; omega,
        fun ht0 h0 => ht0 (congrArg Fin.val h0)⟩
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨(List.replicate x.val (fwdRotWord n)).flatten, ?_⟩
      have hgen : ∀ m S,
          (dfaReverseNFA (leissRevDFA n hn)).evalFrom S
            ((List.replicate m (fwdRotWord n)).flatten) = (fwdRotFn n hn)^[m] '' S := by
        intro m
        induction m with
        | zero => intro S; simp
        | succ m ihm =>
          intro S
          simp only [List.replicate_succ, List.flatten_cons, NFA.evalFrom_append,
            leissRevNFA_evalFrom_fwdRotWord]
          rw [ihm, ← Set.image_comp, Function.iterate_succ]
      change (dfaReverseNFA (leissRevDFA n hn)).evalFrom {⟨0, by omega⟩} _ = _
      rw [hgen, Set.image_singleton, Finset.coe_singleton]
      congr 1
      apply Fin.ext
      rw [fwdRotFn_iterate]
      simp [Nat.mod_eq_of_lt x.isLt]
    · have h2 : 1 < T.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      obtain ⟨wπ, π, hbij, hwπ, hπ0, hπ1⟩ := leissRevNFA_two_transitive hn x y hxy
      let eπ : Fin n ≃ Fin n := Equiv.ofBijective π hbij
      let T' : Finset (Fin n) := (T.erase x).map eπ.symm.toEmbedding
      have hT'_card : T'.card = k + 1 := by
        rw [Finset.card_map, Finset.card_erase_of_mem hx]
        omega
      obtain ⟨w₀, hw₀⟩ := ih (k + 1) (by omega) T' hT'_card
      have h1_mem : (⟨1, by omega⟩ : Fin n) ∈ T' := by
        simp only [T', Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding]
        refine ⟨y, ⟨hxy.symm, hy⟩, ?_⟩
        apply eπ.injective
        simpa [eπ] using hπ1.symm
      refine ⟨w₀ ++ [.merge] ++ wπ, ?_⟩
      rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_append, NFA.evalFrom_singleton]
      change (dfaReverseNFA (leissRevDFA n hn)).evalFrom
          ((dfaReverseNFA (leissRevDFA n hn)).stepSet
            ((dfaReverseNFA (leissRevDFA n hn)).eval w₀) .merge) wπ = _
      rw [hw₀, hwπ]
      have hmerge : (dfaReverseNFA (leissRevDFA n hn)).stepSet (T' : Set (Fin n)) .merge =
          insert ⟨0, by omega⟩ (T' : Set (Fin n)) := by
        ext t
        rw [leissRevNFA_stepSet_merge]
        simp only [Set.mem_insert_iff, Finset.mem_coe]
        constructor
        · rintro (⟨ht0, _⟩ | ⟨_, ht⟩)
          · exact Or.inl (Fin.ext ht0)
          · exact Or.inr ht
        · rintro (rfl | ht)
          · exact Or.inl ⟨rfl, h1_mem⟩
          · by_cases ht0 : t.val = 0
            · exact Or.inl ⟨ht0, h1_mem⟩
            · exact Or.inr ⟨ht0, ht⟩
      rw [hmerge]
      ext z
      simp only [Set.mem_image, Set.mem_insert_iff, Finset.mem_coe]
      constructor
      · rintro ⟨t, rfl | ht, rfl⟩
        · simpa [hπ0] using hx
        · simp only [T', Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          have : π (eπ.symm a) = a := eπ.apply_symm_apply a
          simpa [this] using ha.2
      · intro hz
        by_cases hzx : z = x
        · subst hzx
          exact ⟨⟨0, by omega⟩, Or.inl rfl, hπ0⟩
        · refine ⟨eπ.symm z, Or.inr ?_, eπ.apply_symm_apply z⟩
          simp only [T', Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding]
          exact ⟨z, ⟨hzx, hz⟩, rfl⟩

/-- Suffix `rot^k` tests exactly whether `k ∈ S` in `dfaReverseNFA (leissRevDFA n hn)`. -/
theorem leissRevNFA_acceptsFrom_suffix {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n)) (k : Fin n) :
    List.replicate k.val .rot ∈ (dfaReverseNFA (leissRevDFA n hn)).acceptsFrom S ↔ k ∈ S := by
  change (∃ s ∈ ({⟨0, by omega⟩} : Set (Fin n)),
      s ∈ (dfaReverseNFA (leissRevDFA n hn)).evalFrom S (List.replicate k.val .rot)) ↔ k ∈ S
  simp only [Set.mem_singleton_iff, exists_eq_left, leissRevNFA_evalFrom_rot_pow, Set.mem_image]
  have hiter_fwd : ∀ m (j : Fin n), (revRotFn n hn)^[m] j = ⟨0, by omega⟩ ↔
      j = (fwdRotFn n hn)^[m] ⟨0, by omega⟩ := by
    intro m j
    have hlr : Function.LeftInverse ((fwdRotFn n hn)^[m]) ((revRotFn n hn)^[m]) :=
      Function.LeftInverse.iterate (fwdRotFn_revRotFn hn) m
    have hrl : Function.LeftInverse ((revRotFn n hn)^[m]) ((fwdRotFn n hn)^[m]) :=
      Function.LeftInverse.iterate (revRotFn_fwdRotFn hn) m
    exact ⟨fun h => by rw [← hlr j, h], fun h => by rw [h, hrl]⟩
  have hk_eq : (fwdRotFn n hn)^[k.val] ⟨0, by omega⟩ = k := by
    apply Fin.ext
    rw [fwdRotFn_iterate]
    simp [Nat.mod_eq_of_lt k.isLt]
  constructor
  · rintro ⟨j, hj, h0⟩
    rw [hiter_fwd, hk_eq] at h0
    exact h0 ▸ hj
  · intro hk
    exact ⟨k, hk, (hiter_fwd k.val k).mpr hk_eq.symm⟩

/-- **Exact `2^n` DFA Reversal Blowup Theorem (`n ≥ 2`):** `leissRevDFA n` has `n` states, every
finite DFA accepting `langReverse (leissRevDFA n).accepts` has at least `2^n` states, and powerset
determinization of `dfaReverseNFA (leissRevDFA n)` achieves exactly `2^n` states. -/
theorem mf71_dfa_reversal_exact_2_pow_n (n : ℕ) (hn : 2 ≤ n) :
    dfaSize (leissRevDFA n hn) = n ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA RevSym Q),
      D.accepts = langReverse (leissRevDFA n hn).accepts → 2 ^ n ≤ dfaSize D) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA RevSym Q),
      D.accepts = langReverse (leissRevDFA n hn).accepts ∧ dfaSize D = 2 ^ n) := by
  classical
  refine ⟨by simp [dfaSize], ?_, ?_⟩
  · intro Q _ D hD
    rw [← dfaReverseNFA_accepts] at hD
    choose w hw using leissRevNFA_all_subsets_reachable hn
    have hcard : Fintype.card (Finset (Fin n)) ≤ dfaSize D := by
      refine myhill_nerode_dfa_card_lower_bound (dfaReverseNFA (leissRevDFA n hn)).accepts D hD w ?_
      intro T₁ T₂ hne
      have hdiff : ∃ k : Fin n, (k ∈ T₁) ↔ (k ∉ T₂) := by
        by_contra hall
        apply hne
        ext k
        by_cases h1 : k ∈ T₁
        · exact ⟨fun _ => by by_contra h2; exact hall ⟨k, ⟨fun _ => h2, fun _ => h1⟩⟩,
            fun _ => h1⟩
        · exact ⟨fun hk => absurd hk h1,
            fun h2 => by exfalso; exact hall ⟨k, ⟨fun hk => absurd hk h1, fun hn2 => absurd h2 hn2⟩⟩⟩
      obtain ⟨k, hk⟩ := hdiff
      refine ⟨List.replicate k.val .rot, ?_⟩
      have ha : ∀ T : Finset (Fin n),
          w T ++ List.replicate k.val .rot ∈ (dfaReverseNFA (leissRevDFA n hn)).accepts ↔ k ∈ T := by
        intro T
        have h1 : w T ++ List.replicate k.val .rot ∈ (dfaReverseNFA (leissRevDFA n hn)).accepts ↔
            List.replicate k.val .rot ∈
              (dfaReverseNFA (leissRevDFA n hn)).acceptsFrom
                ((dfaReverseNFA (leissRevDFA n hn)).eval (w T)) := by
          change (∃ s ∈ (dfaReverseNFA (leissRevDFA n hn)).accept,
              s ∈ (dfaReverseNFA (leissRevDFA n hn)).evalFrom
                (dfaReverseNFA (leissRevDFA n hn)).start (w T ++ List.replicate k.val .rot)) ↔
            (∃ s ∈ (dfaReverseNFA (leissRevDFA n hn)).accept,
              s ∈ (dfaReverseNFA (leissRevDFA n hn)).evalFrom
                ((dfaReverseNFA (leissRevDFA n hn)).evalFrom
                  (dfaReverseNFA (leissRevDFA n hn)).start (w T)) (List.replicate k.val .rot))
          rw [NFA.evalFrom_append]
        rw [h1, hw T, leissRevNFA_acceptsFrom_suffix]
        rfl
      rw [ha T₁, ha T₂]
      exact hk
    simpa [Fintype.card_finset, Fintype.card_fin] using hcard
  · obtain ⟨Q, hQ, D, hacc, hsz⟩ := powerset_dfa_size_upper_bound (dfaReverseNFA (leissRevDFA n hn))
    exact ⟨Q, hQ, D, hacc.trans (dfaReverseNFA_accepts _), by simpa [nfaSize] using hsz⟩

/-! ### Exponential `CFG → DFA` Succinctness on Singleton Regular Languages `{true^{2^k}}` -/

/-- Individual production rule of `pow2CFG k`: `0 → [true]` and `(i + 1) → [i, i]`. -/
def pow2Rule (k : ℕ) (i : Fin (k + 1)) : ContextFreeRule Bool (Fin (k + 1)) :=
  if h : i.val = 0 then
    ⟨i, [.terminal true]⟩
  else
    ⟨i, [.nonterminal ⟨i.val - 1, by omega⟩, .nonterminal ⟨i.val - 1, by omega⟩]⟩

/-- `pow2Rule k` is injective in the nonterminal index `i`. -/
theorem pow2Rule_injective (k : ℕ) : Function.Injective (pow2Rule k) := by
  intro i j hij
  have hin : (pow2Rule k i).input = (pow2Rule k j).input := congrArg ContextFreeRule.input hij
  simp only [pow2Rule] at hin
  split_ifs at hin <;> exact hin

/-- Doubling context-free grammar of size `4k + 3` generating the singleton `{true^{2^k}}`. -/
def pow2CFG (k : ℕ) : ContextFreeGrammar Bool where
  NT := Fin (k + 1)
  initial := ⟨k, Nat.lt_succ_self k⟩
  rules := Finset.univ.image (pow2Rule k)

/-- Exact rule count of `pow2CFG k` is `k + 1`. -/
theorem pow2CFG_ruleCount (k : ℕ) : cfgRuleCount (pow2CFG k) = k + 1 := by
  simp [cfgRuleCount, pow2CFG, Finset.card_image_of_injective _ (pow2Rule_injective k)]

/-- Exact symbol-length description size of `pow2CFG k` is `4 * k + 3`. -/
theorem pow2CFG_size (k : ℕ) : cfgSize (pow2CFG k) = 4 * k + 3 := by
  simp only [cfgSize, pow2CFG, Finset.sum_image (fun a _ b _ h => pow2Rule_injective k h)]
  have hsum : ∑ i : Fin (k + 1), ((pow2Rule k i).output.length + 2) =
      ∑ i : Fin (k + 1), (if i.val = 0 then 3 else 4) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pow2Rule]
    split_ifs <;> rfl
  rw [hsum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Deterministic expansion homomorphism mapping each symbol of `pow2CFG k` to its unique
terminal string: `terminal b ↦ [b]` and `nonterminal i ↦ true^{2^i}`. -/
def pow2Expand {k : ℕ} : Symbol Bool (Fin (k + 1)) → List Bool
  | .terminal b => [b]
  | .nonterminal i => List.replicate (2 ^ i.val) true

/-- Every production rule of `pow2CFG k` preserves `List.flatMap pow2Expand`. -/
theorem pow2CFG_produces_expand {k : ℕ} {u v : List (Symbol Bool (Fin (k + 1)))}
    (h : (pow2CFG k).Produces u v) : u.flatMap pow2Expand = v.flatMap pow2Expand := by
  obtain ⟨r, hr, hrew⟩ := h
  obtain ⟨p, q, hp, hq⟩ := hrew.exists_parts
  let p' : List (Symbol Bool (Fin (k + 1))) := p
  let q' : List (Symbol Bool (Fin (k + 1))) := q
  let r' : ContextFreeRule Bool (Fin (k + 1)) := r
  have hp' : u = p' ++ [Symbol.nonterminal r'.input] ++ q' := hp
  have hq' : v = p' ++ r'.output ++ q' := hq
  rw [hp', hq']
  simp only [List.flatMap_append]
  congr 1
  congr 1
  have hr' : r' ∈ Finset.univ.image (pow2Rule k) := hr
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hr'
  obtain ⟨i, hi⟩ := hr'
  rw [← hi]
  simp only [pow2Rule]
  split_ifs with h0
  · simp [pow2Expand, h0]
  · simp only [pow2Expand, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.replicate_add]
    congr 1
    have hpow : 2 ^ i.val = 2 ^ (i.val - 1) + 2 ^ (i.val - 1) := by
      have hi' : i.val = (i.val - 1) + 1 := by omega
      conv_lhs => rw [hi', pow_succ]
      omega
    exact hpow

/-- Multi-step derivations in `pow2CFG k` preserve `List.flatMap pow2Expand`. -/
theorem pow2CFG_derives_expand {k : ℕ} {u v : List (Symbol Bool (Fin (k + 1)))}
    (h : (pow2CFG k).Derives u v) : u.flatMap pow2Expand = v.flatMap pow2Expand := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (pow2CFG_produces_expand hstep)

/-- Completeness of `pow2CFG k`: nonterminal `i` derives `(true^{2^i}).map terminal`. -/
theorem pow2CFG_derives_pow2 (k : ℕ) (i : Fin (k + 1)) :
    (pow2CFG k).Derives [.nonterminal i]
      ((List.replicate (2 ^ i.val) true).map Symbol.terminal) := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    have hr : pow2Rule k ⟨0, hm⟩ ∈ (pow2CFG k).rules :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine Relation.ReflTransGen.single ⟨pow2Rule k ⟨0, hm⟩, hr, ?_⟩
    change (pow2Rule k ⟨0, hm⟩).Rewrites [.nonterminal ⟨0, hm⟩] [.terminal true]
    simpa [pow2Rule] using (ContextFreeRule.Rewrites.input_output (r := pow2Rule k ⟨0, hm⟩))
  | succ m ih =>
    have hr : pow2Rule k ⟨m + 1, hm⟩ ∈ (pow2CFG k).rules :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hstep1 : (pow2CFG k).Produces [.nonterminal ⟨m + 1, hm⟩]
        [.nonterminal ⟨m, by omega⟩, .nonterminal ⟨m, by omega⟩] := by
      refine ⟨pow2Rule k ⟨m + 1, hm⟩, hr, ?_⟩
      change (pow2Rule k ⟨m + 1, hm⟩).Rewrites [.nonterminal ⟨m + 1, hm⟩]
        [.nonterminal ⟨m, by omega⟩, .nonterminal ⟨m, by omega⟩]
      simpa [pow2Rule] using (ContextFreeRule.Rewrites.input_output (r := pow2Rule k ⟨m + 1, hm⟩))
    have hsub := ih (by omega)
    have hleft : (pow2CFG k).Derives
        ([.nonterminal ⟨m, by omega⟩] ++ [.nonterminal ⟨m, by omega⟩])
        (((List.replicate (2 ^ m) true).map Symbol.terminal) ++ [.nonterminal ⟨m, by omega⟩]) :=
      ContextFreeGrammar.Derives.append_right hsub _
    have hright : (pow2CFG k).Derives
        (((List.replicate (2 ^ m) true).map Symbol.terminal) ++ [.nonterminal ⟨m, by omega⟩])
        (((List.replicate (2 ^ m) true).map Symbol.terminal) ++
          ((List.replicate (2 ^ m) true).map Symbol.terminal)) :=
      ContextFreeGrammar.Derives.append_left hsub _
    have hcomb := Relation.ReflTransGen.head hstep1 (hleft.trans hright)
    have hcat : ((List.replicate (2 ^ m) true).map (@Symbol.terminal Bool (Fin (k + 1)))) ++
        ((List.replicate (2 ^ m) true).map (@Symbol.terminal Bool (Fin (k + 1)))) =
        (List.replicate (2 ^ (m + 1)) true).map (@Symbol.terminal Bool (Fin (k + 1))) := by
      rw [← List.map_append, ← List.replicate_add]
      congr 2
      rw [pow_succ]
      omega
    exact hcat ▸ hcomb

/-- `pow2CFG k` generates the exact singleton language `{true^{2^k}}`. -/
theorem pow2CFG_language (k : ℕ) :
    (pow2CFG k).language = ({List.replicate (2 ^ k) true} : Language Bool) := by
  have hterm : ∀ w : List Bool,
      (w.map (@Symbol.terminal Bool (Fin (k + 1)))).flatMap (@pow2Expand k) = w := by
    intro w
    induction w with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.flatMap_cons, pow2Expand, List.singleton_append, ih]
  ext w
  change (pow2CFG k).Derives [.nonterminal (pow2CFG k).initial] (w.map Symbol.terminal) ↔
    w = List.replicate (2 ^ k) true
  constructor
  · intro hder
    have hexp : ([Symbol.nonterminal (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))]).flatMap pow2Expand =
        (w.map (@Symbol.terminal Bool (Fin (k + 1)))).flatMap pow2Expand :=
      pow2CFG_derives_expand hder
    rw [hterm w] at hexp
    simpa [pow2Expand] using hexp.symm
  · rintro rfl
    exact pow2CFG_derives_pow2 k ⟨k, Nat.lt_succ_self k⟩

/-- **Exponential `CFG → DFA` Succinctness on Singleton Regular Languages:** for every `k : ℕ`,
`pow2CFG k` has description size `4 * k + 3` and recognizes the regular singleton `{true^{2^k}}`,
yet every finite DFA accepting `(pow2CFG k).language` requires at least `2 ^ k + 2` states. -/
theorem pow2CFG_succinctness (k : ℕ) :
    cfgSize (pow2CFG k) = 4 * k + 3 ∧
    (pow2CFG k).language = ({List.replicate (2 ^ k) true} : Language Bool) ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (pow2CFG k).language → 2 ^ k + 2 ≤ dfaSize D) := by
  refine ⟨pow2CFG_size k, pow2CFG_language k, fun Q _ D hD => ?_⟩
  have hlb := singleton_dfa_lower_bound false true Bool.false_ne_true
    (List.replicate (2 ^ k) true) D (hD.trans (pow2CFG_language k))
  simpa [List.length_replicate] using hlb


/-- Helper: sum over a union of finsets of natural numbers is bounded by the sum of the sums. -/
theorem finset_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → ℕ) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  omega

/-- Helper: sum over an image finset of natural numbers is bounded by the sum over the domain. -/
theorem finset_sum_image_le {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β) (f : β → ℕ) :
    ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hm : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hm]; omega
    · rw [Finset.sum_insert hm]; omega

/-! ## Section 7: Generic CFG Combinators (`cfgUnion`, `dfaToCFG`, `wrapSubstringCFG`) -/

/-- Map symbols of `G₁` into the left summand of `cfgUnion G₁ G₂`. -/
def liftSymLeft {α NT₁ NT₂ : Type*} : Symbol α NT₁ → Symbol α (Option (NT₁ ⊕ NT₂))
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (some (Sum.inl A))

/-- Map symbols of `G₂` into the right summand of `cfgUnion G₁ G₂`. -/
def liftSymRight {α NT₁ NT₂ : Type*} : Symbol α NT₂ → Symbol α (Option (NT₁ ⊕ NT₂))
  | .terminal a => .terminal a
  | .nonterminal B => .nonterminal (some (Sum.inr B))

/-- Disjoint union of two context-free grammars over the same terminal alphabet `α`. -/
noncomputable def cfgUnion {α : Type*} (G₁ G₂ : ContextFreeGrammar α) : ContextFreeGrammar α where
  NT := Option (G₁.NT ⊕ G₂.NT)
  initial := none
  rules := by
    classical
    exact
      ({⟨none, [.nonterminal (some (Sum.inl G₁.initial))]⟩,
        ⟨none, [.nonterminal (some (Sum.inr G₂.initial))]⟩} :
        Finset (ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT)))) ∪
      (G₁.rules.image (fun r => ⟨some (Sum.inl r.input), r.output.map liftSymLeft⟩)) ∪
      (G₂.rules.image (fun r => ⟨some (Sum.inr r.input), r.output.map liftSymRight⟩))

/-- Rule membership characterization for `cfgUnion G₁ G₂`. -/
theorem mem_cfgUnion_rules {α : Type*} (G₁ G₂ : ContextFreeGrammar α)
    (r : ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT))) :
    r ∈ (cfgUnion G₁ G₂).rules ↔
      r = ⟨none, [.nonterminal (some (Sum.inl G₁.initial))]⟩ ∨
      r = ⟨none, [.nonterminal (some (Sum.inr G₂.initial))]⟩ ∨
      (∃ r₁ ∈ G₁.rules, r = ⟨some (Sum.inl r₁.input), r₁.output.map liftSymLeft⟩) ∨
      (∃ r₂ ∈ G₂.rules, r = ⟨some (Sum.inr r₂.input), r₂.output.map liftSymRight⟩) := by
  classical
  change r ∈ ({⟨none, [.nonterminal (some (Sum.inl G₁.initial))]⟩,
      ⟨none, [.nonterminal (some (Sum.inr G₂.initial))]⟩} :
      Finset (ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT)))) ∪
    (G₁.rules.image (fun r₁ => ⟨some (Sum.inl r₁.input), r₁.output.map liftSymLeft⟩)) ∪
    (G₂.rules.image (fun r₂ => ⟨some (Sum.inr r₂.input), r₂.output.map liftSymRight⟩)) ↔ _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro (((h | h) | ⟨r₁, hr₁, h⟩) | ⟨r₂, hr₂, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨r₁, hr₁, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r₂, hr₂, h.symm⟩))
  · rintro (h | h | ⟨r₁, hr₁, h⟩ | ⟨r₂, hr₂, h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨r₁, hr₁, h.symm⟩)
    · exact Or.inr ⟨r₂, hr₂, h.symm⟩

/-- Forward embedding of `G₁` derivations into `cfgUnion G₁ G₂`. -/
theorem cfgUnion_derives_left {α : Type*} (G₁ G₂ : ContextFreeGrammar α)
    {u v : List (Symbol α G₁.NT)} (h : G₁.Derives u v) :
    (cfgUnion G₁ G₂).Derives (u.map liftSymLeft) (v.map liftSymLeft) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    obtain ⟨r, hr, hrew⟩ := hstep
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    let r' : ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT)) :=
      ⟨some (Sum.inl r.input), r.output.map liftSymLeft⟩
    have hr' : r' ∈ (cfgUnion G₁ G₂).rules :=
      (mem_cfgUnion_rules G₁ G₂ r').mpr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))
    refine ⟨r', hr', ?_⟩
    have h1 := ContextFreeRule.rewrites_of_exists_parts r' (p.map liftSymLeft) (q.map liftSymLeft)
    have hL : p.map liftSymLeft ++ [Symbol.nonterminal r'.input] ++ q.map liftSymLeft =
        (p ++ [Symbol.nonterminal r.input] ++ q).map liftSymLeft := by
      simp [List.map_append, r', liftSymLeft]
    have hR : p.map liftSymLeft ++ r'.output ++ q.map liftSymLeft =
        (p ++ r.output ++ q).map liftSymLeft := by
      simp [List.map_append, r']
    rw [hL, hR] at h1
    exact h1

/-- Forward embedding of `G₂` derivations into `cfgUnion G₁ G₂`. -/
theorem cfgUnion_derives_right {α : Type*} (G₁ G₂ : ContextFreeGrammar α)
    {u v : List (Symbol α G₂.NT)} (h : G₂.Derives u v) :
    (cfgUnion G₁ G₂).Derives (u.map liftSymRight) (v.map liftSymRight) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    obtain ⟨r, hr, hrew⟩ := hstep
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    let r' : ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT)) :=
      ⟨some (Sum.inr r.input), r.output.map liftSymRight⟩
    have hr' : r' ∈ (cfgUnion G₁ G₂).rules :=
      (mem_cfgUnion_rules G₁ G₂ r').mpr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))
    refine ⟨r', hr', ?_⟩
    have h1 := ContextFreeRule.rewrites_of_exists_parts r' (p.map liftSymRight) (q.map liftSymRight)
    have hL : p.map liftSymRight ++ [Symbol.nonterminal r'.input] ++ q.map liftSymRight =
        (p ++ [Symbol.nonterminal r.input] ++ q).map liftSymRight := by
      simp [List.map_append, r', liftSymRight]
    have hR : p.map liftSymRight ++ r'.output ++ q.map liftSymRight =
        (p ++ r.output ++ q).map liftSymRight := by
      simp [List.map_append, r']
    rw [hL, hR] at h1
    exact h1

/-- Backward projection of left-summand derivations in `cfgUnion G₁ G₂` back to `G₁`. -/
theorem cfgUnion_derives_left_rev {α : Type*} (G₁ G₂ : ContextFreeGrammar α)
    {u : List (Symbol α G₁.NT)} {v : List (Symbol α (Option (G₁.NT ⊕ G₂.NT)))}
    (h : (cfgUnion G₁ G₂).Derives (u.map liftSymLeft) v) :
    ∃ v' : List (Symbol α G₁.NT), v = v'.map liftSymLeft ∧ G₁.Derives u v' := by
  induction h with
  | refl => exact ⟨u, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    obtain ⟨v', rfl, hv'⟩ := ih
    obtain ⟨r, hr, hrew⟩ := hstep
    obtain ⟨p, q, hpq, hv2⟩ := hrew.exists_parts
    let r' : ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT)) := r
    let p' : List (Symbol α (Option (G₁.NT ⊕ G₂.NT))) := p
    let q' : List (Symbol α (Option (G₁.NT ⊕ G₂.NT))) := q
    have hpq' : v'.map liftSymLeft = p' ++ [Symbol.nonterminal r'.input] ++ q' := hpq
    have hmem_in : Symbol.nonterminal r'.input ∈ v'.map liftSymLeft := by
      rw [hpq']; simp
    simp only [List.mem_map] at hmem_in
    obtain ⟨s, _, hs⟩ := hmem_in
    have hleft_in : ∃ A : G₁.NT, r'.input = some (Sum.inl A) := by
      cases s with
      | terminal a => simp [liftSymLeft] at hs
      | nonterminal A => simp [liftSymLeft] at hs; exact ⟨A, hs.symm⟩
    obtain ⟨A, hA⟩ := hleft_in
    have hr_mem := (mem_cfgUnion_rules G₁ G₂ r').mp hr
    rcases hr_mem with hrEq | hrEq | ⟨r₁, hr₁, hr1eq⟩ | ⟨r₂, _, hr2eq⟩
    · have hin : r'.input = none := by rw [hrEq]
      rw [hin] at hA; cases hA
    · have hin : r'.input = none := by rw [hrEq]
      rw [hin] at hA; cases hA
    · have hlift_inj : Function.Injective (@liftSymLeft α G₁.NT G₂.NT) := by
        intro x y hxy
        cases x <;> cases y <;> simp [liftSymLeft] at hxy <;> simp [hxy]
      let p₁ := v'.take p'.length
      let q₁ := v'.drop (p'.length + 1)
      have hp₁ : p₁.map liftSymLeft = p' := by
        have h1 := congrArg (List.take p'.length) hpq'
        rw [← List.map_take, List.append_assoc, List.take_left] at h1
        exact h1
      have hq₁ : q₁.map liftSymLeft = q' := by
        have h1 := congrArg (List.drop (p'.length + 1)) hpq'
        rw [List.drop_append_of_le_length (by simp)] at h1
        rw [List.drop_of_length_le (l := p' ++ [Symbol.nonterminal r'.input]) (by simp),
          List.nil_append, ← List.map_drop] at h1
        exact h1
      have hmid : v' = p₁ ++ [.nonterminal r₁.input] ++ q₁ := by
        apply List.map_injective_iff.mpr hlift_inj
        rw [List.map_append, List.map_append, hp₁, hq₁, List.map_singleton]
        have hin : r'.input = some (Sum.inl r₁.input) := by rw [hr1eq]
        simpa [hin, liftSymLeft] using hpq'
      refine ⟨p₁ ++ r₁.output ++ q₁, ?_,
        Relation.ReflTransGen.tail hv' ⟨r₁, hr₁, hmid ▸
          ContextFreeRule.rewrites_of_exists_parts r₁ p₁ q₁⟩⟩
      have hout : r'.output = r₁.output.map liftSymLeft := by rw [hr1eq]
      rw [hv2]
      change p' ++ r'.output ++ q' = (p₁ ++ r₁.output ++ q₁).map liftSymLeft
      rw [List.map_append, List.map_append, hp₁, hq₁, hout]
    · have hin : r'.input = some (Sum.inr r₂.input) := by rw [hr2eq]
      rw [hin] at hA; cases hA

/-- Backward projection of right-summand derivations in `cfgUnion G₁ G₂` back to `G₂`. -/
theorem cfgUnion_derives_right_rev {α : Type*} (G₁ G₂ : ContextFreeGrammar α)
    {u : List (Symbol α G₂.NT)} {v : List (Symbol α (Option (G₁.NT ⊕ G₂.NT)))}
    (h : (cfgUnion G₁ G₂).Derives (u.map liftSymRight) v) :
    ∃ v' : List (Symbol α G₂.NT), v = v'.map liftSymRight ∧ G₂.Derives u v' := by
  induction h with
  | refl => exact ⟨u, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    obtain ⟨v', rfl, hv'⟩ := ih
    obtain ⟨r, hr, hrew⟩ := hstep
    obtain ⟨p, q, hpq, hv2⟩ := hrew.exists_parts
    let r' : ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT)) := r
    let p' : List (Symbol α (Option (G₁.NT ⊕ G₂.NT))) := p
    let q' : List (Symbol α (Option (G₁.NT ⊕ G₂.NT))) := q
    have hpq' : v'.map liftSymRight = p' ++ [Symbol.nonterminal r'.input] ++ q' := hpq
    have hmem_in : Symbol.nonterminal r'.input ∈ v'.map liftSymRight := by
      rw [hpq']; simp
    simp only [List.mem_map] at hmem_in
    obtain ⟨s, _, hs⟩ := hmem_in
    have hright_in : ∃ B : G₂.NT, r'.input = some (Sum.inr B) := by
      cases s with
      | terminal a => simp [liftSymRight] at hs
      | nonterminal B => simp [liftSymRight] at hs; exact ⟨B, hs.symm⟩
    obtain ⟨B, hB⟩ := hright_in
    have hr_mem := (mem_cfgUnion_rules G₁ G₂ r').mp hr
    rcases hr_mem with hrEq | hrEq | ⟨r₁, _, hr1eq⟩ | ⟨r₂, hr₂, hr2eq⟩
    · have hin : r'.input = none := by rw [hrEq]
      rw [hin] at hB; cases hB
    · have hin : r'.input = none := by rw [hrEq]
      rw [hin] at hB; cases hB
    · have hin : r'.input = some (Sum.inl r₁.input) := by rw [hr1eq]
      rw [hin] at hB; cases hB
    · have hlift_inj : Function.Injective (@liftSymRight α G₁.NT G₂.NT) := by
        intro x y hxy
        cases x <;> cases y <;> simp [liftSymRight] at hxy <;> simp [hxy]
      let p₁ := v'.take p'.length
      let q₁ := v'.drop (p'.length + 1)
      have hp₁ : p₁.map liftSymRight = p' := by
        have h1 := congrArg (List.take p'.length) hpq'
        rw [← List.map_take, List.append_assoc, List.take_left] at h1
        exact h1
      have hq₁ : q₁.map liftSymRight = q' := by
        have h1 := congrArg (List.drop (p'.length + 1)) hpq'
        rw [List.drop_append_of_le_length (by simp)] at h1
        rw [List.drop_of_length_le (l := p' ++ [Symbol.nonterminal r'.input]) (by simp),
          List.nil_append, ← List.map_drop] at h1
        exact h1
      have hmid : v' = p₁ ++ [.nonterminal r₂.input] ++ q₁ := by
        apply List.map_injective_iff.mpr hlift_inj
        rw [List.map_append, List.map_append, hp₁, hq₁, List.map_singleton]
        have hin : r'.input = some (Sum.inr r₂.input) := by rw [hr2eq]
        simpa [hin, liftSymRight] using hpq'
      refine ⟨p₁ ++ r₂.output ++ q₁, ?_,
        Relation.ReflTransGen.tail hv' ⟨r₂, hr₂, hmid ▸
          ContextFreeRule.rewrites_of_exists_parts r₂ p₁ q₁⟩⟩
      have hout : r'.output = r₂.output.map liftSymRight := by rw [hr2eq]
      rw [hv2]
      change p' ++ r'.output ++ q' = (p₁ ++ r₂.output ++ q₁).map liftSymRight
      rw [List.map_append, List.map_append, hp₁, hq₁, hout]

/-- Exact language of `cfgUnion G₁ G₂`: `G₁.language + G₂.language` (set union). -/
theorem cfgUnion_language {α : Type*} (G₁ G₂ : ContextFreeGrammar α) :
    (cfgUnion G₁ G₂).language = G₁.language + G₂.language := by
  ext w
  change (cfgUnion G₁ G₂).Derives [.nonterminal none] (w.map Symbol.terminal) ↔
    w ∈ G₁.language ∨ w ∈ G₂.language
  constructor
  · intro hder
    rcases Relation.ReflTransGen.cases_head hder with hEq | ⟨mid, hstep1, hrest⟩
    · cases w <;> simp at hEq
    · obtain ⟨r, hr, hrew⟩ := hstep1
      obtain ⟨p, q, hpq, hmid⟩ := hrew.exists_parts
      let r' : ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT)) := r
      let p' : List (Symbol α (Option (G₁.NT ⊕ G₂.NT))) := p
      let q' : List (Symbol α (Option (G₁.NT ⊕ G₂.NT))) := q
      have hpq' : ([Symbol.nonterminal none] : List (Symbol α (Option (G₁.NT ⊕ G₂.NT)))) =
          p' ++ [Symbol.nonterminal r'.input] ++ q' := hpq
      have hp0 : p' = [] ∧ q' = [] ∧ r'.input = none := by
        rcases hp_def : p' with _ | ⟨hd, tl⟩
        · rw [hp_def] at hpq'
          simp only [List.nil_append, List.singleton_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hpq'
          exact ⟨rfl, hpq'.2.symm, hpq'.1.symm⟩
        · rw [hp_def] at hpq'
          have hlen := congrArg List.length hpq'
          simp at hlen
      obtain ⟨hp_nil, hq_nil, hrin⟩ := hp0
      have hmid' : mid = r'.output := by
        have h1 : mid = p' ++ r'.output ++ q' := hmid
        rw [hp_nil, hq_nil, List.nil_append, List.append_nil] at h1
        exact h1
      subst hmid'
      have hr_mem := (mem_cfgUnion_rules G₁ G₂ r').mp hr
      rcases hr_mem with hrEq | hrEq | ⟨r₁, _, hr1eq⟩ | ⟨r₂, _, hr2eq⟩
      · have hout : r'.output = ([Symbol.nonterminal G₁.initial]).map (@liftSymLeft α G₁.NT G₂.NT) := by
          rw [hrEq]; rfl
        rw [hout] at hrest
        obtain ⟨v', hv', hder1⟩ := cfgUnion_derives_left_rev G₁ G₂ hrest
        have hv'w : v' = w.map Symbol.terminal := by
          have hlift_inj : Function.Injective (@liftSymLeft α G₁.NT G₂.NT) := by
            intro x y hxy
            cases x <;> cases y <;> simp [liftSymLeft] at hxy <;> simp [hxy]
          apply List.map_injective_iff.mpr hlift_inj
          rw [← hv', List.map_map]; rfl
        left
        change G₁.Derives [.nonterminal G₁.initial] (w.map Symbol.terminal)
        rw [← hv'w]
        exact hder1
      · have hout : r'.output = ([Symbol.nonterminal G₂.initial]).map (@liftSymRight α G₁.NT G₂.NT) := by
          rw [hrEq]; rfl
        rw [hout] at hrest
        obtain ⟨v', hv', hder2⟩ := cfgUnion_derives_right_rev G₁ G₂ hrest
        have hv'w : v' = w.map Symbol.terminal := by
          have hlift_inj : Function.Injective (@liftSymRight α G₁.NT G₂.NT) := by
            intro x y hxy
            cases x <;> cases y <;> simp [liftSymRight] at hxy <;> simp [hxy]
          apply List.map_injective_iff.mpr hlift_inj
          rw [← hv', List.map_map]; rfl
        right
        change G₂.Derives [.nonterminal G₂.initial] (w.map Symbol.terminal)
        rw [← hv'w]
        exact hder2
      · have hin : r'.input = some (Sum.inl r₁.input) := by rw [hr1eq]
        rw [hin] at hrin; cases hrin
      · have hin : r'.input = some (Sum.inr r₂.input) := by rw [hr2eq]
        rw [hin] at hrin; cases hrin
  · rintro (h₁ | h₂)
    · let rL : ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT)) :=
        ⟨none, [.nonterminal (some (Sum.inl G₁.initial))]⟩
      have hr : rL ∈ (cfgUnion G₁ G₂).rules := (mem_cfgUnion_rules G₁ G₂ rL).mpr (Or.inl rfl)
      have hstep : (cfgUnion G₁ G₂).Produces [.nonterminal none]
          [.nonterminal (some (Sum.inl G₁.initial))] :=
        ⟨rL, hr, ContextFreeRule.Rewrites.input_output⟩
      have hder := cfgUnion_derives_left G₁ G₂ h₁
      have hm : (w.map (@Symbol.terminal α G₁.NT)).map (@liftSymLeft α G₁.NT G₂.NT) =
          w.map (@Symbol.terminal α (Option (G₁.NT ⊕ G₂.NT))) := by
        rw [List.map_map]; rfl
      have hder' : (cfgUnion G₁ G₂).Derives
          ([Symbol.nonterminal (some (Sum.inl G₁.initial))] : List (Symbol α (Option (G₁.NT ⊕ G₂.NT))))
          (w.map Symbol.terminal) := by
        have htr : ∀ {a b : List (Symbol α (Option (G₁.NT ⊕ G₂.NT)))}, a = b →
            (cfgUnion G₁ G₂).Derives ([Symbol.nonterminal G₁.initial].map liftSymLeft) a →
            (cfgUnion G₁ G₂).Derives ([Symbol.nonterminal G₁.initial].map liftSymLeft) b := by
          rintro _ _ rfl h; exact h
        exact htr hm hder
      exact Relation.ReflTransGen.head hstep hder'
    · let rR : ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT)) :=
        ⟨none, [.nonterminal (some (Sum.inr G₂.initial))]⟩
      have hr : rR ∈ (cfgUnion G₁ G₂).rules :=
        (mem_cfgUnion_rules G₁ G₂ rR).mpr (Or.inr (Or.inl rfl))
      have hstep : (cfgUnion G₁ G₂).Produces [.nonterminal none]
          [.nonterminal (some (Sum.inr G₂.initial))] :=
        ⟨rR, hr, ContextFreeRule.Rewrites.input_output⟩
      have hder := cfgUnion_derives_right G₁ G₂ h₂
      have hm : (w.map (@Symbol.terminal α G₂.NT)).map (@liftSymRight α G₁.NT G₂.NT) =
          w.map (@Symbol.terminal α (Option (G₁.NT ⊕ G₂.NT))) := by
        rw [List.map_map]; rfl
      have hder' : (cfgUnion G₁ G₂).Derives
          ([Symbol.nonterminal (some (Sum.inr G₂.initial))] : List (Symbol α (Option (G₁.NT ⊕ G₂.NT))))
          (w.map Symbol.terminal) := by
        have htr : ∀ {a b : List (Symbol α (Option (G₁.NT ⊕ G₂.NT)))}, a = b →
            (cfgUnion G₁ G₂).Derives ([Symbol.nonterminal G₂.initial].map liftSymRight) a →
            (cfgUnion G₁ G₂).Derives ([Symbol.nonterminal G₂.initial].map liftSymRight) b := by
          rintro _ _ rfl h; exact h
        exact htr hm hder
      exact Relation.ReflTransGen.head hstep hder'

/-- Size upper bound of `cfgUnion G₁ G₂`: at most `cfgSize G₁ + cfgSize G₂ + 6`. -/
theorem cfgUnion_size_le {α : Type*} (G₁ G₂ : ContextFreeGrammar α) :
    cfgSize (cfgUnion G₁ G₂) ≤ cfgSize G₁ + cfgSize G₂ + 6 := by
  classical
  let s₀ : Finset (ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT))) :=
    {⟨none, [.nonterminal (some (Sum.inl G₁.initial))]⟩,
     ⟨none, [.nonterminal (some (Sum.inr G₂.initial))]⟩}
  let s₁ := G₁.rules.image (fun r =>
    (⟨some (Sum.inl r.input), r.output.map (@liftSymLeft α G₁.NT G₂.NT)⟩ :
      ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT))))
  let s₂ := G₂.rules.image (fun r =>
    (⟨some (Sum.inr r.input), r.output.map (@liftSymRight α G₁.NT G₂.NT)⟩ :
      ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT))))
  change ∑ r ∈ s₀ ∪ s₁ ∪ s₂, (r.output.length + 2) ≤
    (∑ r ∈ G₁.rules, (r.output.length + 2)) + (∑ r ∈ G₂.rules, (r.output.length + 2)) + 6
  have hu1 := finset_sum_union_le (s₀ ∪ s₁) s₂ (fun r => r.output.length + 2)
  have hu2 := finset_sum_union_le s₀ s₁ (fun r => r.output.length + 2)
  have hs0 : ∑ r ∈ s₀, (r.output.length + 2) ≤ 6 := by
    have hne : (⟨none, [.nonterminal (some (Sum.inl G₁.initial))]⟩ :
        ContextFreeRule α (Option (G₁.NT ⊕ G₂.NT))) ≠
        ⟨none, [.nonterminal (some (Sum.inr G₂.initial))]⟩ := by
      intro h; have := congrArg ContextFreeRule.output h; simp at this
    simp only [s₀, Finset.sum_pair hne]; simp
  have hs1 : ∑ r ∈ s₁, (r.output.length + 2) ≤ ∑ r ∈ G₁.rules, (r.output.length + 2) := by
    refine (finset_sum_image_le G₁.rules _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun r _ => by simp
  have hs2 : ∑ r ∈ s₂, (r.output.length + 2) ≤ ∑ r ∈ G₂.rules, (r.output.length + 2) := by
    refine (finset_sum_image_le G₂.rules _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun r _ => by simp
  omega

/-- Compile any finite `DFA α Q` into an equivalent right-linear `ContextFreeGrammar α`. -/
noncomputable def dfaToCFG {α Q : Type} [Fintype α] [Fintype Q] (D : DFA α Q) :
    ContextFreeGrammar α where
  NT := Q
  initial := D.start
  rules := by
    classical
    exact
      ((Finset.univ : Finset (Q × α)).image (fun p =>
        ⟨p.1, [.terminal p.2, .nonterminal (D.step p.1 p.2)]⟩)) ∪
      ((Finset.univ.filter (fun q : Q => q ∈ D.accept)).image (fun q => ⟨q, []⟩))

/-- Right-linear invariant of `dfaToCFG D`: from `[.nonterminal q]` it derives
`w.map terminal ++ [.nonterminal (D.evalFrom q w)]`. -/
theorem dfaToCFG_derives_evalFrom {α Q : Type} [Fintype α] [Fintype Q]
    (D : DFA α Q) (q : Q) (w : List α) :
    (dfaToCFG D).Derives [.nonterminal q]
      (w.map Symbol.terminal ++ [.nonterminal (D.evalFrom q w)]) := by
  induction w generalizing q with
  | nil => exact Relation.ReflTransGen.refl
  | cons a w ih =>
    let r : ContextFreeRule α Q := ⟨q, [.terminal a, .nonterminal (D.step q a)]⟩
    have hr : r ∈ (dfaToCFG D).rules := by
      classical
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q, a), Finset.mem_univ _, rfl⟩)
    have hstep : (dfaToCFG D).Produces [.nonterminal q]
        [.terminal a, .nonterminal (D.step q a)] :=
      ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    have hrest := ContextFreeGrammar.Derives.append_left (ih (D.step q a)) [.terminal a]
    simpa [DFA.evalFrom_cons, List.map_cons] using Relation.ReflTransGen.head hstep hrest

/-- Soundness of `dfaToCFG D`: every derivation from `[.nonterminal q]` produces either a terminal
word in `D.acceptsFrom q` or `u.map terminal ++ [.nonterminal (D.evalFrom q u)]`. -/
theorem dfaToCFG_derives_sound {α Q : Type} [Fintype α] [Fintype Q]
    (D : DFA α Q) (q : Q) {v : List (Symbol α Q)}
    (h : (dfaToCFG D).Derives [.nonterminal q] v) :
    (∃ u : List α, v = u.map Symbol.terminal ∧ D.evalFrom q u ∈ D.accept) ∨
    (∃ u : List α, v = u.map Symbol.terminal ++ [.nonterminal (D.evalFrom q u)]) := by
  induction h with
  | refl => exact Or.inr ⟨[], rfl⟩
  | tail _ hstep ih =>
    obtain ⟨r, hr, hrew⟩ := hstep
    obtain ⟨p, q', hpq, hv2⟩ := hrew.exists_parts
    let r' : ContextFreeRule α Q := r
    let p' : List (Symbol α Q) := p
    let q'' : List (Symbol α Q) := q'
    rcases ih with ⟨u, hu, _⟩ | ⟨u, hu⟩
    · exfalso
      have hpq' : u.map (@Symbol.terminal α Q) = p' ++ [Symbol.nonterminal r'.input] ++ q'' :=
        hu.symm.trans hpq
      have hmem : Symbol.nonterminal r'.input ∈ u.map (@Symbol.terminal α Q) := by
        rw [hpq']; simp
      simp at hmem
    · have hpq' : u.map (@Symbol.terminal α Q) ++ [.nonterminal (D.evalFrom q u)] =
          p' ++ [Symbol.nonterminal r'.input] ++ q'' := hu.symm.trans hpq
      have hmem_p : ∀ s ∈ p', ∃ a, s = Symbol.terminal a := by
        intro s hs
        have h1 : s ∈ u.map (@Symbol.terminal α Q) ++ [.nonterminal (D.evalFrom q u)] := by
          rw [hpq']; simp [hs]
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at h1
        rcases h1 with ⟨a, _, rfl⟩ | rfl
        · exact ⟨a, rfl⟩
        · exfalso
          let isNT : Symbol α Q → Bool := fun | .nonterminal _ => true | .terminal _ => false
          have hcnt := congrArg (List.countP isNT) hpq'
          simp only [List.countP_append, List.countP_cons, List.countP_nil, isNT] at hcnt
          have h0 : List.countP isNT (u.map (@Symbol.terminal α Q)) = 0 := by
            induction u with | nil => rfl | cons _ _ _ => simp [isNT]
          have hpos : 1 ≤ List.countP isNT p' :=
            List.countP_pos_iff.mpr ⟨_, hs, rfl⟩
          simp only [isNT] at h0 hpos
          rw [h0] at hcnt
          omega
      have hplen : p'.length = u.length := by
        have h1 : p'.length ≤ u.length := by
          by_contra hgt
          have hlt : u.length < p'.length := by omega
          have hget := congrArg (fun l => l[u.length]?) hpq'
          rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
            List.getElem?_cons_zero] at hget
          rw [List.append_assoc, List.getElem?_append_left hlt] at hget
          obtain ⟨a, ha⟩ := hmem_p _ (List.getElem_mem hlt)
          rw [List.getElem?_eq_getElem hlt, ha] at hget
          cases hget
        have h2 : ¬ p'.length < u.length := by
          intro hlt
          have hget := congrArg (fun l => l[p'.length]?) hpq'
          rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map] at hget
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
          simp only [List.singleton_append, List.getElem?_cons_zero] at hget
          cases hget' : u[p'.length]? with
          | none => rw [hget'] at hget; simp at hget
          | some a => rw [hget'] at hget; simp at hget
        omega
      have hp_eq : p' = u.map (@Symbol.terminal α Q) := by
        have h1 := congrArg (List.take u.length) hpq'
        rw [List.take_left' (by simp), List.append_assoc, List.take_left' hplen] at h1
        exact h1.symm
      have hrest : [.nonterminal (D.evalFrom q u)] = [.nonterminal r'.input] ++ q'' := by
        have h1 := congrArg (List.drop u.length) hpq'
        rw [List.drop_left' (by simp), List.append_assoc, List.drop_left' hplen] at h1
        exact h1
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
      have hrin : r'.input = D.evalFrom q u := Symbol.nonterminal.inj hrest.1.symm
      have hq_nil : q'' = [] := hrest.2.symm
      classical
      have hr_mem : r' ∈ ((Finset.univ : Finset (Q × α)).image (fun p =>
          ⟨p.1, [.terminal p.2, .nonterminal (D.step p.1 p.2)]⟩)) ∪
        ((Finset.univ.filter (fun q : Q => q ∈ D.accept)).image (fun q => ⟨q, []⟩)) := hr
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter] at hr_mem
      rcases hr_mem with ⟨⟨q₁, a⟩, hrEq⟩ | ⟨q₁, hq₁, hrEq⟩
      · right
        have hq1 : q₁ = D.evalFrom q u := by
          have := congrArg ContextFreeRule.input hrEq
          exact this.trans hrin
        have hout : r'.output = [.terminal a, .nonterminal (D.step q₁ a)] := by rw [← hrEq]
        subst hq1
        refine ⟨u ++ [a], ?_⟩
        have hv2' : _ = p' ++ r'.output ++ q'' := hv2
        rw [hv2', hp_eq, hout, hq_nil, List.append_nil, List.map_append, List.map_singleton,
          DFA.evalFrom_of_append, DFA.evalFrom_singleton]
        simp [List.append_assoc]
      · left
        have hq1 : q₁ = D.evalFrom q u := by
          have := congrArg ContextFreeRule.input hrEq
          exact this.trans hrin
        have hout : r'.output = [] := by rw [← hrEq]
        subst hq1
        refine ⟨u, ?_, hq₁⟩
        have hv2' : _ = p' ++ r'.output ++ q'' := hv2
        rw [hv2', hp_eq, hout, hq_nil]
        simp

/-- `dfaToCFG D` generates exactly `D.accepts`. -/
theorem dfaToCFG_language {α Q : Type} [Fintype α] [Fintype Q] (D : DFA α Q) :
    (dfaToCFG D).language = D.accepts := by
  ext w
  change (dfaToCFG D).Derives [.nonterminal D.start] (w.map Symbol.terminal) ↔
    D.evalFrom D.start w ∈ D.accept
  constructor
  · intro hder
    rcases dfaToCFG_derives_sound D D.start hder with ⟨u, hu, hacc⟩ | ⟨u, hu⟩
    · have huw : u = w := by
        apply List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h)
        exact hu.symm
      exact huw ▸ hacc
    · exfalso
      have hu' : w.map (@Symbol.terminal α Q) =
          u.map (@Symbol.terminal α Q) ++ [.nonterminal (D.evalFrom D.start u)] := hu
      have hmem : Symbol.nonterminal (D.evalFrom D.start u) ∈ w.map (@Symbol.terminal α Q) := by
        rw [hu']; simp
      simp at hmem
  · intro hacc
    let r : ContextFreeRule α (dfaToCFG D).NT := ⟨D.evalFrom D.start w, []⟩
    have hr : r ∈ (dfaToCFG D).rules := by
      classical
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨D.evalFrom D.start w,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩, rfl⟩)
    have hstep : (dfaToCFG D).Produces
        (w.map Symbol.terminal ++ [.nonterminal (D.evalFrom D.start w)])
        (w.map Symbol.terminal) := by
      refine ⟨r, hr, ?_⟩
      simpa [r] using ContextFreeRule.rewrites_of_exists_parts r (w.map Symbol.terminal) []
    exact Relation.ReflTransGen.tail (dfaToCFG_derives_evalFrom D D.start w) hstep

/-- Size bound of `dfaToCFG D`: at most `4 * |Q| * |α| + 2 * |Q|`. -/
theorem dfaToCFG_size_le {α Q : Type} [Fintype α] [Fintype Q] (D : DFA α Q) :
    cfgSize (dfaToCFG D) ≤ 4 * Fintype.card Q * Fintype.card α + 2 * Fintype.card Q := by
  classical
  let s₁ := (Finset.univ : Finset (Q × α)).image (fun p =>
    (⟨p.1, [.terminal p.2, .nonterminal (D.step p.1 p.2)]⟩ : ContextFreeRule α Q))
  let s₂ := (Finset.univ.filter (fun q : Q => q ∈ D.accept)).image
    (fun q => (⟨q, []⟩ : ContextFreeRule α Q))
  change ∑ r ∈ s₁ ∪ s₂, (r.output.length + 2) ≤ _
  refine (finset_sum_union_le s₁ s₂ (fun r => r.output.length + 2)).trans ?_
  have h1 : ∑ r ∈ s₁, (r.output.length + 2) ≤ 4 * Fintype.card Q * Fintype.card α := by
    refine (finset_sum_image_le Finset.univ _ _).trans ?_
    simp only [List.length_cons, List.length_nil, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, smul_eq_mul]
    have h4 : (0 + 1 + 1 + 2 : ℕ) = 4 := rfl
    rw [h4, Nat.mul_comm _ 4, ← Nat.mul_assoc]
  have h2 : ∑ r ∈ s₂, (r.output.length + 2) ≤ 2 * Fintype.card Q := by
    refine (finset_sum_image_le _ _ _).trans ?_
    simp only [List.length_nil, zero_add, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (fun q : Q => q ∈ D.accept)).card ≤ Fintype.card Q :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  omega

/-- Prefix-matching DFA recognizing `{ w | p.IsPrefix w }` with `p.length + 2` states. -/
def startPrefixDFA {α : Type} [DecidableEq α] (p : List α) : DFA α (Option (Fin (p.length + 1))) where
  step s a :=
    match s with
    | none => none
    | some k =>
        if h : k.val < p.length then
          if a = p[k.val] then some ⟨k.val + 1, by omega⟩ else none
        else
          some k
  start := some ⟨0, Nat.succ_pos _⟩
  accept := {some ⟨p.length, Nat.lt_succ_self _⟩}

/-- Exact state tracking of `startPrefixDFA p`. -/
theorem startPrefixDFA_evalFrom {α : Type} [DecidableEq α] (p : List α) (w : List α) :
    ∀ k : Fin (p.length + 1),
      (startPrefixDFA p).evalFrom (some k) w =
        if h : w.length < p.length - k.val then
          if w = (p.drop k.val).take w.length then some ⟨k.val + w.length, by omega⟩ else none
        else
          if (p.drop k.val).IsPrefix w then some ⟨p.length, Nat.lt_succ_self _⟩ else none := by
  induction w with
  | nil =>
    intro k
    have hklt : k.val ≤ p.length := Nat.lt_succ_iff.mp k.isLt
    by_cases hlt : 0 < p.length - k.val
    · simp [hlt]
    · have hk : k = ⟨p.length, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
      subst hk
      simp
  | cons a w ih =>
    intro k
    have hklt : k.val ≤ p.length := Nat.lt_succ_iff.mp k.isLt
    rw [DFA.evalFrom_cons]
    by_cases hk : k.val < p.length
    · have hstep : (startPrefixDFA p).step (some k) a =
          if a = p[k.val] then some ⟨k.val + 1, by omega⟩ else none := by
        simp [startPrefixDFA, hk]
      rw [hstep]
      by_cases ha : a = p[k.val]
      · simp only [ha, ↓reduceIte]
        rw [ih ⟨k.val + 1, by omega⟩]
        have hdrop : p.drop k.val = p[k.val] :: p.drop (k.val + 1) := List.drop_eq_getElem_cons hk
        by_cases hlen : w.length + 1 < p.length - k.val
        · have hlen' : w.length < p.length - (k.val + 1) := by omega
          simp only [List.length_cons, hlen, hlen', ↓reduceDIte, hdrop, List.take_succ_cons,
            List.cons.injEq, true_and]
          split_ifs with heq
          · congr 1; apply Fin.ext; dsimp; omega
          · rfl
        · have hlen' : ¬ (w.length < p.length - (k.val + 1)) := by omega
          simp only [List.length_cons, hlen, hlen', ↓reduceDIte, hdrop, List.cons_prefix_cons,
            true_and]
      · simp only [ha, ↓reduceIte]
        have hnone : ∀ u, (startPrefixDFA p).evalFrom none u = none := by
          intro u; induction u with | nil => rfl | cons b u ihu => exact ihu
        rw [hnone]
        have hdrop : p.drop k.val = p[k.val] :: p.drop (k.val + 1) := List.drop_eq_getElem_cons hk
        split_ifs with hlen hEq hPre
        · simp only [hdrop, List.length_cons, List.take_succ_cons, List.cons.injEq] at hEq
          exact absurd hEq.1 ha
        · rfl
        · simp only [hdrop, List.cons_prefix_cons] at hPre
          exact absurd hPre.1.symm ha
        · rfl
    · have hkeq : k = ⟨p.length, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
      subst hkeq
      have hstep : (startPrefixDFA p).step (some ⟨p.length, Nat.lt_succ_self _⟩) a =
          some ⟨p.length, Nat.lt_succ_self _⟩ := by
        simp [startPrefixDFA]
      rw [hstep, ih ⟨p.length, Nat.lt_succ_self _⟩]
      simp

/-- `startPrefixDFA p` recognizes `{ w | p.IsPrefix w }`. -/
theorem startPrefixDFA_accepts {α : Type} [DecidableEq α] (p : List α) (w : List α) :
    w ∈ (startPrefixDFA p).accepts ↔ p.IsPrefix w := by
  change (startPrefixDFA p).evalFrom (some ⟨0, Nat.succ_pos _⟩) w =
      some ⟨p.length, Nat.lt_succ_self _⟩ ↔ p.IsPrefix w
  rw [startPrefixDFA_evalFrom]
  simp only [Nat.sub_zero, List.drop_zero, zero_add]
  by_cases hlen : w.length < p.length
  · simp only [hlen, ↓reduceDIte]
    constructor
    · intro h
      split_ifs at h with hEq
      have hval := congrArg Fin.val (Option.some.inj h)
      dsimp at hval
      omega
    · intro hpre
      have := hpre.length_le
      omega
  · simp only [hlen, ↓reduceDIte]
    split_ifs with hpre <;> simp [hpre]

/-- Lift a symbol of `G` into `wrapSubstringCFG sepL sepR G`. -/
def liftWrapSym {α NT : Type*} : Symbol α NT → Symbol α (Option (Option NT))
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (some (some A))

/-- Wrap any grammar `G` inside arbitrary prefix and suffix words delimited by `sepL` and `sepR`:
generates `{ p ++ [sepL] ++ m ++ [sepR] ++ q | m ∈ G.language }`. -/
noncomputable def wrapSubstringCFG {α : Type} [Fintype α]
    (sepL sepR : α) (G : ContextFreeGrammar α) : ContextFreeGrammar α where
  NT := Option (Option G.NT)
  initial := none
  rules := by
    classical
    exact
      ({⟨none, [.nonterminal (some none), .terminal sepL, .nonterminal (some (some G.initial)),
          .terminal sepR, .nonterminal (some none)]⟩,
        ⟨some none, []⟩} : Finset (ContextFreeRule α (Option (Option G.NT)))) ∪
      ((Finset.univ : Finset α).image (fun a =>
        ⟨some none, [.terminal a, .nonterminal (some none)]⟩)) ∪
      (G.rules.image (fun r => ⟨some (some r.input), r.output.map liftWrapSym⟩))

/-- Rule membership characterization for `wrapSubstringCFG sepL sepR G`. -/
theorem mem_wrapSubstringCFG_rules {α : Type} [Fintype α]
    (sepL sepR : α) (G : ContextFreeGrammar α)
    (r : ContextFreeRule α (Option (Option G.NT))) :
    r ∈ (wrapSubstringCFG sepL sepR G).rules ↔
      r = ⟨none, [.nonterminal (some none), .terminal sepL, .nonterminal (some (some G.initial)),
            .terminal sepR, .nonterminal (some none)]⟩ ∨
      r = ⟨some none, []⟩ ∨
      (∃ a : α, r = ⟨some none, [.terminal a, .nonterminal (some none)]⟩) ∨
      (∃ r₀ ∈ G.rules, r = ⟨some (some r₀.input), r₀.output.map liftWrapSym⟩) := by
  classical
  change r ∈ ({⟨none, [.nonterminal (some none), .terminal sepL,
          .nonterminal (some (some G.initial)), .terminal sepR, .nonterminal (some none)]⟩,
        ⟨some none, []⟩} : Finset (ContextFreeRule α (Option (Option G.NT)))) ∪
      ((Finset.univ : Finset α).image (fun a =>
        ⟨some none, [.terminal a, .nonterminal (some none)]⟩)) ∪
      (G.rules.image (fun r₀ => ⟨some (some r₀.input), r₀.output.map liftWrapSym⟩)) ↔ _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (((h | h) | ⟨a, h⟩) | ⟨r₀, hr₀, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨a, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r₀, hr₀, h.symm⟩))
  · rintro (h | h | ⟨a, h⟩ | ⟨r₀, hr₀, h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨a, h.symm⟩)
    · exact Or.inr ⟨r₀, hr₀, h.symm⟩

/-- `wrapSubstringCFG sepL sepR G` generates `{ p ++ [sepL] ++ m ++ [sepR] ++ q | m ∈ G.language }`. -/
theorem wrapSubstringCFG_language {α : Type} [Fintype α]
    (sepL sepR : α) (G : ContextFreeGrammar α) (w : List α) :
    w ∈ (wrapSubstringCFG sepL sepR G).language ↔
      ∃ p m q : List α, w = p ++ [sepL] ++ m ++ [sepR] ++ q ∧ m ∈ G.language := by
  have hAny_der : ∀ u : List α,
      (wrapSubstringCFG sepL sepR G).Derives [.nonterminal (some none)] (u.map Symbol.terminal) := by
    intro u
    induction u with
    | nil =>
      let r : ContextFreeRule α (Option (Option G.NT)) := ⟨some none, []⟩
      have hr : r ∈ (wrapSubstringCFG sepL sepR G).rules :=
        (mem_wrapSubstringCFG_rules sepL sepR G r).mpr (Or.inr (Or.inl rfl))
      exact Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    | cons a u ih =>
      let r : ContextFreeRule α (Option (Option G.NT)) :=
        ⟨some none, [.terminal a, .nonterminal (some none)]⟩
      have hr : r ∈ (wrapSubstringCFG sepL sepR G).rules :=
        (mem_wrapSubstringCFG_rules sepL sepR G r).mpr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
      have h1 : (wrapSubstringCFG sepL sepR G).Produces [.nonterminal (some none)]
          [.terminal a, .nonterminal (some none)] :=
        ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
      exact Relation.ReflTransGen.head h1 (ContextFreeGrammar.Derives.append_left ih [.terminal a])
  have hG_fwd : ∀ {u v : List (Symbol α G.NT)}, G.Derives u v →
      (wrapSubstringCFG sepL sepR G).Derives (u.map liftWrapSym) (v.map liftWrapSym) := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      obtain ⟨r, hr, hrew⟩ := hstep
      obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
      let r' : ContextFreeRule α (Option (Option G.NT)) :=
        ⟨some (some r.input), r.output.map liftWrapSym⟩
      have hr' : r' ∈ (wrapSubstringCFG sepL sepR G).rules :=
        (mem_wrapSubstringCFG_rules sepL sepR G r').mpr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))
      refine ⟨r', hr', ?_⟩
      have h1 := ContextFreeRule.rewrites_of_exists_parts r' (p.map liftWrapSym) (q.map liftWrapSym)
      have hL : p.map liftWrapSym ++ [Symbol.nonterminal r'.input] ++ q.map liftWrapSym =
          (p ++ [Symbol.nonterminal r.input] ++ q).map liftWrapSym := by
        simp [List.map_append, r', liftWrapSym]
      have hR : p.map liftWrapSym ++ r'.output ++ q.map liftWrapSym =
          (p ++ r.output ++ q).map liftWrapSym := by
        simp [List.map_append, r']
      rw [hL, hR] at h1
      exact h1
  -- Reusable step helper when a `some none` nonterminal is rewritten by `out` whose symbols are
  -- either `some none` or terminals.
  have hstep_any :
      ∀ (lhs rhs p' q' out : List (Symbol α (Option (Option G.NT)))) (mid : List (Symbol α G.NT)),
        (∀ s ∈ lhs, s = .nonterminal (some none) ∨ ∃ a, s = .terminal a) →
        (∀ s ∈ rhs, s = .nonterminal (some none) ∨ ∃ a, s = .terminal a) →
        (∀ s ∈ out, s = .nonterminal (some none) ∨ ∃ a, s = .terminal a) →
        lhs ++ [.terminal sepL] ++ mid.map liftWrapSym ++ [.terminal sepR] ++ rhs =
          p' ++ [.nonterminal (some none)] ++ q' →
        ∃ lhs' rhs' : List (Symbol α (Option (Option G.NT))),
          (∀ s ∈ lhs', s = .nonterminal (some none) ∨ ∃ a, s = .terminal a) ∧
          (∀ s ∈ rhs', s = .nonterminal (some none) ∨ ∃ a, s = .terminal a) ∧
          p' ++ out ++ q' =
            lhs' ++ [.terminal sepL] ++ mid.map liftWrapSym ++ [.terminal sepR] ++ rhs' := by
    intro lhs rhs p' q' out mid hlhs hrhs hout hpq'
    let core : List (Symbol α (Option (Option G.NT))) :=
      [.terminal sepL] ++ mid.map liftWrapSym ++ [.terminal sepR]
    have hcore_no : ∀ s ∈ core, s ≠ .nonterminal (some none) := by
      intro s hs
      simp only [core, List.mem_append, List.mem_singleton, List.mem_map] at hs
      rcases hs with (rfl | ⟨x, _, rfl⟩) | rfl
      · simp
      · cases x <;> simp [liftWrapSym]
      · simp
    have hpq_core : lhs ++ (core ++ rhs) = p' ++ ([.nonterminal (some none)] ++ q') := by
      simpa [core, List.append_assoc] using hpq'
    by_cases hlt : p'.length < lhs.length
    · have hlhs_take : lhs.take p'.length = p' := by
        have h1 := congrArg (List.take p'.length) hpq_core
        rw [List.take_append_of_le_length (le_of_lt hlt), List.take_left] at h1
        exact h1
      have hlhs_at : lhs[p'.length] = .nonterminal (some none) := by
        have h1 := congrArg (fun l => l[p'.length]?) hpq_core
        rw [List.getElem?_append_left hlt, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
          List.getElem?_eq_getElem hlt] at h1
        exact Option.some.inj h1
      have hq_eq : lhs.drop (p'.length + 1) ++ (core ++ rhs) = q' := by
        have hpq_r : lhs ++ (core ++ rhs) = (p' ++ [.nonterminal (some none)]) ++ q' := by
          simpa [List.append_assoc] using hpq_core
        have h1 := congrArg (List.drop (p'.length + 1)) hpq_r
        rw [List.drop_append_of_le_length (Nat.succ_le_of_lt hlt),
          List.drop_left' (by simp)] at h1
        exact h1
      have hlhs_split : lhs = p' ++ [.nonterminal (some none)] ++ lhs.drop (p'.length + 1) := by
        calc lhs = lhs.take p'.length ++ lhs.drop p'.length := (List.take_append_drop _ _).symm
          _ = p' ++ ([.nonterminal (some none)] ++ lhs.drop (p'.length + 1)) := by
              rw [hlhs_take, List.drop_eq_getElem_cons hlt, hlhs_at]; rfl
          _ = p' ++ [.nonterminal (some none)] ++ lhs.drop (p'.length + 1) := by
              simp [List.append_assoc]
      refine ⟨p' ++ out ++ lhs.drop (p'.length + 1), rhs, ?_, hrhs, ?_⟩
      · intro s hs
        simp only [List.mem_append] at hs
        rcases hs with (hsp | hso) | hsd
        · exact hlhs s (by rw [hlhs_split]; simp [hsp])
        · exact hout s hso
        · exact hlhs s (List.mem_of_mem_drop hsd)
      · rw [← hq_eq]
        simp [core, List.append_assoc]
    · have hpq_lc : (lhs ++ core) ++ rhs = p' ++ ([.nonterminal (some none)] ++ q') := by
        simpa [List.append_assoc] using hpq_core
      have hge : (lhs ++ core).length ≤ p'.length := by
        by_contra hlt2
        have hlt2' : p'.length < (lhs ++ core).length := Nat.lt_of_not_ge hlt2
        have h1 := congrArg (fun l => l[p'.length]?) hpq_lc
        rw [List.getElem?_append_left hlt2', List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at h1
        have hge_l : lhs.length ≤ p'.length := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge_l] at h1
        exact hcore_no _ (List.mem_of_getElem? h1) rfl
      let p₁ := p'.drop (lhs ++ core).length
      have hp_eq : p' = (lhs ++ core) ++ p₁ := by
        have h1 := congrArg (List.take (lhs ++ core).length) hpq_lc
        rw [List.take_left, List.take_append_of_le_length hge] at h1
        calc p' = p'.take (lhs ++ core).length ++ p₁ := (List.take_append_drop _ _).symm
          _ = (lhs ++ core) ++ p₁ := by rw [← h1]
      have hrhs_eq : rhs = p₁ ++ [.nonterminal (some none)] ++ q' := by
        have h1 := congrArg (List.drop (lhs ++ core).length) hpq_lc
        rw [List.drop_left, List.drop_append_of_le_length hge] at h1
        simpa [p₁, List.append_assoc] using h1
      refine ⟨lhs, p₁ ++ out ++ q', hlhs, ?_, ?_⟩
      · intro s hs
        simp only [List.mem_append] at hs
        rcases hs with (hsp | hso) | hsq
        · exact hrhs s (by rw [hrhs_eq]; simp [hsp])
        · exact hout s hso
        · exact hrhs s (by rw [hrhs_eq]; simp [hsq])
      · rw [hp_eq]
        simp [core, List.append_assoc]
  have hsound : ∀ {v : List (Symbol α (Option (Option G.NT)))},
      (wrapSubstringCFG sepL sepR G).Derives
        [.nonterminal (some none), .terminal sepL, .nonterminal (some (some G.initial)),
         .terminal sepR, .nonterminal (some none)] v →
      ∃ (lhs rhs : List (Symbol α (Option (Option G.NT)))) (mid : List (Symbol α G.NT)),
        (∀ s ∈ lhs, s = .nonterminal (some none) ∨ ∃ a, s = .terminal a) ∧
        (∀ s ∈ rhs, s = .nonterminal (some none) ∨ ∃ a, s = .terminal a) ∧
        G.Derives [.nonterminal G.initial] mid ∧
        v = lhs ++ [.terminal sepL] ++ mid.map liftWrapSym ++ [.terminal sepR] ++ rhs := by
    intro v hder
    induction hder with
    | refl =>
      refine ⟨[.nonterminal (some none)], [.nonterminal (some none)], [.nonterminal G.initial],
        by simp, by simp, Relation.ReflTransGen.refl, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨lhs, rhs, mid, hlhs, hrhs, hmid, hv⟩ := ih
      obtain ⟨r, hr, hrew⟩ := hstep
      obtain ⟨p, q, hpq, hv2⟩ := hrew.exists_parts
      let r' : ContextFreeRule α (Option (Option G.NT)) := r
      let p' : List (Symbol α (Option (Option G.NT))) := p
      let q' : List (Symbol α (Option (Option G.NT))) := q
      have hpq' : lhs ++ [.terminal sepL] ++ mid.map liftWrapSym ++ [.terminal sepR] ++ rhs =
          p' ++ [Symbol.nonterminal r'.input] ++ q' := hv.symm.trans hpq
      have hlhs_no_G : ∀ s ∈ lhs, ∀ A : G.NT, s ≠ .nonterminal (some (some A)) := by
        intro s hs A
        rcases hlhs s hs with rfl | ⟨a, rfl⟩ <;> simp
      have hrhs_no_G : ∀ s ∈ rhs, ∀ A : G.NT, s ≠ .nonterminal (some (some A)) := by
        intro s hs A
        rcases hrhs s hs with rfl | ⟨a, rfl⟩ <;> simp
      have hr_mem := (mem_wrapSubstringCFG_rules sepL sepR G r').mp hr
      rcases hr_mem with hrEq | hrEq | ⟨a, hrEq⟩ | ⟨r₀, hr₀, hrEq⟩
      · exfalso
        have hin : r'.input = none := by rw [hrEq]
        have hmem : (Symbol.nonterminal none : Symbol α (Option (Option G.NT))) ∈
            lhs ++ [.terminal sepL] ++ mid.map liftWrapSym ++ [.terminal sepR] ++ rhs := by
          rw [hpq', hin]; simp
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at hmem
        rcases hmem with ((((h | h) | ⟨x, _, hx⟩) | h) | h)
        · rcases hlhs _ h with h1 | ⟨a, h1⟩ <;> cases h1
        · cases h
        · cases x <;> simp [liftWrapSym] at hx
        · cases h
        · rcases hrhs _ h with h1 | ⟨a, h1⟩ <;> cases h1
      · have hin : r'.input = some none := by rw [hrEq]
        have hout : r'.output = [] := by rw [hrEq]
        rw [hin] at hpq'
        obtain ⟨lhs', rhs', hlhs', hrhs', heq⟩ :=
          hstep_any lhs rhs p' q' [] mid hlhs hrhs (by simp) hpq'
        refine ⟨lhs', rhs', mid, hlhs', hrhs', hmid, ?_⟩
        have hv2' : _ = p' ++ r'.output ++ q' := hv2
        rw [hv2', hout]
        exact heq
      · have hin : r'.input = some none := by rw [hrEq]
        have hout : r'.output = [.terminal a, .nonterminal (some none)] := by rw [hrEq]
        rw [hin] at hpq'
        obtain ⟨lhs', rhs', hlhs', hrhs', heq⟩ :=
          hstep_any lhs rhs p' q' [.terminal a, .nonterminal (some none)] mid hlhs hrhs
            (fun s hs => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              · exact Or.inr ⟨a, rfl⟩
              · exact Or.inl rfl)
            hpq'
        refine ⟨lhs', rhs', mid, hlhs', hrhs', hmid, ?_⟩
        have hv2' : _ = p' ++ r'.output ++ q' := hv2
        rw [hv2', hout]
        exact heq
      · have hin : r'.input = some (some r₀.input) := by rw [hrEq]
        have hout : r'.output = r₀.output.map liftWrapSym := by rw [hrEq]
        rw [hin] at hpq'
        let Lpre : List (Symbol α (Option (Option G.NT))) := lhs ++ [.terminal sepL]
        let Rsuf : List (Symbol α (Option (Option G.NT))) := [.terminal sepR] ++ rhs
        have hpq_lr : Lpre ++ (mid.map liftWrapSym ++ Rsuf) =
            p' ++ ([.nonterminal (some (some r₀.input))] ++ q') := by
          simpa [Lpre, Rsuf, List.append_assoc] using hpq'
        have hge : Lpre.length ≤ p'.length := by
          by_contra hlt
          have hlt' : p'.length < Lpre.length := Nat.lt_of_not_ge hlt
          have hget := congrArg (fun l => l[p'.length]?) hpq_lr
          rw [List.getElem?_append_left hlt', List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hget
          have hm := List.mem_of_getElem? hget
          simp only [Lpre, List.mem_append, List.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact hlhs_no_G _ h1 r₀.input rfl
          · cases h2
        have hlt_end : p'.length < Lpre.length + mid.length := by
          by_contra hge2
          have hpq_lm : (Lpre ++ mid.map liftWrapSym) ++ Rsuf =
              p' ++ ([.nonterminal (some (some r₀.input))] ++ q') := by
            simpa [List.append_assoc] using hpq_lr
          have hidx : (Lpre ++ mid.map liftWrapSym).length ≤ p'.length := by
            simp only [List.length_append, List.length_map]; omega
          have hget := congrArg (fun l => l[p'.length]?) hpq_lm
          rw [List.getElem?_append_right hidx, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hget
          have hm := List.mem_of_getElem? hget
          simp only [Rsuf, List.mem_append, List.mem_singleton] at hm
          rcases hm with h1 | h2
          · cases h1
          · exact hrhs_no_G _ h2 r₀.input rfl
        let k := p'.length - Lpre.length
        have hk : k < mid.length := by omega
        let midL := mid.take k
        let midR := mid.drop (k + 1)
        have hlift_inj : Function.Injective (@liftWrapSym α G.NT) := by
          intro x y hxy; cases x <;> cases y <;> simp [liftWrapSym] at hxy <;> simp [hxy]
        have hp_eq : p' = Lpre ++ midL.map liftWrapSym := by
          have h1 := congrArg (List.take p'.length) hpq_lr
          rw [List.take_left, List.take_append, List.take_of_length_le hge] at h1
          have h2 : (mid.map liftWrapSym ++ Rsuf).take (p'.length - Lpre.length) =
              midL.map liftWrapSym := by
            rw [List.take_append_of_le_length (by simp; omega), List.map_take]
          rw [h2] at h1
          exact h1.symm
        have hq_eq : q' = midR.map liftWrapSym ++ Rsuf := by
          have hpq_lr2 : Lpre ++ (mid.map liftWrapSym ++ Rsuf) =
              (p' ++ [.nonterminal (some (some r₀.input))]) ++ q' := by
            simpa [List.append_assoc] using hpq_lr
          have hdrop_r : ((p' ++ [Symbol.nonterminal (some (some r₀.input))]) ++ q').drop (p'.length + 1) = q' :=
            List.drop_left' (by simp)
          have h1 := congrArg (List.drop (p'.length + 1)) hpq_lr2
          rw [hdrop_r, List.drop_append, List.drop_of_length_le (l := Lpre) (by omega),
            List.nil_append] at h1
          have hsub : p'.length + 1 - Lpre.length = k + 1 := by omega
          rw [hsub, List.drop_append_of_le_length (by simp; omega), ← List.map_drop] at h1
          exact h1.symm
        have hmid_at : mid[k] = .nonterminal r₀.input := by
          have hget := congrArg (fun l => l[p'.length]?) hpq_lr
          rw [List.getElem?_append_right hge, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hget
          rw [List.getElem?_append_left (by simp; omega)] at hget
          change (mid.map liftWrapSym)[k]? = some (Symbol.nonterminal (some (some r₀.input))) at hget
          rw [List.getElem?_map, List.getElem?_eq_getElem hk] at hget
          exact hlift_inj (Option.some.inj hget)
        have hmid_split : mid = midL ++ [.nonterminal r₀.input] ++ midR := by
          calc mid = mid.take k ++ mid.drop k := (List.take_append_drop k mid).symm
            _ = midL ++ ([.nonterminal r₀.input] ++ midR) := by
                rw [List.drop_eq_getElem_cons hk, hmid_at]; rfl
            _ = midL ++ [.nonterminal r₀.input] ++ midR := by simp [List.append_assoc]
        refine ⟨lhs, rhs, midL ++ r₀.output ++ midR, hlhs, hrhs,
          Relation.ReflTransGen.tail hmid ⟨r₀, hr₀, hmid_split ▸
            ContextFreeRule.rewrites_of_exists_parts r₀ midL midR⟩, ?_⟩
        have hv2' : _ = p' ++ r'.output ++ q' := hv2
        rw [hv2', hout, hp_eq, hq_eq, List.map_append, List.map_append]
        simp [Lpre, Rsuf, List.append_assoc]
  change (wrapSubstringCFG sepL sepR G).Derives [.nonterminal none] (w.map Symbol.terminal) ↔ _
  constructor
  · intro hder
    rcases Relation.ReflTransGen.cases_head hder with hEq | ⟨mid0, hstep1, hrest⟩
    · cases w <;> simp at hEq
    · obtain ⟨r, hr, hrew⟩ := hstep1
      obtain ⟨p, q, hpq, hmid0⟩ := hrew.exists_parts
      let r' : ContextFreeRule α (Option (Option G.NT)) := r
      let p' : List (Symbol α (Option (Option G.NT))) := p
      let q' : List (Symbol α (Option (Option G.NT))) := q
      have hpq' : ([Symbol.nonterminal none] : List (Symbol α (Option (Option G.NT)))) =
          p' ++ [Symbol.nonterminal r'.input] ++ q' := hpq
      have hp0 : p' = [] ∧ q' = [] ∧ r'.input = none := by
        rcases hp_def : p' with _ | ⟨hd, tl⟩
        · rw [hp_def] at hpq'
          simp only [List.nil_append, List.singleton_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hpq'
          exact ⟨rfl, hpq'.2.symm, hpq'.1.symm⟩
        · rw [hp_def] at hpq'
          have hlen := congrArg List.length hpq'
          simp at hlen
      obtain ⟨hp_nil, hq_nil, hrin⟩ := hp0
      have hmid0' : mid0 = r'.output := by
        have h1 : mid0 = p' ++ r'.output ++ q' := hmid0
        rw [hp_nil, hq_nil, List.nil_append, List.append_nil] at h1
        exact h1
      subst hmid0'
      have hr_mem := (mem_wrapSubstringCFG_rules sepL sepR G r').mp hr
      rcases hr_mem with hrEq | hrEq | ⟨a, hrEq⟩ | ⟨r₀, _, hrEq⟩
      · have hout : r'.output = [.nonterminal (some none), .terminal sepL,
            .nonterminal (some (some G.initial)), .terminal sepR, .nonterminal (some none)] := by
          rw [hrEq]
        rw [hout] at hrest
        obtain ⟨lhs, rhs, mid, _, _, hmid, hweq⟩ := hsound hrest
        have hterm : ∀ l : List (Symbol α (Option (Option G.NT))),
            (∀ s ∈ l, ∃ a, s = .terminal a) → ∃ u : List α, l = u.map Symbol.terminal := by
          intro l
          induction l with
          | nil => intro _; exact ⟨[], rfl⟩
          | cons s l ihl =>
            intro h
            obtain ⟨a, rfl⟩ := h s (List.mem_cons_self ..)
            obtain ⟨u, rfl⟩ := ihl (fun x hx => h x (List.mem_cons_of_mem _ hx))
            exact ⟨a :: u, rfl⟩
        have hweq' : w.map (@Symbol.terminal α (Option (Option G.NT))) =
            lhs ++ [.terminal sepL] ++ mid.map liftWrapSym ++ [.terminal sepR] ++ rhs := hweq
        have hall_term : ∀ s ∈ lhs ++ [.terminal sepL] ++ mid.map liftWrapSym ++ [.terminal sepR] ++ rhs,
            ∃ a, s = .terminal a := by
          intro s hs
          rw [← hweq'] at hs
          simp only [List.mem_map] at hs
          obtain ⟨a, _, rfl⟩ := hs
          exact ⟨a, rfl⟩
        obtain ⟨pw, hpw⟩ := hterm lhs (fun s hs => hall_term s (by simp [hs]))
        obtain ⟨qw, hqw⟩ := hterm rhs (fun s hs => hall_term s (by simp [hs]))
        obtain ⟨mw, hmw⟩ := hterm (mid.map liftWrapSym) (fun s hs => hall_term s (by simp [hs]))
        have hmid_eq : mid = mw.map Symbol.terminal := by
          have hlift_inj : Function.Injective (@liftWrapSym α G.NT) := by
            intro x y hxy; cases x <;> cases y <;> simp [liftWrapSym] at hxy <;> simp [hxy]
          apply List.map_injective_iff.mpr hlift_inj
          rw [hmw, List.map_map]; rfl
        have hw_eq : w = pw ++ [sepL] ++ mw ++ [sepR] ++ qw := by
          apply List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h)
          rw [hweq', hpw, hqw, hmw]
          simp [List.map_append]
        exact ⟨pw, mw, qw, hw_eq, by change G.Derives _ _; rw [← hmid_eq]; exact hmid⟩
      · have hin : r'.input = some none := by rw [hrEq]
        rw [hin] at hrin; cases hrin
      · have hin : r'.input = some none := by rw [hrEq]
        rw [hin] at hrin; cases hrin
      · have hin : r'.input = some (some r₀.input) := by rw [hrEq]
        rw [hin] at hrin; cases hrin
  · rintro ⟨pw, mw, qw, rfl, hmw⟩
    let rS : ContextFreeRule α (Option (Option G.NT)) :=
      ⟨none, [.nonterminal (some none), .terminal sepL, .nonterminal (some (some G.initial)),
        .terminal sepR, .nonterminal (some none)]⟩
    have hr : rS ∈ (wrapSubstringCFG sepL sepR G).rules :=
      (mem_wrapSubstringCFG_rules sepL sepR G rS).mpr (Or.inl rfl)
    have hstep1 : (wrapSubstringCFG sepL sepR G).Produces [.nonterminal none]
        [.nonterminal (some none), .terminal sepL, .nonterminal (some (some G.initial)),
         .terminal sepR, .nonterminal (some none)] :=
      ⟨rS, hr, ContextFreeRule.Rewrites.input_output⟩
    have h1 := ContextFreeGrammar.Derives.append_right (hAny_der pw)
      ([.terminal sepL, .nonterminal (some (some G.initial)), .terminal sepR,
        .nonterminal (some none)])
    have h2 := ContextFreeGrammar.Derives.append_left
      (ContextFreeGrammar.Derives.append_right (hG_fwd hmw)
        ([.terminal sepR, .nonterminal (some none)]))
      (pw.map Symbol.terminal ++ [.terminal sepL])
    have h3 := ContextFreeGrammar.Derives.append_left (hAny_der qw)
      (pw.map Symbol.terminal ++ [.terminal sepL] ++ mw.map Symbol.terminal ++ [.terminal sepR])
    have hmw_map : (mw.map (@Symbol.terminal α G.NT)).map (@liftWrapSym α G.NT) =
        mw.map (@Symbol.terminal α (Option (Option G.NT))) := by
      rw [List.map_map]; rfl
    have hcast : ∀ {u₁ u₂ v₁ v₂ : List (Symbol α (Option (Option G.NT)))},
        u₁ = u₂ → v₁ = v₂ →
        (wrapSubstringCFG sepL sepR G).Derives u₁ v₁ →
        (wrapSubstringCFG sepL sepR G).Derives u₂ v₂ := by
      rintro _ _ _ _ rfl rfl h; exact h
    let pwT : List (Symbol α (Option (Option G.NT))) := pw.map Symbol.terminal
    let mwT : List (Symbol α (Option (Option G.NT))) := mw.map Symbol.terminal
    let qwT : List (Symbol α (Option (Option G.NT))) := qw.map Symbol.terminal
    have h1' : (wrapSubstringCFG sepL sepR G).Derives
        [.nonterminal (some none), .terminal sepL, .nonterminal (some (some G.initial)),
         .terminal sepR, .nonterminal (some none)]
        (pwT ++ [.terminal sepL, .nonterminal (some (some G.initial)),
          .terminal sepR, .nonterminal (some none)]) := h1
    have h2' : (wrapSubstringCFG sepL sepR G).Derives
        (pwT ++ [.terminal sepL, .nonterminal (some (some G.initial)),
          .terminal sepR, .nonterminal (some none)])
        (pwT ++ [.terminal sepL] ++ mwT ++ [.terminal sepR, .nonterminal (some none)]) :=
      hcast (by
          change pwT ++ [.terminal sepL] ++ ([Symbol.nonterminal (some (some G.initial))] ++
              [.terminal sepR, .nonterminal (some none)]) =
            pwT ++ [.terminal sepL, .nonterminal (some (some G.initial)),
              .terminal sepR, .nonterminal (some none)]
          simp only [List.append_assoc, List.cons_append, List.nil_append])
        (by
          change pwT ++ [.terminal sepL] ++ ((mw.map (@Symbol.terminal α G.NT)).map (@liftWrapSym α G.NT) ++
              [.terminal sepR, .nonterminal (some none)]) =
            pwT ++ [.terminal sepL] ++ mwT ++ [.terminal sepR, .nonterminal (some none)]
          rw [hmw_map]; simp only [mwT, List.append_assoc, List.cons_append, List.nil_append]) h2
    have h3' : (wrapSubstringCFG sepL sepR G).Derives
        (pwT ++ [.terminal sepL] ++ mwT ++ [.terminal sepR, .nonterminal (some none)])
        ((pw ++ [sepL] ++ mw ++ [sepR] ++ qw).map Symbol.terminal) :=
      hcast (by
          change pwT ++ [.terminal sepL] ++ mwT ++ [.terminal sepR] ++ [.nonterminal (some none)] =
            pwT ++ [.terminal sepL] ++ mwT ++ [.terminal sepR, .nonterminal (some none)]
          simp only [List.append_assoc, List.cons_append, List.nil_append])
        (by
          change pwT ++ [.terminal sepL] ++ mwT ++ [.terminal sepR] ++ qwT =
            (pw ++ [sepL] ++ mw ++ [sepR] ++ qw).map (@Symbol.terminal α (Option (Option G.NT)))
          simp only [pwT, mwT, qwT, List.map_append, List.map_cons,
            List.append_assoc, List.cons_append, List.nil_append]) h3
    exact Relation.ReflTransGen.head hstep1 (h1'.trans (h2'.trans h3'))

/-- Size bound of `wrapSubstringCFG sepL sepR G`: at most `cfgSize G + 4 * |α| + 9`. -/
theorem wrapSubstringCFG_size_le {α : Type} [Fintype α]
    (sepL sepR : α) (G : ContextFreeGrammar α) :
    cfgSize (wrapSubstringCFG sepL sepR G) ≤ cfgSize G + 4 * Fintype.card α + 9 := by
  classical
  let s₀ : Finset (ContextFreeRule α (Option (Option G.NT))) :=
    {⟨none, [.nonterminal (some none), .terminal sepL, .nonterminal (some (some G.initial)),
        .terminal sepR, .nonterminal (some none)]⟩, ⟨some none, []⟩}
  let s₁ := (Finset.univ : Finset α).image (fun a =>
    (⟨some none, [.terminal a, .nonterminal (some none)]⟩ : ContextFreeRule α (Option (Option G.NT))))
  let s₂ := G.rules.image (fun r =>
    (⟨some (some r.input), r.output.map (@liftWrapSym α G.NT)⟩ : ContextFreeRule α (Option (Option G.NT))))
  change ∑ r ∈ s₀ ∪ s₁ ∪ s₂, (r.output.length + 2) ≤
    (∑ r ∈ G.rules, (r.output.length + 2)) + 4 * Fintype.card α + 9
  have hu1 := finset_sum_union_le (s₀ ∪ s₁) s₂ (fun r => r.output.length + 2)
  have hu2 := finset_sum_union_le s₀ s₁ (fun r => r.output.length + 2)
  have hs0 : ∑ r ∈ s₀, (r.output.length + 2) ≤ 9 := by
    have hne : (⟨none, [.nonterminal (some none), .terminal sepL, .nonterminal (some (some G.initial)),
        .terminal sepR, .nonterminal (some none)]⟩ : ContextFreeRule α (Option (Option G.NT))) ≠
        ⟨some none, []⟩ := fun h => by have := congrArg ContextFreeRule.input h; simp at this
    simp only [s₀, Finset.sum_pair hne]; simp
  have hs1 : ∑ r ∈ s₁, (r.output.length + 2) ≤ 4 * Fintype.card α := by
    refine (finset_sum_image_le Finset.univ _ _).trans ?_
    simp [Finset.sum_const, Finset.card_univ]; omega
  have hs2 : ∑ r ∈ s₂, (r.output.length + 2) ≤ ∑ r ∈ G.rules, (r.output.length + 2) :=
    (finset_sum_image_le G.rules _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => by simp))
  omega

/-- Exact-word DFA recognizing the singleton language `{p}` with `p.length + 2` states. -/
def exactWordDFA {α : Type} [DecidableEq α] (p : List α) : DFA α (Option (Fin (p.length + 1))) where
  step s a := match s with
    | none => none
    | some k => if h : k.val < p.length then if a = p[k.val] then some ⟨k.val + 1, by omega⟩ else none else none
  start := some ⟨0, Nat.succ_pos _⟩
  accept := {some ⟨p.length, Nat.lt_succ_self _⟩}

/-- Exact state tracking of `exactWordDFA p`. -/
theorem exactWordDFA_evalFrom {α : Type} [DecidableEq α] (p : List α) (w : List α) :
    ∀ k : Fin (p.length + 1),
      (exactWordDFA p).evalFrom (some k) w =
        if h : w.length ≤ p.length - k.val then
          if w = (p.drop k.val).take w.length then some ⟨k.val + w.length, by omega⟩ else none
        else none := by
  have hnone : ∀ u, (exactWordDFA p).evalFrom none u = none := by
    intro u; induction u with | nil => rfl | cons _ _ ihu => exact ihu
  induction w with
  | nil => intro k; simp
  | cons a w ih =>
    intro k
    have hklt : k.val ≤ p.length := Nat.lt_succ_iff.mp k.isLt
    rw [DFA.evalFrom_cons]
    by_cases hk : k.val < p.length
    · have hstep : (exactWordDFA p).step (some k) a =
          if a = p[k.val] then some ⟨k.val + 1, by omega⟩ else none := by simp [exactWordDFA, hk]
      rw [hstep]
      have hdrop : p.drop k.val = p[k.val] :: p.drop (k.val + 1) := List.drop_eq_getElem_cons hk
      by_cases ha : a = p[k.val]
      · simp only [ha, ↓reduceIte]; rw [ih ⟨k.val + 1, by omega⟩]
        by_cases hlen : w.length + 1 ≤ p.length - k.val
        · have hlen' : w.length ≤ p.length - (k.val + 1) := by omega
          simp only [List.length_cons, hlen, hlen', ↓reduceDIte, hdrop, List.take_succ_cons,
            List.cons.injEq, true_and]
          split_ifs with heq
          · congr 1; apply Fin.ext; dsimp; omega
          · rfl
        · have hlen' : ¬ (w.length ≤ p.length - (k.val + 1)) := by omega
          simp only [List.length_cons, hlen, hlen', ↓reduceDIte]
      · simp only [ha, ↓reduceIte, hnone]
        split_ifs with hlen hEq
        · simp only [hdrop, List.length_cons, List.take_succ_cons, List.cons.injEq] at hEq
          exact absurd hEq.1 ha
        · rfl
        · rfl
    · have hstep : (exactWordDFA p).step (some k) a = none := by simp [exactWordDFA, hk]
      have hnot : ¬ ((a :: w).length ≤ p.length - k.val) := by simp; omega
      rw [hstep, hnone]; simp only [hnot, ↓reduceDIte]

/-- `exactWordDFA p` recognizes the exact singleton language `{p}`. -/
theorem exactWordDFA_accepts {α : Type} [DecidableEq α] (p : List α) (w : List α) :
    w ∈ (exactWordDFA p).accepts ↔ w = p := by
  change (exactWordDFA p).evalFrom (some ⟨0, Nat.succ_pos _⟩) w =
      some ⟨p.length, Nat.lt_succ_self _⟩ ↔ w = p
  rw [exactWordDFA_evalFrom]; simp only [Nat.sub_zero, List.drop_zero, zero_add]
  by_cases hlen : w.length ≤ p.length
  · simp only [hlen, ↓reduceDIte]
    constructor
    · intro h; split_ifs at h with hEq
      have hval := congrArg Fin.val (Option.some.inj h); dsimp at hval
      rw [hEq, hval, List.take_length]
    · rintro rfl; simp
  · simp only [hlen, ↓reduceDIte]
    exact ⟨(fun h => by cases h), (fun h => absurd (h ▸ le_refl _) hlen)⟩

/-- A linear context-free grammar whose productions have either one nonterminal (`A → l B r`)
or only terminals (`A → w`). -/
structure LinearCFG (α NT : Type) where
  -- Initial nonterminal.
  initial : NT
  -- Linear step rules `(A, l, B, r)` representing `A → l B r`.
  stepRules : Finset (NT × List α × NT × List α)
  -- Terminal rules `(A, w)` representing `A → w`.
  termRules : Finset (NT × List α)

/-- Inductive big-step derivation relation for a `LinearCFG`. -/
inductive LinearCFG.Reaches {α NT : Type} (G : LinearCFG α NT) : NT → List α → Prop
  | term {A w} : (A, w) ∈ G.termRules → G.Reaches A w
  | step {A B l r m} : (A, l, B, r) ∈ G.stepRules → G.Reaches B m → G.Reaches A (l ++ m ++ r)

/-- Compile a `LinearCFG` into a standard Mathlib `ContextFreeGrammar`. -/
noncomputable def LinearCFG.toCFG {α NT : Type} (G : LinearCFG α NT) : ContextFreeGrammar α where
  NT := NT
  initial := G.initial
  rules := by
    classical
    exact
      (G.stepRules.image (fun t =>
        ⟨t.1, t.2.1.map .terminal ++ [.nonterminal t.2.2.1] ++ t.2.2.2.map .terminal⟩)) ∪
      (G.termRules.image (fun t => ⟨t.1, t.2.map .terminal⟩))

/-- Rule membership characterization for `LinearCFG.toCFG`. -/
theorem LinearCFG.mem_toCFG_rules {α NT : Type} (G : LinearCFG α NT)
    (r : ContextFreeRule α NT) :
    r ∈ G.toCFG.rules ↔
      (∃ A l B rgt, (A, l, B, rgt) ∈ G.stepRules ∧
        r = ⟨A, l.map .terminal ++ [.nonterminal B] ++ rgt.map .terminal⟩) ∨
      (∃ A w, (A, w) ∈ G.termRules ∧ r = ⟨A, w.map .terminal⟩) := by
  classical
  change r ∈ (G.stepRules.image (fun t =>
      ⟨t.1, t.2.1.map .terminal ++ [.nonterminal t.2.2.1] ++ t.2.2.2.map .terminal⟩)) ∪
    (G.termRules.image (fun t => ⟨t.1, t.2.map .terminal⟩)) ↔ _
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨⟨A, l, B, rgt⟩, hmem, hr⟩ | ⟨⟨A, w⟩, hmem, hr⟩)
    · exact Or.inl ⟨A, l, B, rgt, hmem, hr.symm⟩
    · exact Or.inr ⟨A, w, hmem, hr.symm⟩
  · rintro (⟨A, l, B, rgt, hmem, hr⟩ | ⟨A, w, hmem, hr⟩)
    · exact Or.inl ⟨(A, l, B, rgt), hmem, hr.symm⟩
    · exact Or.inr ⟨(A, w), hmem, hr.symm⟩

/-- Exact language characterization of `LinearCFG.toCFG`: `w ∈ G.toCFG.language ↔ G.Reaches G.initial w`. -/
theorem LinearCFG.toCFG_language {α NT : Type} (G : LinearCFG α NT) (w : List α) :
    w ∈ G.toCFG.language ↔ G.Reaches G.initial w := by
  have hfwd : ∀ {A : NT} {u : List α}, G.Reaches A u →
      G.toCFG.Derives [.nonterminal A] (u.map Symbol.terminal) := by
    intro A u h
    induction h with
    | @term A u hmem =>
      let r : ContextFreeRule α NT := ⟨A, u.map .terminal⟩
      have hr : r ∈ G.toCFG.rules := (G.mem_toCFG_rules r).mpr (Or.inr ⟨A, u, hmem, rfl⟩)
      exact Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    | @step A B l rgt m hmem _ ih =>
      let r : ContextFreeRule α NT :=
        ⟨A, l.map .terminal ++ [.nonterminal B] ++ rgt.map .terminal⟩
      have hr : r ∈ G.toCFG.rules := (G.mem_toCFG_rules r).mpr (Or.inl ⟨A, l, B, rgt, hmem, rfl⟩)
      have h1 : G.toCFG.Produces [.nonterminal A]
          (l.map .terminal ++ [.nonterminal B] ++ rgt.map .terminal) :=
        ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
      have h2 := ContextFreeGrammar.Derives.append_left
        (ContextFreeGrammar.Derives.append_right ih (rgt.map .terminal)) (l.map .terminal)
      have hcast : ∀ {u₁ u₂ v₁ v₂ : List (Symbol α NT)}, u₁ = u₂ → v₁ = v₂ →
          G.toCFG.Derives u₁ v₁ → G.toCFG.Derives u₂ v₂ := by rintro _ _ _ _ rfl rfl h; exact h
      have hl : l.map (@Symbol.terminal α NT) ++ ([.nonterminal B] ++ rgt.map .terminal) =
          l.map .terminal ++ [.nonterminal B] ++ rgt.map .terminal := by simp [List.append_assoc]
      have hr' : l.map (@Symbol.terminal α NT) ++ (m.map .terminal ++ rgt.map .terminal) =
          (l ++ m ++ rgt).map .terminal := by simp [List.map_append, List.append_assoc]
      exact Relation.ReflTransGen.head h1 (hcast hl hr' h2)
  have hbwd : ∀ {v : List (Symbol α NT)}, G.toCFG.Derives [.nonterminal G.initial] v →
      (∃ u : List α, v = u.map .terminal ∧ G.Reaches G.initial u) ∨
      (∃ (l rgt : List α) (B : NT), v = l.map .terminal ++ [.nonterminal B] ++ rgt.map .terminal ∧
        ∀ m, G.Reaches B m → G.Reaches G.initial (l ++ m ++ rgt)) := by
    intro v hder
    induction hder with
    | refl => exact Or.inr ⟨[], [], G.initial, rfl, fun m hm => by simpa using hm⟩
    | tail _ hstep ih =>
      obtain ⟨r, hr, hrew⟩ := hstep
      obtain ⟨p, q, hpq, hv2⟩ := hrew.exists_parts
      let r' : ContextFreeRule α NT := r
      let p' : List (Symbol α NT) := p
      let q' : List (Symbol α NT) := q
      rcases ih with ⟨u, hu, _⟩ | ⟨l, rgt, B, hv, hlift⟩
      · exfalso
        have hpq' : u.map (@Symbol.terminal α NT) = p' ++ [.nonterminal r'.input] ++ q' :=
          hu.symm.trans hpq
        have hmem : Symbol.nonterminal r'.input ∈ u.map (@Symbol.terminal α NT) := by
          rw [hpq']; simp
        simp at hmem
      · have hpq' : l.map (@Symbol.terminal α NT) ++ [.nonterminal B] ++ rgt.map .terminal =
            p' ++ [.nonterminal r'.input] ++ q' := hv.symm.trans hpq
        have hplen : p'.length = l.length := by
          have hle : p'.length ≤ l.length := by
            by_contra hgt
            have hlt : l.length < p'.length := Nat.lt_of_not_ge hgt
            have hget := congrArg (fun x => x[l.length]?) hpq'
            rw [List.getElem?_append_left (by simp),
              List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
              List.getElem?_cons_zero, List.append_assoc, List.getElem?_append_left hlt] at hget
            have hmem2 : Symbol.nonterminal B ∈ p' := List.mem_of_getElem? hget.symm
            let isNT : Symbol α NT → Bool := fun | .nonterminal _ => true | .terminal _ => false
            have hcnt := congrArg (List.countP isNT) hpq'
            have h0 : ∀ t : List α, List.countP isNT (t.map (@Symbol.terminal α NT)) = 0 := by
              intro t; induction t with | nil => rfl | cons _ _ ih => simp [isNT, ih]
            simp only [List.countP_append, List.countP_cons, List.countP_nil, h0, isNT] at hcnt
            have hpos : 1 ≤ List.countP isNT p' := List.countP_pos_iff.mpr ⟨_, hmem2, rfl⟩
            simp only [isNT] at hpos; omega
          have hnlt : ¬ p'.length < l.length := by
            intro hlt
            have hget := congrArg (fun x => x[p'.length]?) hpq'
            rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
              List.getElem?_eq_getElem hlt, List.append_assoc,
              List.getElem?_append_right (le_refl _), Nat.sub_self, List.singleton_append,
              List.getElem?_cons_zero] at hget
            cases hget
          omega
        have hp_eq : p' = l.map .terminal := by
          have h1 := congrArg (List.take l.length) hpq'
          rw [List.append_assoc, List.take_left' (by simp),
            List.append_assoc, List.take_left' hplen] at h1
          exact h1.symm
        have htail : [.nonterminal B] ++ rgt.map (@Symbol.terminal α NT) =
            [.nonterminal r'.input] ++ q' := by
          have h1 := congrArg (List.drop l.length) hpq'
          rw [List.append_assoc, List.drop_left' (by simp),
            List.append_assoc, List.drop_left' hplen] at h1
          exact h1
        simp only [List.singleton_append, List.cons.injEq, Symbol.nonterminal.injEq] at htail
        obtain ⟨hBr, hq_eq⟩ := htail
        have hv2' : _ = p' ++ r'.output ++ q' := hv2
        rcases (G.mem_toCFG_rules r').mp hr with
          ⟨A, l₁, B₁, r₁, hmem, hrEq⟩ | ⟨A, u₁, hmem, hrEq⟩
        · have hin : r'.input = A := by rw [hrEq]
          have hout : r'.output = l₁.map .terminal ++ [.nonterminal B₁] ++ r₁.map .terminal := by
            rw [hrEq]
          have hBA : B = A := hBr.trans hin
          subst hBA
          right
          refine ⟨l ++ l₁, r₁ ++ rgt, B₁, ?_, fun m hm => ?_⟩
          · rw [hv2', hp_eq, hout, ← hq_eq]; simp [List.map_append, List.append_assoc]
          · simpa [List.append_assoc] using hlift (l₁ ++ m ++ r₁) (LinearCFG.Reaches.step hmem hm)
        · have hin : r'.input = A := by rw [hrEq]
          have hout : r'.output = u₁.map .terminal := by rw [hrEq]
          have hBA : B = A := hBr.trans hin
          subst hBA
          left
          refine ⟨l ++ u₁ ++ rgt, ?_, hlift u₁ (LinearCFG.Reaches.term hmem)⟩
          rw [hv2', hp_eq, hout, ← hq_eq]; simp [List.map_append, List.append_assoc]
  constructor
  · intro hder
    rcases hbwd hder with ⟨u, hu, hreach⟩ | ⟨l, rgt, B, hv, _⟩
    · have huw : u = w :=
        (List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h)) hu.symm
      exact huw ▸ hreach
    · exfalso
      have hv' : w.map (@Symbol.terminal α NT) =
          l.map .terminal ++ [.nonterminal B] ++ rgt.map .terminal := hv
      have hmem : Symbol.nonterminal B ∈ w.map (@Symbol.terminal α NT) := by rw [hv']; simp
      simp at hmem
  · exact hfwd

end PNP.MF71AutomataSuccinctnessCore
