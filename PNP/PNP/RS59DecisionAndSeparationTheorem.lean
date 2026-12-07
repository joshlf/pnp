/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Finset.Nat
import PNP.RS59TwoWayCrossingTableCore

/-!
# Rabin–Scott (1959) Decision Problems, Exponential Blowup, and Two-Head Separation

Formalizes the main equivalence, separation, and decidability theorems of:

- M. O. Rabin and D. Scott, *"Finite Automata and Their Decision Problems"*
  (*IBM J. Res. Dev.* 3(2):114–125, April 1959, `doi:10.1147/rd.32.0114`), and
- J. C. Shepherdson, *"The Reduction of Two-Way Automata to One-Way Automata"*
  (*IBM J. Res. Dev.* 3(2):198–200, April 1959, `doi:10.1147/rd.32.0198`).

## Four Flagship Theorems

1. **Equivalence of two-way, one-way, and nondeterministic finite automata
   (`rs59_two_way_eq_one_way`):** `2DFA = 1DFA = NFA`, constructively in all directions with
   explicit state bounds `|Q|`, `(|Q| + 1)^{|Q| + 1}`, and `2^{|Q|}`.
2. **Exact `2^n` NFA-to-DFA state-complexity separation (`rs59_nfa_to_dfa_exp_separation`):**
   for every `n ≥ 1`, the language `L_n = { w ∈ {0,1}^* | n-th symbol from the right is 1 }`
   is accepted by an explicit `(n + 1)`-state `RS59NFA`, while every `RS59DFA` accepting `L_n`
   requires at least `2^n` states via Myhill–Nerode distinguishability.
3. **Computable decision procedures (`rs59_automata_decision_procedures`):** verified executable
   Boolean deciders for emptiness (`|w| < |Q|`), finiteness (`|Q| ≤ |w| < 2·|Q|`), containment,
   and equivalence (`|Q₁| · |Q₂|` product automata) on both `RS59DFA` and `TwoWayDFA`.
4. **Strict two-head separation (`rs59_two_head_separation`) and concrete witnesses:**
   `1-Head 2DFA ⊊ 2-Head DFA`, witnessed by an explicit 2-state `TwoHeadDFA` accepting
   `{ a^n b^n | n ∈ ℕ }` together with a Myhill–Nerode + Shepherdson impossibility proof for all
   `TwoWayDFA`, plus kernel-checked concrete traces (two-way alternating sweep, looping two-way
   run, `L_3` `4`-vs-`≥ 8` separation, and verified decision-procedure traces).
-/

namespace PNP.RS59DecisionAndSeparationTheorem

open PNP.RS59FiniteAutomataCore
open PNP.RS59FiniteAutomataCore.RS59DFA
open PNP.RS59FiniteAutomataCore.RS59NFA
open PNP.RS59FiniteAutomataCore.TwoWayDFA
open PNP.RS59FiniteAutomataCore.TwoHeadDFA
open PNP.RS59TwoWayCrossingTableCore

/-! ## Section 1: Language Classes and Flagship Theorem 1 (`2DFA = 1DFA = NFA`) -/

/-- A language `L` is recognized by a finite-state one-way `RS59DFA`. -/
def RecognizedBy1DFA {α : Type} (L : List α → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : RS59DFA Q α), ∀ w, A.accepts w ↔ L w

/-- A language `L` is recognized by a finite-state `RS59NFA`. -/
def RecognizedByNFA {α : Type} (L : List α → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (N : RS59NFA Q α), ∀ w, N.accepts w ↔ L w

/-- A language `L` is recognized by a finite-state `TwoWayDFA`. -/
def RecognizedBy2DFA {α : Type} (L : List α → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : TwoWayDFA Q α), ∀ w, M.accepts w ↔ L w

/-- A language `L` is recognized by a finite-state `TwoHeadDFA`. -/
def RecognizedByTwoHeadDFA {α : Type} (L : List α → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : TwoHeadDFA Q α), ∀ w, M.accepts w ↔ L w

/-- **Flagship Theorem 1 (`rs59_two_way_eq_one_way`):**
Two-way deterministic, one-way deterministic, and nondeterministic finite automata recognize the
exact same class of languages (`2DFA = 1DFA = NFA`), with explicit constructive state-count
translations in every direction. -/
theorem rs59_two_way_eq_one_way {α : Type} (L : List α → Prop) :
    (RecognizedBy2DFA L ↔ RecognizedBy1DFA L) ∧
    (RecognizedBy1DFA L ↔ RecognizedByNFA L) ∧
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (M : TwoWayDFA Q α),
      (∀ w, (shepherdsonDFA M).accepts w ↔ M.accepts w) ∧
        Fintype.card (CrossingTable Q) = (Fintype.card Q + 1) ^ (Fintype.card Q + 1)) ∧
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (A : RS59DFA Q α),
      ∀ w, (dfaToTwoWayDFA A).accepts w ↔ A.accepts w) ∧
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α),
      (∀ w, (subsetDFA N).accepts w ↔ N.accepts w) ∧
        Fintype.card (Finset Q) = 2 ^ Fintype.card Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨Q, hF, hD, M, hM⟩
      refine ⟨CrossingTable Q, inferInstance, inferInstance, shepherdsonDFA M, fun w => ?_⟩
      exact (shepherdson_2dfa_to_1dfa M w).trans (hM w)
    · rintro ⟨Q, hF, hD, A, hA⟩
      refine ⟨Q, hF, hD, dfaToTwoWayDFA A, fun w => ?_⟩
      exact (dfaToTwoWayDFA_accepts A w).trans (hA w)
  · constructor
    · rintro ⟨Q, hF, hD, A, hA⟩
      refine ⟨Q, hF, hD, dfaToNFA A, fun w => ?_⟩
      exact (dfaToNFA_accepts A w).trans (hA w)
    · rintro ⟨Q, hF, hD, N, hN⟩
      refine ⟨Finset Q, inferInstance, inferInstance, subsetDFA N, fun w => ?_⟩
      exact (subsetDFA_accepts N w).trans (hN w)
  · intro Q _ _ M
    exact ⟨shepherdson_2dfa_to_1dfa M, shepherdsonDFA_card_eq⟩
  · intro Q _ _ A w
    exact dfaToTwoWayDFA_accepts A w
  · intro Q _ _ N
    exact ⟨subsetDFA_accepts N, subsetDFA_card⟩

/-! ## Section 2: Myhill–Nerode Distinguishability & Flagship Theorem 2 (`2^n` Blowup) -/

/-- **Myhill–Nerode Finite State Lower Bound:** if `A` recognizes `L` and `ws : ι → List α` is a
finite family of pairwise `L`-distinguishable prefixes, then `|ι| ≤ |Q|`. -/
theorem myhill_nerode_card_lower_bound {Q α ι : Type} [Fintype Q] [Fintype ι]
    (A : RS59DFA Q α) (L : List α → Prop) (hL : ∀ w, A.accepts w ↔ L w)
    (ws : ι → List α)
    (hdist : ∀ i j, i ≠ j → ∃ z : List α, ¬ (L (ws i ++ z) ↔ L (ws j ++ z))) :
    Fintype.card ι ≤ Fintype.card Q := by
  have hinj : Function.Injective (fun i => A.eval (ws i)) := by
    intro i j heq
    by_contra hne
    obtain ⟨z, hz⟩ := hdist i j hne
    apply hz
    rw [← hL (ws i ++ z), ← hL (ws j ++ z)]
    unfold RS59DFA.accepts
    dsimp only at heq
    rw [RS59DFA.eval_append, RS59DFA.eval_append, heq]
  exact Fintype.card_le_of_injective _ hinj

/-- **Infinite Myhill–Nerode Non-Regularity Theorem:** an infinite family of pairwise
`L`-distinguishable prefixes rules out every finite-state `RS59DFA`. -/
theorem not_recognizedBy1DFA_of_infinite_distinguishable {α : Type} (L : List α → Prop)
    (ws : ℕ → List α)
    (hdist : ∀ i j, i ≠ j → ∃ z : List α, ¬ (L (ws i ++ z) ↔ L (ws j ++ z))) :
    ¬ RecognizedBy1DFA L := by
  rintro ⟨Q, hF, _, A, hA⟩
  have hle : Fintype.card (Fin (Fintype.card Q + 1)) ≤ Fintype.card Q :=
    myhill_nerode_card_lower_bound A L hA (fun i : Fin (Fintype.card Q + 1) => ws i.val)
      (fun i j hij => hdist i.val j.val (Fin.val_ne_of_ne hij))
  rw [Fintype.card_fin] at hle
  omega

/-- An infinite family of pairwise `L`-distinguishable prefixes also rules out every `TwoWayDFA`
(combining Shepherdson's reduction with Myhill–Nerode). -/
theorem not_recognizedBy2DFA_of_infinite_distinguishable {α : Type} (L : List α → Prop)
    (ws : ℕ → List α)
    (hdist : ∀ i j, i ≠ j → ∃ z : List α, ¬ (L (ws i ++ z) ↔ L (ws j ++ z))) :
    ¬ RecognizedBy2DFA L := by
  intro h2
  exact not_recognizedBy1DFA_of_infinite_distinguishable L ws hdist
    ((rs59_two_way_eq_one_way L).1.mp h2)

/-- The canonical NFA-vs-DFA separation language `L_n` (`n ≥ 1`): binary words whose `n`-th symbol
from the right is `true` (`1`), i.e., `w = u ++ true :: v` with `|v| = n - 1`. -/
def nthFromEndLang (n : ℕ) (w : List Bool) : Prop :=
  ∃ u v : List Bool, w = u ++ true :: v ∧ v.length = n - 1

/-- Index characterization of `nthFromEndLang n` for `1 ≤ n`. -/
theorem nthFromEndLang_iff_getElem {n : ℕ} (hn : 1 ≤ n) (w : List Bool) :
    nthFromEndLang n w ↔ ∃ h : n ≤ w.length, w[w.length - n]'(by omega) = true := by
  constructor
  · rintro ⟨u, v, rfl, hv⟩
    have hlen : (u ++ true :: v).length = u.length + n := by
      simp [hv]; omega
    refine ⟨by omega, ?_⟩
    have hidx : (u ++ true :: v).length - n = u.length := by omega
    simp only [hidx]
    simp
  · rintro ⟨hle, hget⟩
    refine ⟨w.take (w.length - n), w.drop (w.length - n + 1), ?_, ?_⟩
    · have hlt : w.length - n < w.length := by omega
      have hsplit : w.take (w.length - n) ++ w[w.length - n]'hlt :: w.drop (w.length - n + 1) = w :=
        by
          have hcons : w[w.length - n]'hlt :: w.drop (w.length - n + 1) = w.drop (w.length - n) :=
            (List.cons_getElem_drop_succ (h := hlt))
          rw [hcons, List.take_append_drop]
      rw [hget] at hsplit
      exact hsplit.symm
    · simp; omega

/-- Explicit `(n + 1)`-state `RS59NFA` accepting `nthFromEndLang n`: state `0` loops on `{0, 1}`
and nondeterministically guesses the `n`-th symbol from the right on `true` (`0 → 1`), then counts
`n - 1` arbitrary symbols deterministically to accepting state `n`. -/
def nthFromEndNFA (n : ℕ) : RS59NFA (Fin (n + 1)) Bool where
  start := fun q => decide (q.val = 0)
  step := fun q b q' =>
    if q.val = 0 then
      decide (q'.val = 0) || (b && decide (q'.val = 1))
    else
      decide (q'.val = q.val + 1)
  accept := fun q => decide (q.val = n)

/-- From any counting state `q.val ≥ 1`, `nthFromEndNFA n` reaches state `n` on `v` iff
`v.length = n - q.val`. -/
private theorem nthFromEndNFA_reaches_tail {n : ℕ} :
    ∀ (v : List Bool) (q : Fin (n + 1)), 1 ≤ q.val →
      ((nthFromEndNFA n).reaches q v ⟨n, Nat.lt_succ_self n⟩ ↔ v.length = n - q.val)
  | [], q, _ => by
      simp only [reaches_nil, List.length_nil]
      constructor
      · intro h; cases h; simp
      · intro h
        apply Fin.ext
        have hle : q.val ≤ n := Nat.le_of_lt_succ q.isLt
        dsimp only
        omega
  | b :: v, q, hq => by
      have hq0 : q.val ≠ 0 := by omega
      simp only [reaches_cons, nthFromEndNFA, hq0, ↓reduceIte, decide_eq_true_eq,
        List.length_cons]
      constructor
      · rintro ⟨q₁, hq1, hreach⟩
        have h1 : 1 ≤ q₁.val := by omega
        have hlen := (nthFromEndNFA_reaches_tail v q₁ h1).mp hreach
        have hlt : q₁.val ≤ n := Nat.le_of_lt_succ q₁.isLt
        omega
      · intro hlen
        have hlt : q.val + 1 < n + 1 := by omega
        refine ⟨⟨q.val + 1, hlt⟩, rfl, ?_⟩
        exact (nthFromEndNFA_reaches_tail v ⟨q.val + 1, hlt⟩ (by dsimp only; omega)).mpr
          (by dsimp only; omega)

/-- From state `0`, `nthFromEndNFA n` reaches state `n` on `w` iff `nthFromEndLang n w`. -/
private theorem nthFromEndNFA_reaches_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ w : List Bool,
      (nthFromEndNFA n).reaches ⟨0, Nat.zero_lt_succ n⟩ w ⟨n, Nat.lt_succ_self n⟩ ↔
        nthFromEndLang n w
  | [] => by
      simp only [reaches_nil, nthFromEndLang]
      constructor
      · intro h
        have h0 : (0 : ℕ) = n := congrArg Fin.val h
        omega
      · rintro ⟨u, v, h, _⟩
        cases u <;> simp at h
  | b :: w => by
      simp only [reaches_cons, nthFromEndNFA, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨q₁, h0 | ⟨rfl, h1⟩, hreach⟩
        · have hq1 : q₁ = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
          subst hq1
          obtain ⟨u, v, hw, hv⟩ := (nthFromEndNFA_reaches_zero hn w).mp hreach
          exact ⟨b :: u, v, by simp [hw], hv⟩
        · have hlen := (nthFromEndNFA_reaches_tail w q₁ (by omega)).mp hreach
          exact ⟨[], w, rfl, by omega⟩
      · rintro ⟨u, v, heq, hv⟩
        cases u with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            refine ⟨⟨1, by omega⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
            exact (nthFromEndNFA_reaches_tail w ⟨1, by omega⟩ (le_refl 1)).mpr hv
        | cons c u' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            refine ⟨⟨0, Nat.zero_lt_succ n⟩, Or.inl rfl, ?_⟩
            exact (nthFromEndNFA_reaches_zero hn (u' ++ true :: v)).mpr ⟨u', v, rfl, hv⟩

/-- `nthFromEndNFA n` accepts exactly `nthFromEndLang n` (for every `n ≥ 1`). -/
theorem nthFromEndNFA_accepts {n : ℕ} (hn : 1 ≤ n) (w : List Bool) :
    (nthFromEndNFA n).accepts w ↔ nthFromEndLang n w := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, h1⟩
    have hq0 : q₀ = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by simpa [nthFromEndNFA] using h0)
    have hq1 : q₁ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simpa [nthFromEndNFA] using h1)
    subst hq0; subst hq1
    exact (nthFromEndNFA_reaches_zero hn w).mp hreach
  · intro hw
    exact ⟨⟨0, Nat.zero_lt_succ n⟩, ⟨n, Nat.lt_succ_self n⟩, by simp [nthFromEndNFA],
      (nthFromEndNFA_reaches_zero hn w).mpr hw, by simp [nthFromEndNFA]⟩

/-- Every `RS59DFA` accepting `nthFromEndLang n` (`n ≥ 1`) requires at least `2^n` states. -/
theorem nthFromEndLang_dfa_card_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {Q : Type} [Fintype Q] (A : RS59DFA Q Bool)
    (hA : ∀ w, A.accepts w ↔ nthFromEndLang n w) :
    2 ^ n ≤ Fintype.card Q := by
  have hmem : ∀ (f : Fin n → Bool) (i : Fin n),
      nthFromEndLang n (List.ofFn f ++ List.replicate i.val false) ↔ f i = true := by
    intro f i
    rw [nthFromEndLang_iff_getElem hn]
    have hlen : (List.ofFn f ++ List.replicate i.val false).length = n + i.val := by simp
    have hle : n ≤ (List.ofFn f ++ List.replicate i.val false).length := by omega
    have hidx : (List.ofFn f ++ List.replicate i.val false).length - n = i.val := by omega
    have hi : i.val < (List.ofFn f).length := by simp
    constructor
    · rintro ⟨_, hget⟩
      have hget' : (List.ofFn f ++ List.replicate i.val false)[i.val]'(by omega) = true := by
        simpa [hidx] using hget
      rw [List.getElem_append_left hi, List.getElem_ofFn] at hget'
      exact hget'
    · intro hfi
      refine ⟨hle, ?_⟩
      have hget' : (List.ofFn f ++ List.replicate i.val false)[i.val]'(by omega) = true := by
        rw [List.getElem_append_left hi, List.getElem_ofFn]
        exact hfi
      simpa [hidx] using hget'
  have hcard : Fintype.card (Fin n → Bool) ≤ Fintype.card Q := by
    refine myhill_nerode_card_lower_bound A (nthFromEndLang n) hA
      (fun f : Fin n → Bool => List.ofFn f) ?_
    intro f g hne
    have hex : ∃ i : Fin n, f i ≠ g i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨List.replicate i.val false, ?_⟩
    rw [hmem f i, hmem g i]
    cases hf : f i <;> cases hg : g i <;> simp [hf, hg] at hi ⊢
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hcard

/-- **Flagship Theorem 2 (`rs59_nfa_to_dfa_exp_separation`):**
For every `n ≥ 1`, `nthFromEndLang n` is accepted by an explicit `(n + 1)`-state `RS59NFA`
(whose powerset determinization has `2^{n + 1}` states), while every `RS59DFA` accepting
`nthFromEndLang n` requires at least `2^n` states. -/
theorem rs59_nfa_to_dfa_exp_separation {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin (n + 1)) = n + 1 ∧
    (∀ w, (nthFromEndNFA n).accepts w ↔ nthFromEndLang n w) ∧
    (∀ w, (subsetDFA (nthFromEndNFA n)).accepts w ↔ nthFromEndLang n w) ∧
    Fintype.card (Finset (Fin (n + 1))) = 2 ^ (n + 1) ∧
    (∀ (Q : Type) [Fintype Q] (A : RS59DFA Q Bool),
      (∀ w, A.accepts w ↔ nthFromEndLang n w) → 2 ^ n ≤ Fintype.card Q) :=
  ⟨Fintype.card_fin (n + 1),
    nthFromEndNFA_accepts hn,
    fun w => (subsetDFA_accepts (nthFromEndNFA n) w).trans (nthFromEndNFA_accepts hn w),
    by simp,
    fun _ _ A hA => nthFromEndLang_dfa_card_lower_bound hn A hA⟩

/-! ## Section 3: Computable Decision Procedures (Emptiness, Finiteness, Containment, Equivalence) -/

section DecisionProcedures

variable {Q Q₁ Q₂ α : Type}

/-- States reachable from `S` in `A` via words of exact length `k`. -/
def reachExact [DecidableEq Q] [Fintype α] (A : RS59DFA Q α) (S : Finset Q) : ℕ → Finset Q
  | 0 => S
  | k + 1 => (reachExact A S k).biUnion (fun q => Finset.univ.image (fun a : α => A.step q a))

/-- Exact characterization of `reachExact A S k`. -/
theorem mem_reachExact_iff [DecidableEq Q] [Fintype α]
    (A : RS59DFA Q α) (S : Finset Q) (k : ℕ) (q' : Q) :
    q' ∈ reachExact A S k ↔ ∃ q ∈ S, ∃ w : List α, w.length = k ∧ A.evalFrom q w = q' := by
  induction k generalizing q' with
  | zero =>
      simp only [reachExact, List.length_eq_zero_iff]
      constructor
      · intro h; exact ⟨q', h, [], rfl, rfl⟩
      · rintro ⟨q, hq, _, rfl, rfl⟩; exact hq
  | succ k ih =>
      simp only [reachExact, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨qm, hqm, a, rfl⟩
        obtain ⟨q, hq, u, hu, hev⟩ := (ih qm).mp hqm
        refine ⟨q, hq, u ++ [a], by simp [hu], ?_⟩
        rw [RS59DFA.evalFrom_append, hev]; rfl
      · rintro ⟨q, hq, w, hw, hev⟩
        have hne : w ≠ [] := by intro h; subst h; simp at hw
        have hsplit : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
        have hu : w.dropLast.length = k := by simp [hw]
        rw [← hsplit, RS59DFA.evalFrom_append] at hev
        exact ⟨A.evalFrom q w.dropLast, (ih _).mpr ⟨q, hq, w.dropLast, hu, rfl⟩,
          w.getLast hne, hev⟩

/-- States reachable from `S` in `A` via words of length `lo ≤ |w| < hi`. -/
def reachRange [DecidableEq Q] [Fintype α]
    (A : RS59DFA Q α) (S : Finset Q) (lo hi : ℕ) : Finset Q :=
  (Finset.Ico lo hi).biUnion (reachExact A S)

/-- Exact characterization of `reachRange A S lo hi`. -/
theorem mem_reachRange_iff [DecidableEq Q] [Fintype α]
    (A : RS59DFA Q α) (S : Finset Q) (lo hi : ℕ) (q' : Q) :
    q' ∈ reachRange A S lo hi ↔
      ∃ q ∈ S, ∃ w : List α, lo ≤ w.length ∧ w.length < hi ∧ A.evalFrom q w = q' := by
  simp only [reachRange, Finset.mem_biUnion, Finset.mem_Ico, mem_reachExact_iff]
  constructor
  · rintro ⟨k, ⟨hlo, hhi⟩, q, hq, w, rfl, hev⟩
    exact ⟨q, hq, w, hlo, hhi, hev⟩
  · rintro ⟨q, hq, w, hlo, hhi, hev⟩
    exact ⟨w.length, ⟨hlo, hhi⟩, q, hq, w, rfl, hev⟩

/-- Cutting out a repeated-state loop `w[i..j)` preserves the final state of `A`. -/
private theorem eval_cut_loop (A : RS59DFA Q α) (w : List α) {i j : ℕ}
    (heq : A.eval (w.take i) = A.eval (w.take j)) :
    A.eval (w.take i ++ w.drop j) = A.eval w := by
  calc
    A.eval (w.take i ++ w.drop j)
        = A.evalFrom (A.eval (w.take i)) (w.drop j) := RS59DFA.eval_append A _ _
    _ = A.evalFrom (A.eval (w.take j)) (w.drop j) := by rw [heq]
    _ = A.eval (w.take j ++ w.drop j) := (RS59DFA.eval_append A _ _).symm
    _ = A.eval w := by rw [List.take_append_drop]

/-- Repeating a loop `y` any number of times preserves state `q`. -/
private theorem evalFrom_replicate_flatten (A : RS59DFA Q α) {q : Q} {y : List α}
    (hloop : A.evalFrom q y = q) :
    ∀ k : ℕ, A.evalFrom q (List.replicate k y).flatten = q
  | 0 => rfl
  | k + 1 => by
      simp only [List.replicate_succ, List.flatten_cons, RS59DFA.evalFrom_append, hloop]
      exact evalFrom_replicate_flatten A hloop k

/-- **Rabin–Scott Theorem 7 (Emptiness Short-Witness Characterization):**
`L(A) ≠ ∅` iff `A` accepts some word of length strictly less than `|Q|`. -/
theorem dfa_nonempty_iff_short [Fintype Q] (A : RS59DFA Q α) :
    (∃ w : List α, A.accepts w) ↔ ∃ w : List α, w.length < Fintype.card Q ∧ A.accepts w := by
  classical
  constructor
  · intro hex
    have hexLen : ∃ m : ℕ, ∃ w : List α, w.length = m ∧ A.accepts w := by
      obtain ⟨w, hw⟩ := hex
      exact ⟨w.length, w, rfl, hw⟩
    set m := Nat.find hexLen
    obtain ⟨w, hlen, hw⟩ := Nat.find_spec hexLen
    by_cases hlt : m < Fintype.card Q
    · exact ⟨w, by omega, hw⟩
    · exfalso
      have hcard : Fintype.card Q < Fintype.card (Fin (w.length + 1)) := by
        rw [Fintype.card_fin]; omega
      let f : Fin (w.length + 1) → Q := fun i => A.eval (w.take i.val)
      obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpair : ∃ (a b : Fin (w.length + 1)), a.val < b.val ∧ f a = f b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact ⟨i, j, h, hfeq⟩
        · exact ⟨j, i, h, hfeq.symm⟩
      obtain ⟨a, b, hab, hfab⟩ := hpair
      let w' := w.take a.val ++ w.drop b.val
      have hw'_acc : A.accepts w' := by
        unfold RS59DFA.accepts
        rw [eval_cut_loop A w hfab]
        exact hw
      have hw'_len : w'.length < m := by
        have ha : a.val ≤ w.length := Nat.le_of_lt_succ a.isLt
        have hb : b.val ≤ w.length := Nat.le_of_lt_succ b.isLt
        simp only [w', List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left ha]
        omega
      exact Nat.find_min hexLen hw'_len ⟨w', rfl, hw'_acc⟩
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩

/-- Over a finite alphabet `α`, the set of words of length `< k` is finite. -/
theorem finite_words_lt_length [Fintype α] (k : ℕ) :
    Set.Finite { w : List α | w.length < k } := by
  let g : (i : Fin k) × (Fin i.val → α) → List α := fun p => List.ofFn p.2
  have hsub : { w : List α | w.length < k } ⊆ Set.range g := by
    intro w hw
    refine ⟨⟨⟨w.length, hw⟩, fun j : Fin w.length => w[j.val]⟩, ?_⟩
    simp [g]
  exact (Set.finite_range g).subset hsub

/-- **Rabin–Scott Theorem 8 (Finiteness Band Characterization):**
`L(A)` is infinite iff `A` accepts some word `w` with `|Q| ≤ |w| < 2 · |Q|`. -/
theorem dfa_infinite_iff_band [Fintype Q] [Fintype α] (A : RS59DFA Q α) :
    Set.Infinite { w : List α | A.accepts w } ↔
      ∃ w : List α, Fintype.card Q ≤ w.length ∧ w.length < 2 * Fintype.card Q ∧ A.accepts w := by
  classical
  constructor
  · intro hinf
    have hex_ge : ∃ w : List α, Fintype.card Q ≤ w.length ∧ A.accepts w := by
      by_contra hnone
      push Not at hnone
      have hsub : { w : List α | A.accepts w } ⊆ { w : List α | w.length < Fintype.card Q } := by
        intro w hw
        by_contra hge
        exact hnone w (Nat.le_of_not_lt hge) hw
      exact hinf ((finite_words_lt_length (α := α) (Fintype.card Q)).subset hsub)
    have hexLen : ∃ m : ℕ, Fintype.card Q ≤ m ∧ ∃ w : List α, w.length = m ∧ A.accepts w := by
      obtain ⟨w, hge, hw⟩ := hex_ge
      exact ⟨w.length, hge, w, rfl, hw⟩
    set m := Nat.find hexLen
    obtain ⟨hm_ge, w, hlen, hw⟩ := Nat.find_spec hexLen
    by_cases hlt : m < 2 * Fintype.card Q
    · exact ⟨w, by omega, by omega, hw⟩
    · exfalso
      have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
        rw [Fintype.card_fin]; omega
      let f : Fin (Fintype.card Q + 1) → Q := fun i => A.eval (w.take i.val)
      obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpair : ∃ (a b : Fin (Fintype.card Q + 1)), a.val < b.val ∧ f a = f b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact ⟨i, j, h, hfeq⟩
        · exact ⟨j, i, h, hfeq.symm⟩
      obtain ⟨a, b, hab, hfab⟩ := hpair
      let w' := w.take a.val ++ w.drop b.val
      have hw'_acc : A.accepts w' := by
        unfold RS59DFA.accepts
        rw [eval_cut_loop A w hfab]
        exact hw
      have ha_le : a.val ≤ w.length := by
        have := Nat.le_of_lt_succ a.isLt; omega
      have hb_le : b.val ≤ Fintype.card Q := Nat.le_of_lt_succ b.isLt
      have hw'_len : w'.length = m - (b.val - a.val) := by
        simp only [w', List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left ha_le]
        omega
      have hw'_lt : w'.length < m := by omega
      have hw'_ge : Fintype.card Q ≤ w'.length := by omega
      exact Nat.find_min hexLen hw'_lt ⟨hw'_ge, w', rfl, hw'_acc⟩
  · rintro ⟨w, hge, _, hw⟩
    have hcard : Fintype.card Q < Fintype.card (Fin (w.length + 1)) := by
      rw [Fintype.card_fin]; omega
    let f : Fin (w.length + 1) → Q := fun i => A.eval (w.take i.val)
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hpair : ∃ (a b : Fin (w.length + 1)), a.val < b.val ∧ f a = f b := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact ⟨i, j, h, hfeq⟩
      · exact ⟨j, i, h, hfeq.symm⟩
    obtain ⟨a, b, hab, hfab⟩ := hpair
    let x := w.take a.val
    let y := (w.drop a.val).take (b.val - a.val)
    let z := w.drop b.val
    have ha_le : a.val ≤ w.length := Nat.le_of_lt_succ a.isLt
    have hb_le : b.val ≤ w.length := Nat.le_of_lt_succ b.isLt
    have hxy : x ++ y = w.take b.val := by
      have hsub : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le (Nat.le_of_lt hab)
      have h1 : (w.take b.val).take a.val = x := by
        simp [x, List.take_take, Nat.min_eq_left (Nat.le_of_lt hab)]
      have h2 : (w.take b.val).drop a.val = y := by
        rw [List.drop_take]
      rw [← h1, ← h2, List.take_append_drop]
    have hfab' : A.eval x = A.eval (w.take b.val) := hfab
    have hloop : A.evalFrom (A.eval x) y = A.eval x := by
      rw [← RS59DFA.eval_append, hxy]
      exact hfab'.symm
    have hy_pos : 0 < y.length := by
      simp only [y, List.length_take, List.length_drop]
      omega
    let pump : ℕ → List α := fun k => x ++ (List.replicate k y).flatten ++ z
    have hpump_acc : ∀ k, pump k ∈ { u : List α | A.accepts u } := by
      intro k
      change A.accept (A.eval (x ++ (List.replicate k y).flatten ++ z)) = true
      rw [RS59DFA.eval_append, RS59DFA.eval_append,
        evalFrom_replicate_flatten A hloop k, hfab', ← RS59DFA.eval_append,
        List.take_append_drop]
      exact hw
    have hpump_len : ∀ k, (pump k).length = x.length + k * y.length + z.length := by
      intro k
      simp [pump, List.length_flatten, List.map_replicate, List.sum_replicate, Nat.add_assoc]
    have hpump_inj : Function.Injective pump := by
      intro k₁ k₂ heq
      have hlen := congrArg List.length heq
      rw [hpump_len k₁, hpump_len k₂] at hlen
      have hmul : k₁ * y.length = k₂ * y.length := by omega
      exact Nat.eq_of_mul_eq_mul_right hy_pos hmul
    exact Set.infinite_of_injective_forall_mem hpump_inj hpump_acc

/-- Computable emptiness decider for `RS59DFA`: checks whether no accepting state is reachable
within `< |Q|` transitions. -/
def decideDFAEmpty [Fintype Q] [DecidableEq Q] [Fintype α] (A : RS59DFA Q α) : Bool :=
  decide (∀ q ∈ reachRange A {A.start} 0 (Fintype.card Q), A.accept q = false)

/-- Exact correctness of `decideDFAEmpty`. -/
theorem decideDFAEmpty_iff [Fintype Q] [DecidableEq Q] [Fintype α] (A : RS59DFA Q α) :
    decideDFAEmpty A = true ↔ ∀ w : List α, ¬ A.accepts w := by
  unfold decideDFAEmpty
  rw [decide_eq_true_eq]
  constructor
  · intro h w hw
    obtain ⟨w₀, hlt, hw₀⟩ := (dfa_nonempty_iff_short A).mp ⟨w, hw⟩
    have hmem : A.eval w₀ ∈ reachRange A {A.start} 0 (Fintype.card Q) := by
      rw [mem_reachRange_iff]
      exact ⟨A.start, Finset.mem_singleton_self _, w₀, Nat.zero_le _, hlt, rfl⟩
    have hf := h (A.eval w₀) hmem
    unfold RS59DFA.accepts at hw₀
    rw [hf] at hw₀; cases hw₀
  · intro hempty q hq
    rw [mem_reachRange_iff] at hq
    obtain ⟨q₀, hq0, w, _, _, hev⟩ := hq
    rw [Finset.mem_singleton] at hq0; subst hq0
    have hna := hempty w
    unfold RS59DFA.accepts RS59DFA.eval at hna
    rw [hev] at hna
    cases hacc : A.accept q
    · rfl
    · exact absurd hacc hna

/-- Computable finiteness decider for `RS59DFA`: checks whether no accepting state is reachable by
a word of length `|Q| ≤ |w| < 2 · |Q|`. -/
def decideDFAFinite [Fintype Q] [DecidableEq Q] [Fintype α] (A : RS59DFA Q α) : Bool :=
  decide (∀ q ∈ reachRange A {A.start} (Fintype.card Q) (2 * Fintype.card Q), A.accept q = false)

/-- Exact correctness of `decideDFAFinite`. -/
theorem decideDFAFinite_iff [Fintype Q] [DecidableEq Q] [Fintype α] (A : RS59DFA Q α) :
    decideDFAFinite A = true ↔ Set.Finite { w : List α | A.accepts w } := by
  unfold decideDFAFinite
  rw [decide_eq_true_eq]
  have hband := dfa_infinite_iff_band A
  constructor
  · intro h
    by_contra hnotfin
    obtain ⟨w, hge, hlt, hw⟩ := hband.mp hnotfin
    have hmem : A.eval w ∈ reachRange A {A.start} (Fintype.card Q) (2 * Fintype.card Q) := by
      rw [mem_reachRange_iff]
      exact ⟨A.start, Finset.mem_singleton_self _, w, hge, hlt, rfl⟩
    have hf := h (A.eval w) hmem
    unfold RS59DFA.accepts at hw
    rw [hf] at hw; cases hw
  · intro hfin q hq
    rw [mem_reachRange_iff] at hq
    obtain ⟨q₀, hq0, w, hge, hlt, hev⟩ := hq
    rw [Finset.mem_singleton] at hq0; subst hq0
    cases hacc : A.accept q
    · rfl
    · exfalso
      have hinf : Set.Infinite { u : List α | A.accepts u } :=
        hband.mpr ⟨w, hge, hlt, by unfold RS59DFA.accepts RS59DFA.eval; rw [hev]; exact hacc⟩
      exact hinf hfin

/-- Computable language containment decider (`L(A) ⊆ L(B)`) via emptiness of the `|Q₁| · |Q₂|`
product-difference automaton `diffDFA A B`. -/
def decideDFASubset [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype α]
    (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) : Bool :=
  decideDFAEmpty (diffDFA A B)

/-- Exact correctness of `decideDFASubset`. -/
theorem decideDFASubset_iff [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype α]
    (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) :
    decideDFASubset A B = true ↔ ∀ w : List α, A.accepts w → B.accepts w := by
  unfold decideDFASubset
  rw [decideDFAEmpty_iff]
  constructor
  · intro h w hA
    by_contra hB
    exact h w ((diffDFA_accepts A B w).mpr ⟨hA, hB⟩)
  · intro hsub w hdiff
    obtain ⟨hA, hB⟩ := (diffDFA_accepts A B w).mp hdiff
    exact hB (hsub w hA)

/-- Computable language equivalence decider (`L(A) = L(B)`) via emptiness of the `|Q₁| · |Q₂|`
symmetric-difference product automaton `symmDiffDFA A B`. -/
def decideDFAEquiv [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype α]
    (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) : Bool :=
  decideDFAEmpty (symmDiffDFA A B)

/-- Exact correctness of `decideDFAEquiv`. -/
theorem decideDFAEquiv_iff [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype α]
    (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) :
    decideDFAEquiv A B = true ↔ ∀ w : List α, A.accepts w ↔ B.accepts w := by
  unfold decideDFAEquiv
  rw [decideDFAEmpty_iff]
  constructor
  · intro h w
    by_contra hne
    exact h w ((symmDiffDFA_accepts A B w).mpr hne)
  · intro heq w hsd
    exact (symmDiffDFA_accepts A B w).mp hsd (heq w)

/-- Computable emptiness decider for `TwoWayDFA` via Shepherdson's crossing-table DFA. -/
def decide2DFAEmpty [Fintype Q] [DecidableEq Q] [Fintype α] (M : TwoWayDFA Q α) : Bool :=
  decideDFAEmpty (shepherdsonDFA M)

/-- Computable finiteness decider for `TwoWayDFA` via Shepherdson's crossing-table DFA. -/
def decide2DFAFinite [Fintype Q] [DecidableEq Q] [Fintype α] (M : TwoWayDFA Q α) : Bool :=
  decideDFAFinite (shepherdsonDFA M)

/-- Computable containment decider for `TwoWayDFA` via Shepherdson's crossing-table DFA. -/
def decide2DFASubset [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype α]
    (M₁ : TwoWayDFA Q₁ α) (M₂ : TwoWayDFA Q₂ α) : Bool :=
  decideDFASubset (shepherdsonDFA M₁) (shepherdsonDFA M₂)

/-- Computable equivalence decider for `TwoWayDFA` via Shepherdson's crossing-table DFA. -/
def decide2DFAEquiv [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype α]
    (M₁ : TwoWayDFA Q₁ α) (M₂ : TwoWayDFA Q₂ α) : Bool :=
  decideDFAEquiv (shepherdsonDFA M₁) (shepherdsonDFA M₂)

/-- Exact correctness of `decide2DFAEmpty`. -/
theorem decide2DFAEmpty_iff [Fintype Q] [DecidableEq Q] [Fintype α] (M : TwoWayDFA Q α) :
    decide2DFAEmpty M = true ↔ ∀ w : List α, ¬ M.accepts w := by
  unfold decide2DFAEmpty
  rw [decideDFAEmpty_iff]
  constructor <;> intro h w <;> simpa [shepherdson_2dfa_to_1dfa] using h w

/-- Exact correctness of `decide2DFAFinite`. -/
theorem decide2DFAFinite_iff [Fintype Q] [DecidableEq Q] [Fintype α] (M : TwoWayDFA Q α) :
    decide2DFAFinite M = true ↔ Set.Finite { w : List α | M.accepts w } := by
  unfold decide2DFAFinite
  rw [decideDFAFinite_iff]
  have heq : { w : List α | (shepherdsonDFA M).accepts w } = { w : List α | M.accepts w } := by
    ext w; exact shepherdson_2dfa_to_1dfa M w
  rw [heq]

/-- Exact correctness of `decide2DFASubset`. -/
theorem decide2DFASubset_iff [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype α]
    (M₁ : TwoWayDFA Q₁ α) (M₂ : TwoWayDFA Q₂ α) :
    decide2DFASubset M₁ M₂ = true ↔ ∀ w : List α, M₁.accepts w → M₂.accepts w := by
  unfold decide2DFASubset
  rw [decideDFASubset_iff]
  constructor <;> intro h w <;> simpa [shepherdson_2dfa_to_1dfa] using h w

/-- Exact correctness of `decide2DFAEquiv`. -/
theorem decide2DFAEquiv_iff [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype α]
    (M₁ : TwoWayDFA Q₁ α) (M₂ : TwoWayDFA Q₂ α) :
    decide2DFAEquiv M₁ M₂ = true ↔ ∀ w : List α, M₁.accepts w ↔ M₂.accepts w := by
  unfold decide2DFAEquiv
  rw [decideDFAEquiv_iff]
  constructor <;> intro h w <;> simpa [shepherdson_2dfa_to_1dfa] using h w

/-- **Flagship Theorem 3 (`rs59_automata_decision_procedures`):**
All four Rabin–Scott decision problems (emptiness, finiteness, containment, and equivalence)
have exact computable decision procedures for both one-way `RS59DFA` (with short-witness bounds
`< |Q|`, `< 2·|Q|`, and product-state size `|Q₁| · |Q₂|`) and two-way `TwoWayDFA`. -/
theorem rs59_automata_decision_procedures
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype α]
    (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α)
    (M₁ : TwoWayDFA Q₁ α) (M₂ : TwoWayDFA Q₂ α) :
    ((∃ w, A.accepts w) ↔ ∃ w, w.length < Fintype.card Q₁ ∧ A.accepts w) ∧
    (Set.Infinite { w | A.accepts w } ↔
      ∃ w, Fintype.card Q₁ ≤ w.length ∧ w.length < 2 * Fintype.card Q₁ ∧ A.accepts w) ∧
    (decideDFAEmpty A = true ↔ ∀ w, ¬ A.accepts w) ∧
    (decideDFAFinite A = true ↔ Set.Finite { w | A.accepts w }) ∧
    (decideDFASubset A B = true ↔ ∀ w, A.accepts w → B.accepts w) ∧
    (decideDFAEquiv A B = true ↔ ∀ w, A.accepts w ↔ B.accepts w) ∧
    Fintype.card (Q₁ × Q₂) = Fintype.card Q₁ * Fintype.card Q₂ ∧
    (decide2DFAEmpty M₁ = true ↔ ∀ w, ¬ M₁.accepts w) ∧
    (decide2DFAFinite M₁ = true ↔ Set.Finite { w | M₁.accepts w }) ∧
    (decide2DFASubset M₁ M₂ = true ↔ ∀ w, M₁.accepts w → M₂.accepts w) ∧
    (decide2DFAEquiv M₁ M₂ = true ↔ ∀ w, M₁.accepts w ↔ M₂.accepts w) :=
  ⟨dfa_nonempty_iff_short A,
    dfa_infinite_iff_band A,
    decideDFAEmpty_iff A,
    decideDFAFinite_iff A,
    decideDFASubset_iff A B,
    decideDFAEquiv_iff A B,
    Fintype.card_prod Q₁ Q₂,
    decide2DFAEmpty_iff M₁,
    decide2DFAFinite_iff M₁,
    decide2DFASubset_iff M₁ M₂,
    decide2DFAEquiv_iff M₁ M₂⟩

end DecisionProcedures

/-! ## Section 4: Flagship Theorem 4 (`1-Head 2DFA ⊊ 2-Head DFA` via `{ a^n b^n }`) -/

/-- The non-regular context-free language `{ false^n ++ true^n | n ∈ ℕ }` (`{ a^n b^n }`). -/
def langAnBn (w : List Bool) : Prop :=
  ∃ n : ℕ, w = List.replicate n false ++ List.replicate n true

/-- Control states for the 2-state two-head automaton recognizing `langAnBn`. -/
inductive TwoHeadAnBnState where
  -- Head 1 stays at index `0` while head 2 advances across the leading `false` block.
  | scanB
  -- Head 1 scans `false`s and head 2 scans `true`s in lockstep.
  | matchAB
  deriving DecidableEq, Repr

instance : Fintype TwoHeadAnBnState where
  elems := {.scanB, .matchAB}
  complete := fun s => by cases s <;> simp

/-- Explicit 2-state `TwoHeadDFA` accepting `{ false^n ++ true^n | n ∈ ℕ }`. -/
def twoHeadAnBn : TwoHeadDFA TwoHeadAnBnState Bool where
  start := .scanB
  step := fun q s₁ s₂ =>
    match q with
    | .scanB =>
        match s₁, s₂ with
        | none, none => .accept
        | _, some false => .move .scanB false true
        | _, some true => .move .matchAB false false
        | _, none => .reject
    | .matchAB =>
        match s₁, s₂ with
        | some false, some true => .move .matchAB true true
        | some true, none => .accept
        | _, _ => .reject

private theorem twoHeadAnBn_matchAB_iff (w : List Bool) (m : ℕ)
    (hpre : ∀ i, i < m → w[i]? = some false) (hm : w[m]? = some true) :
    ∀ (d j : ℕ), m - j = d → j ≤ m → m + j ≤ w.length →
      ((∃ t, twoHeadAnBn.runTwoHead w t .matchAB j (m + j) = .accept) ↔
        w.length = 2 * m ∧ ∀ r, j ≤ r → r < m → w[m + r]? = some true)
  | 0, j, hd, hjm, hmj => by
      have hjeq : j = m := by omega
      subst j
      constructor
      · rintro ⟨t, ht⟩
        cases t with
        | zero => cases ht
        | succ t' =>
            cases hs2 : w[m + m]? with
            | none =>
                have hge : w.length ≤ m + m := List.getElem?_eq_none_iff.mp hs2
                exact ⟨by omega, fun r h1 h2 => by omega⟩
            | some b =>
                have hst : twoHeadAnBn.stepTwoHead w .matchAB m (m + m) = .reject := by
                  simp [stepTwoHead, twoHeadAnBn, hm, hs2]
                simp only [runTwoHead, hst] at ht
                cases ht
      · rintro ⟨hlen, _⟩
        have hnone : w[m + m]? = none := List.getElem?_eq_none (by omega)
        refine ⟨1, ?_⟩
        simp [runTwoHead, stepTwoHead, twoHeadAnBn, hm, hnone]
  | d + 1, j, hd, hjm, hmj => by
      have hjlt : j < m := by omega
      have hwf : w[j]? = some false := hpre j hjlt
      constructor
      · rintro ⟨t, ht⟩
        cases t with
        | zero => cases ht
        | succ t' =>
            cases hs2 : w[m + j]? with
            | none =>
                have hst : twoHeadAnBn.stepTwoHead w .matchAB j (m + j) = .reject := by
                  simp [stepTwoHead, twoHeadAnBn, hwf, hs2]
                simp [runTwoHead, hst] at ht
            | some b =>
                cases b with
                | false =>
                    have hst : twoHeadAnBn.stepTwoHead w .matchAB j (m + j) = .reject := by
                      simp [stepTwoHead, twoHeadAnBn, hwf, hs2]
                    simp [runTwoHead, hst] at ht
                | true =>
                    have hmj_lt : m + j < w.length := by
                      by_contra hge
                      have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                      rw [this] at hs2; cases hs2
                    have hadv1 : advancePos w.length j true = j + 1 := by
                      simp only [advancePos, ↓reduceIte]
                      exact Nat.min_eq_left (by omega)
                    have hadv2 : advancePos w.length (m + j) true = m + (j + 1) := by
                      simp only [advancePos, ↓reduceIte]
                      have : m + j + 1 = m + (j + 1) := by omega
                      rw [this]
                      exact Nat.min_eq_left (by omega)
                    have hst : twoHeadAnBn.stepTwoHead w .matchAB j (m + j) =
                        .running .matchAB (j + 1) (m + (j + 1)) := by
                      simp [stepTwoHead, twoHeadAnBn, hwf, hs2, hadv1, hadv2]
                    simp only [runTwoHead, hst] at ht
                    obtain ⟨hlen, hall⟩ :=
                      (twoHeadAnBn_matchAB_iff w m hpre hm d (j + 1) (by omega) (by omega)
                        (by omega)).mp ⟨t', ht⟩
                    refine ⟨hlen, fun r hr1 hr2 => ?_⟩
                    by_cases hrj : r = j
                    · subst hrj; exact hs2
                    · exact hall r (by omega) hr2
      · rintro ⟨hlen, hall⟩
        have hs2 : w[m + j]? = some true := hall j (le_refl j) hjlt
        have hadv1 : advancePos w.length j true = j + 1 := by
          simp only [advancePos, ↓reduceIte]
          exact Nat.min_eq_left (by omega)
        have hadv2 : advancePos w.length (m + j) true = m + (j + 1) := by
          simp only [advancePos, ↓reduceIte]
          have : m + j + 1 = m + (j + 1) := by omega
          rw [this]
          exact Nat.min_eq_left (by omega)
        have hst : twoHeadAnBn.stepTwoHead w .matchAB j (m + j) =
            .running .matchAB (j + 1) (m + (j + 1)) := by
          simp [stepTwoHead, twoHeadAnBn, hwf, hs2, hadv1, hadv2]
        obtain ⟨t', ht'⟩ :=
          (twoHeadAnBn_matchAB_iff w m hpre hm d (j + 1) (by omega) (by omega) (by omega)).mpr
            ⟨hlen, fun r hr1 hr2 => hall r (by omega) hr2⟩
        exact ⟨t' + 1, by simp [runTwoHead, hst, ht']⟩

private theorem list_eq_anbn_of_indices (w : List Bool) (m : ℕ)
    (hlen : w.length = 2 * m)
    (hpre : ∀ i, i < m → w[i]? = some false)
    (hsuf : ∀ r, r < m → w[m + r]? = some true) :
    w = List.replicate m false ++ List.replicate m true := by
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro i hi₁ hi₂
    by_cases him : i < m
    · have h1 := hpre i him
      rw [List.getElem?_eq_getElem hi₁] at h1
      have h2 : (List.replicate m false ++ List.replicate m true)[i]'hi₂ = false := by
        rw [List.getElem_append_left (by simp [him]), List.getElem_replicate]
      rw [h2]; exact Option.some.inj h1
    · have hr : i - m < m := by omega
      have h1 := hsuf (i - m) hr
      have hsum : m + (i - m) = i := by omega
      rw [hsum, List.getElem?_eq_getElem hi₁] at h1
      have h2 : (List.replicate m false ++ List.replicate m true)[i]'hi₂ = true := by
        rw [List.getElem_append_right (by simp; omega)]
        simp
      rw [h2]; exact Option.some.inj h1

private theorem twoHeadAnBn_scanB_iff (w : List Bool) :
    ∀ (d k : ℕ), w.length - k = d → k ≤ w.length →
      (∀ i, i < k → w[i]? = some false) →
      ((∃ t, twoHeadAnBn.runTwoHead w t .scanB 0 k = .accept) ↔ langAnBn w)
  | 0, k, hd, hkw, hpre => by
      have hkeq : k = w.length := by omega
      subst hkeq
      cases w with
      | nil =>
          constructor
          · intro _; exact ⟨0, rfl⟩
          · intro _
            exact ⟨1, by simp [runTwoHead, stepTwoHead, twoHeadAnBn]⟩
      | cons b rest =>
          have h0 : (b :: rest)[0]? = some false := hpre 0 (by simp)
          have hb : b = false := by simpa using h0
          subst hb
          have hst : twoHeadAnBn.stepTwoHead (false :: rest) .scanB 0 (false :: rest).length =
              .reject := by
            simp [stepTwoHead, twoHeadAnBn]
          constructor
          · rintro ⟨t, ht⟩
            cases t with
            | zero => cases ht
            | succ t' =>
                simp only [runTwoHead, hst] at ht
                cases ht
          · rintro ⟨n, hn⟩
            cases n with
            | zero => simp at hn
            | succ n' =>
                have hlen : (false :: rest).length = 2 * (n' + 1) := by
                  rw [hn]; simp; omega
                have hlast : (false :: rest)[n' + 1]? = some false :=
                  hpre (n' + 1) (by omega)
                have htrue : (false :: rest)[n' + 1]? = some true := by
                  rw [hn]
                  have hlt : n' + 1 < (List.replicate (n' + 1) false ++
                      List.replicate (n' + 1) true).length := by simp
                  rw [List.getElem?_eq_getElem hlt, List.getElem_append_right (by simp)]
                  simp
                rw [hlast] at htrue; cases htrue
  | d + 1, k, hd, hkw, hpre => by
      have hklt : k < w.length := by omega
      cases hwk : w[k]? with
      | none =>
          have := List.getElem?_eq_none_iff.mp hwk
          omega
      | some b =>
          cases b with
          | false =>
              have hmin : min (k + 1) w.length = k + 1 :=
                Nat.min_eq_left (Nat.succ_le_of_lt hklt)
              have hst : twoHeadAnBn.stepTwoHead w .scanB 0 k = .running .scanB 0 (k + 1) := by
                unfold stepTwoHead
                simp only [twoHeadAnBn, hwk]
                cases w[0]? <;> simp [advancePos, hmin]
              have hpre' : ∀ i, i < k + 1 → w[i]? = some false := by
                intro i hi
                by_cases hik : i = k
                · subst hik; exact hwk
                · exact hpre i (by omega)
              have ih := twoHeadAnBn_scanB_iff w d (k + 1) (by omega) (by omega) hpre'
              rw [← ih]
              constructor
              · rintro ⟨t, ht⟩
                cases t with
                | zero => cases ht
                | succ t' => simp only [runTwoHead, hst] at ht; exact ⟨t', ht⟩
              · rintro ⟨t', ht'⟩
                exact ⟨t' + 1, by simp [runTwoHead, hst, ht']⟩
          | true =>
              have hst : twoHeadAnBn.stepTwoHead w .scanB 0 k = .running .matchAB 0 k := by
                simp only [stepTwoHead, twoHeadAnBn, hwk, advancePos, Bool.false_eq_true,
                  ↓reduceIte]
              have hmatch :=
                twoHeadAnBn_matchAB_iff w k hpre hwk k 0 (Nat.sub_zero k) (Nat.zero_le k)
                  (by omega)
              have hstep_iff :
                  (∃ t, twoHeadAnBn.runTwoHead w t .scanB 0 k = .accept) ↔
                    (∃ t, twoHeadAnBn.runTwoHead w t .matchAB 0 (k + 0) = .accept) := by
                constructor
                · rintro ⟨t, ht⟩
                  cases t with
                  | zero => cases ht
                  | succ t' => simp only [runTwoHead, hst] at ht; exact ⟨t', ht⟩
                · rintro ⟨t', ht'⟩
                  exact ⟨t' + 1, by simpa [runTwoHead, hst] using ht'⟩
              rw [hstep_iff, hmatch]
              constructor
              · rintro ⟨hlen, hall⟩
                exact ⟨k, list_eq_anbn_of_indices w k hlen hpre
                  (fun r hr => hall r (Nat.zero_le r) hr)⟩
              · rintro ⟨n, rfl⟩
                have hk_lt_2n : k < n + n := by simpa using hklt
                have hkn : k = n := by
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have hlt' : k < (List.replicate n false ++ List.replicate n true).length := by
                      simp; omega
                    rw [List.getElem?_eq_getElem hlt',
                      List.getElem_append_left (by simp [hlt]), List.getElem_replicate] at hwk
                    cases hwk
                  · have h1 := hpre n hgt
                    have hlt' : n < (List.replicate n false ++ List.replicate n true).length := by
                      simp; omega
                    rw [List.getElem?_eq_getElem hlt',
                      List.getElem_append_right (by simp)] at h1
                    simp at h1
                subst hkn
                refine ⟨by simp; omega, fun r _ hr => ?_⟩
                have hlt' : k + r < (List.replicate k false ++ List.replicate k true).length := by
                  simp; omega
                rw [List.getElem?_eq_getElem hlt',
                  List.getElem_append_right (by simp)]
                simp

/-- Exact acceptance theorem for `twoHeadAnBn`: it accepts `w` iff `w = false^n ++ true^n`. -/
theorem twoHeadAnBn_accepts_iff (w : List Bool) :
    twoHeadAnBn.accepts w ↔ langAnBn w :=
  twoHeadAnBn_scanB_iff w w.length 0 (Nat.sub_zero _) (Nat.zero_le _) (fun _ h => by omega)

/-- `langAnBn` is not recognized by any `TwoWayDFA` (by Myhill–Nerode + Shepherdson). -/
theorem langAnBn_not_recognizedBy2DFA : ¬ RecognizedBy2DFA langAnBn := by
  refine not_recognizedBy2DFA_of_infinite_distinguishable langAnBn
    (fun n => List.replicate n false) ?_
  intro i j hij
  refine ⟨List.replicate i true, ?_⟩
  intro hiff
  have hi : langAnBn (List.replicate i false ++ List.replicate i true) := ⟨i, rfl⟩
  obtain ⟨m, hm⟩ := hiff.mp hi
  have hf := congrArg (List.count false) hm
  have ht := congrArg (List.count true) hm
  simp [List.count_append, List.count_replicate] at hf ht
  exact hij (ht.trans hf.symm)

/-- **Flagship Theorem 4 (`rs59_two_head_separation`):**
Strict Rabin–Scott multi-head separation `1-Head 2DFA ⊊ 2-Head DFA`:
1. Every language accepted by a `TwoWayDFA` is accepted by a `TwoHeadDFA`;
2. `langAnBn = { false^n ++ true^n | n ∈ ℕ }` is accepted by the 2-state `twoHeadAnBn`,
   yet is accepted by no `TwoWayDFA` (and hence no `RS59DFA` or `RS59NFA`). -/
theorem rs59_two_head_separation :
    (∀ {α : Type} (L : List α → Prop), RecognizedBy2DFA L → RecognizedByTwoHeadDFA L) ∧
    Fintype.card TwoHeadAnBnState = 2 ∧
    (∀ w, twoHeadAnBn.accepts w ↔ langAnBn w) ∧
    RecognizedByTwoHeadDFA langAnBn ∧
    ¬ RecognizedBy2DFA langAnBn ∧
    ¬ RecognizedBy1DFA langAnBn := by
  refine ⟨?_, rfl, twoHeadAnBn_accepts_iff, ?_, langAnBn_not_recognizedBy2DFA, ?_⟩
  · intro α L h2
    obtain ⟨Q, hF, hD, A, hA⟩ := (rs59_two_way_eq_one_way L).1.mp h2
    exact ⟨Q, hF, hD, dfaToTwoHeadDFA A, fun w => (dfaToTwoHeadDFA_accepts A w).trans (hA w)⟩
  · exact ⟨TwoHeadAnBnState, inferInstance, inferInstance, twoHeadAnBn, twoHeadAnBn_accepts_iff⟩
  · intro h1
    exact langAnBn_not_recognizedBy2DFA ((rs59_two_way_eq_one_way langAnBn).1.mpr h1)

/-! ## Section 5: Kernel-Checked Concrete Witnesses -/

/-- States for a genuinely two-way 5-state alternating-sweep automaton checking that an input
binary string has an even number of `false`s AND an even number of `true`s. -/
inductive SweepParityState where
  -- Forward sweep (left-to-right), parity of `false`s seen is even.
  | fwdEven
  -- Forward sweep (left-to-right), parity of `false`s seen is odd.
  | fwdOdd
  -- Backward sweep (right-to-left), parity of `true`s seen is even.
  | bwdEven
  -- Backward sweep (right-to-left), parity of `true`s seen is odd.
  | bwdOdd
  -- Final right sweep to exit off `⊣` in an accepting state.
  | exitAcc
  deriving DecidableEq, Repr

instance : Fintype SweepParityState where
  elems := {.fwdEven, .fwdOdd, .bwdEven, .bwdOdd, .exitAcc}
  complete := fun s => by cases s <;> simp

/-- Genuinely two-way alternating-sweep `TwoWayDFA`: sweeps right counting `false`s mod 2,
bounces `Dir.L` off `⊣` if even, sweeps left counting `true`s mod 2, bounces `Dir.R` off `⊢` if
even, and sweeps right to accept off `⊣`. -/
def sweepParity2DFA : TwoWayDFA SweepParityState Bool where
  start := .fwdEven
  step := fun q s =>
    match q, s with
    | .fwdEven, .leftEnd => (.fwdEven, .R)
    | .fwdEven, .sym false => (.fwdOdd, .R)
    | .fwdEven, .sym true => (.fwdEven, .R)
    | .fwdEven, .rightEnd => (.bwdEven, .L)
    | .fwdOdd, .leftEnd => (.fwdOdd, .L)
    | .fwdOdd, .sym false => (.fwdEven, .R)
    | .fwdOdd, .sym true => (.fwdOdd, .R)
    | .fwdOdd, .rightEnd => (.fwdOdd, .R)
    | .bwdEven, .sym true => (.bwdOdd, .L)
    | .bwdEven, .sym false => (.bwdEven, .L)
    | .bwdEven, .leftEnd => (.exitAcc, .R)
    | .bwdEven, .rightEnd => (.bwdEven, .L)
    | .bwdOdd, .sym true => (.bwdEven, .L)
    | .bwdOdd, .sym false => (.bwdOdd, .L)
    | .bwdOdd, .leftEnd => (.bwdOdd, .L)
    | .bwdOdd, .rightEnd => (.bwdOdd, .L)
    | .exitAcc, _ => (.exitAcc, .R)
  accept := fun q => decide (q = .exitAcc)

/-- A 2-state `TwoWayDFA` that loops forever between `⊢` and `⊣` on `false`-only words while
accepting words containing `true`. -/
def loopingWitness2DFA : TwoWayDFA Bool Bool where
  start := false
  step := fun q s =>
    match q, s with
    | false, .leftEnd => (false, .R)
    | false, .sym false => (false, .R)
    | false, .sym true => (true, .R)
    | false, .rightEnd => (false, .L)
    | true, _ => (true, .R)
  accept := fun q => q

/-- Kernel-checked concrete two-way traces: alternating-sweep acceptance/rejection, Shepherdson
agreement, and bounded-cycle looping detection. -/
theorem rs59_concrete_twoway_witnesses :
    sweepParity2DFA.accepts [] ∧
    sweepParity2DFA.accepts [false, false] ∧
    sweepParity2DFA.accepts [false, true, false, true] ∧
    ¬ sweepParity2DFA.accepts [false] ∧
    ¬ sweepParity2DFA.accepts [false, true] ∧
    ¬ sweepParity2DFA.accepts [false, false, true] ∧
    (shepherdsonDFA sweepParity2DFA).accepts [false, true, false, true] ∧
    ¬ (shepherdsonDFA sweepParity2DFA).accepts [false, true] ∧
    loopingWitness2DFA.loops [] ∧
    loopingWitness2DFA.loops [false, false] ∧
    loopingWitness2DFA.accepts [false, true] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_,
    by decide, by decide, by decide⟩
  · rw [shepherdson_2dfa_to_1dfa]; decide
  · rw [shepherdson_2dfa_to_1dfa]; decide

/-- Kernel-checked concrete `L_3` separation witness: `4`-state NFA vs. `≥ 8`-state DFA. -/
theorem rs59_concrete_L3_witness :
    Fintype.card (Fin 4) = 4 ∧
    (nthFromEndNFA 3).accepts [true, false, false] ∧
    (nthFromEndNFA 3).accepts [false, true, true, false] ∧
    ¬ (nthFromEndNFA 3).accepts [true, false] ∧
    ∀ (Q : Type) [Fintype Q] (A : RS59DFA Q Bool),
      (∀ w, A.accepts w ↔ nthFromEndLang 3 w) → 8 ≤ Fintype.card Q := by
  refine ⟨rfl, ?_, ?_, ?_, fun Q _ A hA => ?_⟩
  · rw [nthFromEndNFA_accepts (by omega)]
    exact ⟨[], [false, false], rfl, rfl⟩
  · rw [nthFromEndNFA_accepts (by omega)]
    exact ⟨[false], [true, false], rfl, rfl⟩
  · rw [nthFromEndNFA_accepts (by omega)]
    rintro ⟨u, v, heq, hv⟩
    have hlen := congrArg List.length heq
    simp [hv] at hlen
  · simpa using nthFromEndLang_dfa_card_lower_bound (n := 3) (by omega) A hA

/-- Trivial 1-state empty DFA over `Bool`. -/
def emptyBoolDFA : RS59DFA Unit Bool where
  start := ()
  step := fun _ _ => ()
  accept := fun _ => false

/-- Trivial 1-state universal DFA over `Bool`. -/
def allBoolDFA : RS59DFA Unit Bool where
  start := ()
  step := fun _ _ => ()
  accept := fun _ => true

/-- 2-state DFA recognizing even-length binary strings. -/
def evenLenDFA : RS59DFA Bool Bool where
  start := true
  step := fun q _ => !q
  accept := fun q => q

/-- 4-state DFA recognizing even-length binary strings (counts length mod 4, accepts `{0, 2}`). -/
def evenLenMod4DFA : RS59DFA (Fin 4) Bool where
  start := ⟨0, by decide⟩
  step := fun q _ => ⟨(q.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  accept := fun q => decide (q.val = 0 ∨ q.val = 2)

/-- 4-state DFA accepting strictly the singleton language `{[true, false]}`. -/
def singletonTrueFalseDFA : RS59DFA (Fin 4) Bool where
  start := ⟨0, by decide⟩
  step := fun q b =>
    match q.val, b with
    | 0, true => ⟨1, by decide⟩
    | 1, false => ⟨2, by decide⟩
    | _, _ => ⟨3, by decide⟩
  accept := fun q => decide (q.val = 2)

/-- Kernel-checked concrete traces of `decideDFAEmpty`, `decideDFAFinite`, `decideDFASubset`,
and `decideDFAEquiv`. -/
theorem rs59_concrete_decision_traces :
    decideDFAEmpty emptyBoolDFA = true ∧
    decideDFAEmpty singletonTrueFalseDFA = false ∧
    decideDFAFinite emptyBoolDFA = true ∧
    decideDFAFinite singletonTrueFalseDFA = true ∧
    decideDFAFinite evenLenDFA = false ∧
    decideDFASubset singletonTrueFalseDFA evenLenDFA = true ∧
    decideDFASubset evenLenDFA singletonTrueFalseDFA = false ∧
    decideDFAEquiv evenLenDFA evenLenMod4DFA = true ∧
    decideDFAEquiv evenLenDFA allBoolDFA = false := by
  decide

end PNP.RS59DecisionAndSeparationTheorem
