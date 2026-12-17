/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RS59FiniteAutomataCore
import PNP.Ang87DFAMyhillNerodeCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

infixl:50 " <+ " => List.Sublist

/-!
# Alternating Towers of Subsequences and Prefixes: Core & Upper Bound (Holub–Masopust–Thomazo 2019)

Formalizes the foundational definitions, automaton bridges, greedy cyclic factorization, and
polynomial-in-states / exponential-in-alphabet upper bound (`Theorem 1`) from Holub, Masopust,
and Thomazo, *"On the Height of Towers of Subsequences and Prefixes"* (*Information and
Computation* 265:77–93, 2019, `doi:10.1016/j.ic.2019.01.004`; `arXiv:1705.02813v1`).

## Main Components
1. `IsTowerWith`, `HasInfTowerWith`, `IsSubseqTower`, `IsPrefixTower`, `PartialDFA`, total
   completion `toTotalRS59DFA`, `partialDFAToNFA`, and `RS59DFA`/`AngDFA` bridges.
2. `NFAWalk`, `wordAlph`, `IsCycleStep`, `greedyFactorize`, and the `depth = 3` counterexample
   `starCounterNFA_refutes_depth_bound` showing the cyclic factorization bound needs `|Q|`.
3. `greedyFactorize_nice`: at most `|Q|` cycle factors and `|Q| - 1` fixed 1-letter factors.
4. Division-free `towerWeight` (`towerWeight n 0 = 0`, `towerWeight n (x+1) = n * towerWeight n x + n`),
   proving `holubMT19_theorem1`, `holubMT19_theorem1_closed_form`, and
   `holubMT19_arb_height_imp_inf_tower` (preserving fixed 1-letter child weights `1` under refinement).
-/

namespace PNP.HolubMT19

open PNP.RS59FiniteAutomataCore
open PNP.Ang87DFAMyhillNerodeCore

/-! ## Section 1: Alternating Towers, Partial DFAs, and Anchor Bridges -/

/-- A finite sequence `ws` of words is an alternating tower with respect to relation `rel`
between languages `K` and `L` iff its first word (if nonempty) lies in `K ∪ L` and every
adjacent pair `(ws[i], ws[i+1])` satisfies `rel` while alternating between `K` and `L`. -/
def IsTowerWith {α : Type*} (rel : List α → List α → Prop)
    (K L : List α → Prop) (ws : List (List α)) : Prop :=
  (∀ h : ws ≠ [], K (ws.head h) ∨ L (ws.head h)) ∧
  ∀ (i : ℕ) (hi : i + 1 < ws.length),
    rel ws[i] ws[i + 1] ∧ (K ws[i] → L ws[i + 1]) ∧ (L ws[i] → K ws[i + 1])

/-- An infinite sequence `w : ℕ → List α` is an infinite alternating tower with respect to
`rel` between `K` and `L`. -/
def HasInfTowerWith {α : Type*} (rel : List α → List α → Prop)
    (K L : List α → Prop) : Prop :=
  ∃ w : ℕ → List α, (K (w 0) ∨ L (w 0)) ∧
    ∀ i : ℕ, rel (w i) (w (i + 1)) ∧ (K (w i) → L (w (i + 1))) ∧ (L (w i) → K (w (i + 1)))

/-- Finite alternating tower of subsequences (`List.Sublist`). -/
abbrev IsSubseqTower {α : Type*} (K L : List α → Prop) (ws : List (List α)) : Prop :=
  IsTowerWith List.Sublist K L ws

/-- Finite alternating tower of prefixes (`List.IsPrefix`). -/
abbrev IsPrefixTower {α : Type*} (K L : List α → Prop) (ws : List (List α)) : Prop :=
  IsTowerWith List.IsPrefix K L ws

/-- Existence of an infinite alternating tower of subsequences. -/
abbrev HasInfSubseqTower {α : Type*} (K L : List α → Prop) : Prop :=
  HasInfTowerWith List.Sublist K L

/-- Existence of an infinite alternating tower of prefixes. -/
abbrev HasInfPrefixTower {α : Type*} (K L : List α → Prop) : Prop :=
  HasInfTowerWith List.IsPrefix K L

/-- Every prefix tower is also a subsequence tower. -/
theorem isPrefixTower_to_subseqTower {α : Type*} {K L : List α → Prop} {ws : List (List α)}
    (h : IsPrefixTower K L ws) : IsSubseqTower K L ws :=
  ⟨h.1, fun i hi => let ⟨hp, hkl, hlk⟩ := h.2 i hi; ⟨hp.sublist, hkl, hlk⟩⟩

/-- An infinite prefix tower induces an infinite subsequence tower. -/
theorem hasInfPrefixTower_to_subseqTower {α : Type*} {K L : List α → Prop}
    (h : HasInfPrefixTower K L) : HasInfSubseqTower K L :=
  let ⟨w, h0, hw⟩ := h; ⟨w, h0, fun i => let ⟨hp, hkl, hlk⟩ := hw i; ⟨hp.sublist, hkl, hlk⟩⟩

/-- Absence of an infinite tower under a reflexive relation implies `K` and `L` are disjoint. -/
theorem disjoint_of_not_hasInfTower {α : Type*} {rel : List α → List α → Prop}
    (hrefl : ∀ w, rel w w) {K L : List α → Prop} (hno : ¬ HasInfTowerWith rel K L) :
    ∀ w : List α, ¬ (K w ∧ L w) := fun w ⟨hk, hl⟩ =>
  hno ⟨fun _ => w, Or.inl hk, fun _ => ⟨hrefl w, fun _ => hl, fun _ => hk⟩⟩

/-- Absence of an infinite subsequence tower implies `K` and `L` are disjoint. -/
theorem disjoint_of_not_hasInfSubseqTower {α : Type*} {K L : List α → Prop}
    (hno : ¬ HasInfSubseqTower K L) : ∀ w : List α, ¬ (K w ∧ L w) :=
  disjoint_of_not_hasInfTower List.Sublist.refl hno

/-- Absence of an infinite prefix tower implies `K` and `L` are disjoint. -/
theorem disjoint_of_not_hasInfPrefixTower {α : Type*} {K L : List α → Prop}
    (hno : ¬ HasInfPrefixTower K L) : ∀ w : List α, ¬ (K w ∧ L w) :=
  disjoint_of_not_hasInfTower List.prefix_refl hno

/-- Every element of a valid tower belongs to `K ∪ L`. -/
theorem isTowerWith_mem_union {α : Type*} {rel : List α → List α → Prop}
    {K L : List α → Prop} {ws : List (List α)} (h : IsTowerWith rel K L ws) :
    ∀ (i : ℕ) (hi : i < ws.length), K ws[i] ∨ L ws[i] := by
  intro i hi; induction i with
  | zero => simpa [List.head_eq_getElem_zero] using h.1 (List.ne_nil_of_length_pos hi)
  | succ i ih =>
      rcases (h.2 i hi).2 with ⟨hkl, hlk⟩
      exact (ih (Nat.lt_of_succ_lt hi)).elim (Or.inr ∘ hkl) (Or.inl ∘ hlk)

/-- Every element of an infinite tower belongs to `K ∪ L`. -/
theorem hasInfTowerWith_mem_union {α : Type*} {rel : List α → List α → Prop}
    {K L : List α → Prop} {w : ℕ → List α} (h0 : K (w 0) ∨ L (w 0))
    (hstep : ∀ i : ℕ,
      rel (w i) (w (i + 1)) ∧ (K (w i) → L (w (i + 1))) ∧ (L (w i) → K (w (i + 1)))) :
    ∀ i : ℕ, K (w i) ∨ L (w i) := by
  intro i; induction i with
  | zero => exact h0
  | succ i ih => rcases (hstep i).2 with ⟨hkl, hlk⟩; exact ih.elim (Or.inr ∘ hkl) (Or.inl ∘ hlk)

/-- Swapping `K` and `L` preserves `IsTowerWith`. -/
theorem isTowerWith_symm {α : Type*} {rel : List α → List α → Prop}
    {K L : List α → Prop} {ws : List (List α)} (h : IsTowerWith rel K L ws) :
    IsTowerWith rel L K ws :=
  ⟨fun hne => (h.1 hne).symm, fun i hi => let ⟨hr, hkl, hlk⟩ := h.2 i hi; ⟨hr, hlk, hkl⟩⟩

/-- Swapping `K` and `L` preserves `HasInfTowerWith`. -/
theorem hasInfTowerWith_symm {α : Type*} {rel : List α → List α → Prop}
    {K L : List α → Prop} (h : HasInfTowerWith rel K L) : HasInfTowerWith rel L K :=
  let ⟨w, h0, hs⟩ := h; ⟨w, h0.symm, fun i => let ⟨hr, hkl, hlk⟩ := hs i; ⟨hr, hlk, hkl⟩⟩

/-- Taking a prefix slice `ws.take k` preserves `IsTowerWith`. -/
theorem isTowerWith_take {α : Type*} {rel : List α → List α → Prop}
    {K L : List α → Prop} {ws : List (List α)} (k : ℕ)
    (h : IsTowerWith rel K L ws) : IsTowerWith rel K L (ws.take k) := by
  refine ⟨fun hne => ?_, fun i hi => ?_⟩
  · have hne_ws : ws ≠ [] := fun he => by subst he; simp at hne
    rw [List.head_eq_getElem_zero, List.getElem_take, ← List.head_eq_getElem_zero hne_ws]; exact h.1 hne_ws
  · simpa [List.getElem_take] using h.2 i (lt_of_lt_of_le hi (List.length_take_le' k ws))

/-- Dropping `k` elements from the front preserves `IsTowerWith`. -/
theorem isTowerWith_drop {α : Type*} {rel : List α → List α → Prop}
    {K L : List α → Prop} {ws : List (List α)} (k : ℕ)
    (h : IsTowerWith rel K L ws) : IsTowerWith rel K L (ws.drop k) := by
  refine ⟨fun hne => ?_, fun i hi => ?_⟩
  · have hk : k < ws.length := by have := List.length_pos_of_ne_nil hne; rw [List.length_drop] at this; omega
    simpa [List.head_eq_getElem_zero, List.getElem_drop] using isTowerWith_mem_union h k hk
  · have hiw : k + i + 1 < ws.length := by rw [List.length_drop] at hi; omega
    simpa [List.getElem_drop, Nat.add_assoc] using h.2 (k + i) hiw

/-- Extracts an infinite alternating tower along strictly increasing indices `idx` when `K` and
`L` are disjoint and parity alternates `K` at even indices and `L` at odd indices. -/
theorem hasInfTowerWith_of_alt {α : Type*} {rel : List α → List α → Prop}
    (htrans : ∀ {a b c}, rel a b → rel b c → rel a c)
    {K L : List α → Prop} (hdisj : ∀ u, ¬ (K u ∧ L u)) {w : ℕ → List α} (hstep : ∀ i : ℕ, rel (w i) (w (i + 1)))
    {idx : ℕ → ℕ} (hidx : ∀ k, idx k < idx (k + 1))
    (hmem : ∀ k, (k % 2 = 0 → K (w (idx k))) ∧ (k % 2 = 1 → L (w (idx k)))) :
    HasInfTowerWith rel K L := by
  have hrel_le : ∀ {a b : ℕ}, a < b → rel (w a) (w b) := by
    intro a b hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => simpa using hstep a
    | succ d ih => exact htrans (ih (by omega)) (by simpa [Nat.add_assoc, Nat.add_comm] using hstep (a + d + 1))
  refine ⟨fun k => w (idx k), Or.inl ((hmem 0).1 rfl), fun k => ⟨hrel_le (hidx k), ?_, ?_⟩⟩
  · intro hk; rcases Nat.mod_two_eq_zero_or_one k with _ | ho
    · exact (hmem (k + 1)).2 (by omega)
    · exact False.elim (hdisj _ ⟨hk, (hmem k).2 ho⟩)
  · intro hl; rcases Nat.mod_two_eq_zero_or_one k with he | _
    · exact False.elim (hdisj _ ⟨(hmem k).1 he, hl⟩)
    · exact (hmem (k + 1)).1 (by omega)

/-- Transporting a finite tower along a map `f` when target languages `KB, LB` are disjoint. -/
theorem isTowerWith_map_of_disj {α β : Type*}
    {relA : List α → List α → Prop} {relB : List β → List β → Prop}
    {KA LA : List α → Prop} {KB LB : List β → Prop} (f : List α → List β)
    (hrel : ∀ {u v}, relA u v → relB (f u) (f v)) (hK : ∀ {u}, KA u → KB (f u)) (hL : ∀ {u}, LA u → LB (f u))
    (hdisjB : ∀ v, ¬ (KB v ∧ LB v)) {ws : List (List α)} (ht : IsTowerWith relA KA LA ws) :
    IsTowerWith relB KB LB (ws.map f) := by
  refine ⟨fun hne => ?_, fun i hi => ?_⟩
  · have hne0 : ws ≠ [] := fun h => by subst h; simp at hne
    rw [show (ws.map f).head hne = f (ws.head hne0) by simp [List.head_eq_getElem_zero]]
    exact (ht.1 hne0).elim (Or.inl ∘ hK) (Or.inr ∘ hL)
  · have hi0 : i + 1 < ws.length := by simpa using hi
    have hmem_i := isTowerWith_mem_union ht i (Nat.lt_of_succ_lt hi0)
    rcases ht.2 i hi0 with ⟨hr, hkl, hlk⟩; simp only [List.getElem_map]
    refine ⟨hrel hr, fun hKB => ?_, fun hLB => ?_⟩
    · exact hmem_i.elim (fun hKA => hL (hkl hKA)) (fun hLA => False.elim (hdisjB _ ⟨hKB, hL hLA⟩))
    · exact hmem_i.elim (fun hKA => False.elim (hdisjB _ ⟨hK hKA, hLB⟩)) (fun hLA => hK (hlk hLA))

/-- Transporting an infinite tower along `f` when target languages `KB, LB` are disjoint. -/
theorem hasInfTowerWith_map_of_disj {α β : Type*}
    {relA : List α → List α → Prop} {relB : List β → List β → Prop}
    {KA LA : List α → Prop} {KB LB : List β → Prop} (f : List α → List β)
    (hrel : ∀ {u v}, relA u v → relB (f u) (f v)) (hK : ∀ {u}, KA u → KB (f u)) (hL : ∀ {u}, LA u → LB (f u))
    (hdisjB : ∀ v, ¬ (KB v ∧ LB v)) (ht : HasInfTowerWith relA KA LA) : HasInfTowerWith relB KB LB := by
  obtain ⟨w, h0, hs⟩ := ht
  refine ⟨fun i => f (w i), h0.elim (Or.inl ∘ hK) (Or.inr ∘ hL), fun i => ?_⟩
  have hmem_i := hasInfTowerWith_mem_union h0 hs i; rcases hs i with ⟨hr, hkl, hlk⟩
  refine ⟨hrel hr, fun hKB => ?_, fun hLB => ?_⟩
  · exact hmem_i.elim (fun hKA => hL (hkl hKA)) (fun hLA => False.elim (hdisjB _ ⟨hKB, hL hLA⟩))
  · exact hmem_i.elim (fun hKA => False.elim (hdisjB _ ⟨hK hKA, hLB⟩)) (fun hLA => hK (hlk hLA))

/-- Contrapositive transport of no-infinite-tower along a map `f`. -/
theorem not_hasInfTowerWith_of_map {α β : Type*}
    {relA : List α → List α → Prop} {relB : List β → List β → Prop} (hreflB : ∀ v, relB v v)
    {KA LA : List α → Prop} {KB LB : List β → Prop} (f : List α → List β)
    (hrel : ∀ {u v}, relA u v → relB (f u) (f v)) (hK : ∀ {u}, KA u → KB (f u)) (hL : ∀ {u}, LA u → LB (f u))
    (hnoB : ¬ HasInfTowerWith relB KB LB) : ¬ HasInfTowerWith relA KA LA :=
  fun ht => hnoB (hasInfTowerWith_map_of_disj f hrel hK hL (disjoint_of_not_hasInfTower hreflB hnoB) ht)

/-- Building an `IsTowerWith` from an explicit parity-alternating list over disjoint languages. -/
theorem isTowerWith_of_parity {α : Type*} {rel : List α → List α → Prop}
    {K L : List α → Prop} (hdisj : ∀ u, ¬ (K u ∧ L u)) {ws : List (List α)}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < ws.length), rel ws[i] ws[i + 1])
    (hpar : ∀ (i : ℕ) (hi : i < ws.length), (i % 2 = 0 → K ws[i]) ∧ (i % 2 = 1 → L ws[i])) :
    IsTowerWith rel K L ws := by
  refine ⟨fun hne => ?_, fun i hi => ⟨hstep i hi, fun hK => ?_, fun hL => ?_⟩⟩
  · rw [List.head_eq_getElem_zero]; exact Or.inl ((hpar 0 (List.length_pos_of_ne_nil hne)).1 rfl)
  · rcases Nat.mod_two_eq_zero_or_one i with _ | ho
    · exact (hpar (i + 1) hi).2 (by omega)
    · exact False.elim (hdisj _ ⟨hK, (hpar i (Nat.lt_of_succ_lt hi)).2 ho⟩)
  · rcases Nat.mod_two_eq_zero_or_one i with he | _
    · exact False.elim (hdisj _ ⟨(hpar i (Nat.lt_of_succ_lt hi)).1 he, hL⟩)
    · exact (hpar (i + 1) hi).1 (by omega)

/-- Partial (trim / incomplete) deterministic finite automaton omitting dead sink states. -/
structure PartialDFA (Q α : Type) where
  -- Initial state.
  start : Q
  -- Partial deterministic transition function (`none` denotes an undefined transition).
  step : Q → α → Option Q
  -- Accepting-state predicate.
  accept : Q → Bool

namespace PartialDFA

variable {Q α : Type}

/-- Runs a `PartialDFA` from an optional state along `w`. -/
def evalFrom? (A : PartialDFA Q α) : Option Q → List α → Option Q
  | none, _ => none
  | some q, [] => some q
  | some q, a :: w => A.evalFrom? (A.step q a) w

/-- Runs `A` from `some A.start` on `w`. -/
def eval? (A : PartialDFA Q α) (w : List α) : Option Q :=
  A.evalFrom? (some A.start) w

/-- Propositional acceptance predicate for a `PartialDFA`. -/
def accepts (A : PartialDFA Q α) (w : List α) : Prop :=
  ∃ q, A.eval? w = some q ∧ A.accept q = true

/-- Boolean acceptance predicate for a `PartialDFA`. -/
def acceptsBool (A : PartialDFA Q α) (w : List α) : Bool :=
  match A.eval? w with
  | some q => A.accept q
  | none => false

/-- `A.accepts w` holds iff `A.acceptsBool w = true`. -/
theorem accepts_iff_acceptsBool (A : PartialDFA Q α) (w : List α) :
    A.accepts w ↔ A.acceptsBool w = true := by
  unfold accepts acceptsBool
  cases A.eval? w <;> simp

instance decidableAccepts (A : PartialDFA Q α) : DecidablePred A.accepts :=
  fun w => decidable_of_iff (A.acceptsBool w = true) (A.accepts_iff_acceptsBool w).symm

/-- `evalFrom?` from `none` always returns `none`. -/
@[simp] theorem evalFrom?_none (A : PartialDFA Q α) (w : List α) : A.evalFrom? none w = none := by cases w <;> rfl
/-- `evalFrom?` on empty word returns the starting optional state. -/
@[simp] theorem evalFrom?_nil (A : PartialDFA Q α) (o : Option Q) : A.evalFrom? o [] = o := by cases o <;> rfl
/-- `evalFrom?` on `a :: w` steps once from `some q`. -/
@[simp] theorem evalFrom?_cons (A : PartialDFA Q α) (q : Q) (a : α) (w : List α) :
    A.evalFrom? (some q) (a :: w) = A.evalFrom? (A.step q a) w := rfl
/-- `evalFrom?` distributes over concatenation `u ++ v`. -/
@[simp] theorem evalFrom?_append (A : PartialDFA Q α) (o : Option Q) (u v : List α) :
    A.evalFrom? o (u ++ v) = A.evalFrom? (A.evalFrom? o u) v := by
  induction u generalizing o with
  | nil => simp
  | cons a u ih => cases o with | none => simp | some q => exact ih (A.step q a)
/-- `eval?` distributes over concatenation `u ++ v`. -/
@[simp] theorem eval?_append (A : PartialDFA Q α) (u v : List α) :
    A.eval? (u ++ v) = A.evalFrom? (A.eval? u) v := A.evalFrom?_append (some A.start) u v

/-- Any `PartialDFA` embeds into a total `RS59DFA (Option Q) α` by adding one sink `none`. -/
def toTotalRS59DFA (A : PartialDFA Q α) : RS59DFA (Option Q) α where
  start := some A.start
  step := fun o a => match o with | none => none | some q => A.step q a
  accept := fun o => match o with | none => false | some q => A.accept q

/-- `toTotalRS59DFA` matches `A.evalFrom?` identically. -/
theorem toTotalRS59DFA_evalFrom (A : PartialDFA Q α) (o : Option Q) (w : List α) :
    A.toTotalRS59DFA.evalFrom o w = A.evalFrom? o w := by
  induction w generalizing o with
  | nil => simp
  | cons a w ih =>
      cases o with
      | none =>
          have hst : A.toTotalRS59DFA.step none a = none := rfl
          rw [RS59DFA.evalFrom_cons, hst, ih none, evalFrom?_none, evalFrom?_none]
      | some q => exact ih (A.step q a)

/-- `toTotalRS59DFA` recognizes the exact same language as `A`. -/
theorem toTotalRS59DFA_accepts (A : PartialDFA Q α) (w : List α) :
    A.toTotalRS59DFA.accepts w ↔ A.accepts w := by
  unfold RS59DFA.accepts RS59DFA.eval accepts eval?
  have hev : A.toTotalRS59DFA.evalFrom (some A.start) w = A.evalFrom? (some A.start) w :=
    toTotalRS59DFA_evalFrom A (some A.start) w
  change A.toTotalRS59DFA.accept (A.toTotalRS59DFA.evalFrom (some A.start) w) = true ↔ _
  rw [hev]
  cases A.evalFrom? (some A.start) w with
  | none => exact by change false = true ↔ _; simp
  | some q => exact by change A.accept q = true ↔ _; simp

/-- Totalizing a finite `PartialDFA` increases its state count by exactly `1` (the dead sink). -/
theorem toTotalRS59DFA_card [Fintype Q] :
    Fintype.card (Option Q) = Fintype.card Q + 1 :=
  Fintype.card_option

/-- Embeds a `PartialDFA Q α` into an `RS59NFA Q α` with the exact same state set `Q`. -/
def partialDFAToNFA [DecidableEq Q] (A : PartialDFA Q α) : RS59NFA Q α where
  start := fun q => decide (q = A.start)
  step := fun q a q' => decide (A.step q a = some q')
  accept := A.accept

/-- Reachability in `partialDFAToNFA A` coincides with `A.evalFrom?`. -/
theorem partialDFAToNFA_reaches [DecidableEq Q] (A : PartialDFA Q α)
    (q : Q) (w : List α) (q' : Q) :
    A.partialDFAToNFA.reaches q w q' ↔ A.evalFrom? (some q) w = some q' := by
  induction w generalizing q with
  | nil => simp [RS59NFA.reaches_nil, eq_comm]
  | cons a w ih =>
      simp only [RS59NFA.reaches_cons, partialDFAToNFA, decide_eq_true_eq, evalFrom?_cons]
      constructor
      · rintro ⟨q₁, hst, hrec⟩; rw [hst]; exact (ih q₁).mp hrec
      · intro h
        cases hst : A.step q a with
        | none => rw [hst] at h; simp at h
        | some q₁ => rw [hst] at h; exact ⟨q₁, rfl, (ih q₁).mpr h⟩

/-- `partialDFAToNFA A` accepts the exact same language as `A` with the same state count. -/
theorem partialDFAToNFA_accepts [DecidableEq Q] (A : PartialDFA Q α) (w : List α) :
    A.partialDFAToNFA.accepts w ↔ A.accepts w := by
  unfold RS59NFA.accepts accepts eval?
  constructor
  · rintro ⟨q₀, q₁, h0, hrec, hacc⟩
    have hq0 : q₀ = A.start := by simpa [partialDFAToNFA] using h0
    subst hq0
    exact ⟨q₁, (partialDFAToNFA_reaches A A.start w q₁).mp hrec, hacc⟩
  · rintro ⟨q₁, hev, hacc⟩
    exact ⟨A.start, q₁, by simp [partialDFAToNFA],
      (partialDFAToNFA_reaches A A.start w q₁).mpr hev, hacc⟩

end PartialDFA

/-- Embeds any total `RS59DFA Q α` into a `PartialDFA Q α` with the exact same state count. -/
def rs59DFAToPartialDFA {Q α : Type} (A : RS59DFA Q α) : PartialDFA Q α where
  start := A.start
  step := fun q a => some (A.step q a)
  accept := A.accept

/-- `rs59DFAToPartialDFA A` evaluates identically to `some (A.evalFrom q w)`. -/
theorem rs59DFAToPartialDFA_evalFrom {Q α : Type} (A : RS59DFA Q α) (q : Q) (w : List α) :
    (rs59DFAToPartialDFA A).evalFrom? (some q) w = some (A.evalFrom q w) := by
  induction w generalizing q with | nil => rfl | cons a w ih => exact ih (A.step q a)
/-- `rs59DFAToPartialDFA A` recognizes the exact same language as `A`. -/
theorem rs59DFAToPartialDFA_accepts {Q α : Type} (A : RS59DFA Q α) (w : List α) :
    (rs59DFAToPartialDFA A).accepts w ↔ A.accepts w := by
  unfold PartialDFA.accepts PartialDFA.eval? RS59DFA.accepts RS59DFA.eval
  rw [rs59DFAToPartialDFA_evalFrom]; simp [rs59DFAToPartialDFA]

/-- Converts a total `RS59DFA Q α` to an `AngDFA α Q` (bridging to `Ang87DFAMyhillNerodeCore`). -/
def rs59DFAToAngDFA {Q α : Type} (A : RS59DFA Q α) : AngDFA α Q := ⟨A.start, A.step, A.accept⟩
/-- `rs59DFAToAngDFA A` evaluates identically to `A`. -/
theorem rs59DFAToAngDFA_runFrom {Q α : Type} (A : RS59DFA Q α) (q : Q) (w : List α) :
    (rs59DFAToAngDFA A).runFrom q w = A.evalFrom q w := by
  induction w generalizing q with | nil => rfl | cons a w ih => exact ih (A.step q a)
/-- `rs59DFAToAngDFA A` recognizes the exact same language as `A`. -/
theorem rs59DFAToAngDFA_accepts {Q α : Type} (A : RS59DFA Q α) (w : List α) :
    (rs59DFAToAngDFA A).lang w = true ↔ A.accepts w := by
  unfold AngDFA.lang AngDFA.eval AngDFA.run RS59DFA.accepts RS59DFA.eval
  rw [rs59DFAToAngDFA_runFrom]; rfl

/-- Converts an `AngDFA α Q` back to an `RS59DFA Q α`. -/
def angDFAToRS59DFA {Q α : Type} (M : AngDFA α Q) : RS59DFA Q α := ⟨M.start, M.step, M.accept⟩
/-- `angDFAToRS59DFA M` recognizes the exact same language as `M`. -/
theorem angDFAToRS59DFA_accepts {Q α : Type} (M : AngDFA α Q) (w : List α) :
    (angDFAToRS59DFA M).accepts w ↔ M.lang w = true := by
  have h := rs59DFAToAngDFA_accepts (angDFAToRS59DFA M) w; simpa [rs59DFAToAngDFA, angDFAToRS59DFA] using h.symm

/-! ## Section 2: Concrete NFA Walks, Depth, and the `depth = 3` Counterexample -/

/-- Explicit finite walk in an automaton over state type `Q` and alphabet `α`, avoiding
dependent-index transport casts when splitting or pumping segments. -/
structure NFAWalk (Q α : Type) where
  -- Starting state of the walk.
  start : Q
  -- Sequence of `(letter, next_state)` transitions.
  steps : List (α × Q)
  deriving DecidableEq, Repr

namespace NFAWalk

variable {Q α : Type}

/-- Input word labeling `w`. -/
def word (w : NFAWalk Q α) : List α := w.steps.map Prod.fst

/-- Final state reached at the end of `w`. -/
def finish (w : NFAWalk Q α) : Q :=
  match w.steps.getLast? with | none => w.start | some (_, q) => q

/-- Full state sequence visited along `w` (length `w.steps.length + 1`). -/
def states (w : NFAWalk Q α) : List Q := w.start :: w.steps.map Prod.snd

/-- State at vertex index `i` along `w` (clamped at `w.start` for out-of-range indices). -/
def stateAt (w : NFAWalk Q α) (i : ℕ) : Q := w.states[i]?.getD w.start

/-- Prefix subwalk of length `k` steps starting at `w.start`. -/
def take (w : NFAWalk Q α) (k : ℕ) : NFAWalk Q α := ⟨w.start, w.steps.take k⟩

/-- Suffix subwalk starting at step index `k`. -/
def drop (w : NFAWalk Q α) (k : ℕ) : NFAWalk Q α := ⟨w.stateAt k, w.steps.drop k⟩

/-- Slice subwalk from step index `i` to step index `j`. -/
def slice (w : NFAWalk Q α) (i j : ℕ) : NFAWalk Q α := (w.drop i).take (j - i)

/-- Length of `w.word` equals `w.steps.length`. -/
@[simp] theorem word_length (w : NFAWalk Q α) : w.word.length = w.steps.length := by simp [word]
/-- Length of `w.states` equals `w.steps.length + 1`. -/
@[simp] theorem states_length (w : NFAWalk Q α) : w.states.length = w.steps.length + 1 := by simp [states]
/-- `stateAt 0` is `w.start`. -/
@[simp] theorem stateAt_zero (w : NFAWalk Q α) : w.stateAt 0 = w.start := rfl
/-- `stateAt` for `k ≤ w.steps.length` equals `(w.take k).finish`. -/
theorem take_finish (w : NFAWalk Q α) {k : ℕ} (hk : k ≤ w.steps.length) : (w.take k).finish = w.stateAt k := by
  cases k with
  | zero => simp [take, finish, stateAt, states]
  | succ m =>
      have hm : m < w.steps.length := hk
      have hlast : (w.steps.take (m + 1)).getLast? = some (w.steps[m]) := by
        rw [List.getLast?_eq_getElem?, List.length_take_of_le hk]; simp
      simp only [take, finish, hlast]; simp [stateAt, states, hm]

/-- `stateAt w w.steps.length` equals `w.finish`. -/
@[simp] theorem stateAt_length (w : NFAWalk Q α) : w.stateAt w.steps.length = w.finish := by
  have h := w.take_finish (le_refl w.steps.length); simpa [take] using h.symm

/-- `finish` of `w.drop k` equals `w.finish` whenever `k ≤ w.steps.length`. -/
theorem drop_finish (w : NFAWalk Q α) {k : ℕ} (hk : k ≤ w.steps.length) :
    (w.drop k).finish = w.finish := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [drop, finish]
  · have hne : w.steps.drop k ≠ [] := by
      intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
    have hne0 : w.steps ≠ [] := fun h => by rw [h] at hlt; simp at hlt
    have hlast1 : (w.steps.drop k).getLast? =
        some ((w.steps.drop k)[(w.steps.drop k).length - 1]'(by
          have := List.length_pos_of_ne_nil hne; omega)) := by
      rw [List.getLast?_eq_getElem?]; simp
    have hlast2 : w.steps.getLast? =
        some (w.steps[w.steps.length - 1]'(by
          have := List.length_pos_of_ne_nil hne0; omega)) := by
      rw [List.getLast?_eq_getElem?]; simp
    simp only [drop, finish, hlast1, hlast2, List.getElem_drop, List.length_drop]
    have heq : k + (w.steps.length - k - 1) = w.steps.length - 1 := by omega
    simp [heq]

/-- Word of `w.take k` is `w.word.take k`. -/
@[simp] theorem take_word (w : NFAWalk Q α) (k : ℕ) : (w.take k).word = w.word.take k := by
  simp [take, word, List.map_take]

/-- Word of `w.drop k` is `w.word.drop k`. -/
@[simp] theorem drop_word (w : NFAWalk Q α) (k : ℕ) : (w.drop k).word = w.word.drop k := by
  simp [drop, word, List.map_drop]

/-- Concatenates two walks whose endpoints align. -/
def append (w₁ w₂ : NFAWalk Q α) : NFAWalk Q α := ⟨w₁.start, w₁.steps ++ w₂.steps⟩

/-- Word of `append w₁ w₂` is `w₁.word ++ w₂.word`. -/
@[simp] theorem append_word (w₁ w₂ : NFAWalk Q α) :
    (w₁.append w₂).word = w₁.word ++ w₂.word := by simp [append, word]

/-- Finish of `append w₁ w₂` when `w₂.steps ≠ []` is `w₂.finish`. -/
theorem append_finish_of_ne {w₁ w₂ : NFAWalk Q α} (h : w₂.steps ≠ []) :
    (w₁.append w₂).finish = w₂.finish := by
  simp only [append, finish]; rw [List.getLast?_append_of_ne_nil _ h]
  cases hlast : w₂.steps.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) h
  | some _ => rfl

/-- Finish of `append w₁ w₂` when `w₁.finish = w₂.start`. -/
theorem append_finish {w₁ w₂ : NFAWalk Q α} (h : w₁.finish = w₂.start) :
    (w₁.append w₂).finish = w₂.finish := by
  cases hs : w₂.steps with
  | nil => simp [append, finish, hs] at h ⊢; exact h
  | cons x xs => exact append_finish_of_ne (by rw [hs]; simp)

private theorem stateAt_succ (w : NFAWalk Q α) {i : ℕ} (hi : i < w.steps.length) :
    w.stateAt (i + 1) = w.steps[i].2 := by simp [stateAt, states, hi]

/-- `stateAt` inside `w.drop k` shifts indices by `k`. -/
theorem drop_stateAt (w : NFAWalk Q α) {k i : ℕ} (hki : k + i ≤ w.steps.length) :
    (w.drop k).stateAt i = w.stateAt (k + i) := by
  cases i with
  | zero => simp [drop, stateAt, states]
  | succ m =>
      rw [(w.drop k).stateAt_succ (by simp [drop, List.length_drop]; omega),
        ← Nat.add_assoc, w.stateAt_succ (by omega)]
      simp [drop, List.getElem_drop]

/-- `stateAt` inside `w.take m` matches `w.stateAt` for `i ≤ m ≤ w.steps.length`. -/
theorem take_stateAt (w : NFAWalk Q α) {i m : ℕ} (him : i ≤ m) (hm : m ≤ w.steps.length) :
    (w.take m).stateAt i = w.stateAt i := by
  cases i with
  | zero => simp [take, stateAt, states]
  | succ r =>
      rw [(w.take m).stateAt_succ (by simp [take, List.length_take_of_le hm]; omega),
        w.stateAt_succ (by omega)]
      simp [take, List.getElem_take]

/-- `stateAt` inside `w.slice a b` shifts indices by `a` for `a + i ≤ b ≤ w.steps.length`. -/
theorem slice_stateAt (w : NFAWalk Q α) {a b i : ℕ} (hai : a + i ≤ b) (hb : b ≤ w.steps.length) :
    (w.slice a b).stateAt i = w.stateAt (a + i) := by
  unfold slice
  rw [(w.drop a).take_stateAt (by omega) (by simp [drop, List.length_drop]; omega),
    w.drop_stateAt (by omega)]

/-- `slice w i j` word as a sublist of `slice w a b` when `a ≤ i ≤ j ≤ b`. -/
theorem slice_word_sublist (w : NFAWalk Q α) {a i j b : ℕ} (hai : a ≤ i) (hjb : j ≤ b) :
    (w.slice i j).word <+ (w.slice a b).word := by
  have hcut : ∀ (xs : List α) (m k : ℕ), m ≤ k →
      xs.take k = xs.take m ++ (xs.drop m).take (k - m) := fun xs m k hm => by
    calc xs.take k = (xs.take k).take m ++ (xs.take k).drop m := (List.take_append_drop _ _).symm
      _ = xs.take m ++ (xs.drop m).take (k - m) := by
          rw [List.take_take, Nat.min_eq_left hm, List.drop_take]
  rcases le_or_gt i j with hij | hij
  · simp only [slice, drop, take, word, List.map_take, List.map_drop]
    have h1 := hcut ((w.steps.map Prod.fst).drop a) (i - a) (b - a) (by omega)
    have h2 := hcut ((w.steps.map Prod.fst).drop i) (j - i) (b - i) (by omega)
    have hd1 : ((w.steps.map Prod.fst).drop a).drop (i - a) = (w.steps.map Prod.fst).drop i := by
      rw [List.drop_drop]; congr 1; omega
    have hd2 : ((w.steps.map Prod.fst).drop i).drop (j - i) = (w.steps.map Prod.fst).drop j := by
      rw [List.drop_drop]; congr 1; omega
    rw [hd1, (by omega : (b - a) - (i - a) = b - i)] at h1
    rw [hd2, (by omega : (b - i) - (j - i) = b - j)] at h2
    rw [h1, h2]; exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
  · simp [slice, take, word, (by omega : j - i = 0)]

/-- Splitting `slice w a c` at `b` (`a ≤ b ≤ c`) partitions its word. -/
theorem slice_word_split (w : NFAWalk Q α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (w.slice a c).word = (w.slice a b).word ++ (w.slice b c).word := by
  simp only [slice, drop, take, word, List.map_take, List.map_drop]
  calc (w.word.drop a).take (c - a)
      = ((w.word.drop a).take (c - a)).take (b - a) ++
          ((w.word.drop a).take (c - a)).drop (b - a) := (List.take_append_drop _ _).symm
    _ = (w.word.drop a).take (b - a) ++ (w.word.drop b).take (c - b) := by
        rw [List.take_take, Nat.min_eq_left (by omega : b - a ≤ c - a), List.drop_take,
          List.drop_drop, (by omega : (c - a) - (b - a) = c - b)]
        congr 2; congr 1; omega

/-- Nested slice reduction: `(w.slice a b).slice i j = w.slice (a + i) (a + j)` when
`a + j ≤ b ≤ w.steps.length`. -/
theorem slice_slice (w : NFAWalk Q α) {a b i j : ℕ} (hij : i ≤ j)
    (hjb : a + j ≤ b) (hb : b ≤ w.steps.length) :
    (w.slice a b).slice i j = w.slice (a + i) (a + j) := by
  have hst : (w.slice a b).stateAt i = w.stateAt (a + i) := w.slice_stateAt (by omega) hb
  unfold slice drop take; simp only [List.take_take, List.drop_take, List.drop_drop]
  have hs0 : (⟨w.stateAt a, (w.steps.drop a).take (b - a)⟩ : NFAWalk Q α).stateAt i =
      w.stateAt (a + i) := by simpa [slice, drop, take] using hst
  rw [hs0, (by omega : min (j - i) (b - a - i) = j - i), (by omega : a + j - (a + i) = j - i)]

/-- Validity of transition list `steps` from `q` in an `RS59NFA`. -/
def stepsValid (N : RS59NFA Q α) : Q → List (α × Q) → Prop
  | _, [] => True
  | q, (a, q') :: rest => N.step q a q' = true ∧ stepsValid N q' rest

/-- A walk is valid in `N` iff every transition step is enabled in `N`. -/
def IsValid (N : RS59NFA Q α) (w : NFAWalk Q α) : Prop := stepsValid N w.start w.steps

/-- Final state of `steps` starting from `q`. -/
def stepsFinish (q : Q) (steps : List (α × Q)) : Q :=
  match steps.getLast? with | none => q | some (_, q') => q'

/-- `stepsValid` decomposes across list concatenation. -/
theorem stepsValid_append (N : RS59NFA Q α) (q : Q) (s₁ s₂ : List (α × Q)) :
    stepsValid N q (s₁ ++ s₂) ↔ stepsValid N q s₁ ∧ stepsValid N (stepsFinish q s₁) s₂ := by
  induction s₁ generalizing q with
  | nil => simp [stepsValid, stepsFinish]
  | cons x s₁ ih =>
      rcases x with ⟨a, q₁⟩; simp only [List.cons_append, stepsValid]
      have hfin : stepsFinish q ((a, q₁) :: s₁) = stepsFinish q₁ s₁ := by
        cases s₁ with | nil => simp [stepsFinish] | cons _ _ => simp [stepsFinish, List.getLast?_cons]
      rw [hfin, ih q₁]; tauto

/-- Validity of `append w₁ w₂` when `w₁.finish = w₂.start`. -/
theorem isValid_append {N : RS59NFA Q α} {w₁ w₂ : NFAWalk Q α}
    (h1 : w₁.IsValid N) (h2 : w₂.IsValid N) (heq : w₁.finish = w₂.start) :
    (w₁.append w₂).IsValid N := by
  unfold IsValid append; rw [stepsValid_append]
  exact ⟨h1, by change stepsValid N w₁.finish w₂.steps; rw [heq]; exact h2⟩

/-- Taking a prefix preserves `IsValid`. -/
theorem isValid_take {N : RS59NFA Q α} {w : NFAWalk Q α} (k : ℕ) (h : w.IsValid N) : (w.take k).IsValid N := by
  have hv : stepsValid N w.start (w.steps.take k ++ w.steps.drop k) := by rw [List.take_append_drop]; exact h
  exact ((stepsValid_append N w.start _ _).mp hv).1

/-- Dropping a prefix `k ≤ w.steps.length` preserves `IsValid`. -/
theorem isValid_drop {N : RS59NFA Q α} {w : NFAWalk Q α} {k : ℕ} (hk : k ≤ w.steps.length)
    (h : w.IsValid N) : (w.drop k).IsValid N := by
  have hv : stepsValid N w.start (w.steps.take k ++ w.steps.drop k) := by rw [List.take_append_drop]; exact h
  have hv2 := ((stepsValid_append N w.start _ _).mp hv).2
  have hfin : stepsFinish w.start (w.steps.take k) = w.stateAt k := w.take_finish hk
  rwa [hfin] at hv2

/-- Slicing `i ≤ j ≤ w.steps.length` preserves `IsValid`. -/
theorem isValid_slice {N : RS59NFA Q α} {w : NFAWalk Q α} {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ w.steps.length) (h : w.IsValid N) : (w.slice i j).IsValid N :=
  isValid_take (j - i) (isValid_drop (le_trans hij hj) h)

private theorem finish_cons (q q₁ : Q) (a : α) (steps : List (α × Q)) :
    (⟨q, (a, q₁) :: steps⟩ : NFAWalk Q α).finish = (⟨q₁, steps⟩ : NFAWalk Q α).finish := by
  cases steps with | nil => rfl | cons y ys => simp [finish, List.getLast?_cons]

/-- Equivalence between `N.reaches` and existence of a valid `NFAWalk`. -/
theorem reaches_iff_exists_walk (N : RS59NFA Q α) (q : Q) (v : List α) (q' : Q) :
    N.reaches q v q' ↔ ∃ w : NFAWalk Q α, w.IsValid N ∧ w.start = q ∧ w.word = v ∧ w.finish = q' := by
  constructor
  · intro h; induction v generalizing q with
    | nil => subst h; exact ⟨⟨q, []⟩, trivial, rfl, rfl, rfl⟩
    | cons a v ih =>
        rcases h with ⟨q₁, hst, hrec⟩; obtain ⟨w, hw_val, hw_s, hw_w, hw_f⟩ := ih q₁ hrec
        subst hw_s; simp only [word] at hw_w
        refine ⟨⟨q, (a, w.start) :: w.steps⟩, ⟨hst, hw_val⟩, rfl, by simp [word, hw_w], ?_⟩
        rw [finish_cons]; cases w; exact hw_f
  · rintro ⟨w, hw_val, rfl, rfl, rfl⟩; rcases w with ⟨qs, steps⟩
    induction steps generalizing qs with
    | nil => simp [word, finish]
    | cons x rest ih =>
        rcases x with ⟨a, q₁⟩; simp only [word, List.map_cons, RS59NFA.reaches_cons]
        rw [finish_cons qs q₁ a rest]; exact ⟨q₁, hw_val.1, ih q₁ hw_val.2⟩

/-- Simple walk: no state appears twice in `w.states`. -/
def IsSimple (w : NFAWalk Q α) : Prop := w.states.Nodup

/-- Accepting walk in an `RS59NFA`: starts in an initial state, valid, and finishes in an
accepting state. -/
def IsAccepting (N : RS59NFA Q α) (w : NFAWalk Q α) : Prop :=
  N.start w.start = true ∧ w.IsValid N ∧ N.accept w.finish = true

/-- `N` accepts `v` iff there exists an accepting walk in `N` with word `v`. -/
theorem accepts_iff_exists_walk (N : RS59NFA Q α) (v : List α) :
    N.accepts v ↔ ∃ w : NFAWalk Q α, w.IsAccepting N ∧ w.word = v := by
  unfold RS59NFA.accepts IsAccepting
  constructor
  · rintro ⟨q₀, q₁, h0, hrec, hacc⟩
    obtain ⟨w, hval, rfl, hw, rfl⟩ := (reaches_iff_exists_walk N q₀ v q₁).mp hrec
    exact ⟨w, ⟨h0, hval, hacc⟩, hw⟩
  · rintro ⟨w, ⟨h0, hval, hacc⟩, rfl⟩
    exact ⟨w.start, w.finish, h0, (reaches_iff_exists_walk N w.start w.word w.finish).mpr
      ⟨w, hval, rfl, rfl, rfl⟩, hacc⟩

instance decidableStepsValid (N : RS59NFA Q α) (q : Q) (steps : List (α × Q)) :
    Decidable (stepsValid N q steps) := by
  induction steps generalizing q with
  | nil => unfold stepsValid; infer_instance
  | cons x rest ih =>
      rcases x with ⟨a, q'⟩; unfold stepsValid
      exact inferInstanceAs (Decidable (N.step q a q' = true ∧ stepsValid N q' rest))

instance decidableIsValid (N : RS59NFA Q α) (w : NFAWalk Q α) : Decidable (w.IsValid N) :=
  decidableStepsValid N w.start w.steps

instance decidableIsSimple [DecidableEq Q] (w : NFAWalk Q α) : Decidable w.IsSimple :=
  inferInstanceAs (Decidable w.states.Nodup)

instance decidableIsAccepting (N : RS59NFA Q α) (w : NFAWalk Q α) : Decidable (w.IsAccepting N) :=
  inferInstanceAs (Decidable (N.start w.start = true ∧ w.IsValid N ∧ N.accept w.finish = true))

end NFAWalk

/-- Finset of alphabet symbols appearing in `w`. -/
def wordAlph {α : Type} [DecidableEq α] (w : List α) : Finset α := w.toFinset

/-- `a ∈ wordAlph w` iff `a ∈ w`. -/
@[simp] theorem mem_wordAlph {α : Type} [DecidableEq α] {a : α} {w : List α} :
    a ∈ wordAlph w ↔ a ∈ w := List.mem_toFinset

/-- Sublists have subset alphabets. -/
theorem wordAlph_subset_of_sublist {α : Type} [DecidableEq α] {u v : List α}
    (h : u <+ v) : wordAlph u ⊆ wordAlph v := fun _ ha => mem_wordAlph.mpr (h.mem (mem_wordAlph.mp ha))

/-- Sublists have at most equal alphabet cardinality. -/
theorem wordAlph_card_le_of_sublist {α : Type} [DecidableEq α] {u v : List α}
    (h : u <+ v) : (wordAlph u).card ≤ (wordAlph v).card :=
  Finset.card_le_card (wordAlph_subset_of_sublist h)

/-- Alphabet of `u ++ v` is `wordAlph u ∪ wordAlph v`. -/
@[simp] theorem wordAlph_append {α : Type} [DecidableEq α] (u v : List α) :
    wordAlph (u ++ v) = wordAlph u ∪ wordAlph v := by ext a; simp [wordAlph]

/-- Pure-list decision procedure checking whether two words share the same alphabet. -/
def sameLettersBool {α : Type} [DecidableEq α] (u v : List α) : Bool :=
  u.all (· ∈ v) && v.all (· ∈ u)

/-- `sameLettersBool u v = true` iff `wordAlph u = wordAlph v`. -/
theorem sameLettersBool_eq_true_iff {α : Type} [DecidableEq α] (u v : List α) :
    sameLettersBool u v = true ↔ wordAlph u = wordAlph v := by
  simp only [sameLettersBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Finset.ext_iff, mem_wordAlph]
  exact ⟨fun ⟨huv, hvu⟩ a => ⟨fun ha => huv a ha, fun ha => hvu a ha⟩,
    fun h => ⟨fun a ha => (h a).mp ha, fun a ha => (h a).mpr ha⟩⟩

/-- A non-empty walk `w` is a *cycle-step* walk iff it contains a non-empty subwalk `i < j`
returning to the same state `w.stateAt i = w.stateAt j` whose word covers all letters of `w`. -/
def IsCycleStep {Q α : Type} [DecidableEq Q] [DecidableEq α] (w : NFAWalk Q α) : Prop :=
  0 < w.steps.length ∧
    ∃ i j : ℕ, i < j ∧ j ≤ w.steps.length ∧ w.stateAt i = w.stateAt j ∧
      wordAlph (w.slice i j).word = wordAlph w.word

/-- Decidability of `IsCycleStep` via explicit bounded search over `(i, j)`. -/
def isCycleStepBool {Q α : Type} [DecidableEq Q] [DecidableEq α] (w : NFAWalk Q α) : Bool :=
  0 < w.steps.length &&
  (List.range w.steps.length).any fun i =>
    (List.range (w.steps.length + 1)).any fun j =>
      decide (i < j) && decide (w.stateAt i = w.stateAt j) &&
        sameLettersBool (w.slice i j).word w.word

/-- Soundness and completeness of `isCycleStepBool`. -/
theorem isCycleStepBool_eq_true_iff {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) : isCycleStepBool w = true ↔ IsCycleStep w := by
  unfold isCycleStepBool IsCycleStep
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    sameLettersBool_eq_true_iff]
  exact ⟨fun ⟨hpos, i, _, j, hj, ⟨⟨hij, heq⟩, halp⟩⟩ =>
      ⟨hpos, i, j, hij, Nat.lt_succ_iff.mp hj, heq, halp⟩,
    fun ⟨hpos, i, j, hij, hj, heq, halp⟩ =>
      ⟨hpos, i, Nat.lt_of_lt_of_le hij hj, j, Nat.lt_succ_of_le hj, ⟨⟨hij, heq⟩, halp⟩⟩⟩

instance decidableIsCycleStep {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) : Decidable (IsCycleStep w) :=
  decidable_of_iff (isCycleStepBool w = true) (isCycleStepBool_eq_true_iff w)

/-- Longest prefix length `L ∈ {1, ..., w.steps.length}` satisfying `IsCycleStep (w.take L)`,
or `0` if none exists. -/
def longestCyclePrefix {Q α : Type} [DecidableEq Q] [DecidableEq α] (w : NFAWalk Q α) : ℕ :=
  ((List.range (w.steps.length + 1)).reverse.find? fun L =>
    decide (0 < L) && isCycleStepBool (w.take L)).getD 0

/-- One segment in a cyclic factorization of a walk. -/
structure FactorSeg (Q α : Type) where
  -- Underlying walk of this factor.
  walk : NFAWalk Q α
  -- `true` if this segment is a cycle factor, `false` if it is a fixed 1-letter factor.
  isCycle : Bool
  deriving DecidableEq, Repr

/-- Single greedy step extracting `(seg, stepLen)` from a nonempty walk `w`. -/
def nextGreedySeg {Q α : Type} [DecidableEq Q] [DecidableEq α] (w : NFAWalk Q α) :
    FactorSeg Q α × ℕ :=
  let L := longestCyclePrefix w
  if 0 < L ∧ L ≤ w.steps.length then ({ walk := w.take L, isCycle := true }, L)
  else ({ walk := w.take 1, isCycle := false }, 1)

/-- Structural-fuel worker implementing greedy cyclic factorization. -/
def greedyFactorizeAux {Q α : Type} [DecidableEq Q] [DecidableEq α] :
    ℕ → NFAWalk Q α → List (FactorSeg Q α)
  | 0, _ => []
  | fuel + 1, w =>
      if w.steps.length = 0 then []
      else let p := nextGreedySeg w; p.1 :: greedyFactorizeAux fuel (w.drop p.2)

/-- Greedy cyclic factorization of a walk `w` by iteratively taking `nextGreedySeg`. -/
def greedyFactorize {Q α : Type} [DecidableEq Q] [DecidableEq α] (w : NFAWalk Q α) :
    List (FactorSeg Q α) :=
  greedyFactorizeAux w.steps.length w

private theorem greedyFactorizeAux_eq_of_le {Q α : Type} [DecidableEq Q] [DecidableEq α] :
    ∀ (f₁ f₂ : ℕ) (w : NFAWalk Q α), w.steps.length ≤ f₁ → w.steps.length ≤ f₂ →
      greedyFactorizeAux f₁ w = greedyFactorizeAux f₂ w
  | 0, f₂, w, h1, _ => by
      cases f₂ with | zero => rfl | succ _ => simp [greedyFactorizeAux, (by omega : w.steps.length = 0)]
  | _ + 1, 0, w, _, h2 => by simp [greedyFactorizeAux, (by omega : w.steps.length = 0)]
  | f₁ + 1, f₂ + 1, w, h1, h2 => by
      dsimp [greedyFactorizeAux]; split_ifs with h0
      · rfl
      · have hL : 0 < (nextGreedySeg w).2 := by
          dsimp [nextGreedySeg]; split_ifs with h <;> [exact h.1; exact Nat.one_pos]
        rw [greedyFactorizeAux_eq_of_le f₁ f₂ (w.drop (nextGreedySeg w).2)
          (by simp [NFAWalk.drop, List.length_drop]; omega)
          (by simp [NFAWalk.drop, List.length_drop]; omega)]

/-- Unfolding recurrence equation for `greedyFactorize`. -/
theorem greedyFactorize_eq {Q α : Type} [DecidableEq Q] [DecidableEq α] (w : NFAWalk Q α) :
    greedyFactorize w =
      if w.steps.length = 0 then []
      else let p := nextGreedySeg w; p.1 :: greedyFactorize (w.drop p.2) := by
  unfold greedyFactorize
  cases hlen : w.steps.length with
  | zero => simp; rfl
  | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      dsimp [greedyFactorizeAux]; simp only [hlen, Nat.succ_ne_zero, ↓reduceIte]
      have hL : 0 < (nextGreedySeg w).2 := by
        dsimp [nextGreedySeg]; split_ifs with h <;> [exact h.1; exact Nat.one_pos]
      congr 1
      exact greedyFactorizeAux_eq_of_le k _ (w.drop (nextGreedySeg w).2)
        (by simp [NFAWalk.drop, List.length_drop, hlen]; omega) (le_refl _)

/-- `[HolubMT19-E1]` 5-state trim star NFA (`K = 4`, states `{0, 1, 2, 3, 4}`, alphabet `Fin 8`
where `0..3` are `b₁..b₄` and `4..7` are `a₁..a₄`): every simple path has `≤ 3` states (`depth = 3`),
yet `greedyFactorize` produces `4` cycle factors on its accepting path. -/
def starCounterNFA : RS59NFA (Fin 5) (Fin 8) where
  start := fun q => decide (q = 1)
  accept := fun q => decide (q = 0)
  step := fun q s q' =>
    if s.val < 4 then decide (q.val = s.val + 1 ∧ q' = q)
    else
      let i := s.val - 3
      decide ((q.val = i ∧ q' = q) ∨ (q.val = i ∧ q'.val = 0) ∨ (q.val = 0 ∧ i < 4 ∧ q'.val = i + 1))

/-- Concrete 15-step accepting walk in `starCounterNFA` visiting leaves `1, 2, 3, 4` via `4`
greedy cycle factors while `depth = 3`. -/
def starCounterWalk : NFAWalk (Fin 5) (Fin 8) where
  start := 1
  steps :=
    [ (0, 1), (4, 1), (4, 0), (4, 2), (1, 2), (5, 2), (5, 0), (5, 3),
      (2, 3), (6, 3), (6, 0), (6, 4), (3, 4), (7, 4), (7, 0) ]

/-- Every edge in `starCounterNFA` either stays in place (`q = q'`) or touches hub `0`. -/
theorem starCounterNFA_edge_bipartite {q q' : Fin 5} {s : Fin 8}
    (h : starCounterNFA.step q s q' = true) : q = q' ∨ q = 0 ∨ q' = 0 := by
  exact (by decide : ∀ (q q' : Fin 5) (s : Fin 8),
    starCounterNFA.step q s q' = true → q = q' ∨ q = 0 ∨ q' = 0) q q' s h

/-- Every simple walk in `starCounterNFA` has at most `3` states (`depth ≤ 3`). -/
theorem starCounterNFA_depth_le_three (w : NFAWalk (Fin 5) (Fin 8))
    (hval : w.IsValid starCounterNFA) (hsimp : w.IsSimple) : w.states.length ≤ 3 := by
  by_contra hgt; have hlen : 3 ≤ w.steps.length := by have := w.states_length; omega
  rcases w with ⟨q₀, _ | ⟨⟨s₁, q₁⟩, _ | ⟨⟨s₂, q₂⟩, _ | ⟨⟨s₃, q₃⟩, rest₃⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hsp : ([q₀, q₁, q₂, q₃] ++ rest₃.map Prod.snd).Nodup := hsimp
    have hnd := (List.nodup_append.mp hsp).1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    have hb1 : q₀ = 0 ∨ q₁ = 0 :=
      (starCounterNFA_edge_bipartite hval.1).elim (fun h => absurd h hnd.1.1) id
    have hb3 : q₂ = 0 ∨ q₃ = 0 :=
      (starCounterNFA_edge_bipartite hval.2.2.1).elim (fun h => absurd h hnd.2.2.1) id
    rcases hb1 with rfl | rfl <;> rcases hb3 with h20 | h30
    · exact hnd.1.2.1 h20.symm
    · exact hnd.1.2.2 h30.symm
    · exact hnd.2.1.1 h20.symm
    · exact hnd.2.1.2 h30.symm

/-- Witness simple walk of `3` states (`[1, 0, 2]`), proving `depth(starCounterNFA) = 3`. -/
def starCounterSimple3 : NFAWalk (Fin 5) (Fin 8) := ⟨1, [(4, 0), (4, 2)]⟩

/-- `starCounterSimple3` is valid, simple, and has `3` states. -/
theorem starCounterSimple3_spec :
    starCounterSimple3.IsValid starCounterNFA ∧
    starCounterSimple3.IsSimple ∧
    starCounterSimple3.states.length = 3 := by decide

/-- **`[HolubMT19-E1]` Refutation of the Published `depth(A)` Greedy Bound:**
`starCounterWalk` is a valid accepting walk in the 5-state trim NFA `starCounterNFA` of
`depth = 3`, yet `greedyFactorize starCounterWalk` produces **`4 > 3` cycle factors**. -/
theorem starCounterNFA_refutes_depth_bound :
    starCounterWalk.IsAccepting starCounterNFA ∧
    (∀ q, ∃ w : NFAWalk (Fin 5) (Fin 8), w.IsAccepting starCounterNFA ∧ q ∈ w.states) ∧
    (∀ w : NFAWalk (Fin 5) (Fin 8), w.IsValid starCounterNFA → w.IsSimple → w.states.length ≤ 3) ∧
    (greedyFactorize starCounterWalk).countP (·.isCycle) = 4 := by
  have hall : ∀ q : Fin 5, q ∈ starCounterWalk.states := by decide
  exact ⟨by decide, fun q => ⟨starCounterWalk, by decide, hall q⟩,
    starCounterNFA_depth_le_three, by decide⟩

/-! ## Section 3: Sound Greedy Cyclic Factorization (`≤ |Q|` Cycles, `≤ |Q| - 1` Letters) -/

private theorem longestCyclePrefix_spec {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) {L : ℕ}
    (hmem : (List.range (w.steps.length + 1)).reverse.find? (fun k =>
      decide (0 < k) && isCycleStepBool (w.take k)) = some L) :
    0 < L ∧ L ≤ w.steps.length ∧ IsCycleStep (w.take L) ∧
    ∀ M, L < M → M ≤ w.steps.length → ¬ IsCycleStep (w.take M) := by
  have hpred := List.find?_some hmem
  have hmemL := List.mem_of_find?_eq_some hmem
  rw [List.mem_reverse, List.mem_range] at hmemL
  simp only [Bool.and_eq_true, decide_eq_true_eq, isCycleStepBool_eq_true_iff] at hpred
  refine ⟨hpred.1, Nat.lt_succ_iff.mp hmemL, hpred.2, fun M hLM hM hcyc => ?_⟩
  have hfind_M : (decide (0 < M) && isCycleStepBool (w.take M)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, isCycleStepBool_eq_true_iff]
    exact ⟨by omega, hcyc⟩
  obtain ⟨_, pre, suf, happ, hnone⟩ := List.find?_eq_some_iff_append.mp hmem
  have hM_in : M ∈ pre ++ L :: suf :=
    happ ▸ List.mem_reverse.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hM))
  rcases List.mem_append.mp hM_in with hpre | hLsuf
  · have := hnone M hpre; simp_all
  · rcases List.mem_cons.mp hLsuf with rfl | hsuf
    · omega
    · obtain ⟨b0, hb0_lt, hb0⟩ := List.mem_iff_getElem.mp hsuf
      have hget : ∀ (k : ℕ) (hk : k < w.steps.length + 1),
          (List.range (w.steps.length + 1)).reverse[k]'(by simp [hk]) = w.steps.length - k := by
        intro k hk; rw [List.getElem_reverse]; simp [List.getElem_range]
      have ha : (List.range (w.steps.length + 1)).reverse[pre.length]? = some L := by
        rw [happ]; simp
      have hb : (List.range (w.steps.length + 1)).reverse[pre.length + 1 + b0]? = some M := by
        rw [happ, List.getElem?_append_right (by omega)]
        rw [(by omega : pre.length + 1 + b0 - pre.length = b0 + 1), List.getElem?_cons_succ,
          List.getElem?_eq_getElem hb0_lt, hb0]
      have hlen_r : (List.range (w.steps.length + 1)).reverse.length = w.steps.length + 1 := by simp
      have ha' : pre.length < w.steps.length + 1 := by
        by_contra hg; rw [List.getElem?_eq_none (by omega)] at ha; cases ha
      have hb' : pre.length + 1 + b0 < w.steps.length + 1 := by
        by_contra hg; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
      have hx := hget pre.length ha'; have hy := hget (pre.length + 1 + b0) hb'
      rw [List.getElem?_eq_getElem (by omega)] at ha hb
      have hL_eq : w.steps.length - pre.length = L := by rw [← hx]; exact Option.some.inj ha
      have hM_eq : w.steps.length - (pre.length + 1 + b0) = M := by
        rw [← hy]; exact Option.some.inj hb
      omega

private theorem longestCyclePrefix_none {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α)
    (hnone : (List.range (w.steps.length + 1)).reverse.find? (fun k =>
      decide (0 < k) && isCycleStepBool (w.take k)) = none) :
    ∀ M, 0 < M → M ≤ w.steps.length → ¬ IsCycleStep (w.take M) := fun M hpos hM hcyc =>
  (List.find?_eq_none.mp hnone M (List.mem_reverse.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hM))))
    (by simp only [Bool.and_eq_true, decide_eq_true_eq, isCycleStepBool_eq_true_iff]; exact ⟨hpos, hcyc⟩)

private theorem nextGreedySeg_spec {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {w : NFAWalk Q α} (hpos : 0 < w.steps.length) :
    let p := nextGreedySeg w
    0 < p.2 ∧ p.2 ≤ w.steps.length ∧ p.1.walk = w.take p.2 ∧ p.1.walk.steps.length = p.2 ∧
    (p.1.isCycle = true → IsCycleStep p.1.walk ∧
      ∀ M, p.2 < M → M ≤ w.steps.length → ¬ IsCycleStep (w.take M)) ∧
    (p.1.isCycle = false → p.2 = 1 ∧ p.1.walk.start ≠ p.1.walk.finish ∧
      ∀ M, 0 < M → M ≤ w.steps.length → ¬ IsCycleStep (w.take M)) := by
  dsimp [nextGreedySeg]; split_ifs with hL
  · have hfind : ∃ L, (List.range (w.steps.length + 1)).reverse.find? (fun k =>
        decide (0 < k) && isCycleStepBool (w.take k)) = some L := by
      cases hf : (List.range (w.steps.length + 1)).reverse.find? (fun k =>
          decide (0 < k) && isCycleStepBool (w.take k)) with
      | none =>
          exfalso; have : longestCyclePrefix w = 0 := by dsimp [longestCyclePrefix]; rw [hf]; rfl
          omega
      | some L => exact ⟨L, rfl⟩
    rcases hfind with ⟨L, hfind⟩
    have hLeq : longestCyclePrefix w = L := by dsimp [longestCyclePrefix]; rw [hfind]; rfl
    have hspec := longestCyclePrefix_spec w hfind
    have hlenL : (w.take (longestCyclePrefix w)).steps.length = longestCyclePrefix w := by
      simp [NFAWalk.take, List.length_take_of_le hL.2]
    exact ⟨hL.1, hL.2, rfl, hlenL, fun _ => ⟨hLeq ▸ hspec.2.2.1, hLeq ▸ hspec.2.2.2⟩,
      fun h => by simp at h⟩
  · have hnone : (List.range (w.steps.length + 1)).reverse.find? (fun k =>
        decide (0 < k) && isCycleStepBool (w.take k)) = none := by
      cases hf : (List.range (w.steps.length + 1)).reverse.find? (fun k =>
          decide (0 < k) && isCycleStepBool (w.take k)) with
      | none => rfl
      | some L =>
          exfalso; have hs := longestCyclePrefix_spec w hf
          have hLeq : longestCyclePrefix w = L := by dsimp [longestCyclePrefix]; rw [hf]; rfl
          exact hL ⟨hLeq ▸ hs.1, hLeq ▸ hs.2.1⟩
    have hno_cyc := longestCyclePrefix_none w hnone
    have hlen1 : (w.take 1).steps.length = 1 := by simp [NFAWalk.take]; exact hpos
    refine ⟨Nat.one_pos, hpos, rfl, hlen1, fun h => by simp at h, fun _ => ⟨rfl, ?_, hno_cyc⟩⟩
    intro heq; apply hno_cyc 1 Nat.one_pos hpos
    refine ⟨by simp [hlen1], 0, 1, Nat.one_pos, by simp [hlen1], ?_, ?_⟩
    · have hfin := (w.take 1).stateAt_length
      rw [hlen1] at hfin; simpa [NFAWalk.take] using heq.trans hfin.symm
    · cases w; simp [NFAWalk.slice, NFAWalk.drop, NFAWalk.take, NFAWalk.stateAt, NFAWalk.states,
        List.take_take]

/-- `greedyFactorize w` is empty iff `w` has zero steps. -/
theorem greedyFactorize_eq_nil_iff {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) : greedyFactorize w = [] ↔ w.steps.length = 0 := by
  rw [greedyFactorize_eq]; split_ifs with h0 <;> simp [h0]

/-- Every segment in `greedyFactorize w` has positive length, concatenates to `w.word`, and
satisfies its cycle or 1-letter specification. -/
theorem greedyFactorize_segments_spec {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) :
    ((greedyFactorize w).map (·.walk.word)).flatten = w.word ∧
    (∀ seg ∈ greedyFactorize w, 0 < seg.walk.steps.length ∧
      (seg.isCycle = true → IsCycleStep seg.walk) ∧
      (seg.isCycle = false → seg.walk.steps.length = 1 ∧ seg.walk.start ≠ seg.walk.finish)) := by
  induction hn : w.steps.length using Nat.strong_induction_on generalizing w with
  | h len ih =>
      rw [greedyFactorize_eq]; split_ifs with h0
      · have hs : w.steps = [] := List.eq_nil_of_length_eq_zero h0; simp [NFAWalk.word, hs]
      · have hns := nextGreedySeg_spec (Nat.pos_of_ne_zero h0); set p := nextGreedySeg w
        obtain ⟨hflat, hsegs⟩ :=
          ih _ (by simp [NFAWalk.drop, List.length_drop]; omega) (w.drop p.2) rfl
        refine ⟨?_, fun seg hmem => ?_⟩
        · simp only [List.map_cons, List.flatten_cons]; rw [hns.2.2.1, NFAWalk.take_word]
          simp only [NFAWalk.drop_word] at hflat; rw [hflat, List.take_append_drop]
        · rcases List.mem_cons.mp hmem with rfl | htail
          · exact ⟨by rw [hns.2.2.2.1]; exact hns.1, fun hc => (hns.2.2.2.2.1 hc).1,
              fun hf => ⟨by rw [hns.2.2.2.1, (hns.2.2.2.2.2 hf).1], (hns.2.2.2.2.2 hf).2.1⟩⟩
          · exact hsegs seg htail

/-- Every segment produced by `greedyFactorize w` inherits `IsValid N`. -/
theorem greedyFactorize_isValid {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {N : RS59NFA Q α} {w : NFAWalk Q α} (hval : w.IsValid N) :
    ∀ seg ∈ greedyFactorize w, seg.walk.IsValid N := by
  induction hn : w.steps.length using Nat.strong_induction_on generalizing w with
  | h len ih =>
      rw [greedyFactorize_eq]; split_ifs with h0
      · simp
      · have hns := nextGreedySeg_spec (Nat.pos_of_ne_zero h0); set p := nextGreedySeg w
        have hdrop_val := NFAWalk.isValid_drop hns.2.1 hval
        intro seg hmem; rcases List.mem_cons.mp hmem with rfl | htail
        · rw [hns.2.2.1]; exact NFAWalk.isValid_take _ hval
        · exact ih _ (by simp [NFAWalk.drop, List.length_drop]; omega) hdrop_val rfl seg htail

/-- Every segment produced by `greedyFactorize w` chains cleanly from `w.start` to `w.finish`. -/
theorem greedyFactorize_endpoints {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) :
    (∀ h : greedyFactorize w ≠ [],
      ((greedyFactorize w).head h).walk.start = w.start ∧
      ((greedyFactorize w).getLast h).walk.finish = w.finish) ∧
    (∀ (i : ℕ) (hi : i + 1 < (greedyFactorize w).length),
      (greedyFactorize w)[i].walk.finish = (greedyFactorize w)[i + 1].walk.start) := by
  suffices h : ∀ (len : ℕ) (w : NFAWalk Q α), w.steps.length = len → ∀ (g : List (FactorSeg Q α)),
      g = greedyFactorize w →
      (∀ h : g ≠ [], (g.head h).walk.start = w.start ∧ (g.getLast h).walk.finish = w.finish) ∧
      (∀ (i : ℕ) (hi : i + 1 < g.length), g[i].walk.finish = g[i + 1].walk.start) from
    h w.steps.length w rfl (greedyFactorize w) rfl
  intro len; induction len using Nat.strong_induction_on with
  | h len ih =>
      intro w hn g hg; rw [greedyFactorize_eq] at hg; split_ifs at hg with h0
      · subst hg; exact ⟨fun h => absurd rfl h, fun i hi => by simp at hi⟩
      · have hns := nextGreedySeg_spec (Nat.pos_of_ne_zero h0); set p := nextGreedySeg w
        obtain ⟨ht_end, ht_adj⟩ :=
          ih _ (by simp [NFAWalk.drop, List.length_drop, hn]; omega) (w.drop p.2) rfl _ rfl
        subst hg
        have hp_fin : p.1.walk.finish = (w.drop p.2).start := by rw [hns.2.2.1, w.take_finish hns.2.1]; rfl
        refine ⟨fun hne => ⟨by change p.1.walk.start = w.start; rw [hns.2.2.1]; rfl, ?_⟩,
          fun i hi => ?_⟩
        · by_cases htail : greedyFactorize (w.drop p.2) = []
          · have hpeq : p.2 = w.steps.length := by
              have hd := (greedyFactorize_eq_nil_iff _).mp htail
              simp only [NFAWalk.drop, List.length_drop] at hd; omega
            have hlast : (p.1 :: greedyFactorize (w.drop p.2)).getLast hne = p.1 := by simp [htail]
            rw [hlast, hp_fin]; change w.stateAt p.2 = w.finish; rw [hpeq, w.stateAt_length]
          · rw [List.getLast_cons htail]; exact (ht_end htail).2.trans (w.drop_finish hns.2.1)
        · cases i with
          | zero =>
              have htail_ne : greedyFactorize (w.drop p.2) ≠ [] := List.ne_nil_of_length_pos (by
                have hlen_c := hi; rw [List.length_cons] at hlen_c; omega)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              rw [hp_fin, ← List.head_eq_getElem_zero htail_ne]; exact (ht_end htail_ne).1.symm
          | succ r => exact ht_adj r (by simpa using hi)

/-- Slice/offset invariant for `greedyFactorize w`, used to prove factor count bounds. -/
private theorem greedyFactorize_offsets_strict {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) :
    ∃ segs : List (ℕ × FactorSeg Q α), segs.map Prod.snd = greedyFactorize w ∧
      (∀ (idx₁ idx₂ : ℕ) (h1 : idx₁ < segs.length) (h2 : idx₂ < segs.length), idx₁ < idx₂ →
        segs[idx₁].1 + segs[idx₁].2.walk.steps.length ≤ segs[idx₂].1) ∧
      (∀ e ∈ segs, e.1 + e.2.walk.steps.length ≤ w.steps.length ∧
        e.2.walk = w.slice e.1 (e.1 + e.2.walk.steps.length) ∧
        (e.2.isCycle = true → ∃ p : Q, ∃ i j : ℕ, e.1 ≤ i ∧ i < j ∧ j ≤ e.1 + e.2.walk.steps.length ∧
          w.stateAt i = p ∧ w.stateAt j = p ∧ wordAlph (w.slice i j).word = wordAlph e.2.walk.word ∧
          ∀ M, e.1 + e.2.walk.steps.length < M → M ≤ w.steps.length → ¬ IsCycleStep (w.slice e.1 M)) ∧
        (e.2.isCycle = false → e.2.walk.steps.length = 1 ∧
          ∀ k : ℕ, e.1 < k → k ≤ w.steps.length → w.stateAt e.1 ≠ w.stateAt k)) := by
  induction hn : w.steps.length using Nat.strong_induction_on generalizing w with
  | h len ih =>
      rw [← hn, greedyFactorize_eq]; split_ifs with h0
      · exact ⟨[], by simp, fun _ _ h1 => by simp at h1, by simp⟩
      · have hns := nextGreedySeg_spec (Nat.pos_of_ne_zero h0); set p := nextGreedySeg w
        obtain ⟨tail, htail_eq, htail_ord, htail_inv⟩ :=
          ih _ (by simp [NFAWalk.drop, List.length_drop]; omega) (w.drop p.2) rfl
        have hdrop_slice : ∀ a b, a ≤ b → b ≤ (w.drop p.2).steps.length →
            (w.drop p.2).slice a b = w.slice (p.2 + a) (p.2 + b) := by
          intro a b hab hb
          have ha_le : p.2 + a ≤ w.steps.length := by simp only [NFAWalk.drop, List.length_drop] at hb; omega
          have heq_drop : (w.drop p.2).drop a = w.drop (p.2 + a) := by
            change NFAWalk.mk ((w.drop p.2).stateAt a) ((w.drop p.2).steps.drop a) =
              NFAWalk.mk (w.stateAt (p.2 + a)) (w.steps.drop (p.2 + a))
            rw [w.drop_stateAt ha_le]; simp [NFAWalk.drop, List.drop_drop, Nat.add_comm]
          simp only [NFAWalk.slice, heq_drop, Nat.add_sub_add_left]
        have hslice0 : p.1.walk = w.slice 0 (0 + p.1.walk.steps.length) := by
          rw [Nat.zero_add, hns.2.2.2.1, hns.2.2.1]
          cases w; simp [NFAWalk.slice, NFAWalk.drop, NFAWalk.take, NFAWalk.stateAt, NFAWalk.states]
        refine ⟨(0, p.1) :: tail.map (fun e => (p.2 + e.1, e.2)),
          by simp only [List.map_cons, List.map_map, Function.comp_def]; congr 1, ?_, ?_⟩
        · intro idx₁ idx₂ h1 h2 hlt
          cases idx₁ with
          | zero => cases idx₂ with | zero => omega | succ r₂ =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map, hns.2.2.2.1]; omega
          | succ r₁ => cases idx₂ with | zero => omega | succ r₂ =>
              simp only [List.getElem_cons_succ, List.getElem_map]
              have ho := htail_ord r₁ r₂ (by simpa using h1) (by simpa using h2) (by omega); omega
        · intro e he; rcases List.mem_cons.mp he with rfl | he_tail
          · dsimp only
            refine ⟨by rw [Nat.zero_add, hns.2.2.2.1]; exact hns.2.1, hslice0, fun hc => ?_, fun hf => ?_⟩
            · obtain ⟨hcyc, hmax⟩ := hns.2.2.2.2.1 hc; obtain ⟨_, i, j, hij, hj, heq, halp⟩ := hcyc
              have hjL : j ≤ p.2 := by simpa [hns.2.2.2.1] using hj
              have hsi := hns.2.2.1 ▸ w.take_stateAt (le_trans (Nat.le_of_lt hij) hjL) hns.2.1
              have hsj := hns.2.2.1 ▸ w.take_stateAt hjL hns.2.1
              have htake_slice : p.1.walk.slice i j = w.slice i j := by
                have hst := w.take_stateAt (le_trans (Nat.le_of_lt hij) hjL) hns.2.1
                rw [hns.2.2.1]; dsimp only [NFAWalk.slice, NFAWalk.drop]; rw [hst]
                simp only [NFAWalk.take]; congr 1
                rw [List.drop_take, List.take_take, Nat.min_eq_left (Nat.sub_le_sub_right hjL i)]
              refine ⟨w.stateAt i, i, j, Nat.zero_le _, hij, by rw [Nat.zero_add, hns.2.2.2.1]; exact hjL,
                rfl, hsj.symm.trans (heq.symm.trans hsi), htake_slice ▸ halp, fun M hLM hMw hcycM => ?_⟩
              rw [Nat.zero_add, hns.2.2.2.1] at hLM
              have hsliceM : w.slice 0 M = w.take M := by
                cases w; simp [NFAWalk.slice, NFAWalk.drop, NFAWalk.take, NFAWalk.stateAt, NFAWalk.states]
              exact hmax M hLM hMw (hsliceM ▸ hcycM)
            · obtain ⟨hp1, _, hno_cyc⟩ := hns.2.2.2.2.2 hf
              refine ⟨by rw [hns.2.2.2.1, hp1], fun k hk hkw heq => hno_cyc k hk hkw ?_⟩
              refine ⟨by simp [NFAWalk.take, Nat.min_eq_left hkw]; exact hk, 0, k, hk,
                by simp [NFAWalk.take, Nat.min_eq_left hkw], ?_, ?_⟩
              · rw [(w.take k).stateAt_zero, w.take_stateAt (le_refl k) hkw]; exact heq
              · have hs_all : (w.take k).slice 0 k = w.take k := by
                  cases w; simp [NFAWalk.slice, NFAWalk.drop, NFAWalk.take, NFAWalk.stateAt, NFAWalk.states]
                rw [hs_all]
          · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he_tail; dsimp only
            obtain ⟨hlen_e, hslice_e, hcyc_e, hlet_e⟩ := htail_inv e₀ he₀
            have hdrop_len : (w.drop p.2).steps.length = w.steps.length - p.2 := by
              simp [NFAWalk.drop, List.length_drop]
            have hle_sum : p.2 + (e₀.1 + e₀.2.walk.steps.length) ≤ w.steps.length := by
              rw [hdrop_len] at hlen_e; omega
            refine ⟨by omega, ?_, fun htc => ?_, fun htf => ?_⟩
            · calc e₀.2.walk = (w.drop p.2).slice e₀.1 (e₀.1 + e₀.2.walk.steps.length) := hslice_e
                _ = w.slice (p.2 + e₀.1) (p.2 + (e₀.1 + e₀.2.walk.steps.length)) :=
                    hdrop_slice e₀.1 _ (Nat.le_add_right _ _) hlen_e
                _ = w.slice (p.2 + e₀.1) ((p.2 + e₀.1) + e₀.2.walk.steps.length) := by rw [Nat.add_assoc]
            · obtain ⟨q, i, j, hei, hij, hj, hqi, hqj, halp, hmax⟩ := hcyc_e htc
              have hjw : p.2 + j ≤ w.steps.length := by omega
              have hiw : p.2 + i ≤ w.steps.length := by omega
              refine ⟨q, p.2 + i, p.2 + j, by omega, by omega, by omega,
                by rw [← w.drop_stateAt hiw]; exact hqi, by rw [← w.drop_stateAt hjw]; exact hqj, ?_,
                fun M hLM hMw hcycM => ?_⟩
              · rw [← hdrop_slice i j (Nat.le_of_lt hij) (le_trans hj hlen_e)]; exact halp
              · have hML : M - p.2 ≤ (w.drop p.2).steps.length := by rw [hdrop_len]; omega
                have hslice_eq : (w.drop p.2).slice e₀.1 (M - p.2) = w.slice (p.2 + e₀.1) M := by
                  have hds := hdrop_slice e₀.1 (M - p.2) (by omega) hML
                  rwa [(by omega : p.2 + (M - p.2) = M)] at hds
                exact hmax (M - p.2) (by omega) hML (hslice_eq ▸ hcycM)
            · obtain ⟨hlen1, hno_reapp⟩ := hlet_e htf
              refine ⟨hlen1, fun k hk hkw => ?_⟩
              have hk_le : k - p.2 ≤ (w.drop p.2).steps.length := by rw [hdrop_len]; omega
              have hne := hno_reapp (k - p.2) (by omega) hk_le
              rw [w.drop_stateAt (by omega : p.2 + e₀.1 ≤ w.steps.length),
                w.drop_stateAt (by omega : p.2 + (k - p.2) ≤ w.steps.length),
                (by omega : p.2 + (k - p.2) = k)] at hne
              exact hne

private theorem countP_eq_filter_finRange_length {ι : Type*} (l : List ι) (p : ι → Bool) :
    l.countP p = ((List.finRange l.length).filter (fun i => p l[i])).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hmap : ((List.finRange xs.length).map Fin.succ).filter (fun i => p (x :: xs)[i]) =
          ((List.finRange xs.length).filter (fun i => p xs[i])).map Fin.succ := by rw [List.filter_map]; rfl
      change (x :: xs).countP p =
        ((List.finRange (xs.length + 1)).filter (fun i => p (x :: xs)[i])).length
      rw [List.countP_cons, List.finRange_succ, List.filter_cons]
      have h0 : p (x :: xs)[(0 : Fin (xs.length + 1))] = p x := rfl
      rw [h0, hmap]; cases hx : p x <;> simp [List.length_map, ih, Nat.add_comm]

private theorem nodup_map_of_inj_on {α β : Type*} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hinj, hnd => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_map_of_inj_on (fun a ha b hb =>
        hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hxs⟩
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
      exact hx ((hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hyx) ▸ hy)

private theorem cycCount_le_card_aux {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) (segs : List (ℕ × FactorSeg Q α)) (hmap : segs.map Prod.snd = greedyFactorize w)
    (hord : ∀ (a b : ℕ) (ha : a < segs.length) (hb : b < segs.length), a < b →
      segs[a].1 + segs[a].2.walk.steps.length ≤ segs[b].1)
    (hinv : ∀ e ∈ segs, e.1 + e.2.walk.steps.length ≤ w.steps.length ∧
      e.2.walk = w.slice e.1 (e.1 + e.2.walk.steps.length) ∧
      (e.2.isCycle = true → ∃ p : Q, ∃ i j : ℕ, e.1 ≤ i ∧ i < j ∧ j ≤ e.1 + e.2.walk.steps.length ∧
        w.stateAt i = p ∧ w.stateAt j = p ∧ wordAlph (w.slice i j).word = wordAlph e.2.walk.word ∧
        ∀ M, e.1 + e.2.walk.steps.length < M → M ≤ w.steps.length → ¬ IsCycleStep (w.slice e.1 M))) :
    (greedyFactorize w).countP (·.isCycle) ≤ Fintype.card Q := by
  classical
  rw [← hmap, List.countP_map, countP_eq_filter_finRange_length]
  let idxs := (List.finRange segs.length).filter (fun idx => segs[idx.1].2.isCycle)
  let witness : Fin segs.length → Q := fun idx =>
    if hc : segs[idx.1].2.isCycle = true then
      Classical.choose ((hinv segs[idx.1] (List.getElem_mem idx.isLt)).2.2 hc)
    else w.start
  have hinj : ∀ idx₁ ∈ idxs, ∀ idx₂ ∈ idxs, witness idx₁ = witness idx₂ → idx₁ = idx₂ := by
    intro idx₁ h1 idx₂ h2 heq; by_contra hne
    have hc₁ : segs[idx₁.1].2.isCycle = true := by simpa [idxs] using (List.mem_filter.mp h1).2
    have hc₂ : segs[idx₂.1].2.isCycle = true := by simpa [idxs] using (List.mem_filter.mp h2).2
    suffices hc : ∀ a b : Fin segs.length, a.1 < b.1 →
        segs[a.1].2.isCycle = true → segs[b.1].2.isCycle = true → witness a = witness b → False by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hc idx₁ idx₂ hlt hc₁ hc₂ heq
      · exact hc idx₂ idx₁ hgt hc₂ hc₁ heq.symm
    intro a b hab hca hcb hwab
    have ha_inv := hinv segs[a.1] (List.getElem_mem a.isLt)
    have hb_inv := hinv segs[b.1] (List.getElem_mem b.isLt)
    obtain ⟨i₁, j₁, ha_i, hij₁, hj₁, hsi₁, _, halp₁, hmax₁⟩ := Classical.choose_spec (ha_inv.2.2 hca)
    obtain ⟨i₂, j₂, hb_i, hij₂, hj₂, _, hsj₂, halp₂, _⟩ := Classical.choose_spec (hb_inv.2.2 hcb)
    have hwa : witness a = Classical.choose ((ha_inv.2.2 hca)) := by simp [witness, hca]
    have hwb : witness b = Classical.choose ((hb_inv.2.2 hcb)) := by simp [witness, hcb]
    have hq_eq : w.stateAt i₁ = w.stateAt j₂ := by
      have hp := hwa ▸ hwb ▸ hwab; exact hsi₁.trans (hp.trans hsj₂.symm)
    set sA := segs[a.1].1; set lA := segs[a.1].2.walk.steps.length
    set sB := segs[b.1].1; set M := sB + segs[b.1].2.walk.steps.length
    have hoff := hord a.1 b.1 a.isLt b.isLt hab
    have hM_le : M ≤ w.steps.length := hb_inv.1
    have hlen_sl : (w.slice sA M).steps.length = M - sA := by
      simp [NFAWalk.slice, NFAWalk.drop, NFAWalk.take, List.length_take, List.length_drop]; omega
    apply hmax₁ M (by omega) hM_le
    refine ⟨by rw [hlen_sl]; omega, i₁ - sA, j₂ - sA, by omega, by rw [hlen_sl]; omega, ?_, ?_⟩
    · rw [w.slice_stateAt (by omega) hM_le, (by omega : sA + (i₁ - sA) = i₁),
        w.slice_stateAt (by omega) hM_le, (by omega : sA + (j₂ - sA) = j₂)]; exact hq_eq
    · rw [w.slice_slice (by omega) (by omega) hM_le, (by omega : sA + (i₁ - sA) = i₁),
        (by omega : sA + (j₂ - sA) = j₂)]
      refine Finset.Subset.antisymm (wordAlph_subset_of_sublist (w.slice_word_sublist ha_i hj₂)) ?_
      have hpart := (w.slice_word_split (Nat.le_add_right sA lA) (by omega : sA + lA ≤ M)).trans
        (congrArg ((w.slice sA (sA + lA)).word ++ ·) (w.slice_word_split hoff (Nat.le_add_right sB _)))
      rw [hpart, wordAlph_append, wordAlph_append]
      refine Finset.union_subset ?_ (Finset.union_subset ?_ ?_)
      · rw [← ha_inv.2.1, ← halp₁]; exact wordAlph_subset_of_sublist (w.slice_word_sublist (le_refl i₁) (by omega))
      · exact wordAlph_subset_of_sublist (w.slice_word_sublist (by omega) (by omega))
      · rw [← hb_inv.2.1, ← halp₂]; exact wordAlph_subset_of_sublist (w.slice_word_sublist (by omega) (le_refl j₂))
  have hnd := nodup_map_of_inj_on hinj ((List.nodup_finRange _).filter _)
  calc idxs.length = (idxs.map witness).toFinset.card := by rw [List.toFinset_card_of_nodup hnd, List.length_map]
    _ ≤ Fintype.card Q := by simpa [Finset.card_univ] using Finset.card_le_univ (idxs.map witness).toFinset

private theorem letCount_le_card_pred_aux {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) (segs : List (ℕ × FactorSeg Q α)) (hmap : segs.map Prod.snd = greedyFactorize w)
    (hord : ∀ (a b : ℕ) (ha : a < segs.length) (hb : b < segs.length), a < b →
      segs[a].1 + segs[a].2.walk.steps.length ≤ segs[b].1)
    (hinv : ∀ e ∈ segs, e.1 + e.2.walk.steps.length ≤ w.steps.length ∧
      (e.2.isCycle = false → e.2.walk.steps.length = 1 ∧
        ∀ k : ℕ, e.1 < k → k ≤ w.steps.length → w.stateAt e.1 ≠ w.stateAt k)) :
    (greedyFactorize w).countP (!·.isCycle) ≤ Fintype.card Q - 1 := by
  classical
  rw [← hmap, List.countP_map, countP_eq_filter_finRange_length]
  let idxs := (List.finRange segs.length).filter (fun idx => !segs[idx.1].2.isCycle)
  let lw : Fin segs.length → Q := fun idx => w.stateAt segs[idx.1].1
  have hinj : ∀ idx₁ ∈ idxs, ∀ idx₂ ∈ idxs, lw idx₁ = lw idx₂ → idx₁ = idx₂ := by
    intro idx₁ h1 idx₂ h2 heq; by_contra hne
    have hf1 : segs[idx₁.1].2.isCycle = false := by simpa [idxs] using (List.mem_filter.mp h1).2
    have hf2 : segs[idx₂.1].2.isCycle = false := by simpa [idxs] using (List.mem_filter.mp h2).2
    suffices hc : ∀ a b : Fin segs.length, a.1 < b.1 → segs[a.1].2.isCycle = false → lw a = lw b → False by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hc idx₁ idx₂ hlt hf1 heq
      · exact hc idx₂ idx₁ hgt hf2 heq.symm
    intro a b hab hfa hwab
    have ha := hinv segs[a.1] (List.getElem_mem a.isLt); have hb := hinv segs[b.1] (List.getElem_mem b.isLt)
    have ha1 := (ha.2 hfa).1; have hoff := hord a.1 b.1 a.isLt b.isLt hab
    exact (ha.2 hfa).2 segs[b.1].1 (by omega) (by omega) hwab
  have hnot_fin : w.finish ∉ idxs.map lw := by
    rintro hmem; obtain ⟨idx, hidx, heq⟩ := List.mem_map.mp hmem
    have hf : segs[idx.1].2.isCycle = false := by simpa [idxs] using (List.mem_filter.mp hidx).2
    have hi := hinv segs[idx.1] (List.getElem_mem idx.isLt); have h1 := (hi.2 hf).1
    dsimp only [lw] at heq
    exact (hi.2 hf).2 w.steps.length (by omega) (le_refl _) (heq.trans w.stateAt_length.symm)
  have hnd : (w.finish :: idxs.map lw).Nodup :=
    List.nodup_cons.mpr ⟨hnot_fin, nodup_map_of_inj_on hinj ((List.nodup_finRange _).filter _)⟩
  have hcard : idxs.length + 1 ≤ Fintype.card Q := by
    calc idxs.length + 1 = (w.finish :: idxs.map lw).toFinset.card := by rw [List.toFinset_card_of_nodup hnd]; simp
      _ ≤ Fintype.card Q := by simpa [Finset.card_univ] using Finset.card_le_univ _
  change idxs.length ≤ Fintype.card Q - 1; omega

/-- Every greedy cyclic factorization has at most `|Q|` cycle factors and at most `|Q| - 1`
letter factors, and if `length > 1`, every cycle factor uses strictly fewer letters than `w`. -/
theorem greedyFactorize_nice {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (w : NFAWalk Q α) :
    (greedyFactorize w).countP (·.isCycle) ≤ Fintype.card Q ∧
    (greedyFactorize w).countP (!·.isCycle) ≤ Fintype.card Q - 1 ∧
    (1 < (greedyFactorize w).length →
      ∀ seg ∈ greedyFactorize w, seg.isCycle = true → wordAlph seg.walk.word ⊂ wordAlph w.word) := by
  obtain ⟨segs, hmap, hord, hinv⟩ := greedyFactorize_offsets_strict w
  refine ⟨cycCount_le_card_aux w segs hmap hord fun e he => let ⟨a, b, c, _⟩ := hinv e he; ⟨a, b, c⟩,
    letCount_le_card_pred_aux w segs hmap hord fun e he => let ⟨a, _, _, d⟩ := hinv e he; ⟨a, d⟩,
    fun hlen seg hmem hcyc => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hmap ▸ hmem)
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp he; subst hidx_eq
  have he_inv := hinv segs[idx] (List.getElem_mem hidx_lt)
  have hsub : wordAlph segs[idx].2.walk.word ⊆ wordAlph w.word := by
    have hs_all : w.slice 0 w.steps.length = w := by
      cases w; simp [NFAWalk.slice, NFAWalk.drop, NFAWalk.take, NFAWalk.stateAt, NFAWalk.states]
    have hs_sub := wordAlph_subset_of_sublist (w.slice_word_sublist (Nat.zero_le segs[idx].1) he_inv.1)
    rw [he_inv.2.1]; simpa [hs_all] using hs_sub
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
  obtain ⟨q, i, j, _, hij, hj, hqi, hqj, halp, _⟩ := he_inv.2.2.1 hcyc
  have hcyc_w : IsCycleStep w := ⟨by omega, i, j, hij, le_trans hj he_inv.1, hqi.trans hqj.symm, by rw [halp, heq]⟩
  have hpos_w : 0 < w.steps.length := by omega
  have hL_eq : longestCyclePrefix w = w.steps.length := by
    cases hf : (List.range (w.steps.length + 1)).reverse.find?
        (fun k => decide (0 < k) && isCycleStepBool (w.take k)) with
    | none => exfalso; exact longestCyclePrefix_none w hf w.steps.length hpos_w (le_refl _) (by simpa [NFAWalk.take])
    | some L =>
        have hs := longestCyclePrefix_spec w hf
        have hLeq : longestCyclePrefix w = L := by dsimp [longestCyclePrefix]; rw [hf]; rfl
        have hge : w.steps.length ≤ L := by
          by_contra hlt; exact hs.2.2.2 w.steps.length (by omega) (le_refl _) (by simpa [NFAWalk.take])
        omega
  have hg_len : (greedyFactorize w).length = 1 := by
    rw [greedyFactorize_eq]; simp only [Nat.ne_of_gt hpos_w, ↓reduceIte]
    have hns : (nextGreedySeg w).2 = w.steps.length := by dsimp [nextGreedySeg]; simp [hL_eq, hpos_w]
    rw [(greedyFactorize_eq_nil_iff _).mpr (by simp [NFAWalk.drop, hns])]; simp
  omega

/-! ## Section 4: Pure-`Nat` `towerWeight` and Theorem 1 -/

/-- Pure-`Nat` weight function replacing `n * (n^x - 1) / (n - 1)` for all `n ≥ 1`, `x ≥ 0`. -/
def towerWeight (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => n * towerWeight n x + n

/-- `towerWeight n` at `0` is `0`. -/
@[simp] theorem towerWeight_zero (n : ℕ) : towerWeight n 0 = 0 := rfl
/-- Step recurrence for `towerWeight`. -/
@[simp] theorem towerWeight_succ (n x : ℕ) : towerWeight n (x + 1) = n * towerWeight n x + n := rfl
/-- At `n = 1`, `towerWeight 1 x = x`. -/
theorem towerWeight_one (x : ℕ) : towerWeight 1 x = x := by
  induction x with | zero => rfl | succ x ih => simp [ih]

/-- Closed-form polynomial identity `(n - 1) * (towerWeight n s + 1) = n^(s + 1) - 1`. -/
theorem towerWeight_closed_form {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (n - 1) * (towerWeight n s + 1) = n ^ (s + 1) - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hpos : 1 ≤ n ^ (s + 1) := Nat.one_le_pow _ _ hn
      set a := n ^ (s + 1) - 1
      have hpow2 : n ^ (s + 2) = n * a + n := by
        rw [Nat.pow_succ', (Nat.sub_add_cancel hpos).symm, Nat.mul_add, Nat.mul_one]
      calc (n - 1) * (towerWeight n (s + 1) + 1)
          = n * ((n - 1) * (towerWeight n s + 1)) + (n - 1) := by simp [towerWeight]; ring
        _ = n * a + (n - 1) := by rw [ih]
        _ = n ^ (s + 2) - 1 := by omega

/-- `towerWeight 0 s = 0` for every `s`. -/
@[simp] theorem towerWeight_zero_left (s : ℕ) : towerWeight 0 s = 0 := by induction s <;> simp [*]
/-- Closed-form division formula for `n ≥ 2`: `towerWeight n s + 1 = (n^(s + 1) - 1) / (n - 1)`. -/
theorem towerWeight_div_eq {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    towerWeight n s + 1 = (n ^ (s + 1) - 1) / (n - 1) := by
  rw [← towerWeight_closed_form (by omega) s, Nat.mul_comm]
  exact (Nat.mul_div_cancel _ (by omega)).symm

/-- Monotonicity of `towerWeight n` in its second argument. -/
theorem towerWeight_mono_right (n : ℕ) {x y : ℕ} (h : x ≤ y) :
    towerWeight n x ≤ towerWeight n y := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
      cases n with
      | zero => simp
      | succ m =>
          simp only [towerWeight_succ]
          exact Nat.le_add_right_of_le (Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)))

/-- Strict monotonicity of `towerWeight n` in its second argument whenever `1 ≤ n`. -/
theorem towerWeight_strictMono_right {n : ℕ} (hn : 1 ≤ n) {x y : ℕ} (h : x < y) :
    towerWeight n x < towerWeight n y := by
  have hy1 : 1 ≤ y := by omega
  have hle := towerWeight_mono_right n (by omega : x ≤ y - 1)
  have hm := Nat.le_mul_of_pos_left (towerWeight n (y - 1)) hn
  have hlt : n * towerWeight n (y - 1) < n * towerWeight n (y - 1) + n := Nat.lt_add_of_pos_right hn
  rw [← towerWeight_succ, Nat.sub_add_cancel hy1] at hlt; omega

/-- Segment weight `f(seg)`: `towerWeight n |alp(seg)|` for cycle factors, `1` for 1-letter factors. -/
def segWeight {Q α : Type} [DecidableEq α] (n : ℕ) (seg : FactorSeg Q α) : ℕ :=
  if seg.isCycle then towerWeight n (wordAlph seg.walk.word).card else 1

/-- Total potential `W_i = ∑ f(v_{i,j})` of a factorization `segs`. -/
def cfWeight {Q α : Type} [DecidableEq α] (n : ℕ) (segs : List (FactorSeg Q α)) : ℕ :=
  (segs.map (segWeight n)).sum

/-- Type-independent signature `(isCycle, wordAlph)` of a factor segment. -/
def segKey {Q α : Type} [DecidableEq α] (seg : FactorSeg Q α) : Bool × Finset α :=
  (seg.isCycle, wordAlph seg.walk.word)

/-- Splitting a list `w'` that is a sublist of `parts.flatten` into aligned sublists. -/
theorem sublist_partition_of_flatten {α : Type*} :
    ∀ (parts : List (List α)) (w' : List α), w' <+ parts.flatten →
      ∃ subparts : List (List α), ∃ hlen : subparts.length = parts.length, subparts.flatten = w' ∧
        ∀ (j : ℕ) (hj : j < parts.length), subparts[j]'(hlen ▸ hj) <+ parts[j] := by
  have hsplit_app : ∀ (u v w' : List α), w' <+ u ++ v →
      ∃ u' v', u' ++ v' = w' ∧ u' <+ u ∧ v' <+ v := by
    intro u v w' h; induction u generalizing w' with
    | nil => exact ⟨[], w', rfl, List.Sublist.refl [], by simpa using h⟩
    | cons a u ih =>
        cases w' with
        | nil => exact ⟨[], [], rfl, List.nil_sublist _, List.nil_sublist _⟩
        | cons _ w'' =>
            simp only [List.cons_append] at h; cases h with
            | cons _ hrest =>
                obtain ⟨u', v', heq, hu, hv⟩ := ih _ hrest
                exact ⟨u', v', heq, List.Sublist.cons a hu, hv⟩
            | cons_cons _ hrest =>
                obtain ⟨u', v', heq, hu, hv⟩ := ih _ hrest
                exact ⟨a :: u', v', by simp [heq], List.Sublist.cons_cons a hu, hv⟩
  intro parts; induction parts with
  | nil => intro w' h; rw [List.sublist_nil.mp h]; exact ⟨[], rfl, rfl, fun j hj => by simp at hj⟩
  | cons p ps ih =>
      intro w' h; simp only [List.flatten_cons] at h
      obtain ⟨w1, w2, heq, hw1, hw2⟩ := hsplit_app p ps.flatten w' h
      obtain ⟨subs, hslen, hsflat, hsub_j⟩ := ih w2 hw2
      refine ⟨w1 :: subs, by simp [hslen], by simp [hsflat, heq], fun j hj => ?_⟩
      cases j with | zero => simpa using hw1 | succ j => exact hsub_j j (by simpa using hj)

/-- Splits walk `w` at step counts `ks` (`ks.sum = w.steps.length`). -/
def splitWalkBy {Q α : Type} (w : NFAWalk Q α) : List ℕ → List (NFAWalk Q α)
  | [] => []
  | k :: ks => w.take k :: splitWalkBy (w.drop k) ks

/-- Length of `splitWalkBy w ks` equals `ks.length`. -/
@[simp] theorem splitWalkBy_length {Q α : Type} (w : NFAWalk Q α) :
    ∀ ks : List ℕ, (splitWalkBy w ks).length = ks.length
  | [] => rfl
  | _ :: ks => by simp [splitWalkBy, splitWalkBy_length]

/-- Splitting `w` according to `subwords` whose `.flatten = w.word` recovers `subwords` exact
segment words. -/
theorem splitWalkBy_word_eq {Q α : Type} :
    ∀ (subwords : List (List α)) (w : NFAWalk Q α), subwords.flatten = w.word →
      (splitWalkBy w (subwords.map List.length)).map (·.word) = subwords
  | [], _, _ => rfl
  | s :: ss, w, hflat => by
      have hw : w.word = s ++ ss.flatten := by simpa [List.flatten_cons] using hflat.symm
      simp only [List.map_cons, splitWalkBy, List.cons.injEq]
      exact ⟨by rw [NFAWalk.take_word, hw, List.take_left],
        splitWalkBy_word_eq ss (w.drop s.length) (by rw [NFAWalk.drop_word, hw, List.drop_left])⟩

/-- Properties of `splitWalkBy w ks` when `ks.sum = w.steps.length`. -/
theorem splitWalkBy_spec {Q α : Type} {N : RS59NFA Q α} :
    ∀ (ks : List ℕ) (w : NFAWalk Q α), ks.sum = w.steps.length → w.IsValid N →
      (∀ (j : ℕ) (hj : j < ks.length),
        ((splitWalkBy w ks)[j]'(by simp [hj])).steps.length = ks[j] ∧
        ((splitWalkBy w ks)[j]'(by simp [hj])).IsValid N) ∧
      (∀ h : splitWalkBy w ks ≠ [],
        ((splitWalkBy w ks).head h).start = w.start ∧
        ((splitWalkBy w ks).getLast h).finish = w.finish) ∧
      (∀ (i : ℕ) (hi : i + 1 < (splitWalkBy w ks).length),
        (splitWalkBy w ks)[i].finish = (splitWalkBy w ks)[i + 1].start) := by
  intro ks; induction ks with
  | nil => intro _ _ _; exact ⟨fun j hj => by simp at hj, fun h => absurd rfl h, fun i hi => by simp at hi⟩
  | cons k ks ih =>
      intro w hsum hval
      have hk_le : k ≤ w.steps.length := by simp at hsum; omega
      have hdrop_sum : ks.sum = (w.drop k).steps.length := by
        simp [NFAWalk.drop, List.length_drop] at hsum ⊢; omega
      obtain ⟨hj_spec, hend, hadj⟩ := ih (w.drop k) hdrop_sum (NFAWalk.isValid_drop hk_le hval)
      have htake_fin : (w.take k).finish = (w.drop k).start := w.take_finish hk_le
      refine ⟨fun j hj => ?_, fun _ => ⟨rfl, ?_⟩, fun i hi => ?_⟩
      · cases j with
        | zero => exact ⟨by simp [splitWalkBy, NFAWalk.take, List.length_take_of_le hk_le], NFAWalk.isValid_take k hval⟩
        | succ r => exact hj_spec r (by simpa using hj)
      · cases ks with
        | nil =>
            have hkeq : k = w.steps.length := by simpa using hsum
            simp only [splitWalkBy, List.getLast_singleton]
            rw [htake_fin]; change w.stateAt k = w.finish; rw [hkeq, w.stateAt_length]
        | cons k₂ ks₂ =>
            have hne : splitWalkBy (w.drop k) (k₂ :: ks₂) ≠ [] := by simp [splitWalkBy]
            simp only [splitWalkBy]; exact (hend hne).2.trans (w.drop_finish hk_le)
      · cases i with
        | zero =>
            cases ks with
            | nil => simp [splitWalkBy] at hi
            | cons k₂ ks₂ =>
                have hne : splitWalkBy (w.drop k) (k₂ :: ks₂) ≠ [] := by simp [splitWalkBy]
                simp only [splitWalkBy, List.getElem_cons_zero, List.getElem_cons_succ]
                rw [htake_fin]; exact (hend hne).1.symm
        | succ r => exact hadj r (by simpa [splitWalkBy] using hi)

/-- Geometric endpoint chaining for a list of factor segments from `qs` to `qe`. -/
def ChainWalks {Q α : Type} (segs : List (FactorSeg Q α)) (qs qe : Q) : Prop :=
  (segs = [] → qs = qe) ∧
  (∀ h : segs ≠ [], (segs.head h).walk.start = qs ∧ (segs.getLast h).walk.finish = qe) ∧
  (∀ (i : ℕ) (hi : i + 1 < segs.length), segs[i].walk.finish = segs[i + 1].walk.start)

/-- Appending two chained segment lists preserves `ChainWalks`. -/
theorem chainWalks_append {Q α : Type} {l₁ l₂ : List (FactorSeg Q α)} {qs qm qe : Q}
    (h1 : ChainWalks l₁ qs qm) (h2 : ChainWalks l₂ qm qe) : ChainWalks (l₁ ++ l₂) qs qe := by
  refine ⟨fun happ => by obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp happ; exact (h1.1 rfl).trans (h2.1 rfl),
    fun hne => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · cases l₁ with
    | nil => have h2e : l₂ ≠ [] := by simpa using hne
             simp only [List.nil_append]; exact (h2.2.1 h2e).1.trans (h1.1 rfl).symm
    | cons _ _ => rw [List.head_append_of_ne_nil (by simp)]; exact (h1.2.1 (by simp)).1
  · cases l₂ with
    | nil => have h1e : l₁ ≠ [] := by simpa using hne
             simp only [List.append_nil]; exact (h1.2.1 h1e).2.trans (h2.1 rfl)
    | cons _ _ => rw [List.getLast_append_of_ne_nil _ (by simp)]; exact (h2.2.1 (by simp)).2
  · by_cases hlt1 : i + 1 < l₁.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt1), List.getElem_append_left hlt1]; exact h1.2.2 i hlt1
    · by_cases heq1 : i + 1 = l₁.length
      · have hi1 : i < l₁.length := by omega
        have hl1_ne : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hl2_ne : l₂ ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_append] at hi; omega)
        rw [List.getElem_append_left hi1, List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
        simp only [(by omega : i + 1 - l₁.length = 0)]
        have hf : l₁[i] = l₁.getLast hl1_ne := by rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hf, ← List.head_eq_getElem_zero hl2_ne, (h1.2.1 hl1_ne).2, (h2.2.1 hl2_ne).1]
      · have hidx : i + 1 - l₁.length = i - l₁.length + 1 := by omega
        rw [List.getElem_append_right (by omega : l₁.length ≤ i),
          List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
        simpa [hidx] using h2.2.2 (i - l₁.length) (by rw [List.length_append] at hi; omega)

private theorem flatten_blocks_chainWalks {Q Q₀ α : Type}
    (blockFn : Q₀ × NFAWalk Q α → List (FactorSeg Q α))
    (hblock_chain : ∀ p, ChainWalks (blockFn p) p.2.start p.2.finish) :
    ∀ (ps : List (Q₀ × NFAWalk Q α)) (qs qe : Q), (ps = [] → qs = qe) →
      (∀ h : ps ≠ [], (ps.head h).2.start = qs ∧ (ps.getLast h).2.finish = qe) →
      (∀ (i : ℕ) (hi : i + 1 < ps.length), ps[i].2.finish = ps[i + 1].2.start) →
      ChainWalks ((ps.map blockFn).flatten) qs qe := by
  intro ps; induction ps with
  | nil => intro qs qe hnil _ _; exact ⟨fun _ => hnil rfl, fun h => absurd rfl h, fun i hi => by simp at hi⟩
  | cons p rest ih =>
      intro qs qe _ hpend hpadj
      have hrest_end : ∀ h : rest ≠ [], (rest.head h).2.start = p.2.finish ∧ (rest.getLast h).2.finish = qe := by
        intro hne; cases rest with
        | nil => exact absurd rfl hne
        | cons _ _ => exact ⟨(hpadj 0 (by simp)).symm, by simpa [List.getLast_cons hne] using (hpend (by simp)).2⟩
      have hb_p : ChainWalks (blockFn p) qs p.2.finish := by
        rw [← (hpend (by simp)).1]; exact hblock_chain p
      have hb_rest := ih p.2.finish qe (fun hr => by subst hr; exact (hpend (by simp)).2)
        hrest_end (fun i hi => hpadj (i + 1) (by simp; exact hi))
      simpa only [List.map_cons, List.flatten_cons] using chainWalks_append hb_p hb_rest

/-- Full acceptance + validity + chaining predicate for a segment list in `N`. -/
def ChainValid {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (N : RS59NFA Q α) (segs : List (FactorSeg Q α)) : Prop :=
  ∃ qs qe : Q, N.start qs = true ∧ N.accept qe = true ∧ ChainWalks segs qs qe ∧
    ∀ seg ∈ segs, seg.walk.IsValid N ∧ 0 < seg.walk.steps.length ∧
      (seg.isCycle = true → IsCycleStep seg.walk) ∧ (seg.isCycle = false → seg.walk.steps.length = 1)

/-- Converting any accepting walk `w` in `N` directly into a `ChainValid` list via
`greedyFactorize w`. -/
theorem greedyFactorize_chainValid {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {N : RS59NFA Q α} {w : NFAWalk Q α} (hacc : w.IsAccepting N) :
    ChainValid N (greedyFactorize w) := by
  have hspec := greedyFactorize_segments_spec w
  have hval := greedyFactorize_isValid hacc.2.1; have hend := greedyFactorize_endpoints w
  refine ⟨w.start, w.finish, hacc.1, hacc.2.2, ⟨fun hnil => ?_, hend.1, hend.2⟩, fun seg hmem => ?_⟩
  · have hs : w.steps = [] := List.eq_nil_of_length_eq_zero ((greedyFactorize_eq_nil_iff w).mp hnil)
    simp [NFAWalk.finish, hs]
  · have hs := hspec.2 seg hmem; exact ⟨hval seg hmem, hs.1, hs.2.1, fun hf => (hs.2.2 hf).1⟩

/-- Child refinement block for a parent segment `pSeg` and aligned child subwalk `cw`. -/
def refineBlock {Q_p Q_c α : Type} [DecidableEq Q_c] [DecidableEq α]
    (pSeg : FactorSeg Q_p α) (cw : NFAWalk Q_c α) : List (FactorSeg Q_c α) :=
  if cw.steps.length = 0 then []
  else if pSeg.isCycle then greedyFactorize cw else [{ walk := cw, isCycle := false }]

/-- `refineBlock` preserves `ChainWalks` from `cw.start` to `cw.finish`. -/
theorem refineBlock_chainWalks {Q_p Q_c α : Type} [DecidableEq Q_c] [DecidableEq α]
    (pSeg : FactorSeg Q_p α) (cw : NFAWalk Q_c α) :
    ChainWalks (refineBlock pSeg cw) cw.start cw.finish := by
  unfold refineBlock; split_ifs with h0 hc
  · exact ⟨fun _ => by simp [NFAWalk.finish, List.eq_nil_of_length_eq_zero h0],
      fun h => absurd rfl h, fun i hi => by simp at hi⟩
  · have hend := greedyFactorize_endpoints cw
    exact ⟨fun hnil => absurd ((greedyFactorize_eq_nil_iff cw).mp hnil) h0, hend.1, hend.2⟩
  · exact ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩, fun i hi => by simp at hi⟩

/-- `refineBlock` word concatenation equals `cw.word`. -/
theorem refineBlock_word {Q_p Q_c α : Type} [DecidableEq Q_c] [DecidableEq α]
    (pSeg : FactorSeg Q_p α) (cw : NFAWalk Q_c α) :
    ((refineBlock pSeg cw).map (·.walk.word)).flatten = cw.word := by
  unfold refineBlock; split_ifs with h0 hc
  · simp [NFAWalk.word, List.eq_nil_of_length_eq_zero h0]
  · exact (greedyFactorize_segments_spec cw).1
  · simp

private theorem cfWeight_le_of_seg_bound {Q α : Type} [DecidableEq α] {n m : ℕ} :
    ∀ (l : List (FactorSeg Q α)),
      (∀ seg ∈ l, segWeight n seg ≤ if seg.isCycle then towerWeight n m else 1) →
      cfWeight n l ≤ l.countP (·.isCycle) * towerWeight n m + l.countP (!·.isCycle)
  | [], _ => by simp [cfWeight]
  | x :: xs, hb => by
      have hx := hb x List.mem_cons_self
      have hxs := cfWeight_le_of_seg_bound xs fun s hs => hb s (List.mem_cons_of_mem _ hs)
      simp only [cfWeight, List.map_cons, List.sum_cons, List.countP_cons] at hxs ⊢
      cases hxc : x.isCycle
      · simp only [segWeight, hxc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.add_zero] at hx hxs ⊢; omega
      · simp only [segWeight, hxc, ↓reduceIte, Bool.not_true] at hx hxs ⊢; rw [Nat.add_mul, Nat.one_mul]; omega

/-- Potential inequality and equality characterization for one `refineBlock`. -/
theorem refineBlock_weight_le {Q_p Q_c α : Type} [Fintype Q_c] [DecidableEq Q_c] [DecidableEq α]
    {n : ℕ} (hn_card : Fintype.card Q_c ≤ n) (hn_pos : 1 ≤ n)
    {pSeg : FactorSeg Q_p α} (hp_pos : 0 < pSeg.walk.steps.length)
    (hp_let : pSeg.isCycle = false → pSeg.walk.steps.length = 1)
    {cw : NFAWalk Q_c α} (hsub : cw.word <+ pSeg.walk.word) :
    cfWeight n (refineBlock pSeg cw) ≤ segWeight n pSeg ∧
    (cfWeight n (refineBlock pSeg cw) = segWeight n pSeg →
      ∃ seg', refineBlock pSeg cw = [seg'] ∧ segKey seg' = segKey pSeg) := by
  unfold refineBlock; split_ifs with h0 hc
  · have hsw_pos : 0 < segWeight n pSeg := by
      unfold segWeight; split_ifs with hpc
      · rw [← NFAWalk.word_length] at hp_pos
        have hcp : 0 < (wordAlph pSeg.walk.word).card := by
          rw [Finset.card_pos]; cases hw : pSeg.walk.word with
          | nil => rw [hw] at hp_pos; simp at hp_pos
          | cons a _ => exact ⟨a, mem_wordAlph.mpr List.mem_cons_self⟩
        have hm1 := towerWeight_mono_right n hcp
        simp only [towerWeight_succ, towerWeight_zero, Nat.mul_zero, Nat.zero_add] at hm1; omega
      · exact Nat.one_pos
    exact ⟨Nat.zero_le _, fun heq => by simp [cfWeight] at heq; omega⟩
  · have hpos_cw : 0 < cw.steps.length := Nat.pos_of_ne_zero h0
    set g := greedyFactorize cw; have hg_ne : g ≠ [] := fun h => h0 ((greedyFactorize_eq_nil_iff cw).mp h)
    have hspec := greedyFactorize_segments_spec cw; have hnice := greedyFactorize_nice cw
    have halp_sub := wordAlph_subset_of_sublist hsub
    have hp_wlen : 0 < pSeg.walk.word.length := by rw [NFAWalk.word_length]; exact hp_pos
    have hcp : 0 < (wordAlph pSeg.walk.word).card := by
      rw [Finset.card_pos]; cases hw : pSeg.walk.word with
      | nil => rw [hw] at hp_wlen; simp at hp_wlen
      | cons a _ => exact ⟨a, mem_wordAlph.mpr List.mem_cons_self⟩
    have hsw : segWeight n pSeg = towerWeight n (wordAlph pSeg.walk.word).card := by simp [segWeight, hc]
    rw [hsw]; rcases Nat.lt_trichotomy g.length 1 with hlt1 | heq1 | hgt1
    · exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hg_ne
    · obtain ⟨seg', hseg'⟩ := List.length_eq_one_iff.mp heq1
      have hseg_mem : seg' ∈ g := by rw [hseg']; exact List.mem_cons_self
      have hword_eq : seg'.walk.word = cw.word := by
        have hf : (g.map (·.walk.word)).flatten = cw.word := hspec.1; rw [hseg'] at hf; simpa using hf
      by_cases hsc : seg'.isCycle = true
      · have hcw_le : cfWeight n g = towerWeight n (wordAlph seg'.walk.word).card := by
          simp [cfWeight, hseg', segWeight, hsc]
        have hcard_le : (wordAlph seg'.walk.word).card ≤ (wordAlph pSeg.walk.word).card := by
          rw [hword_eq]; exact Finset.card_le_card halp_sub
        refine ⟨hcw_le ▸ towerWeight_mono_right n hcard_le, fun heq => ?_⟩; rw [hcw_le] at heq
        have hcard_eq : (wordAlph seg'.walk.word).card = (wordAlph pSeg.walk.word).card := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.ne_of_lt (towerWeight_strictMono_right hn_pos hlt) heq
          · omega
        exact ⟨seg', hseg', by simp [segKey, hsc, hc,
          Finset.eq_of_subset_of_card_le (hword_eq ▸ halp_sub) (le_of_eq hcard_eq.symm)]⟩
      · have hscf : seg'.isCycle = false := Bool.eq_false_iff.mpr hsc
        have hcw_eq1 : cfWeight n g = 1 := by simp [cfWeight, hseg', segWeight, hscf]
        have hne_end := ((hspec.2 seg' hseg_mem).2.2 hscf).2
        have hcard2 : 2 ≤ Fintype.card Q_c := by
          by_contra hlt2; exact hne_end ((Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim _ _)
        have hm1 := towerWeight_mono_right n hcp
        simp only [towerWeight_succ, towerWeight_zero, Nat.mul_zero, Nat.zero_add] at hm1; omega
    · set m := (wordAlph pSeg.walk.word).card - 1
      have hsum_le := cfWeight_le_of_seg_bound (n := n) (m := m) g fun seg hmem => by
        by_cases hsc : seg.isCycle = true
        · simp only [segWeight, hsc, ↓reduceIte]
          have hlt_c := lt_of_lt_of_le (Finset.card_lt_card (hnice.2.2 hgt1 seg hmem hsc))
            (Finset.card_le_card halp_sub)
          exact towerWeight_mono_right n (by omega)
        · simp [segWeight, Bool.eq_false_iff.mpr hsc]
      have hlt_tw : cfWeight n g < towerWeight n (wordAlph pSeg.walk.word).card := by
        rw [(Nat.sub_add_cancel hcp).symm, towerWeight_succ]
        have h1 : g.countP (·.isCycle) ≤ n := hnice.1.trans hn_card
        have h2 : g.countP (!·.isCycle) ≤ n - 1 := hnice.2.1.trans (Nat.sub_le_sub_right hn_card 1)
        have hmul : g.countP (·.isCycle) * towerWeight n m ≤ n * towerWeight n m := Nat.mul_le_mul_right _ h1
        calc cfWeight n g ≤ g.countP (·.isCycle) * towerWeight n m + g.countP (!·.isCycle) := hsum_le
          _ ≤ n * towerWeight n m + (n - 1) := by omega
          _ < n * towerWeight n m + n := by omega
      exact ⟨le_of_lt hlt_tw, fun heq => by omega⟩
  · have hpf : pSeg.isCycle = false := Bool.eq_false_iff.mpr hc
    have hcw1 : cw.steps.length = 1 := by
      have := hsub.length_le; simp only [NFAWalk.word_length] at this; have := hp_let hpf; omega
    have hword_eq : cw.word = pSeg.walk.word := List.Sublist.eq_of_length hsub (by simp [hcw1, hp_let hpf])
    exact ⟨by simp [cfWeight, segWeight, hpf], fun _ => ⟨{ walk := cw, isCycle := false }, rfl,
      by simp [segKey, hpf, hword_eq]⟩⟩

private theorem cfWeight_flatten_zip_le {Q_p Q_c α : Type} [DecidableEq α] (n : ℕ)
    (f : FactorSeg Q_p α × NFAWalk Q_c α → List (FactorSeg Q_c α)) :
    ∀ (ps : List (FactorSeg Q_p α)) (cws : List (NFAWalk Q_c α)) (hlen : ps.length = cws.length),
      (∀ (j : ℕ) (hj : j < ps.length), cfWeight n (f (ps[j], cws[j]'(hlen ▸ hj))) ≤ segWeight n ps[j]) →
      (∀ (j : ℕ) (hj : j < ps.length), cfWeight n (f (ps[j], cws[j]'(hlen ▸ hj))) = segWeight n ps[j] →
        ∃ seg', f (ps[j], cws[j]'(hlen ▸ hj)) = [seg'] ∧ segKey seg' = segKey ps[j]) →
      cfWeight n (((ps.zip cws).map f).flatten) ≤ cfWeight n ps ∧
      (cfWeight n (((ps.zip cws).map f).flatten) = cfWeight n ps →
        (((ps.zip cws).map f).flatten).map segKey = ps.map segKey) := by
  intro ps; induction ps with
  | nil => intro cws hlen _ _; cases cws with | nil => simp [cfWeight] | cons _ _ => simp at hlen
  | cons p ps ih =>
      intro cws hlen hle heq_fn; cases cws with
      | nil => simp at hlen
      | cons cw cws =>
          have hle0 := hle 0 (by simp); dsimp only [List.getElem_cons_zero] at hle0
          have htail := ih cws (by simpa using hlen) (fun j hj => hle (j + 1) (by simpa using hj))
            (fun j hj => heq_fn (j + 1) (by simpa using hj))
          have hsum_app : ∀ a b : List (FactorSeg Q_c α), cfWeight n (a ++ b) = cfWeight n a + cfWeight n b := by
            simp [cfWeight]
          simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
          rw [hsum_app, show cfWeight n (p :: ps) = segWeight n p + cfWeight n ps by simp [cfWeight]]
          refine ⟨by omega, fun heq_tot => ?_⟩
          have h0_eq : cfWeight n (f (p, cw)) = segWeight n p := by omega
          have htail_eq : (((ps.zip cws).map f).flatten).map segKey = ps.map segKey := htail.2 (by omega)
          obtain ⟨seg', hseg', hk'⟩ := heq_fn 0 (by simp) h0_eq
          dsimp only [List.getElem_cons_zero] at hseg' hk'
          rw [List.map_append, hseg', List.map_cons, List.map_nil, List.singleton_append, hk', htail_eq]

/-- Refines a `ChainValid` factorization `parent` into a `ChainValid` factorization `child`
for a sublist word accepted by `N_c`. -/
theorem refineChain_step {Q_p Q_c α : Type} [Fintype Q_c] [DecidableEq Q_p] [DecidableEq Q_c] [DecidableEq α]
    {N_p : RS59NFA Q_p α} {N_c : RS59NFA Q_c α} {n : ℕ} (hn_card : Fintype.card Q_c ≤ n) (hn_pos : 1 ≤ n)
    {parent : List (FactorSeg Q_p α)} (hp : ChainValid N_p parent)
    {w_c : NFAWalk Q_c α} (hw_acc : w_c.IsAccepting N_c)
    (hsub : w_c.word <+ (parent.map (·.walk.word)).flatten) :
    ∃ child : List (FactorSeg Q_c α), ChainValid N_c child ∧
      (child.map (·.walk.word)).flatten = w_c.word ∧ cfWeight n child ≤ cfWeight n parent ∧
      (cfWeight n child = cfWeight n parent → child.map segKey = parent.map segKey) := by
  obtain ⟨_, _, _, _, _, hp_segs⟩ := hp
  obtain ⟨subwords, hsw_len0, hsw_flat, hsw_sub⟩ :=
    sublist_partition_of_flatten (parent.map (·.walk.word)) w_c.word hsub
  have hsw_len : subwords.length = parent.length := by simpa [List.length_map] using hsw_len0
  have hsum : (subwords.map List.length).sum = w_c.steps.length := by
    rw [← List.length_flatten, hsw_flat, NFAWalk.word_length]
  set cws := splitWalkBy w_c (subwords.map List.length)
  have hcws_spec := splitWalkBy_spec (subwords.map List.length) w_c hsum hw_acc.2.1
  have hcws_words := splitWalkBy_word_eq subwords w_c hsw_flat
  have hcws_len : cws.length = parent.length := by simp [cws, hsw_len]
  set pairs := parent.zip cws
  have hpairs_len : pairs.length = parent.length := by simp [pairs, hcws_len]
  set child := (pairs.map (fun pr => refineBlock pr.1 pr.2)).flatten
  have hcws_getWord : ∀ (j : ℕ) (hj : j < parent.length),
      (cws[j]'(hcws_len ▸ hj)).word = subwords[j]'(hsw_len ▸ hj) := by
    intro j hj; have h1 := congrArg (fun l : List (List α) => l[j]?) hcws_words
    rw [List.getElem?_map, List.getElem?_eq_getElem (hcws_len ▸ hj),
      List.getElem?_eq_getElem (hsw_len ▸ hj)] at h1
    exact Option.some.inj h1
  refine ⟨child, ?_, ?_, ?_⟩
  · have hchain_walks : ChainWalks child w_c.start w_c.finish := by
      apply flatten_blocks_chainWalks (fun pr => refineBlock pr.1 pr.2)
        (fun pr => refineBlock_chainWalks pr.1 pr.2)
      · intro hnil; have hc_len0 : cws.length = 0 := by
          have hp0 : pairs.length = 0 := by rw [hnil]; rfl
          omega
        have hsw0 : subwords = [] := List.eq_nil_of_length_eq_zero (by simpa [cws] using hc_len0)
        have hw0 : w_c.steps.length = 0 := by rw [← hsum, hsw0]; rfl
        simp [NFAWalk.finish, List.eq_nil_of_length_eq_zero hw0]
      · intro hne; have hc_ne : cws ≠ [] := fun h => by simp [pairs, h] at hne
        have h0_pairs : 0 < pairs.length := List.length_pos_of_ne_nil hne
        have hc0 : (pairs.head hne).2 = cws.head hc_ne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [pairs]
        have hlast_pairs : (pairs.getLast hne).2 = cws.getLast hc_ne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp [pairs, hcws_len, hpairs_len]
        rw [hc0, hlast_pairs]; exact hcws_spec.2.1 hc_ne
      · intro i hi; simp only [pairs, List.getElem_zip]
        exact hcws_spec.2.2 i (by dsimp only [cws] at hcws_len; omega)
    refine ⟨w_c.start, w_c.finish, hw_acc.1, hw_acc.2.2, hchain_walks, fun seg hmem => ?_⟩
    obtain ⟨_, hpr_mem, hseg_in⟩ := List.mem_flatten.mp hmem
    obtain ⟨pr', hpr'_mem, rfl⟩ := List.mem_map.mp hpr_mem
    obtain ⟨j, hj_pairs, hj_eq⟩ := List.mem_iff_getElem.mp hpr'_mem
    have hj_p : j < parent.length := by omega
    have hcw_val : pr'.2.IsValid N_c := by
      have hv := (hcws_spec.1 j (by simpa [List.length_map, hsw_len] using hj_p)).2
      rw [← hj_eq]; simpa [pairs, cws] using hv
    unfold refineBlock at hseg_in; split_ifs at hseg_in with h0 hc
    · simp at hseg_in
    · have hseg_sp := (greedyFactorize_segments_spec pr'.2).2 seg hseg_in
      exact ⟨greedyFactorize_isValid hcw_val seg hseg_in, hseg_sp.1, hseg_sp.2.1, fun hf => (hseg_sp.2.2 hf).1⟩
    · simp only [List.mem_singleton] at hseg_in; subst hseg_in
      have hp_mem : pr'.1 ∈ parent := by
        rw [← hj_eq]; simp only [pairs, List.getElem_zip]; exact List.getElem_mem hj_p
      have hp_let := (hp_segs pr'.1 hp_mem).2.2.2 (Bool.eq_false_iff.mpr hc)
      have hsub_j : pr'.2.word <+ pr'.1.walk.word := by
        rw [← hj_eq]; simp only [pairs, List.getElem_zip, hcws_getWord j hj_p]
        have hs0 := hsw_sub j (by simp [hj_p]); simp only [List.getElem_map] at hs0; exact hs0
      have hlen_le := hsub_j.length_le; simp only [NFAWalk.word_length] at hlen_le
      exact ⟨hcw_val, Nat.pos_of_ne_zero h0, fun h => by simp at h,
        fun _ => Nat.le_antisymm (hlen_le.trans hp_let.le) (Nat.pos_of_ne_zero h0)⟩
  · have hmap_w : (pairs.map (fun pr => ((refineBlock pr.1 pr.2).map (·.walk.word)).flatten)) =
        pairs.map (fun pr => pr.2.word) := by congr 1; funext pr; exact refineBlock_word pr.1 pr.2
    have hzip_w : pairs.map (fun pr => pr.2.word) = cws.map (·.word) := by
      have hsnd : pairs.map Prod.snd = cws := List.map_snd_zip (le_of_eq hcws_len); rw [← hsnd, List.map_map]; rfl
    calc (child.map (·.walk.word)).flatten
        = ((pairs.map (fun pr => (refineBlock pr.1 pr.2).map (·.walk.word))).flatten).flatten := by
          dsimp only [child]; rw [List.map_flatten, List.map_map]; rfl
      _ = (pairs.map (fun pr => ((refineBlock pr.1 pr.2).map (·.walk.word)).flatten)).flatten := by
          rw [List.flatten_flatten, List.map_map]; rfl
      _ = w_c.word := by rw [hmap_w, hzip_w, hcws_words, hsw_flat]
  · have hsub_at : ∀ j (hj : j < parent.length), (cws[j]'(hcws_len.symm ▸ hj)).word <+ parent[j].walk.word := by
      intro j hj; rw [hcws_getWord j hj]; have hs0 := hsw_sub j (by simp [hj])
      simp only [List.getElem_map] at hs0; exact hs0
    refine cfWeight_flatten_zip_le n (fun pr => refineBlock pr.1 pr.2) parent cws hcws_len.symm
      (fun j hj => ?_) (fun j hj => ?_)
    · have hp_inv := hp_segs parent[j] (List.getElem_mem hj)
      exact (refineBlock_weight_le hn_card hn_pos hp_inv.2.1 hp_inv.2.2.2 (hsub_at j hj)).1
    · have hp_inv := hp_segs parent[j] (List.getElem_mem hj)
      exact (refineBlock_weight_le hn_card hn_pos hp_inv.2.1 hp_inv.2.2.2 (hsub_at j hj)).2

/-- Repeats a closed walk `c` (`c.start = c.finish`) `m` times. -/
def repeatWalk {Q α : Type} (c : NFAWalk Q α) : ℕ → NFAWalk Q α
  | 0 => ⟨c.start, []⟩
  | m + 1 => c.append (repeatWalk c m)

private theorem repeatWalk_spec {Q α : Type} {N : RS59NFA Q α} {c : NFAWalk Q α}
    (hc_val : c.IsValid N) (hc_loop : c.start = c.finish) (m : ℕ) :
    (repeatWalk c m).IsValid N ∧
    (repeatWalk c m).start = c.start ∧
    (repeatWalk c m).finish = c.start ∧
    (repeatWalk c m).word = (List.replicate m c.word).flatten := by
  induction m with
  | zero => exact ⟨trivial, rfl, rfl, rfl⟩
  | succ m ih =>
      refine ⟨NFAWalk.isValid_append hc_val ih.1 (hc_loop.symm.trans ih.2.1.symm), rfl,
        (NFAWalk.append_finish (hc_loop.symm.trans ih.2.1.symm)).trans ih.2.2.1, ?_⟩
      simp [repeatWalk, NFAWalk.append_word, ih.2.2.2, List.replicate_succ]

private theorem sublist_replicate_of_alph {α : Type} [DecidableEq α]
    {y c : List α} (hsub : wordAlph y ⊆ wordAlph c) :
    ∀ {m : ℕ}, y.length ≤ m → y <+ (List.replicate m c).flatten := by
  induction y with
  | nil => intro m _; exact List.nil_sublist _
  | cons a y' ih =>
      intro m hm
      cases m with
      | zero => simp at hm
      | succ m =>
          have ha_mem : a ∈ c := mem_wordAlph.mp (hsub (mem_wordAlph.mpr List.mem_cons_self))
          have hy'_sub : y' <+ (List.replicate m c).flatten :=
            ih (fun z hz => hsub (mem_wordAlph.mpr (List.mem_cons_of_mem _ (mem_wordAlph.mp hz))))
              (by simp at hm; omega)
          rw [List.replicate_succ, List.flatten_cons]
          exact (List.singleton_sublist.mpr ha_mem).append hy'_sub

/-- Pumps a cycle segment `m` times (or keeps a 1-letter segment unchanged). -/
noncomputable def pumpSeg {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (seg : FactorSeg Q α) (m : ℕ) : NFAWalk Q α :=
  if hc : seg.isCycle = true ∧ IsCycleStep seg.walk then
    let i := Classical.choose hc.2.2
    let j := Classical.choose (Classical.choose_spec hc.2.2)
    (seg.walk.take i).append ((repeatWalk (seg.walk.slice i j) m).append (seg.walk.drop j))
  else seg.walk

private theorem pumpSeg_spec {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {N : RS59NFA Q α} {seg : FactorSeg Q α}
    (hval : seg.walk.IsValid N)
    (hcyc_imp : seg.isCycle = true → IsCycleStep seg.walk)
    (_hlet_imp : seg.isCycle = false → seg.walk.steps.length = 1) (m : ℕ) :
    (pumpSeg seg m).IsValid N ∧
    (pumpSeg seg m).start = seg.walk.start ∧
    (pumpSeg seg m).finish = seg.walk.finish ∧
    wordAlph (pumpSeg seg m).word ⊆ wordAlph seg.walk.word ∧
    (seg.isCycle = false → (pumpSeg seg m).word = seg.walk.word) ∧
    (seg.isCycle = true → ∀ y, wordAlph y ⊆ wordAlph seg.walk.word → y.length ≤ m →
      y <+ (pumpSeg seg m).word) := by
  unfold pumpSeg
  split_ifs with hcond
  · set i := Classical.choose hcond.2.2
    have hsp1 := Classical.choose_spec hcond.2.2
    set j := Classical.choose hsp1
    obtain ⟨hij, hj, heq, halp⟩ := Classical.choose_spec hsp1
    have hci : seg.walk.stateAt i = seg.walk.stateAt j := heq
    set cyc := seg.walk.slice i j
    have hcyc_start : cyc.start = seg.walk.stateAt i := by simp [cyc, NFAWalk.slice, NFAWalk.drop, NFAWalk.take]
    have hcyc_fin : cyc.finish = seg.walk.stateAt j := by
      have hlen_c : cyc.steps.length = j - i := by
        simp [cyc, NFAWalk.slice, NFAWalk.drop, NFAWalk.take, List.length_take, List.length_drop]
        omega
      rw [← cyc.stateAt_length, hlen_c, seg.walk.slice_stateAt (by omega) hj,
        Nat.add_sub_cancel' (le_of_lt hij)]
    have hcyc_val : cyc.IsValid N := seg.walk.isValid_slice (le_of_lt hij) hj hval
    have hrep := repeatWalk_spec hcyc_val (hcyc_start.trans (hci.trans hcyc_fin.symm)) m
    have htake_fin : (seg.walk.take i).finish = ((repeatWalk cyc m).append (seg.walk.drop j)).start := by
      rw [seg.walk.take_finish (le_trans (le_of_lt hij) hj)]; exact (hrep.2.1.trans hcyc_start).symm
    have hrep_drop : (repeatWalk cyc m).finish = (seg.walk.drop j).start := by
      rw [hrep.2.2.1, hcyc_start, hci]; rfl
    have happ2_val := NFAWalk.isValid_append hrep.1 (NFAWalk.isValid_drop hj hval) hrep_drop
    have happ2_fin := (NFAWalk.append_finish hrep_drop).trans (seg.walk.drop_finish hj)
    refine ⟨NFAWalk.isValid_append (NFAWalk.isValid_take i hval) happ2_val htake_fin, rfl,
      (NFAWalk.append_finish htake_fin).trans happ2_fin, ?_, fun hf => absurd hcond.1 (by simp [hf]),
      fun _ y hy_sub hy_len => ?_⟩
    · simp only [NFAWalk.append_word, wordAlph_append]; rw [hrep.2.2.2]
      have h1 : wordAlph (seg.walk.take i).word ⊆ wordAlph seg.walk.word := by
        rw [NFAWalk.take_word]; exact wordAlph_subset_of_sublist (List.take_sublist _ _)
      have h2 : wordAlph (List.replicate m cyc.word).flatten ⊆ wordAlph seg.walk.word := by
        intro a ha; obtain ⟨blk, hblk, ha_blk⟩ := List.mem_flatten.mp (mem_wordAlph.mp ha)
        rw [List.eq_of_mem_replicate hblk] at ha_blk; exact halp ▸ mem_wordAlph.mpr ha_blk
      have h3 : wordAlph (seg.walk.drop j).word ⊆ wordAlph seg.walk.word := by
        rw [NFAWalk.drop_word]; exact wordAlph_subset_of_sublist (List.drop_sublist _ _)
      exact Finset.union_subset h1 (Finset.union_subset h2 h3)
    · have hy_rep : y <+ (repeatWalk cyc m).word := by
        rw [hrep.2.2.2]; exact sublist_replicate_of_alph (halp ▸ hy_sub) hy_len
      simp only [NFAWalk.append_word]
      exact List.sublist_append_of_sublist_right (List.Sublist.trans hy_rep (List.sublist_append_left _ _))
  · refine ⟨hval, rfl, rfl, Finset.Subset.refl _, fun _ => rfl, fun hc => absurd ⟨hc, hcyc_imp hc⟩ hcond⟩

private theorem pumpConcat_spec {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {N : RS59NFA Q α} {segs : List (FactorSeg Q α)} (hc : ChainValid N segs) (m : ℕ) :
    ∃ w : NFAWalk Q α, w.IsAccepting N ∧ w.word = (segs.map (fun s => (pumpSeg s m).word)).flatten := by
  obtain ⟨qs, qe, hqs, hqe, hchain, hsegs⟩ := hc
  have hgen : ∀ (l : List (FactorSeg Q α)) (a b : Q), ChainWalks l a b →
      (∀ s ∈ l, s.walk.IsValid N ∧ 0 < s.walk.steps.length ∧
        (s.isCycle = true → IsCycleStep s.walk) ∧ (s.isCycle = false → s.walk.steps.length = 1)) →
      ∃ w : NFAWalk Q α, w.IsValid N ∧ w.start = a ∧ w.finish = b ∧
        w.word = (l.map (fun s => (pumpSeg s m).word)).flatten := by
    intro l; induction l with
    | nil => intro a b hcw _; exact ⟨⟨a, []⟩, trivial, rfl, hcw.1 rfl, rfl⟩
    | cons s rest ih =>
        intro a b hcw hs_inv
        have hs0 := hs_inv s List.mem_cons_self; have hps := pumpSeg_spec hs0.1 hs0.2.2.1 hs0.2.2.2 m
        have hrest_cw : ChainWalks rest s.walk.finish b := by
          refine ⟨fun hr => by subst hr; exact (hcw.2.1 (by simp)).2, fun hr => ?_,
            fun i hi => hcw.2.2 (i + 1) (by simpa using hi)⟩
          cases rest with | nil => exact absurd rfl hr | cons _ _ =>
            exact ⟨(hcw.2.2 0 (by simp)).symm, by simpa [List.getLast_cons hr] using (hcw.2.1 (by simp)).2⟩
        obtain ⟨w_r, hwr_val, hwr_s, hwr_f, hwr_w⟩ :=
          ih s.walk.finish b hrest_cw fun x hx => hs_inv x (List.mem_cons_of_mem _ hx)
        exact ⟨(pumpSeg s m).append w_r,
          NFAWalk.isValid_append hps.1 hwr_val (hps.2.2.1.trans hwr_s.symm),
          hps.2.1.trans (hcw.2.1 (by simp)).1,
          (NFAWalk.append_finish (hps.2.2.1.trans hwr_s.symm)).trans hwr_f, by simp [hwr_w]⟩
  obtain ⟨w, hw_val, hw_s, hw_f, hw_w⟩ := hgen segs qs qe hchain hsegs
  exact ⟨w, ⟨hw_s ▸ hqs, hw_val, hw_f ▸ hqe⟩, hw_w⟩

private theorem le_sum_of_mem_nat : ∀ {x : ℕ} {l : List ℕ}, x ∈ l → x ≤ l.sum
  | _, [], h => by simp at h
  | x, y :: ys, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · simp
      · have := le_sum_of_mem_nat hmem; simp; omega

/-- Aligned chains `(segs₀, segs₁)` with matching `(isCycle, wordAlph)` signatures induce an
infinite subsequence tower between `N₀` and `N₁`. -/
theorem inf_tower_of_aligned_chain {Q₀ Q₁ α : Type} [DecidableEq Q₀] [DecidableEq Q₁] [DecidableEq α]
    {N₀ : RS59NFA Q₀ α} {N₁ : RS59NFA Q₁ α}
    {segs₀ : List (FactorSeg Q₀ α)} {segs₁ : List (FactorSeg Q₁ α)}
    (h0 : ChainValid N₀ segs₀) (h1 : ChainValid N₁ segs₁)
    (hkey : segs₀.map segKey = segs₁.map segKey) : HasInfSubseqTower N₀.accepts N₁.accepts := by
  classical
  have h0' := h0; obtain ⟨_, _, _, _, _, hsegs₀⟩ := h0'
  have h1' := h1; obtain ⟨_, _, _, _, _, hsegs₁⟩ := h1'
  let stepWords : ℕ → List (List α) := Nat.rec (segs₀.map fun s => (pumpSeg s 1).word) fun t prev =>
    let m := prev.flatten.length + 1
    if (t + 1) % 2 = 0 then segs₀.map fun s => (pumpSeg s m).word
    else segs₁.map fun s => (pumpSeg s m).word
  have hlen_eq : segs₀.length = segs₁.length := by have := congrArg List.length hkey; simpa using this
  have hlen_sw : ∀ t, (stepWords t).length = segs₀.length := by
    intro t; induction t with
    | zero => simp [stepWords]
    | succ t _ => simp only [stepWords]; split_ifs <;> simp [hlen_eq]
  have hkey_j : ∀ j (hj : j < segs₀.length), segKey segs₀[j] = segKey (segs₁[j]'(hlen_eq ▸ hj)) := fun j hj => by
    simpa [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hlen_eq ▸ hj)] using
      congrArg (fun l => l[j]?) hkey
  have hstep_inv : ∀ t : ℕ, (t % 2 = 0 → N₀.accepts (stepWords t).flatten) ∧
      (t % 2 = 1 → N₁.accepts (stepWords t).flatten) ∧ ∀ (j : ℕ) (hj : j < segs₀.length),
      wordAlph ((stepWords t)[j]'(by rw [hlen_sw]; exact hj)) ⊆ wordAlph segs₀[j].walk.word ∧
      (segs₀[j].isCycle = false → (stepWords t)[j]'(by rw [hlen_sw]; exact hj) = segs₀[j].walk.word) := by
    intro t; induction t with
    | zero =>
        obtain ⟨w, hw_acc, hw_w⟩ := pumpConcat_spec h0 1
        refine ⟨fun _ => (NFAWalk.accepts_iff_exists_walk N₀ _).mpr ⟨w, hw_acc, hw_w⟩,
          fun h => by omega, fun j hj => ?_⟩
        have hs0 := hsegs₀ segs₀[j] (List.getElem_mem hj); have hps := pumpSeg_spec hs0.1 hs0.2.2.1 hs0.2.2.2 1
        simpa [stepWords] using ⟨hps.2.2.2.1, hps.2.2.2.2.1⟩
    | succ t _ =>
        set m := (stepWords t).flatten.length + 1
        have hsw_succ : stepWords (t + 1) = if (t + 1) % 2 = 0 then segs₀.map (fun s => (pumpSeg s m).word)
            else segs₁.map (fun s => (pumpSeg s m).word) := rfl
        by_cases he : (t + 1) % 2 = 0
        · obtain ⟨w, hw_acc, hw_w⟩ := pumpConcat_spec h0 m
          refine ⟨fun _ => (NFAWalk.accepts_iff_exists_walk N₀ _).mpr ⟨w, hw_acc, by simpa [hsw_succ, he] using hw_w⟩,
            fun ho => by omega, fun j hj => ?_⟩
          have hs0 := hsegs₀ segs₀[j] (List.getElem_mem hj); have hps := pumpSeg_spec hs0.1 hs0.2.2.1 hs0.2.2.2 m
          simpa [hsw_succ, he] using ⟨hps.2.2.2.1, hps.2.2.2.2.1⟩
        · obtain ⟨w, hw_acc, hw_w⟩ := pumpConcat_spec h1 m
          refine ⟨fun he' => by omega, fun _ => (NFAWalk.accepts_iff_exists_walk N₁ _).mpr
            ⟨w, hw_acc, by simpa [hsw_succ, he] using hw_w⟩, fun j hj => ?_⟩
          have hs1 := hsegs₁ (segs₁[j]'(hlen_eq ▸ hj)) (List.getElem_mem _)
          have hps := pumpSeg_spec hs1.1 hs1.2.2.1 hs1.2.2.2 m
          have halp_j : wordAlph (segs₁[j]'(hlen_eq ▸ hj)).walk.word = wordAlph segs₀[j].walk.word := by
            simpa [segKey] using (congrArg Prod.snd (hkey_j j hj)).symm
          have hcyc_j : (segs₁[j]'(hlen_eq ▸ hj)).isCycle = segs₀[j].isCycle := by
            simpa [segKey] using (congrArg Prod.fst (hkey_j j hj)).symm
          simp only [hsw_succ, he, ↓reduceIte, List.getElem_map]
          refine ⟨halp_j ▸ hps.2.2.2.1, fun hf => ?_⟩
          have h1w : (segs₁[j]'(hlen_eq ▸ hj)).walk.word = segs₀[j].walk.word := by
            have hl1 := hs1.2.2.2 (hcyc_j.trans hf); have hl0 := (hsegs₀ segs₀[j] (List.getElem_mem hj)).2.2.2 hf
            cases hw1 : (segs₁[j]'(hlen_eq ▸ hj)).walk.word with
            | nil => exact False.elim (by have h := hl1; rw [← NFAWalk.word_length, hw1] at h; simp at h)
            | cons a r1 => cases hw0 : segs₀[j].walk.word with
              | nil => exact False.elim (by have h := hl0; rw [← NFAWalk.word_length, hw0] at h; simp at h)
              | cons b r0 =>
                  have hr1 : r1 = [] := List.eq_nil_of_length_eq_zero (by
                    have h := congrArg List.length hw1; rw [NFAWalk.word_length, hl1] at h
                    simp only [List.length_cons] at h; omega)
                  have hr0 : r0 = [] := List.eq_nil_of_length_eq_zero (by
                    have h := congrArg List.length hw0; rw [NFAWalk.word_length, hl0] at h
                    simp only [List.length_cons] at h; omega)
                  subst hr1 hr0
                  have ha : a ∈ [b] := by
                    rw [← mem_wordAlph, ← hw0, ← halp_j, hw1]; exact mem_wordAlph.mpr List.mem_cons_self
                  rw [List.mem_singleton.mp ha]
          exact (hps.2.2.2.2.1 (hcyc_j.trans hf)).trans h1w
  have hsub_step : ∀ t : ℕ, (stepWords t).flatten <+ (stepWords (t + 1)).flatten := by
    intro t; have hlt_t := hstep_inv t; have hlt_t1 := hstep_inv (t + 1)
    have hfl : ∀ (l₁ l₂ : List (List α)) (hl : l₁.length = l₂.length),
        (∀ j (hj : j < l₁.length), l₁[j] <+ l₂[j]'(hl ▸ hj)) → l₁.flatten <+ l₂.flatten := by
      intro l₁; induction l₁ with
      | nil => intro l₂ hl _; cases l₂ with | nil => exact List.Sublist.refl _ | cons _ _ => simp at hl
      | cons _ l₁ ihl => intro l₂ hl hb; cases l₂ with
        | nil => simp at hl
        | cons _ l₂ =>
            simp only [List.flatten_cons]
            exact (hb 0 (by simp)).append (ihl l₂ (by simpa using hl) fun j hj => hb (j + 1) (by simpa using hj))
    refine hfl _ _ ((hlen_sw t).trans (hlen_sw (t + 1)).symm) fun j hj => ?_
    have hj' : j < segs₀.length := (hlen_sw t) ▸ hj
    have hmem_len : ((stepWords t)[j]'(hlen_sw t ▸ hj')).length ≤ (stepWords t).flatten.length + 1 := by
      have hle_s : ((stepWords t)[j]'(hlen_sw t ▸ hj')).length ≤ (stepWords t).flatten.length := by
        rw [List.length_flatten]; exact le_sum_of_mem_nat (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
      omega
    by_cases hcf : segs₀[j].isCycle = false
    · rw [(hlt_t.2.2 j hj').2 hcf, (hlt_t1.2.2 j hj').2 hcf]
    · have hct : segs₀[j].isCycle = true := Bool.eq_true_of_not_eq_false hcf
      set m := (stepWords t).flatten.length + 1
      have hsw_succ : stepWords (t + 1) =
          if (t + 1) % 2 = 0 then segs₀.map (fun s => (pumpSeg s m).word)
          else segs₁.map (fun s => (pumpSeg s m).word) := rfl
      by_cases he : (t + 1) % 2 = 0
      · have hs0 := hsegs₀ segs₀[j] (List.getElem_mem hj'); have hps := pumpSeg_spec hs0.1 hs0.2.2.1 hs0.2.2.2 m
        simpa [hsw_succ, he] using hps.2.2.2.2.2 hct _ (hlt_t.2.2 j hj').1 hmem_len
      · have hs1 := hsegs₁ (segs₁[j]'(hlen_eq ▸ hj')) (List.getElem_mem _)
        have hps := pumpSeg_spec hs1.1 hs1.2.2.1 hs1.2.2.2 m
        have halp_j : wordAlph segs₀[j].walk.word = wordAlph (segs₁[j]'(hlen_eq ▸ hj')).walk.word := by
          simpa [segKey] using congrArg Prod.snd (hkey_j j hj')
        have hcyc_j : (segs₁[j]'(hlen_eq ▸ hj')).isCycle = true := by
          simpa [segKey, hct] using (congrArg Prod.fst (hkey_j j hj')).symm
        simpa [hsw_succ, he] using hps.2.2.2.2.2 hcyc_j _ (halp_j ▸ (hlt_t.2.2 j hj').1) hmem_len
  by_cases hnon_disj : ∃ w, N₀.accepts w ∧ N₁.accepts w
  · rcases hnon_disj with ⟨w, hw0, hw1⟩
    exact ⟨fun _ => w, Or.inl hw0, fun _ => ⟨List.Sublist.refl _, fun _ => hw1, fun _ => hw0⟩⟩
  · refine ⟨fun t => (stepWords t).flatten, Or.inl ((hstep_inv 0).1 rfl),
      fun t => ⟨hsub_step t, fun hN0 => ?_, fun hN1 => ?_⟩⟩
    · rcases Nat.mod_two_eq_zero_or_one t with he | ho
      · exact (hstep_inv (t + 1)).2.1 (by omega)
      · exact (hnon_disj ⟨_, hN0, (hstep_inv t).2.1 ho⟩).elim
    · rcases Nat.mod_two_eq_zero_or_one t with he | ho
      · exact (hnon_disj ⟨_, (hstep_inv t).1 he, hN1⟩).elim
      · exact (hstep_inv (t + 1)).1 (by omega)

/-- Any walk `w` in an `RS59NFA Q α` with `|Q| ≤ n` (`1 ≤ n`) has greedy cyclic weight at most
`towerWeight n |α|`. -/
theorem greedyFactorize_cfWeight_le_towerWeight {Q α : Type} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] {n : ℕ} (hn_card : Fintype.card Q ≤ n) (hn_pos : 1 ≤ n)
    (w : NFAWalk Q α) : cfWeight n (greedyFactorize w) ≤ towerWeight n (Fintype.card α) := by
  set g := greedyFactorize w; have hspec := greedyFactorize_segments_spec w; have hnice := greedyFactorize_nice w
  rcases Nat.lt_trichotomy g.length 1 with hlt1 | heq1 | hgt1
  · simp [cfWeight, List.eq_nil_of_length_eq_zero (by omega : g.length = 0)]
  · obtain ⟨seg, hseg⟩ := List.length_eq_one_iff.mp heq1
    have hmem : seg ∈ greedyFactorize w := by change seg ∈ g; rw [hseg]; exact List.mem_cons_self
    by_cases hsc : seg.isCycle = true
    · have hcf : cfWeight n g = towerWeight n (wordAlph seg.walk.word).card := by
        simp [cfWeight, hseg, segWeight, hsc]
      exact hcf ▸ towerWeight_mono_right n (Finset.card_le_univ _)
    · have hsf : seg.isCycle = false := Bool.eq_false_iff.mpr hsc
      have hcf : cfWeight n g = 1 := by simp [cfWeight, hseg, segWeight, hsf]
      have hpos_len := (hspec.2 seg hmem).1
      have hcard_pos : 1 ≤ Fintype.card α := by
        cases hw : seg.walk.word with
        | nil => exact False.elim (Nat.ne_of_gt hpos_len (by rw [← NFAWalk.word_length, hw]; rfl))
        | cons a _ => exact Finset.card_pos.mpr ⟨a, Finset.mem_univ a⟩
      have hm1 := towerWeight_mono_right n hcard_pos
      simp only [towerWeight_succ, towerWeight_zero, Nat.mul_zero, Nat.zero_add] at hm1; omega
  · have hpos_g : g ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos_w : 0 < w.steps.length := by
      by_contra h0; exact hpos_g ((greedyFactorize_eq_nil_iff w).mpr (by omega))
    have hcard_pos : 1 ≤ Fintype.card α := by
      cases hw : w.word with
      | nil => exact False.elim (Nat.ne_of_gt hpos_w (by rw [← NFAWalk.word_length, hw]; rfl))
      | cons a _ => exact Finset.card_pos.mpr ⟨a, Finset.mem_univ a⟩
    set m := Fintype.card α - 1
    have hsum_le := cfWeight_le_of_seg_bound (n := n) (m := m) g fun seg hmem => by
      by_cases hsc : seg.isCycle = true
      · simp only [segWeight, hsc, ↓reduceIte]
        have hlt_c := lt_of_lt_of_le (Finset.card_lt_card (hnice.2.2 hgt1 seg hmem hsc)) (Finset.card_le_univ _)
        exact towerWeight_mono_right n (by omega)
      · simp [segWeight, Bool.eq_false_iff.mpr hsc]
    have h1 : g.countP (·.isCycle) ≤ n := hnice.1.trans hn_card
    have h2 : g.countP (!·.isCycle) ≤ n - 1 := hnice.2.1.trans (Nat.sub_le_sub_right hn_card 1)
    have hmul : g.countP (·.isCycle) * towerWeight n m ≤ n * towerWeight n m := Nat.mul_le_mul_right _ h1
    have htw_eq : towerWeight n (Fintype.card α) = n * towerWeight n m + n := by
      rw [← towerWeight_succ, Nat.sub_add_cancel hcard_pos]
    calc cfWeight n g ≤ g.countP (·.isCycle) * towerWeight n m + g.countP (!·.isCycle) := hsum_le
      _ ≤ n * towerWeight n m + (n - 1) := by omega
      _ ≤ towerWeight n (Fintype.card α) := by omega

private def ValidChainAt {Q₀ Q₁ α : Type} [DecidableEq Q₀] [DecidableEq Q₁] [DecidableEq α]
    (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) (n : ℕ) : Bool → List α → ℕ → Prop
  | false, word, wt => ∃ segs : List (FactorSeg Q₀ α),
      ChainValid N₀ segs ∧ (segs.map (·.walk.word)).flatten = word ∧ cfWeight n segs = wt
  | true, word, wt => ∃ segs : List (FactorSeg Q₁ α),
      ChainValid N₁ segs ∧ (segs.map (·.walk.word)).flatten = word ∧ cfWeight n segs = wt

private theorem tower_chain_induction {Q₀ Q₁ α : Type}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁] [Fintype α] [DecidableEq α]
    (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) (hno_inf : ¬ HasInfSubseqTower N₀.accepts N₁.accepts) :
    ∀ (ws : List (List α)) (b : Bool) (hne : ws ≠ []),
      (if b then N₁.accepts (ws.head hne) else N₀.accepts (ws.head hne)) →
      IsSubseqTower N₀.accepts N₁.accepts ws →
      ∃ wt, ValidChainAt N₀ N₁ (max 1 (max (Fintype.card Q₀) (Fintype.card Q₁))) b (ws.head hne) wt ∧
        wt + ws.length ≤
          towerWeight (max 1 (max (Fintype.card Q₀) (Fintype.card Q₁))) (Fintype.card α) + 1 := by
  intro ws; induction ws with
  | nil => intro _ hne; exact absurd rfl hne
  | cons w rest ih =>
      intro b _ hhead htow; set n := max 1 (max (Fintype.card Q₀) (Fintype.card Q₁))
      have hn1 : 1 ≤ n := le_max_left _ _
      have hnq0 : Fintype.card Q₀ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
      have hnq1 : Fintype.card Q₁ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
      cases rest with
      | nil => cases b with
        | false =>
            obtain ⟨wk, hacc, rfl⟩ := (NFAWalk.accepts_iff_exists_walk N₀ w).mp hhead
            exact ⟨cfWeight n (greedyFactorize wk), ⟨greedyFactorize wk, greedyFactorize_chainValid hacc,
              (greedyFactorize_segments_spec wk).1, rfl⟩,
              by simpa using Nat.add_le_add_right (greedyFactorize_cfWeight_le_towerWeight hnq0 hn1 wk) 1⟩
        | true =>
            obtain ⟨wk, hacc, rfl⟩ := (NFAWalk.accepts_iff_exists_walk N₁ w).mp hhead
            exact ⟨cfWeight n (greedyFactorize wk), ⟨greedyFactorize wk, greedyFactorize_chainValid hacc,
              (greedyFactorize_segments_spec wk).1, rfl⟩,
              by simpa using Nat.add_le_add_right (greedyFactorize_cfWeight_le_towerWeight hnq1 hn1 wk) 1⟩
      | cons w₂ rest₂ =>
          have hstep0 := htow.2 0 (by simp)
          have hnext_acc : if !b then N₁.accepts w₂ else N₀.accepts w₂ := by
            cases b <;> [exact hstep0.2.1 (by simpa using hhead); exact hstep0.2.2 (by simpa using hhead)]
          obtain ⟨wt₂, hv₂, hbd₂⟩ := ih (!b) (by simp) hnext_acc (isTowerWith_drop 1 htow)
          cases b with
          | false =>
              obtain ⟨segs₁, hc₁, hflat₁, _⟩ := hv₂
              obtain ⟨wk₀, hacc₀, rfl⟩ := (NFAWalk.accepts_iff_exists_walk N₀ w).mp hhead
              obtain ⟨child, hc_c, hflat_c, _, heq_c⟩ :=
                refineChain_step hnq0 hn1 hc₁ hacc₀ (by simpa [hflat₁] using hstep0.1)
              have hlt : cfWeight n child < wt₂ := by
                by_contra hge; exact hno_inf (inf_tower_of_aligned_chain hc_c hc₁ (heq_c (by omega)))
              exact ⟨cfWeight n child, ⟨child, hc_c, hflat_c, rfl⟩, by simp only [List.length_cons] at hbd₂ ⊢; omega⟩
          | true =>
              obtain ⟨segs₀, hc₀, hflat₀, _⟩ := hv₂
              obtain ⟨wk₁, hacc₁, rfl⟩ := (NFAWalk.accepts_iff_exists_walk N₁ w).mp hhead
              obtain ⟨child, hc_c, hflat_c, _, heq_c⟩ :=
                refineChain_step hnq1 hn1 hc₀ hacc₁ (by simpa [hflat₀] using hstep0.1)
              have hlt : cfWeight n child < wt₂ := by
                by_contra hge
                exact hno_inf (hasInfTowerWith_symm (inf_tower_of_aligned_chain hc_c hc₀ (heq_c (by omega))))
              exact ⟨cfWeight n child, ⟨child, hc_c, hflat_c, rfl⟩, by simp only [List.length_cons] at hbd₂ ⊢; omega⟩

/-- **Holub–Masopust–Thomazo (2019), Theorem 1 (Uniform Pure-`Nat` Bound):**
If there is no infinite alternating subsequence tower between `N₀` and `N₁`, every finite
subsequence tower `ws` has height `ws.length ≤ towerWeight (max 1 (max |Q₀| |Q₁|)) |α| + 1`. -/
theorem holubMT19_theorem1 {Q₀ Q₁ α : Type}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁] [Fintype α] [DecidableEq α]
    (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) (hno_inf : ¬ HasInfSubseqTower N₀.accepts N₁.accepts)
    {ws : List (List α)} (htow : IsSubseqTower N₀.accepts N₁.accepts ws) :
    ws.length ≤ towerWeight (max 1 (max (Fintype.card Q₀) (Fintype.card Q₁))) (Fintype.card α) + 1 := by
  cases ws with
  | nil => simp
  | cons w rest =>
      rcases htow.1 (by simp) with h0 | h1
      · obtain ⟨_, _, hbd⟩ := tower_chain_induction N₀ N₁ hno_inf (w :: rest) false (by simp) h0 htow; omega
      · obtain ⟨_, _, hbd⟩ := tower_chain_induction N₀ N₁ hno_inf (w :: rest) true (by simp) h1 htow; omega

/-- **Holub–Masopust–Thomazo (2019), Theorem 1 (Closed-Form Division Corollary, `n ≥ 2`):**
Whenever `2 ≤ n` and `|Q₀|, |Q₁| ≤ n`, any finite alternating subsequence tower has height at
most `(n ^ (|α| + 1) - 1) / (n - 1)`. -/
theorem holubMT19_theorem1_closed_form {Q₀ Q₁ α : Type}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁] [Fintype α] [DecidableEq α]
    (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) {n : ℕ} (hn2 : 2 ≤ n)
    (hq0 : Fintype.card Q₀ ≤ n) (hq1 : Fintype.card Q₁ ≤ n)
    (hno_inf : ¬ HasInfSubseqTower N₀.accepts N₁.accepts)
    {ws : List (List α)} (htow : IsSubseqTower N₀.accepts N₁.accepts ws) :
    ws.length ≤ (n ^ (Fintype.card α + 1) - 1) / (n - 1) := by
  rw [← towerWeight_div_eq hn2]
  have h1 := holubMT19_theorem1 N₀ N₁ hno_inf htow
  have hm : max 1 (max (Fintype.card Q₀) (Fintype.card Q₁)) ≤ n := by omega
  have htw : towerWeight (max 1 (max (Fintype.card Q₀) (Fintype.card Q₁))) (Fintype.card α) ≤
      towerWeight n (Fintype.card α) := by
    set m := max 1 (max (Fintype.card Q₀) (Fintype.card Q₁)); clear h1 htow hno_inf N₀ N₁
    induction Fintype.card α with
    | zero => simp
    | succ _ ih => simp only [towerWeight_succ]; have := Nat.mul_le_mul hm ih; omega
  omega

/-- Zero-blackbox equivalence between unbounded finite towers and an infinite subsequence tower
between two finite-state languages: any pair of NFAs admitting finite subsequence towers of
arbitrary height admits a computable/constructive infinite subsequence tower. -/
theorem holubMT19_arb_height_imp_inf_tower {Q₀ Q₁ α : Type}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁] [Fintype α] [DecidableEq α]
    (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α)
    (harb : ∀ B : ℕ, ∃ ws : List (List α), IsSubseqTower N₀.accepts N₁.accepts ws ∧ B ≤ ws.length) :
    HasInfSubseqTower N₀.accepts N₁.accepts := by
  by_contra hno
  obtain ⟨ws, htow, hlen⟩ :=
    harb (towerWeight (max 1 (max (Fintype.card Q₀) (Fintype.card Q₁))) (Fintype.card α) + 2)
  have h1 := holubMT19_theorem1 N₀ N₁ hno htow; omega

end PNP.HolubMT19