/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Digraph Intervals and Interval-Respecting Automata Core (Grech–Kisielewicz 2013)

Foundational definitions, congruence reductions, and directed-graph interval theory for Mariusz
Grech and Andrzej Kisielewicz, *"The Černý conjecture for automata respecting intervals of a
directed graph"*, *Discrete Mathematics & Theoretical Computer Science (DMTCS)* 15(3):61–72, 2013
(`https://doi.org/10.46298/dmtcs.619`, `https://doi.org/10.48550/arXiv.1207.2556`):

1. **Deterministic complete automata (`DetAuto`), quotients, and shortest-path bounds
   (`Section 1`):** transition semantics, image collapse, synchronizability, Černý's conjecture
   predicate, finite shortest-path bounds between disjoint subsets, the Section 1 folklore reduction
   from any synchronizing automaton to its unique minimal strongly connected component, and
   **Proposition 1.1** (singleton-class congruence reduction with right-appended reset word `wu`,
   paired with a 3-state counterexample showing `uw` fails).
2. **Directed graphs, singular paths, reversal duality, and directed intervals (`Section 2`):**
   singular paths allowing internal repetitions while forbidding internal occurrences of endpoints,
   exact vertex-avoidance decomposition `z ∈ [x, y] ↔ AvoidsReaches y x z ∧ AvoidsReaches x z y`
   for `x ≠ y`, `z ∉ {x, y}`, `[x, x]` as the strongly connected component of `x`, and exact
   duality under graph reversal `D.reverse`.
3. **Interval-respecting automata and `scc-dense` digraphs (`Section 3`):** `RespectsIntervals`
   with the essential `x ≠ y` guard in condition `(iii)` (paired with a 4-cycle counterexample
   showing unguarded `(iii)` fails at `x = y`), **Lemma 2.1** (closure under all words `Σ*`),
   **Lemma 2.2** (characterization via the quotient partial order on `D / ∼_sc`), acyclic digraph
   specialization, **Lemma 2.3** (`scc-dense` iff check-point free), and **Lemma 2.4** (every
   collapsing subset of an sc-component lies inside a collapsing directed interval `[x, y]`).
-/

set_option autoImplicit false

namespace PNP.GK12DigraphIntervalCore

/-! ## Section 1: Complete Deterministic Automata, Quotients, and Proposition 1.1 -/

/-- A complete deterministic finite-state automaton `⟨Q, Σ, δ⟩` without distinguished start or
accepting states, matching Grech–Kisielewicz (Section 1). -/
structure DetAuto (Q α : Type*) where
  -- Deterministic single-letter state transition function `δ(q, a) = qa`.
  step : Q → α → Q

namespace DetAuto

variable {Q α : Type*}

/-- Iterated right action `qw = δ(q, w)` of a word `w : List α` on a state `q : Q`. -/
def run (A : DetAuto Q α) : Q → List α → Q
  | q, [] => q
  | q, a :: w => run A (A.step q a) w

/-- Running the empty word leaves every state unchanged. -/
@[simp] theorem run_nil (A : DetAuto Q α) (q : Q) : A.run q [] = q := rfl

/-- Running `a :: w` steps by `a` and continues along `w`. -/
@[simp] theorem run_cons (A : DetAuto Q α) (q : Q) (a : α) (w : List α) :
    A.run q (a :: w) = A.run (A.step q a) w := rfl

/-- Running a concatenated word `u ++ v` composes the action of `u` followed by `v`. -/
@[simp] theorem run_append (A : DetAuto Q α) (q : Q) (u v : List α) :
    A.run q (u ++ v) = A.run (A.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (A.step q a)

/-- Image `Sw = {qw : q ∈ S}` of a finite state subset `S` under word `w`. -/
def img [DecidableEq Q] (A : DetAuto Q α) (S : Finset Q) (w : List α) : Finset Q :=
  S.image (fun q => A.run q w)

/-- Image under the empty word is the subset itself. -/
@[simp] theorem img_nil [DecidableEq Q] (A : DetAuto Q α) (S : Finset Q) :
    A.img S [] = S := by
  simp [img]

/-- Image under `u ++ v` equals the image of `A.img S u` under `v`. -/
@[simp] theorem img_append [DecidableEq Q] (A : DetAuto Q α) (S : Finset Q) (u v : List α) :
    A.img S (u ++ v) = A.img (A.img S u) v := by
  ext x
  simp only [img, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨A.run q u, ⟨q, hq, rfl⟩, (A.run_append q u v).symm⟩
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, A.run_append q u v⟩

/-- Image is monotone with respect to subset inclusion. -/
theorem img_mono [DecidableEq Q] (A : DetAuto Q α) {S T : Finset Q} (hST : S ⊆ T) (w : List α) :
    A.img S w ⊆ A.img T w :=
  Finset.image_subset_image hST

/-- Image of a nonempty subset is nonempty. -/
theorem img_nonempty [DecidableEq Q] (A : DetAuto Q α) {S : Finset Q} (hS : S.Nonempty)
    (w : List α) : (A.img S w).Nonempty :=
  hS.image _

/-- Image cardinality never exceeds the source subset cardinality. -/
theorem card_img_le [DecidableEq Q] (A : DetAuto Q α) (S : Finset Q) (w : List α) :
    (A.img S w).card ≤ S.card :=
  Finset.card_image_le

/-- A word `w` collapses a subset `S : Set Q` if it maps all states of `S` to a single state. -/
def Collapses (A : DetAuto Q α) (S : Set Q) (w : List α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, A.run x w = A.run y w

/-- Collapsing is preserved under subset restriction. -/
theorem collapses_subset (A : DetAuto Q α) {S T : Set Q} {w : List α}
    (hST : S ⊆ T) (hT : A.Collapses T w) : A.Collapses S w :=
  fun _ hx _ hy => hT _ (hST hx) _ (hST hy)

/-- Collapsing is preserved when appending a suffix word. -/
theorem collapses_append (A : DetAuto Q α) {S : Set Q} {u v : List α}
    (hu : A.Collapses S u) : A.Collapses S (u ++ v) := by
  intro x hx y hy
  rw [run_append, run_append, hu x hx y hy]

/-- For a finite subset `S`, `Collapses` holds iff `(A.img S w).card ≤ 1`. -/
theorem collapses_iff_card_img_le_one [DecidableEq Q] (A : DetAuto Q α) (S : Finset Q)
    (w : List α) : A.Collapses (S : Set Q) w ↔ (A.img S w).card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · intro h x hx y hy
    simp only [img, Finset.mem_image] at hx hy
    obtain ⟨qx, hqx, rfl⟩ := hx
    obtain ⟨qy, hqy, rfl⟩ := hy
    exact h qx hqx qy hqy
  · intro h x hx y hy
    exact h _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)

/-- For a nonempty finite subset `S`, `Collapses` holds iff `(A.img S w).card = 1`. -/
theorem collapses_iff_card_img_eq_one [DecidableEq Q] (A : DetAuto Q α) {S : Finset Q}
    (hS : S.Nonempty) (w : List α) : A.Collapses (S : Set Q) w ↔ (A.img S w).card = 1 := by
  rw [collapses_iff_card_img_le_one]
  have hpos : 1 ≤ (A.img S w).card := Finset.one_le_card.mpr (A.img_nonempty hS w)
  omega

/-- A word `w` is a synchronizing (reset) word for `A` if it sends all states to the same state. -/
def IsSyncWord (A : DetAuto Q α) (w : List α) : Prop :=
  ∀ s t : Q, A.run s w = A.run t w

/-- Appending any suffix to a synchronizing word preserves synchronization. -/
theorem isSyncWord_append_right (A : DetAuto Q α) {u : List α} (hu : A.IsSyncWord u)
    (v : List α) : A.IsSyncWord (u ++ v) := by
  intro s t
  rw [run_append, run_append, hu s t]

/-- Prepending any prefix to a synchronizing word preserves synchronization. -/
theorem isSyncWord_append_left (A : DetAuto Q α) (u : List α) {v : List α}
    (hv : A.IsSyncWord v) : A.IsSyncWord (u ++ v) := by
  intro s t
  rw [run_append, run_append]
  exact hv (A.run s u) (A.run t u)

/-- An automaton `A` is synchronizing if it admits a reset word. -/
def IsSynchronizable (A : DetAuto Q α) : Prop :=
  ∃ w : List α, A.IsSyncWord w

/-- An automaton `A` satisfies the Černý conjecture if, whenever `A` is synchronizing, it has a
reset word of length at most `(|Q| - 1)^2`. -/
def SatisfiesCernyConjecture [Fintype Q] (A : DetAuto Q α) : Prop :=
  A.IsSynchronizable → ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2

/-- Every automaton with at most one state trivially satisfies the Černý conjecture. -/
theorem satisfiesCernyConjecture_of_subsingleton [Fintype Q] [Subsingleton Q]
    (A : DetAuto Q α) : A.SatisfiesCernyConjecture := by
  intro _
  exact ⟨[], fun _ _ => Subsingleton.elim _ _, by simp⟩

/-- Transition-digraph reachability: state `y` is reachable from state `x` in `A`. -/
def Reaches (A : DetAuto Q α) (x y : Q) : Prop :=
  ∃ w : List α, A.run x w = y

/-- Transition reachability is reflexive. -/
theorem reaches_refl (A : DetAuto Q α) (x : Q) : A.Reaches x x :=
  ⟨[], rfl⟩

/-- Transition reachability is transitive. -/
theorem reaches_trans (A : DetAuto Q α) {x y z : Q}
    (hxy : A.Reaches x y) (hyz : A.Reaches y z) : A.Reaches x z := by
  obtain ⟨u, rfl⟩ := hxy
  obtain ⟨v, rfl⟩ := hyz
  exact ⟨u ++ v, A.run_append x u v⟩

/-- `A` is strongly connected if every state is reachable from every other state. -/
def StronglyConnected (A : DetAuto Q α) : Prop :=
  ∀ x y : Q, A.Reaches x y

/-- An equivalence relation `s : Setoid Q` is a congruence on `A` if every letter preserves `s`. -/
def IsCongruence (A : DetAuto Q α) (s : Setoid Q) : Prop :=
  ∀ x y : Q, ∀ a : α, s.r x y → s.r (A.step x a) (A.step y a)

/-- Any congruence is preserved by every word `w : List α`. -/
theorem isCongruence_run (A : DetAuto Q α) {s : Setoid Q} (hs : A.IsCongruence s) :
    ∀ (w : List α) {x y : Q}, s.r x y → s.r (A.run x w) (A.run y w) := by
  intro w
  induction w with
  | nil => intro _ _ h; exact h
  | cons a w ih => intro x y h; exact ih (hs x y a h)

/-- Quotient automaton `A / s` induced by a congruence `s` on `A`. -/
def quotient (A : DetAuto Q α) (s : Setoid Q) (hs : A.IsCongruence s) :
    DetAuto (Quotient s) α where
  step q a := Quotient.liftOn q (fun x => Quotient.mk s (A.step x a))
    (fun x y hxy => Quotient.sound (hs x y a hxy))

/-- Word evaluation on the quotient automaton commutes with the quotient projection. -/
@[simp] theorem quotient_run (A : DetAuto Q α) (s : Setoid Q) (hs : A.IsCongruence s)
    (q : Q) (w : List α) :
    (A.quotient s hs).run (Quotient.mk s q) w = Quotient.mk s (A.run q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (A.step q a)

/-- A quotient of a strongly connected automaton is strongly connected. -/
theorem stronglyConnected_quotient (A : DetAuto Q α) (s : Setoid Q) (hs : A.IsCongruence s)
    (hSC : A.StronglyConnected) : (A.quotient s hs).StronglyConnected := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  obtain ⟨w, hw⟩ := hSC a b
  exact ⟨w, by rw [quotient_run, hw]⟩

/-- Any synchronizing word of `A` also synchronizes every quotient `A / s`. -/
theorem isSyncWord_quotient (A : DetAuto Q α) (s : Setoid Q) (hs : A.IsCongruence s)
    {w : List α} (hw : A.IsSyncWord w) : (A.quotient s hs).IsSyncWord w := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  rw [quotient_run, quotient_run, hw a b]

/-- A quotient of a synchronizing automaton is synchronizing. -/
theorem isSynchronizable_quotient (A : DetAuto Q α) (s : Setoid Q) (hs : A.IsCongruence s)
    (hSync : A.IsSynchronizable) : (A.quotient s hs).IsSynchronizable := by
  obtain ⟨w, hw⟩ := hSync
  exact ⟨w, A.isSyncWord_quotient s hs hw⟩

/-- **Shortest-Path-Between-Subsets Bound:** in a finite automaton `A`, if disjoint subsets `X`
and `T` admit some path from `X` into `T`, then a shortest such path visits no state of `X ∪ T`
internally and repeats no internal state, so its length satisfies `|v| + |X| + |T| ≤ |Q| + 1`. -/
theorem exists_word_subset_to_subset_len_le [Fintype Q] [DecidableEq Q] (A : DetAuto Q α)
    {X T : Finset Q} (hdisj : Disjoint X T)
    (hreach : ∃ x ∈ X, ∃ v : List α, A.run x v ∈ T) :
    ∃ x ∈ X, ∃ v : List α, A.run x v ∈ T ∧ v.length + X.card + T.card ≤ Fintype.card Q + 1 := by
  classical
  have hex : ∃ L : ℕ, ∃ x ∈ X, ∃ v : List α, v.length = L ∧ A.run x v ∈ T := by
    obtain ⟨x, hx, v, hv⟩ := hreach
    exact ⟨v.length, x, hx, v, rfl, hv⟩
  let L := Nat.find hex
  obtain ⟨x, hx, v, hvlen, hvT⟩ := Nat.find_spec hex
  have hLpos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (hvlen.trans hL0)
    rw [hv0, run_nil] at hvT
    exact Finset.disjoint_left.mp hdisj hx hvT
  let M : Finset Q := Finset.univ \ (X ∪ T)
  let visit : Fin (L - 1) → {q : Q // q ∈ M} := fun i =>
    ⟨A.run x (v.take (i.val + 1)), by
      simp only [M, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
      rintro (hinX | hinT)
      · have hshort : (v.drop (i.val + 1)).length < L := by
          rw [List.length_drop, hvlen]
          omega
        have hhit : A.run (A.run x (v.take (i.val + 1))) (v.drop (i.val + 1)) ∈ T := by
          rw [← run_append, List.take_append_drop]
          exact hvT
        exact Nat.find_min hex hshort ⟨_, hinX, v.drop (i.val + 1), rfl, hhit⟩
      · have hshort : (v.take (i.val + 1)).length < L := by
          rw [List.length_take, hvlen]
          omega
        exact Nat.find_min hex hshort ⟨x, hx, v.take (i.val + 1), rfl, hinT⟩⟩
  have hinj : Function.Injective visit := by
    have hlt_contra : ∀ i j : Fin (L - 1), visit i = visit j → i.val < j.val → False := by
      intro i j hij hlt
      have heq : A.run x (v.take (i.val + 1)) = A.run x (v.take (j.val + 1)) :=
        congrArg Subtype.val hij
      let v' := v.take (i.val + 1) ++ v.drop (j.val + 1)
      have hv'len : v'.length < L := by
        simp only [v', List.length_append, List.length_take, List.length_drop, hvlen]
        omega
      have hv'T : A.run x v' ∈ T := by
        dsimp only [v']
        rw [run_append, heq, ← run_append, List.take_append_drop]
        exact hvT
      exact Nat.find_min hex hv'len ⟨x, hx, v', rfl, hv'T⟩
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hlt_contra i j hij hlt
    · exact hlt_contra j i hij.symm hlt
  have hcard_le : Fintype.card (Fin (L - 1)) ≤ Fintype.card {q : Q // q ∈ M} :=
    Fintype.card_le_of_injective visit hinj
  rw [Fintype.card_fin, Fintype.card_coe] at hcard_le
  have hMcard : M.card + (X ∪ T).card = Fintype.card Q := by
    have hsub : X ∪ T ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    simpa [M] using hs
  have hunion : (X ∪ T).card = X.card + T.card := Finset.card_union_of_disjoint hdisj
  refine ⟨x, hx, v, hvT, ?_⟩
  omega

/-- Shortest-path bound between two states in a finite automaton: if `y` is reachable from `x`,
then there is a word of length at most `|Q| - 1` sending `x` to `y`. -/
theorem exists_word_run_eq_len_le [Fintype Q] (A : DetAuto Q α) {x y : Q}
    (hxy : A.Reaches x y) :
    ∃ u : List α, A.run x u = y ∧ u.length ≤ Fintype.card Q - 1 := by
  classical
  by_cases h : x = y
  · subst h
    exact ⟨[], rfl, Nat.zero_le _⟩
  · have hdisj : Disjoint ({x} : Finset Q) ({y} : Finset Q) := by
      simp [h]
    have hreach : ∃ z ∈ ({x} : Finset Q), ∃ v : List α, A.run z v ∈ ({y} : Finset Q) := by
      obtain ⟨v, hv⟩ := hxy
      exact ⟨x, Finset.mem_singleton_self x, v, by simpa using hv⟩
    obtain ⟨z, hz, v, hv, hlen⟩ := A.exists_word_subset_to_subset_len_le hdisj hreach
    simp only [Finset.mem_singleton] at hz hv
    subst hz
    refine ⟨v, hv, ?_⟩
    simp only [Finset.card_singleton] at hlen
    omega

/-! ### Section 1 Folklore Reduction to the Unique Minimal Strongly Connected Component -/

/-- Restriction of an automaton `A` to a transition-closed subset `C`. -/
def restrictClosed (A : DetAuto Q α) (C : Finset Q)
    (hclosed : ∀ q ∈ C, ∀ a : α, A.step q a ∈ C) : DetAuto {q // q ∈ C} α where
  step q a := ⟨A.step q.val a, hclosed q.val q.property a⟩

/-- Word execution on a transition-closed restriction agrees with the ambient automaton. -/
@[simp] theorem restrictClosed_run_val (A : DetAuto Q α) (C : Finset Q)
    (hclosed : ∀ q ∈ C, ∀ a : α, A.step q a ∈ C) (q : {q // q ∈ C}) (w : List α) :
    ((A.restrictClosed C hclosed).run q w).val = A.run q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih ⟨A.step q.val a, hclosed q.val q.property a⟩

/-- Any transition-closed subset is closed under arbitrary words. -/
theorem mem_of_closed_run (A : DetAuto Q α) {C : Finset Q}
    (hclosed : ∀ q ∈ C, ∀ a : α, A.step q a ∈ C) {q : Q} (hq : q ∈ C) (w : List α) :
    A.run q w ∈ C := by
  induction w generalizing q with
  | nil => exact hq
  | cons a w ih => exact ih (hclosed q hq a)

private theorem drive_into_closed_len [Fintype Q] [DecidableEq Q] (A : DetAuto Q α)
    {C : Finset Q} (hclosed : ∀ q ∈ C, ∀ a : α, A.step q a ∈ C)
    (hreachC : ∀ q : Q, ∃ u : List α, A.run q u ∈ C) :
    ∀ (r : ℕ), r ≤ Fintype.card Q - C.card → ∀ (S : Finset Q), (S \ C).card ≤ r →
      ∃ u : List α, 2 * u.length ≤ r * (2 * (Fintype.card Q - C.card) + 1 - r) ∧
        ∀ q ∈ S, A.run q u ∈ C := by
  intro r
  induction r with
  | zero =>
    intro _ S hS
    refine ⟨[], by simp, fun q hq => ?_⟩
    have hempty : S \ C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    by_contra hqC
    exact Finset.notMem_empty q (hempty ▸ Finset.mem_sdiff.mpr ⟨hq, hqC⟩)
  | succ r ih =>
    intro hrd S hS
    set R := S \ C
    set d := Fintype.card Q - C.card
    by_cases hR : R.card ≤ r
    · obtain ⟨u, hulen, huC⟩ := ih (by omega) S hR
      refine ⟨u, ?_, huC⟩
      have hstep : r * (2 * d + 1 - r) ≤ (r + 1) * (2 * d + 1 - (r + 1)) := by
        zify [show r ≤ 2 * d + 1 by omega, show r + 1 ≤ 2 * d + 1 by omega]
        nlinarith
      exact hulen.trans hstep
    · have hR_eq : R.card = r + 1 := by omega
      have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      have hdisj : Disjoint R C := disjoint_sdiff_self_left
      have hreach : ∃ x ∈ R, ∃ v : List α, A.run x v ∈ C := by
        obtain ⟨x, hx⟩ := hRne
        obtain ⟨v, hv⟩ := hreachC x
        exact ⟨x, hx, v, hv⟩
      obtain ⟨x₀, hx₀R, v, hvC, hvlen⟩ := A.exists_word_subset_to_subset_len_le hdisj hreach
      let S' := A.img S v
      have hS'sub : S' \ C ⊆ A.img (R.erase x₀) v := by
        intro y hy
        simp only [S', img, Finset.mem_sdiff, Finset.mem_image] at hy
        obtain ⟨⟨q, hqS, rfl⟩, hqC⟩ := hy
        have hqR : q ∈ R :=
          Finset.mem_sdiff.mpr ⟨hqS, fun hqin => hqC (A.mem_of_closed_run hclosed hqin v)⟩
        have hqne : q ≠ x₀ := by
          intro heq
          subst heq
          exact hqC hvC
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hqne, hqR⟩)
      have hS'card : (S' \ C).card ≤ r := by
        calc (S' \ C).card ≤ (A.img (R.erase x₀) v).card := Finset.card_le_card hS'sub
          _ ≤ (R.erase x₀).card := A.card_img_le _ _
          _ = R.card - 1 := Finset.card_erase_of_mem hx₀R
          _ = r := by omega
      obtain ⟨u', hu'len, hu'C⟩ := ih (by omega) S' hS'card
      refine ⟨v ++ u', ?_, ?_⟩
      · have hCle : C.card ≤ Fintype.card Q := Finset.card_le_univ C
        have hv_bound : v.length ≤ d - r := by omega
        rw [List.length_append]
        zify [show r ≤ d by omega, show r ≤ 2 * d + 1 by omega,
          show r + 1 ≤ 2 * d + 1 by omega] at hv_bound hu'len ⊢
        nlinarith
      · intro q hq
        rw [run_append]
        exact hu'C (A.run q v) (Finset.mem_image_of_mem _ hq)

/-- **Section 1 Folklore Reduction:** every nonempty finite synchronizing automaton `A` has a
unique minimal strongly connected component `C` of its transition digraph, the restriction `A|_C`
is strongly connected and synchronizing, and if `A|_C` satisfies the Černý conjecture then `A`
itself satisfies the Černý conjecture. -/
theorem folklore_minimal_scc_cerny [Fintype Q] [Nonempty Q] (A : DetAuto Q α)
    (hSync : A.IsSynchronizable) :
    ∃ (C : Finset Q) (hclosed : ∀ q ∈ C, ∀ a : α, A.step q a ∈ C),
      C.Nonempty ∧
      (∀ q : Q, ∀ c ∈ C, A.Reaches q c) ∧
      (∀ c ∈ C, ∀ q : Q, A.Reaches c q → q ∈ C) ∧
      (A.restrictClosed C hclosed).StronglyConnected ∧
      (A.restrictClosed C hclosed).IsSynchronizable ∧
      ((A.restrictClosed C hclosed).SatisfiesCernyConjecture →
        ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ (Fintype.card Q - 1) ^ 2) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hSync
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let s₀ := A.run q₀ w₀
  have hreach_s₀ : ∀ q : Q, A.run q w₀ = s₀ := fun q => hw₀ q q₀
  let C : Finset Q := Finset.univ.filter (fun q => A.Reaches s₀ q)
  have hs₀C : s₀ ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact A.reaches_refl s₀
  have hclosed : ∀ q ∈ C, ∀ a : α, A.step q a ∈ C := by
    intro q hq a
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact A.reaches_trans hq ⟨[a], rfl⟩
  have hall_reach : ∀ q : Q, ∀ c ∈ C, A.Reaches q c := by
    intro q c hc
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact A.reaches_trans ⟨w₀, hreach_s₀ q⟩ hc
  have hmin : ∀ c ∈ C, ∀ q : Q, A.Reaches c q → q ∈ C := by
    intro c hc q hcq
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact A.reaches_trans hc hcq
  have hSC : (A.restrictClosed C hclosed).StronglyConnected := by
    intro x y
    obtain ⟨w, hw⟩ := hall_reach x.val y.val y.property
    exact ⟨w, Subtype.ext (by rw [restrictClosed_run_val]; exact hw)⟩
  have hSyncC : (A.restrictClosed C hclosed).IsSynchronizable := by
    refine ⟨w₀, fun x y => Subtype.ext ?_⟩
    rw [restrictClosed_run_val, restrictClosed_run_val]
    exact hw₀ x.val y.val
  refine ⟨C, hclosed, ⟨s₀, hs₀C⟩, hall_reach, hmin, hSC, hSyncC, ?_⟩
  intro hCerny
  obtain ⟨wC, hwCsync, hwClen⟩ := hCerny hSyncC
  rw [Fintype.card_coe] at hwClen
  have hreachC : ∀ q : Q, ∃ u : List α, A.run q u ∈ C := fun q => ⟨w₀, (hreach_s₀ q) ▸ hs₀C⟩
  let d := Fintype.card Q - C.card
  have hSdiff : ((Finset.univ : Finset Q) \ C).card ≤ d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
  obtain ⟨u, hulen, huC⟩ := drive_into_closed_len A hclosed hreachC d le_rfl Finset.univ hSdiff
  refine ⟨u ++ wC, ?_, ?_⟩
  · intro s t
    rw [run_append, run_append]
    have hs : A.run s u ∈ C := huC s (Finset.mem_univ s)
    have ht : A.run t u ∈ C := huC t (Finset.mem_univ t)
    have heq := congrArg Subtype.val (hwCsync ⟨A.run s u, hs⟩ ⟨A.run t u, ht⟩)
    simpa [restrictClosed_run_val] using heq
  · have hCpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨s₀, hs₀C⟩
    have hCle : C.card ≤ Fintype.card Q := Finset.card_le_univ C
    have h2d : 2 * d + 1 - d = d + 1 := by omega
    rw [h2d] at hulen
    rw [List.length_append]
    have hN : Fintype.card Q = C.card + d := by omega
    rw [hN]
    set c := C.card
    zify [show 1 ≤ c by omega, show 1 ≤ c + d by omega] at hulen hwClen ⊢
    nlinarith

/-! ### Proposition 1.1: Singleton-Class Congruence Quotient Reduction -/

/-- **Proposition 1.1 (Constructive Word Form):** if `s` is a congruence on a finite strongly
connected automaton `A` with a singleton equivalence class `{q₀}`, and `w` resets `A / s` in length
at most `(|Q / s| - 1)^2`, then there exists `u` of length at most `|Q / s| - 1` such that `w ++ u`
(applying `w` first, then `u`) resets `A` in length at most `(|Q| - 1)^2`. -/
theorem prop1_1_singleton_congruence_word [Fintype Q] (A : DetAuto Q α)
    (hSC : A.StronglyConnected) (s : Setoid Q) (hs : A.IsCongruence s)
    [Fintype (Quotient s)]
    (hsingle : ∃ q₀ : Q, ∀ y : Q, s.r q₀ y → y = q₀)
    {w : List α} (hw : (A.quotient s hs).IsSyncWord w)
    (hwlen : w.length ≤ (Fintype.card (Quotient s) - 1) ^ 2) :
    ∃ u : List α, u.length ≤ Fintype.card (Quotient s) - 1 ∧
      A.IsSyncWord (w ++ u) ∧ (w ++ u).length ≤ (Fintype.card Q - 1) ^ 2 := by
  classical
  obtain ⟨q₀, hq₀⟩ := hsingle
  set k := Fintype.card (Quotient s)
  set n := Fintype.card Q
  have hkn : k ≤ n := Fintype.card_le_of_surjective (Quotient.mk s) Quotient.exists_rep
  by_cases hEq : k = n
  · have hinj : Function.Injective (Quotient.mk s) := by
      have himg : (Finset.univ : Finset Q).image (Quotient.mk s) = Finset.univ := by
        ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact Quotient.exists_rep c
      have hcard_eq : ((Finset.univ : Finset Q).image (Quotient.mk s)).card =
          (Finset.univ : Finset Q).card := by
        rw [himg, Finset.card_univ, Finset.card_univ]
        exact hEq
      have hinjOn := Finset.injOn_of_card_image_eq hcard_eq
      exact fun x y hxy => hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
    refine ⟨[], Nat.zero_le _, ?_, ?_⟩
    · intro x y
      rw [List.append_nil]
      apply hinj
      rw [← quotient_run A s hs, ← quotient_run A s hs]
      exact hw (Quotient.mk s x) (Quotient.mk s y)
    · rw [List.append_nil]
      exact hwlen.trans (by rw [hEq])
  · have hlt : k < n := by omega
    let B := (A.quotient s hs).run (Quotient.mk s q₀) w
    have hSCq : (A.quotient s hs).StronglyConnected := A.stronglyConnected_quotient s hs hSC
    obtain ⟨u, hu, hulen⟩ := (A.quotient s hs).exists_word_run_eq_len_le (hSCq B (Quotient.mk s q₀))
    refine ⟨u, hulen, ?_, ?_⟩
    · intro x y
      have hto : ∀ z : Q, A.run z (w ++ u) = q₀ := by
        intro z
        have hq : Quotient.mk s (A.run z (w ++ u)) = Quotient.mk s q₀ := by
          rw [← quotient_run A s hs, run_append, hw (Quotient.mk s z) (Quotient.mk s q₀)]
          exact hu
        exact hq₀ _ (s.symm (Quotient.exact hq))
      rw [hto x, hto y]
    · rw [List.length_append]
      have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨Quotient.mk s q₀⟩
      have hn1 : 1 ≤ n := by omega
      have hsq : (k - 1) ^ 2 + (k - 1) ≤ (n - 1) ^ 2 := by
        zify [hk1, hn1] at hlt ⊢
        nlinarith
      omega

/-- **Proposition 1.1 (Grech–Kisielewicz):** let `s` be a congruence on a finite strongly connected
automaton `A` with at least one singleton equivalence class. If `A / s` satisfies the Černý
conjecture, then `A` satisfies the Černý conjecture. -/
theorem prop1_1_singleton_congruence [Fintype Q] (A : DetAuto Q α)
    (hSC : A.StronglyConnected) (s : Setoid Q) (hs : A.IsCongruence s)
    [Fintype (Quotient s)]
    (hsingle : ∃ q₀ : Q, ∀ y : Q, s.r q₀ y → y = q₀)
    (hQuot : (A.quotient s hs).SatisfiesCernyConjecture) :
    A.SatisfiesCernyConjecture := by
  intro hSync
  obtain ⟨w, hw, hwlen⟩ := hQuot (A.isSynchronizable_quotient s hs hSync)
  obtain ⟨u, _, hwu, hwulen⟩ := A.prop1_1_singleton_congruence_word hSC s hs hsingle hw hwlen
  exact ⟨w ++ u, hwu, hwulen⟩

/-- Concrete 3-state strongly connected automaton demonstrating that Proposition 1.1 requires the
order `w ++ u` rather than `u ++ w` under left-to-right word action: `false` sends `{0, 1, 2}` into
`{0, 1}` (fixing `0, 1` and sending `2 ↦ 0`), while `true` sends `0, 1 ↦ 2` and `2 ↦ 1`. -/
def prop11OrderAuto : DetAuto (Fin 3) Bool where
  step q a :=
    if a then
      match q with
      | ⟨0, _⟩ => ⟨2, by omega⟩
      | ⟨1, _⟩ => ⟨2, by omega⟩
      | ⟨2, _⟩ => ⟨1, by omega⟩
    else
      match q with
      | ⟨0, _⟩ => ⟨0, by omega⟩
      | ⟨1, _⟩ => ⟨1, by omega⟩
      | ⟨2, _⟩ => ⟨0, by omega⟩

/-- Equivalence relation on `Fin 3` with non-singleton class `{0, 1}` and singleton class `{2}`. -/
def prop11OrderSetoid : Setoid (Fin 3) where
  r x y := (x.val = 2) ↔ (y.val = 2)
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- `prop11OrderSetoid` is a congruence on `prop11OrderAuto`. -/
theorem prop11OrderAuto_isCongruence :
    prop11OrderAuto.IsCongruence prop11OrderSetoid := by
  intro x y a h
  change ((prop11OrderAuto.step x a).val = 2 ↔ (prop11OrderAuto.step y a).val = 2)
  change (x.val = 2 ↔ y.val = 2) at h
  fin_cases x <;> fin_cases y <;> fin_cases a <;>
    simp [prop11OrderAuto] at h ⊢

/-- Verification of the word-order requirement in Proposition 1.1 on `prop11OrderAuto`:
`prop11OrderSetoid` is a congruence with singleton class `{2}`, `prop11OrderAuto` is strongly
connected, `w = [false]` resets the quotient into `{0, 1}`, `u = [true]` maps `{0, 1}` to `{2}`,
`w ++ u` synchronizes `prop11OrderAuto`, and the reversed order `u ++ w` fails to synchronize it. -/
theorem prop1_1_uw_order_counterexample :
    prop11OrderAuto.StronglyConnected ∧
    prop11OrderAuto.IsCongruence prop11OrderSetoid ∧
    (∀ y : Fin 3, prop11OrderSetoid.r ⟨2, by omega⟩ y → y = ⟨2, by omega⟩) ∧
    (prop11OrderAuto.quotient prop11OrderSetoid prop11OrderAuto_isCongruence).IsSyncWord [false] ∧
    prop11OrderAuto.IsSyncWord ([false] ++ [true]) ∧
    ¬ prop11OrderAuto.IsSyncWord ([true] ++ [false]) := by
  refine ⟨?_, prop11OrderAuto_isCongruence, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y
    · exact ⟨[], rfl⟩
    · exact ⟨[true, true], rfl⟩
    · exact ⟨[true], rfl⟩
    · exact ⟨[true, false], rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[true], rfl⟩
    · exact ⟨[false], rfl⟩
    · exact ⟨[true], rfl⟩
    · exact ⟨[], rfl⟩
  · intro y hy
    change ((2 : ℕ) = 2 ↔ y.val = 2) at hy
    fin_cases y <;> simp at hy ⊢
  · intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    rw [quotient_run, quotient_run]
    apply Quotient.sound
    change ((prop11OrderAuto.run a [false]).val = 2 ↔ (prop11OrderAuto.run b [false]).val = 2)
    fin_cases a <;> fin_cases b <;> simp [prop11OrderAuto]
  · intro x y
    fin_cases x <;> fin_cases y <;> rfl
  · intro hsync
    have h02 := hsync ⟨0, by omega⟩ ⟨2, by omega⟩
    simp [prop11OrderAuto] at h02

end DetAuto

/-! ## Section 2: Finite Directed Graphs, Singular Paths, Reversal Duality, and Intervals -/

/-- A directed graph `D = ⟨Q, E⟩` on vertex set `Q`. -/
structure Digraph (Q : Type*) where
  -- Directed adjacency predicate `(x, y) ∈ E`.
  edge : Q → Q → Prop

namespace Digraph

variable {Q : Type*}

/-- The edge-reversed (opposite) directed graph `Dᵒᵖ`. -/
def reverse (D : Digraph Q) : Digraph Q where
  edge x y := D.edge y x

/-- Reversing a digraph twice recovers the original digraph. -/
@[simp] theorem reverse_reverse (D : Digraph Q) : D.reverse.reverse = D := rfl

/-- A directed path (walk) `x₀, x₁, ..., xₙ` (`n ≥ 0`) in `D`, allowing trivial length-0 walks
`[x]` and repeated vertices. -/
inductive IsPath (D : Digraph Q) : List Q → Prop
  | single (x : Q) : IsPath D [x]
  | cons {x y : Q} {rest : List Q} :
      D.edge x y → IsPath D (y :: rest) → IsPath D (x :: y :: rest)

/-- Every directed path is nonempty. -/
theorem isPath_ne_nil {D : Digraph Q} {p : List Q} (hp : D.IsPath p) : p ≠ [] := by
  cases hp <;> simp

/-- Internal vertices `{x₁, ..., x_{n-1}}` of a path `x₀, x₁, ..., xₙ`. -/
def internalVerts (p : List Q) : List Q :=
  p.tail.dropLast

/-- Internal vertices of a 1-vertex path are empty. -/
@[simp] theorem internalVerts_singleton (x : Q) : internalVerts [x] = [] := rfl

/-- Internal vertices of a 1-edge path are empty. -/
@[simp] theorem internalVerts_pair (x y : Q) : internalVerts [x, y] = [] := rfl

/-- Every internal vertex belongs to the path. -/
theorem mem_of_mem_internalVerts {p : List Q} {v : Q} (hv : v ∈ internalVerts p) : v ∈ p :=
  List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)

/-- Every internal vertex belongs to `p.dropLast`. -/
theorem mem_dropLast_of_mem_internalVerts {p : List Q} {v : Q} (hv : v ∈ internalVerts p) :
    v ∈ p.dropLast := by
  cases p with
  | nil => simp [internalVerts] at hv
  | cons a t =>
    cases t with
    | nil => simp [internalVerts] at hv
    | cons b r =>
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r)]
      exact List.mem_cons_of_mem a hv

private theorem dropLast_reverse_eq_reverse_tail (l : List Q) :
    l.reverse.dropLast = l.tail.reverse := by
  cases l with
  | nil => rfl
  | cons a t => simp

private theorem tail_reverse_eq_reverse_dropLast (l : List Q) :
    l.reverse.tail = l.dropLast.reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [List.reverse_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r)]
      rw [List.tail_append_of_ne_nil (by simp)]
      simpa using congrArg (· ++ [a]) ih

/-- Internal vertices of a reversed path are the reverse of its internal vertices. -/
theorem internalVerts_reverse (p : List Q) :
    internalVerts p.reverse = (internalVerts p).reverse := by
  unfold internalVerts
  rw [tail_reverse_eq_reverse_dropLast, dropLast_reverse_eq_reverse_tail]
  cases p with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp [List.dropLast_cons_of_ne_nil]

/-- Appending a single edge to the end of a path preserves `IsPath`. -/
theorem isPath_append_singleton {D : Digraph Q} {p : List Q} {y z : Q}
    (hp : D.IsPath p) (hlast : p.getLast? = some y) (he : D.edge y z) :
    D.IsPath (p ++ [z]) := by
  induction hp with
  | single x =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    exact IsPath.cons he (IsPath.single z)
  | @cons a b rest hab hrest ih =>
    have hlast' : (b :: rest).getLast? = some y := by
      simpa [List.getLast?_cons_cons] using hlast
    exact IsPath.cons hab (ih hlast')

/-- Reversing a directed path yields a directed path in `D.reverse`. -/
theorem isPath_reverse {D : Digraph Q} {p : List Q} (hp : D.IsPath p) :
    D.reverse.IsPath p.reverse := by
  induction hp with
  | single x => exact IsPath.single x
  | @cons x y rest hxy hrest ih =>
    have hlast : (y :: rest).reverse.getLast? = some y := by simp
    simpa [List.reverse_cons] using isPath_append_singleton ih hlast hxy

/-- Exact reversal equivalence for `IsPath`. -/
theorem isPath_reverse_iff {D : Digraph Q} {p : List Q} :
    D.reverse.IsPath p.reverse ↔ D.IsPath p :=
  ⟨fun h => by simpa using isPath_reverse h, isPath_reverse⟩

/-- Concatenating two paths `p₁` (ending at `z`) and `p₂` (starting at `z`) along `z`. -/
theorem isPath_append_tail {D : Digraph Q} {p₁ p₂ : List Q} {z : Q}
    (hp₁ : D.IsPath p₁) (hp₂ : D.IsPath p₂)
    (hlast₁ : p₁.getLast? = some z) (hhead₂ : p₂.head? = some z) :
    D.IsPath (p₁ ++ p₂.tail) := by
  induction hp₁ with
  | single x =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast₁
    subst hlast₁
    cases p₂ with
    | nil => simp at hhead₂
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead₂
      subst hhead₂
      simpa using hp₂
  | @cons a b rest hab hrest ih =>
    have hlast' : (b :: rest).getLast? = some z := by
      simpa [List.getLast?_cons_cons] using hlast₁
    exact IsPath.cons hab (ih hlast')

/-- Splitting a path at the **first** occurrence of `z ∈ p`: yields a prefix path `p₁` ending at
`z` with `z ∉ p₁.dropLast`, and a suffix path `p₂` starting at `z`, with `p₁ ++ p₂.tail = p`. -/
theorem isPath_split_first {D : Digraph Q} {p : List Q} {z : Q}
    (hp : D.IsPath p) (hz : z ∈ p) :
    ∃ p₁ p₂ : List Q,
      D.IsPath p₁ ∧ D.IsPath p₂ ∧
      p₁.head? = p.head? ∧ p₁.getLast? = some z ∧
      p₂.head? = some z ∧ p₂.getLast? = p.getLast? ∧
      z ∉ p₁.dropLast ∧ p₁ ++ p₂.tail = p := by
  classical
  induction hp with
  | single x =>
    simp only [List.mem_singleton] at hz
    rcases hz with rfl
    exact ⟨[z], [z], IsPath.single z, IsPath.single z, rfl, rfl, rfl, rfl, by simp, rfl⟩
  | @cons x y rest hxy hrest ih =>
    by_cases hxz : x = z
    · rcases hxz with rfl
      exact ⟨[x], x :: y :: rest, IsPath.single x, IsPath.cons hxy hrest,
        rfl, rfl, rfl, rfl, by simp, rfl⟩
    · have hz' : z ∈ y :: rest := by
        rcases List.mem_cons.mp hz with h | h
        · exact absurd h.symm hxz
        · exact h
      obtain ⟨p₁, p₂, hp₁, hp₂, hh₁, hl₁, hh₂, hl₂, hnot, happ⟩ := ih hz'
      cases p₁ with
      | nil => exact absurd rfl (isPath_ne_nil hp₁)
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh₁
        rcases hh₁ with rfl
        refine ⟨x :: a :: t, p₂, IsPath.cons hxy hp₁, hp₂, rfl, ?_, hh₂, ?_, ?_, ?_⟩
        · simpa [List.getLast?_cons_cons] using hl₁
        · simpa [List.getLast?_cons_cons] using hl₂
        · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil a t)]
          simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm hxz, hnot⟩
        · simpa using congrArg (x :: ·) happ

/-- Splitting a path at the **last** occurrence of `z ∈ p`: yields a prefix path `p₁` ending at
`z` and a suffix path `p₂` starting at `z` with `z ∉ p₂.tail`, with `p₁ ++ p₂.tail = p`. -/
theorem isPath_split_last {D : Digraph Q} {p : List Q} {z : Q}
    (hp : D.IsPath p) (hz : z ∈ p) :
    ∃ p₁ p₂ : List Q,
      D.IsPath p₁ ∧ D.IsPath p₂ ∧
      p₁.head? = p.head? ∧ p₁.getLast? = some z ∧
      p₂.head? = some z ∧ p₂.getLast? = p.getLast? ∧
      z ∉ p₂.tail ∧ p₁ ++ p₂.tail = p := by
  have hrev := isPath_reverse hp
  have hzrev : z ∈ p.reverse := List.mem_reverse.mpr hz
  obtain ⟨r₁, r₂, hr₁, hr₂, hh₁, hl₁, hh₂, hl₂, hnot, happ⟩ := isPath_split_first hrev hzrev
  have hp₁ : D.IsPath r₂.reverse := isPath_reverse_iff.mp (by simpa using hr₂)
  have hp₂ : D.IsPath r₁.reverse := isPath_reverse_iff.mp (by simpa using hr₁)
  refine ⟨r₂.reverse, r₁.reverse, hp₁, hp₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_reverse, hl₂, List.getLast?_reverse]
  · rw [List.getLast?_reverse, hh₂]
  · rw [List.head?_reverse, hl₁]
  · rw [List.getLast?_reverse, hh₁, List.head?_reverse]
  · rw [tail_reverse_eq_reverse_dropLast, List.mem_reverse]
    exact hnot
  · have hrev_app := congrArg List.reverse happ
    rw [List.reverse_append, List.reverse_reverse] at hrev_app
    cases r₁ with
    | nil => exact absurd rfl (isPath_ne_nil hr₁)
    | cons a t =>
      cases r₂ with
      | nil => exact absurd rfl (isPath_ne_nil hr₂)
      | cons b s =>
        simp only [List.head?_cons, Option.some.injEq] at hh₂
        rcases hh₂ with rfl
        have hr₁_eq : (a :: t).reverse = b :: (a :: t).dropLast.reverse := by
          have hne : (a :: t).reverse ≠ [] := by simp
          have hh : (a :: t).reverse.head? = some b := by rw [List.head?_reverse]; exact hl₁
          cases hrv : (a :: t).reverse with
          | nil => exact absurd hrv hne
          | cons c cs =>
            rw [hrv] at hh
            simp only [List.head?_cons, Option.some.injEq] at hh
            rcases hh with rfl
            have htail := tail_reverse_eq_reverse_dropLast (a :: t)
            rw [hrv, List.tail_cons] at htail
            rw [htail]
        simp only [List.tail_cons] at hrev_app ⊢
        rw [← hrev_app, List.reverse_cons, hr₁_eq]
        simp [List.append_assoc]

/-- A singular path from `x` to `y` in `D`: a directed path starting at `x`, ending at `y`,
whose internal vertices exclude both `x` and `y` (Grech–Kisielewicz Section 2). -/
def IsSingularPath (D : Digraph Q) (x y : Q) (p : List Q) : Prop :=
  D.IsPath p ∧ p.head? = some x ∧ p.getLast? = some y ∧
    x ∉ internalVerts p ∧ y ∉ internalVerts p

/-- Reversal equivalence for singular paths. -/
theorem isSingularPath_reverse_iff {D : Digraph Q} {x y : Q} {p : List Q} :
    D.reverse.IsSingularPath y x p.reverse ↔ D.IsSingularPath x y p := by
  simp only [IsSingularPath, isPath_reverse_iff, List.head?_reverse, List.getLast?_reverse,
    internalVerts_reverse, List.mem_reverse]
  tauto

/-- Directed reachability in `D` (allowing 0-step trivial paths). -/
def Reaches (D : Digraph Q) (x y : Q) : Prop :=
  ∃ p : List Q, D.IsPath p ∧ p.head? = some x ∧ p.getLast? = some y

/-- `D.Reaches` is reflexive. -/
theorem reaches_refl (D : Digraph Q) (x : Q) : D.Reaches x x :=
  ⟨[x], IsPath.single x, rfl, rfl⟩

/-- A single directed edge implies reachability. -/
theorem reaches_of_edge (D : Digraph Q) {x y : Q} (h : D.edge x y) : D.Reaches x y :=
  ⟨[x, y], IsPath.cons h (IsPath.single y), rfl, rfl⟩

/-- `D.Reaches` is transitive. -/
theorem reaches_trans (D : Digraph Q) {x y z : Q}
    (hxy : D.Reaches x y) (hyz : D.Reaches y z) : D.Reaches x z := by
  obtain ⟨p₁, hp₁, hh₁, hl₁⟩ := hxy
  obtain ⟨p₂, hp₂, hh₂, hl₂⟩ := hyz
  refine ⟨p₁ ++ p₂.tail, isPath_append_tail hp₁ hp₂ hl₁ hh₂, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ (isPath_ne_nil hp₁)]
    exact hh₁
  · cases p₂ with
    | nil => exact absurd rfl (isPath_ne_nil hp₂)
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hh₂
        simp only [List.getLast?_singleton, Option.some.injEq] at hl₂
        subst hh₂; subst hl₂
        simpa using hl₁
      | cons b r =>
        simp only [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b r)]
        simpa [List.getLast?_cons_cons] using hl₂

/-- Reversal equivalence for `D.Reaches`. -/
theorem reaches_reverse_iff (D : Digraph Q) (x y : Q) :
    D.reverse.Reaches y x ↔ D.Reaches x y := by
  constructor
  · rintro ⟨p, hp, hh, hl⟩
    refine ⟨p.reverse, isPath_reverse_iff.mp (by simpa using hp), ?_, ?_⟩
    · rw [List.head?_reverse]; exact hl
    · rw [List.getLast?_reverse]; exact hh
  · rintro ⟨p, hp, hh, hl⟩
    refine ⟨p.reverse, isPath_reverse hp, ?_, ?_⟩
    · rw [List.head?_reverse]; exact hl
    · rw [List.getLast?_reverse]; exact hh

/-- Reachability from `x` to `y` along a directed path that completely avoids vertex `v`. -/
def AvoidsReaches (D : Digraph Q) (v x y : Q) : Prop :=
  ∃ p : List Q, D.IsPath p ∧ p.head? = some x ∧ p.getLast? = some y ∧ v ∉ p

/-- `AvoidsReaches` is reflexive whenever `x ≠ v`. -/
theorem avoidsReaches_refl (D : Digraph Q) {v x : Q} (h : x ≠ v) : D.AvoidsReaches v x x :=
  ⟨[x], IsPath.single x, rfl, rfl, by simp [Ne.symm h]⟩

/-- `AvoidsReaches` implies ordinary `Reaches`. -/
theorem reaches_of_avoidsReaches {D : Digraph Q} {v x y : Q} (h : D.AvoidsReaches v x y) :
    D.Reaches x y := by
  obtain ⟨p, hp, hh, hl, _⟩ := h
  exact ⟨p, hp, hh, hl⟩

/-- `AvoidsReaches` is transitive. -/
theorem avoidsReaches_trans (D : Digraph Q) {v x y z : Q}
    (hxy : D.AvoidsReaches v x y) (hyz : D.AvoidsReaches v y z) : D.AvoidsReaches v x z := by
  obtain ⟨p₁, hp₁, hh₁, hl₁, hv₁⟩ := hxy
  obtain ⟨p₂, hp₂, hh₂, hl₂, hv₂⟩ := hyz
  refine ⟨p₁ ++ p₂.tail, isPath_append_tail hp₁ hp₂ hl₁ hh₂, ?_, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ (isPath_ne_nil hp₁)]; exact hh₁
  · cases p₂ with
    | nil => exact absurd rfl (isPath_ne_nil hp₂)
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hh₂
        simp only [List.getLast?_singleton, Option.some.injEq] at hl₂
        subst hh₂; subst hl₂
        simpa using hl₁
      | cons b r =>
        simp only [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b r)]
        simpa [List.getLast?_cons_cons] using hl₂
  · intro hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hv₁ h1
    · exact hv₂ (List.mem_of_mem_tail h2)

/-- Reversal equivalence for `AvoidsReaches`. -/
theorem avoidsReaches_reverse_iff (D : Digraph Q) (v x y : Q) :
    D.reverse.AvoidsReaches v y x ↔ D.AvoidsReaches v x y := by
  constructor
  · rintro ⟨p, hp, hh, hl, hv⟩
    exact ⟨p.reverse, isPath_reverse_iff.mp (by simpa using hp),
      by rw [List.head?_reverse]; exact hl, by rw [List.getLast?_reverse]; exact hh,
      by simpa using hv⟩
  · rintro ⟨p, hp, hh, hl, hv⟩
    exact ⟨p.reverse, isPath_reverse hp,
      by rw [List.head?_reverse]; exact hl, by rw [List.getLast?_reverse]; exact hh,
      by simpa using hv⟩

/-- Every directed path from `x` to `y` can be trimmed to a singular path from `x` to `y` whose
vertices are a subset of the original path. -/
theorem exists_singular_subpath {D : Digraph Q} {x y : Q} {p : List Q}
    (hp : D.IsPath p) (hh : p.head? = some x) (hl : p.getLast? = some y) :
    ∃ q : List Q, D.IsSingularPath x y q ∧ ∀ v ∈ q, v ∈ p := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨[x], ⟨IsPath.single x, rfl, rfl, by simp, by simp⟩, ?_⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact List.mem_of_head? hh
  · have hxmem : x ∈ p := List.mem_of_head? hh
    obtain ⟨_, p₂, _, hp₂, _, _, hh₂, hl₂, hxnot, happ₁⟩ := isPath_split_last hp hxmem
    have hy₂ : y ∈ p₂ := List.mem_of_getLast? (hl₂.trans hl)
    obtain ⟨q, _, hq, _, hhq, hlq, _, _, hynot, happ₂⟩ := isPath_split_first hp₂ hy₂
    have hq_sub_p₂ : ∀ v ∈ q, v ∈ p₂ := fun v hv => by
      rw [← happ₂]
      exact List.mem_append_left _ hv
    have hp₂_sub_p : ∀ v ∈ p₂, v ∈ p := by
      intro v hv
      cases p₂ with
      | nil => simp at hv
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh₂
        subst hh₂
        rcases List.mem_cons.mp hv with rfl | ht
        · exact hxmem
        · rw [← happ₁]
          exact List.mem_append_right _ ht
    have hq_tail_sub : ∀ v ∈ q.tail, v ∈ p₂.tail := by
      intro v hv
      cases q with
      | nil => simp at hv
      | cons a t =>
        rw [List.tail_cons] at hv
        cases p₂ with
        | nil => simp at hh₂
        | cons b s =>
          rw [← happ₂]
          simp only [List.cons_append, List.tail_cons]
          exact List.mem_append_left _ hv
    refine ⟨q, ⟨hq, hhq.trans hh₂, hlq, ?_, ?_⟩, fun v hv => hp₂_sub_p v (hq_sub_p₂ v hv)⟩
    · intro hxint
      exact hxnot (hq_tail_sub x (List.mem_of_mem_dropLast hxint))
    · intro hyint
      exact hynot (mem_dropLast_of_mem_internalVerts hyint)

/-- The directed interval `[x, y]` in `D`: the set of all vertices lying on some singular path from
`x` to `y` (Grech–Kisielewicz Section 2). -/
def interval (D : Digraph Q) (x y : Q) : Set Q :=
  {z : Q | ∃ p : List Q, D.IsSingularPath x y p ∧ z ∈ p}

/-- Reversing the digraph swaps interval endpoints: `[x, y]_{Dᵒᵖ} = [y, x]_D`. -/
theorem mem_interval_reverse (D : Digraph Q) (x y z : Q) :
    z ∈ D.reverse.interval x y ↔ z ∈ D.interval y x := by
  constructor
  · rintro ⟨p, hp, hz⟩
    exact ⟨p.reverse, isSingularPath_reverse_iff.mp (by simpa using hp), List.mem_reverse.mpr hz⟩
  · rintro ⟨p, hp, hz⟩
    exact ⟨p.reverse, isSingularPath_reverse_iff.mpr hp, List.mem_reverse.mpr hz⟩

/-- Left endpoint belongs to `[x, y]` iff `y` is reachable from `x`. -/
theorem left_mem_interval_iff (D : Digraph Q) (x y : Q) :
    x ∈ D.interval x y ↔ D.Reaches x y := by
  constructor
  · rintro ⟨p, ⟨hp, hh, hl, _, _⟩, _⟩
    exact ⟨p, hp, hh, hl⟩
  · rintro ⟨p, hp, hh, hl⟩
    obtain ⟨q, hq, _⟩ := exists_singular_subpath hp hh hl
    exact ⟨q, hq, List.mem_of_head? hq.2.1⟩

/-- Right endpoint belongs to `[x, y]` iff `y` is reachable from `x`. -/
theorem right_mem_interval_iff (D : Digraph Q) (x y : Q) :
    y ∈ D.interval x y ↔ D.Reaches x y := by
  rw [← mem_interval_reverse, left_mem_interval_iff, reaches_reverse_iff]

/-- `[x, y]` is nonempty iff `y` is reachable from `x`. -/
theorem interval_nonempty_iff (D : Digraph Q) (x y : Q) :
    (D.interval x y).Nonempty ↔ D.Reaches x y := by
  constructor
  · rintro ⟨_, p, ⟨hp, hh, hl, _, _⟩, _⟩
    exact ⟨p, hp, hh, hl⟩
  · intro h
    exact ⟨x, (D.left_mem_interval_iff x y).mpr h⟩

/-- Every vertex in `[x, y]` is reachable from `x` and reaches `y`. -/
theorem reaches_of_mem_interval {D : Digraph Q} {x y z : Q} (hz : z ∈ D.interval x y) :
    D.Reaches x z ∧ D.Reaches z y := by
  obtain ⟨p, ⟨hp, hh, hl, _, _⟩, hzp⟩ := hz
  obtain ⟨p₁, p₂, hp₁, hp₂, hh₁, hl₁, hh₂, hl₂, _, _⟩ := isPath_split_first hp hzp
  exact ⟨⟨p₁, hp₁, hh₁.trans hh, hl₁⟩, ⟨p₂, hp₂, hh₂, hl₂.trans hl⟩⟩

private theorem path_tail_ne_nil_of_ne {p : List Q} {a b : Q}
    (hh : p.head? = some a) (hl : p.getLast? = some b) (hne : a ≠ b) : p.tail ≠ [] := by
  cases p with
  | nil => simp at hh
  | cons c t =>
    cases t with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd (hh.symm.trans hl) hne
    | cons _ _ => simp

private theorem internalVerts_concat_of_tails_ne_nil {p₁ p₂ : List Q}
    (h₁ : p₁.tail ≠ []) (h₂ : p₂.tail ≠ []) :
    internalVerts (p₁ ++ p₂.tail) = p₁.tail ++ p₂.tail.dropLast := by
  cases p₁ with
  | nil => simp at h₁
  | cons a t =>
    simp only [internalVerts, List.cons_append, List.tail_cons]
    exact List.dropLast_append_of_ne_nil h₂

/-- **Exact Avoidance Decomposition of Directed Intervals:** for distinct `x ≠ y` and `z ∉ {x, y}`,
`z ∈ [x, y]` holds iff there is a directed path `x → z` avoiding `y` AND a directed path `z → y`
avoiding `x`. -/
theorem mem_interval_iff_avoidsReaches (D : Digraph Q) {x y z : Q}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ D.interval x y ↔ D.AvoidsReaches y x z ∧ D.AvoidsReaches x z y := by
  constructor
  · rintro ⟨p, ⟨hp, hh, hl, hxnot, hynot⟩, hzp⟩
    obtain ⟨p₁, p₂, hp₁, hp₂, hh₁, hl₁, hh₂, hl₂, _, happ⟩ := isPath_split_first hp hzp
    have h₁ne : p₁.tail ≠ [] := path_tail_ne_nil_of_ne (hh₁.trans hh) hl₁ (Ne.symm hzx)
    have h₂ne : p₂.tail ≠ [] := path_tail_ne_nil_of_ne hh₂ (hl₂.trans hl) hzy
    have hint : internalVerts p = p₁.tail ++ p₂.tail.dropLast := by
      rw [← happ, internalVerts_concat_of_tails_ne_nil h₁ne h₂ne]
    refine ⟨⟨p₁, hp₁, hh₁.trans hh, hl₁, ?_⟩, ⟨p₂, hp₂, hh₂, hl₂.trans hl, ?_⟩⟩
    · intro hy
      cases p₁ with
      | nil => simp at hy
      | cons a t =>
        rcases List.mem_cons.mp hy with rfl | hyt
        · have hyx : y = x := by simpa [hh] using hh₁
          exact hxy hyx.symm
        · exact hynot (by rw [hint]; exact List.mem_append_left _ hyt)
    · intro hx
      cases p₂ with
      | nil => simp at hx
      | cons a t =>
        have haz : a = z := by simpa using hh₂
        rcases haz with rfl
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hzx rfl
        · have ht_ne : t ≠ [] := by simpa using h₂ne
          have hlast_t : t.getLast ht_ne = y := by
            have hl' : (a :: t).getLast? = some y := hl₂.trans hl
            have hgl : t.getLast? = some y := by
              cases t with
              | nil => exact absurd rfl ht_ne
              | cons b r => simpa [List.getLast?_cons_cons] using hl'
            have := List.getLast?_eq_some_getLast ht_ne
            rw [hgl] at this
            exact (Option.some.inj this).symm
          have hdecomp := List.dropLast_append_getLast ht_ne
          rw [hlast_t] at hdecomp
          rw [← hdecomp] at hxt
          rcases List.mem_append.mp hxt with hdrop | hlast_mem
          · exact hxnot (by rw [hint]; exact List.mem_append_right _ hdrop)
          · simp only [List.mem_singleton] at hlast_mem
            exact hxy hlast_mem
  · rintro ⟨⟨p₁, hp₁, hh₁, hl₁, hynot₁⟩, ⟨p₂, hp₂, hh₂, hl₂, hxnot₂⟩⟩
    obtain ⟨_, q₁, _, hq₁, _, _, hhq₁, hlq₁, hxnot_tail, happ₁⟩ :=
      isPath_split_last hp₁ (List.mem_of_head? hh₁)
    obtain ⟨q₂, _, hq₂, _, hhq₂, hlq₂, _, _, hynot_drop, happ₂⟩ :=
      isPath_split_first hp₂ (List.mem_of_getLast? hl₂)
    have hq₁_sub : ∀ v ∈ q₁, v ∈ p₁ := by
      intro v hv
      cases q₁ with
      | nil => simp at hv
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hhq₁
        subst hhq₁
        rcases List.mem_cons.mp hv with rfl | ht
        · exact List.mem_of_head? hh₁
        · rw [← happ₁]; exact List.mem_append_right _ ht
    have hq₂_sub : ∀ v ∈ q₂, v ∈ p₂ := fun v hv => by
      rw [← happ₂]; exact List.mem_append_left _ hv
    have h₁ne : q₁.tail ≠ [] := path_tail_ne_nil_of_ne hhq₁ (hlq₁.trans hl₁) (Ne.symm hzx)
    have h₂ne : q₂.tail ≠ [] := path_tail_ne_nil_of_ne (hhq₂.trans hh₂) hlq₂ hzy
    let q := q₁ ++ q₂.tail
    have hq_path : D.IsPath q := isPath_append_tail hq₁ hq₂ (hlq₁.trans hl₁) (hhq₂.trans hh₂)
    have hq_head : q.head? = some x := by
      rw [List.head?_append_of_ne_nil _ (isPath_ne_nil hq₁)]; exact hhq₁
    have hq_last : q.getLast? = some y := by
      rw [List.getLast?_append_of_ne_nil _ h₂ne]
      cases q₂ with
      | nil => simp at h₂ne
      | cons a t =>
        cases t with
        | nil => simp at h₂ne
        | cons b r => simpa [List.getLast?_cons_cons] using hlq₂
    have hint : internalVerts q = q₁.tail ++ q₂.tail.dropLast :=
      internalVerts_concat_of_tails_ne_nil h₁ne h₂ne
    refine ⟨q, ⟨hq_path, hq_head, hq_last, ?_, ?_⟩, ?_⟩
    · intro hxint
      rw [hint] at hxint
      rcases List.mem_append.mp hxint with h1 | h2
      · exact hxnot_tail h1
      · exact hxnot₂ (hq₂_sub x (List.mem_of_mem_tail (List.mem_of_mem_dropLast h2)))
    · intro hyint
      rw [hint] at hyint
      rcases List.mem_append.mp hyint with h1 | h2
      · exact hynot₁ (hq₁_sub y (List.mem_of_mem_tail h1))
      · exact hynot_drop (mem_dropLast_of_mem_internalVerts h2)
    · exact List.mem_append_left _ (List.mem_of_getLast? (hlq₁.trans hl₁))

/-- `[x, x]` equals the strongly connected component of `x` in `D` (Grech–Kisielewicz Section 2). -/
theorem mem_interval_self_iff (D : Digraph Q) (x z : Q) :
    z ∈ D.interval x x ↔ D.Reaches x z ∧ D.Reaches z x := by
  constructor
  · exact reaches_of_mem_interval
  · rintro ⟨⟨p₁, hp₁, hh₁, hl₁⟩, ⟨p₂, hp₂, hh₂, hl₂⟩⟩
    by_cases hzx : z = x
    · subst hzx
      exact ⟨[z], ⟨IsPath.single z, rfl, rfl, by simp, by simp⟩, List.mem_singleton_self z⟩
    · obtain ⟨_, q₁, _, hq₁, _, _, hhq₁, hlq₁, hxnot_tail, _⟩ :=
        isPath_split_last hp₁ (List.mem_of_head? hh₁)
      obtain ⟨q₂, _, hq₂, _, hhq₂, hlq₂, _, _, hxnot_drop, _⟩ :=
        isPath_split_first hp₂ (List.mem_of_getLast? hl₂)
      have h₁ne : q₁.tail ≠ [] := path_tail_ne_nil_of_ne hhq₁ (hlq₁.trans hl₁) (Ne.symm hzx)
      have h₂ne : q₂.tail ≠ [] := path_tail_ne_nil_of_ne (hhq₂.trans hh₂) hlq₂ hzx
      let q := q₁ ++ q₂.tail
      have hq_path : D.IsPath q := isPath_append_tail hq₁ hq₂ (hlq₁.trans hl₁) (hhq₂.trans hh₂)
      have hq_head : q.head? = some x := by
        rw [List.head?_append_of_ne_nil _ (isPath_ne_nil hq₁)]; exact hhq₁
      have hq_last : q.getLast? = some x := by
        rw [List.getLast?_append_of_ne_nil _ h₂ne]
        cases q₂ with
        | nil => simp at h₂ne
        | cons a t =>
          cases t with
          | nil => simp at h₂ne
          | cons b r => simpa [List.getLast?_cons_cons] using hlq₂
      have hint : internalVerts q = q₁.tail ++ q₂.tail.dropLast :=
        internalVerts_concat_of_tails_ne_nil h₁ne h₂ne
      have hxint : x ∉ internalVerts q := by
        rw [hint]
        intro hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hxnot_tail h1
        · exact hxnot_drop (mem_dropLast_of_mem_internalVerts h2)
      exact ⟨q, ⟨hq_path, hq_head, hq_last, hxint, hxint⟩,
        List.mem_append_left _ (List.mem_of_getLast? (hlq₁.trans hl₁))⟩

/-- If `z ∉ [x, y]` while `x` reaches `y`, then there is a directed path `x → y` avoiding `z`. -/
theorem avoidsReaches_of_not_mem_interval {D : Digraph Q} {x y z : Q}
    (hxy : D.Reaches x y) (hz : z ∉ D.interval x y) : D.AvoidsReaches z x y := by
  obtain ⟨p, hp, hh, hl⟩ := hxy
  obtain ⟨q, hq, _⟩ := exists_singular_subpath hp hh hl
  exact ⟨q, hq.1, hq.2.1, hq.2.2.1, fun hzq => hz ⟨q, hq, hzq⟩⟩

/-! ## Section 3: Strongly/Weakly Connected Components, `RespectsIntervals`, and Lemmas 2.1–2.4 -/

/-- Strong connectivity equivalence relation `∼_sc` on `D`. -/
def scEquiv (D : Digraph Q) (x y : Q) : Prop :=
  D.Reaches x y ∧ D.Reaches y x

/-- `scEquiv D` is an equivalence relation. -/
theorem scEquiv_equivalence (D : Digraph Q) : Equivalence D.scEquiv where
  refl x := ⟨D.reaches_refl x, D.reaches_refl x⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨D.reaches_trans h₁.1 h₂.1, D.reaches_trans h₂.2 h₁.2⟩

/-- Setoid of strongly connected components of `D`. -/
def scSetoid (D : Digraph Q) : Setoid Q :=
  ⟨D.scEquiv, D.scEquiv_equivalence⟩

/-- Weak connectivity equivalence relation `∼_wc` on `D`: the equivalence closure (`Relation.EqvGen`)
of `D.edge`. -/
def wcEquiv (D : Digraph Q) (x y : Q) : Prop :=
  Relation.EqvGen D.edge x y

/-- Setoid of weakly connected components of `D`. -/
def wcSetoid (D : Digraph Q) : Setoid Q :=
  ⟨D.wcEquiv, Relation.EqvGen.is_equivalence D.edge⟩

/-- Directed reachability implies weak connectivity. -/
theorem wcEquiv_of_reaches {D : Digraph Q} {x y : Q} (h : D.Reaches x y) : D.wcEquiv x y := by
  obtain ⟨p, hp, hh, hl⟩ := h
  induction hp generalizing x y with
  | single a =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl
    exact Relation.EqvGen.refl a
  | @cons a b rest hab hrest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hl' : (b :: rest).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl
    exact Relation.EqvGen.trans a b y (Relation.EqvGen.rel a b hab) (ih rfl hl')

/-- Strong connectivity refines weak connectivity (`∼_sc ⊆ ∼_wc`). -/
theorem wcEquiv_of_scEquiv {D : Digraph Q} {x y : Q} (h : D.scEquiv x y) : D.wcEquiv x y :=
  wcEquiv_of_reaches h.1

/-- Graph reversal preserves strong connectivity identically. -/
theorem scEquiv_reverse (D : Digraph Q) (x y : Q) :
    D.reverse.scEquiv x y ↔ D.scEquiv x y := by
  simp only [scEquiv, reaches_reverse_iff]
  exact and_comm

/-- Graph reversal preserves weak connectivity identically. -/
theorem wcEquiv_reverse (D : Digraph Q) (x y : Q) :
    D.reverse.wcEquiv x y ↔ D.wcEquiv x y := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Relation.EqvGen.symm b a (Relation.EqvGen.rel b a hab)
    | refl a => exact Relation.EqvGen.refl a
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel a b hab => exact Relation.EqvGen.symm b a (Relation.EqvGen.rel b a hab)
    | refl a => exact Relation.EqvGen.refl a
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Natural partial order on the strongly connected components `Q / ∼_sc` induced by reachability
in `D`. -/
def scLE (D : Digraph Q) : Quotient D.scSetoid → Quotient D.scSetoid → Prop :=
  Quotient.lift₂ D.Reaches (by
    intro a₁ b₁ a₂ b₂ ha hb
    exact propext ⟨fun h => D.reaches_trans ha.2 (D.reaches_trans h hb.1),
      fun h => D.reaches_trans ha.1 (D.reaches_trans h hb.2)⟩)

/-- `scLE` on quotient representatives equals `D.Reaches`. -/
@[simp] theorem scLE_mk (D : Digraph Q) (x y : Q) :
    D.scLE (Quotient.mk D.scSetoid x) (Quotient.mk D.scSetoid y) ↔ D.Reaches x y := Iff.rfl

/-- `scLE` is reflexive. -/
theorem scLE_refl (D : Digraph Q) (c : Quotient D.scSetoid) : D.scLE c c :=
  Quotient.inductionOn c D.reaches_refl

/-- `scLE` is transitive. -/
theorem scLE_trans (D : Digraph Q) {c₁ c₂ c₃ : Quotient D.scSetoid}
    (h₁₂ : D.scLE c₁ c₂) (h₂₃ : D.scLE c₂ c₃) : D.scLE c₁ c₃ :=
  Quotient.inductionOn₃ c₁ c₂ c₃ (fun _ _ _ h₁ h₂ => D.reaches_trans h₁ h₂) h₁₂ h₂₃

/-- `scLE` is antisymmetric. -/
theorem scLE_antisymm (D : Digraph Q) {c₁ c₂ : Quotient D.scSetoid}
    (h₁₂ : D.scLE c₁ c₂) (h₂₁ : D.scLE c₂ c₁) : c₁ = c₂ :=
  Quotient.inductionOn₂ c₁ c₂ (fun _ _ h₁ h₂ => Quotient.sound ⟨h₁, h₂⟩) h₁₂ h₂₁

/-- An automaton `A` **respects the intervals** of a directed graph `D` if for every letter `a`
and all `x, y ∈ Q`:
- `(i)` if `[x, y] ≠ ∅`, then `[xa, ya] ≠ ∅`;
- `(ii)` if `[x, y] ≠ ∅` and `[y, x] ≠ ∅`, then `[x, y]a ⊆ [xa, ya]`;
- `(iii)` if `x ≠ y` and `xa = ya`, then `[x, y]a` or `[y, x]a` has at most one element.

Note the mandatory `x ≠ y` guard in `(iii)`: without it, even the cyclic rotation on `C₄` fails at
`x = y = 0` since `|[0, 0]a| = 4 > 1` (proved in `cycle4_unguarded_iii_fails` below). -/
structure RespectsIntervals {α : Type*} (A : DetAuto Q α) (D : Digraph Q) : Prop where
  -- Condition `(i)`: reachability (`[x, y] ≠ ∅`) is preserved by every letter.
  preserve_nonempty : ∀ (a : α) (x y : Q),
    (D.interval x y).Nonempty → (D.interval (A.step x a) (A.step y a)).Nonempty
  -- Condition `(ii)`: mutual-reachability intervals are mapped into intervals.
  preserve_interval : ∀ (a : α) (x y : Q),
    (D.interval x y).Nonempty → (D.interval y x).Nonempty →
    ∀ z ∈ D.interval x y, A.step z a ∈ D.interval (A.step x a) (A.step y a)
  -- Condition `(iii)` with `x ≠ y`: merging distinct endpoints collapses at least one arc.
  collapse_on_merge : ∀ (a : α) (x y : Q), x ≠ y → A.step x a = A.step y a →
    (∀ z₁ ∈ D.interval x y, ∀ z₂ ∈ D.interval x y, A.step z₁ a = A.step z₂ a) ∨
    (∀ z₁ ∈ D.interval y x, ∀ z₂ ∈ D.interval y x, A.step z₁ a = A.step z₂ a)

/-- Respecting intervals of `D` is equivalent to respecting intervals of `D.reverse`. -/
theorem respectsIntervals_reverse_iff {α : Type*} (A : DetAuto Q α) (D : Digraph Q) :
    RespectsIntervals A D.reverse ↔ RespectsIntervals A D := by
  have haux : ∀ (D' : Digraph Q), RespectsIntervals A D' → RespectsIntervals A D'.reverse := by
    intro D' h
    refine ⟨?_, ?_, ?_⟩
    · intro a x y hne
      obtain ⟨z, hz⟩ := hne
      rw [mem_interval_reverse] at hz
      obtain ⟨w, hw⟩ := h.preserve_nonempty a y x ⟨z, hz⟩
      exact ⟨w, (mem_interval_reverse D' _ _ w).mpr hw⟩
    · intro a x y hxy hyx z hz
      rw [mem_interval_reverse] at hz ⊢
      obtain ⟨u, hu⟩ := hxy; rw [mem_interval_reverse] at hu
      obtain ⟨v, hv⟩ := hyx; rw [mem_interval_reverse] at hv
      exact h.preserve_interval a y x ⟨u, hu⟩ ⟨v, hv⟩ z hz
    · intro a x y hne hmerge
      rcases h.collapse_on_merge a x y hne hmerge with h1 | h2
      · right
        intro z₁ hz₁ z₂ hz₂
        exact h1 z₁ ((mem_interval_reverse D' _ _ z₁).mp hz₁) z₂
          ((mem_interval_reverse D' _ _ z₂).mp hz₂)
      · left
        intro z₁ hz₁ z₂ hz₂
        exact h2 z₁ ((mem_interval_reverse D' _ _ z₁).mp hz₁) z₂
          ((mem_interval_reverse D' _ _ z₂).mp hz₂)
  exact ⟨fun h => by simpa using haux D.reverse h, haux D⟩

/-- Condition `(i)` implies `D.Reaches` is preserved by every letter. -/
theorem preserves_reaches_of_respectsIntervals {α : Type*} {A : DetAuto Q α} {D : Digraph Q}
    (hResp : RespectsIntervals A D) {a : α} {x y : Q} (h : D.Reaches x y) :
    D.Reaches (A.step x a) (A.step y a) :=
  (D.interval_nonempty_iff _ _).mp
    (hResp.preserve_nonempty a x y ((D.interval_nonempty_iff x y).mpr h))

/-- `∼_sc` is a congruence on any automaton respecting the intervals of `D`. -/
theorem scCongruence_of_respectsIntervals {α : Type*} {A : DetAuto Q α} {D : Digraph Q}
    (hResp : RespectsIntervals A D) : A.IsCongruence D.scSetoid :=
  fun _ _ _ h =>
    ⟨preserves_reaches_of_respectsIntervals hResp h.1,
     preserves_reaches_of_respectsIntervals hResp h.2⟩

/-- `∼_wc` is a congruence on any automaton respecting the intervals of `D`. -/
theorem wcCongruence_of_respectsIntervals {α : Type*} {A : DetAuto Q α} {D : Digraph Q}
    (hResp : RespectsIntervals A D) : A.IsCongruence D.wcSetoid := by
  intro x y a hxy
  induction hxy with
  | rel u v huv =>
    exact wcEquiv_of_reaches (preserves_reaches_of_respectsIntervals hResp (D.reaches_of_edge huv))
  | refl u => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **Lemma 2.1 (Grech–Kisielewicz):** if `A` respects the intervals of `D`, then conditions
`(i)`, `(ii)`, and `(iii)` (with `x ≠ y`) hold for every word `w ∈ Σ*`. -/
theorem lemma2_1_respectsIntervals_word {α : Type*} {A : DetAuto Q α} {D : Digraph Q}
    (hResp : RespectsIntervals A D) (w : List α) :
    (∀ x y : Q, (D.interval x y).Nonempty →
      (D.interval (A.run x w) (A.run y w)).Nonempty) ∧
    (∀ x y : Q, (D.interval x y).Nonempty → (D.interval y x).Nonempty →
      ∀ z ∈ D.interval x y, A.run z w ∈ D.interval (A.run x w) (A.run y w)) ∧
    (∀ x y : Q, x ≠ y → A.run x w = A.run y w →
      A.Collapses (D.interval x y) w ∨ A.Collapses (D.interval y x) w) := by
  have h1 : ∀ (u : List α) (x y : Q),
      (D.interval x y).Nonempty → (D.interval (A.run x u) (A.run y u)).Nonempty := by
    intro u
    induction u with
    | nil => intro _ _ h; exact h
    | cons a u ih => intro x y h; exact ih _ _ (hResp.preserve_nonempty a x y h)
  have h2 : ∀ (u : List α) (x y : Q),
      (D.interval x y).Nonempty → (D.interval y x).Nonempty →
      ∀ z ∈ D.interval x y, A.run z u ∈ D.interval (A.run x u) (A.run y u) := by
    intro u
    induction u with
    | nil => intro _ _ _ _ _ hz; exact hz
    | cons a u ih =>
      intro x y hxy hyx z hz
      exact ih (A.step x a) (A.step y a) (hResp.preserve_nonempty a x y hxy)
        (hResp.preserve_nonempty a y x hyx) (A.step z a)
        (hResp.preserve_interval a x y hxy hyx z hz)
  have h3 : ∀ (u : List α) (x y : Q), x ≠ y → A.run x u = A.run y u →
      A.Collapses (D.interval x y) u ∨ A.Collapses (D.interval y x) u := by
    intro u
    induction u with
    | nil => intro x y hne heq; exact absurd heq hne
    | cons a u ih =>
      intro x y hne heq
      by_cases hxy : (D.interval x y).Nonempty
      · by_cases hyx : (D.interval y x).Nonempty
        · by_cases hstep : A.step x a = A.step y a
          · rcases hResp.collapse_on_merge a x y hne hstep with hl | hr
            · left
              intro z₁ hz₁ z₂ hz₂
              simp only [DetAuto.run_cons, hl z₁ hz₁ z₂ hz₂]
            · right
              intro z₁ hz₁ z₂ hz₂
              simp only [DetAuto.run_cons, hr z₁ hz₁ z₂ hz₂]
          · rcases ih (A.step x a) (A.step y a) hstep heq with hl | hr
            · left
              intro z₁ hz₁ z₂ hz₂
              exact hl _ (hResp.preserve_interval a x y hxy hyx z₁ hz₁)
                _ (hResp.preserve_interval a x y hxy hyx z₂ hz₂)
            · right
              intro z₁ hz₁ z₂ hz₂
              exact hr _ (hResp.preserve_interval a y x hyx hxy z₁ hz₁)
                _ (hResp.preserve_interval a y x hyx hxy z₂ hz₂)
        · right
          intro z₁ hz₁
          exact absurd ⟨z₁, hz₁⟩ hyx
      · left
        intro z₁ hz₁
        exact absurd ⟨z₁, hz₁⟩ hxy
  exact ⟨h1 w, h2 w, h3 w⟩

/-- **Lemma 2.2 (Grech–Kisielewicz):** `A` respects the intervals of `D` iff `∼_sc` is a congruence
whose quotient `A / ∼_sc` preserves the induced partial order `scLE` on `D / ∼_sc`, and conditions
`(ii)` and `(iii)` (with `x ≠ y`) hold for all `x, y` in the same sc-component of `D`. -/
theorem lemma2_2_respectsIntervals_iff {α : Type*} (A : DetAuto Q α) (D : Digraph Q) :
    RespectsIntervals A D ↔
      (∃ hsc : A.IsCongruence D.scSetoid,
        ∀ (a : α) (c₁ c₂ : Quotient D.scSetoid),
          D.scLE c₁ c₂ → D.scLE ((A.quotient D.scSetoid hsc).step c₁ a)
            ((A.quotient D.scSetoid hsc).step c₂ a)) ∧
      (∀ (a : α) (x y : Q), D.scEquiv x y →
        (∀ z ∈ D.interval x y, A.step z a ∈ D.interval (A.step x a) (A.step y a)) ∧
        (x ≠ y → A.step x a = A.step y a →
          (∀ z₁ ∈ D.interval x y, ∀ z₂ ∈ D.interval x y, A.step z₁ a = A.step z₂ a) ∨
          (∀ z₁ ∈ D.interval y x, ∀ z₂ ∈ D.interval y x, A.step z₁ a = A.step z₂ a))) := by
  constructor
  · intro hResp
    refine ⟨⟨scCongruence_of_respectsIntervals hResp, ?_⟩, ?_⟩
    · intro a c₁ c₂ hle
      refine Quotient.inductionOn₂ c₁ c₂ (fun x y hxy => ?_) hle
      exact preserves_reaches_of_respectsIntervals hResp hxy
    · intro a x y hsc
      have hxy : (D.interval x y).Nonempty := (D.interval_nonempty_iff x y).mpr hsc.1
      have hyx : (D.interval y x).Nonempty := (D.interval_nonempty_iff y x).mpr hsc.2
      exact ⟨hResp.preserve_interval a x y hxy hyx, hResp.collapse_on_merge a x y⟩
  · rintro ⟨⟨hsc, hord⟩, hcomp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a x y hne
      have hr : D.Reaches x y := (D.interval_nonempty_iff x y).mp hne
      have h' : D.Reaches (A.step x a) (A.step y a) :=
        hord a (Quotient.mk D.scSetoid x) (Quotient.mk D.scSetoid y) hr
      exact (D.interval_nonempty_iff _ _).mpr h'
    · intro a x y hxy hyx
      have hsc_xy : D.scEquiv x y :=
        ⟨(D.interval_nonempty_iff x y).mp hxy, (D.interval_nonempty_iff y x).mp hyx⟩
      exact (hcomp a x y hsc_xy).1
    · intro a x y hne hmerge
      by_cases hxy : (D.interval x y).Nonempty
      · by_cases hyx : (D.interval y x).Nonempty
        · have hsc_xy : D.scEquiv x y :=
            ⟨(D.interval_nonempty_iff x y).mp hxy, (D.interval_nonempty_iff y x).mp hyx⟩
          exact (hcomp a x y hsc_xy).2 hne hmerge
        · right; intro z₁ hz₁; exact absurd ⟨z₁, hz₁⟩ hyx
      · left; intro z₁ hz₁; exact absurd ⟨z₁, hz₁⟩ hxy

/-- **Section 2 Acyclic Digraph Specialization:** when `D` is acyclic (every sc-component is a
singleton), respecting the intervals of `D` is equivalent to preserving the induced partial order
`D.Reaches`. -/
theorem respectsIntervals_acyclic_iff {α : Type*} (A : DetAuto Q α) (D : Digraph Q)
    (hAcyc : ∀ x y : Q, D.scEquiv x y → x = y) :
    RespectsIntervals A D ↔ ∀ (a : α) (x y : Q), D.Reaches x y → D.Reaches (A.step x a) (A.step y a) := by
  constructor
  · intro hResp a x y hxy
    exact preserves_reaches_of_respectsIntervals hResp hxy
  · intro hpres
    refine ⟨?_, ?_, ?_⟩
    · intro a x y hne
      exact (D.interval_nonempty_iff _ _).mpr (hpres a x y ((D.interval_nonempty_iff x y).mp hne))
    · intro a x y hxy hyx z hz
      have hEq : x = y := hAcyc x y ⟨(D.interval_nonempty_iff x y).mp hxy,
        (D.interval_nonempty_iff y x).mp hyx⟩
      subst hEq
      have hzsc : D.scEquiv x z := (D.mem_interval_self_iff x z).mp hz
      have hzx : z = x := (hAcyc x z hzsc).symm
      subst hzx
      exact (D.left_mem_interval_iff _ _).mpr (D.reaches_refl _)
    · intro a x y hne _
      by_cases hxy : (D.interval x y).Nonempty
      · by_cases hyx : (D.interval y x).Nonempty
        · exact absurd (hAcyc x y ⟨(D.interval_nonempty_iff x y).mp hxy,
            (D.interval_nonempty_iff y x).mp hyx⟩) hne
        · right; intro z₁ hz₁; exact absurd ⟨z₁, hz₁⟩ hyx
      · left; intro z₁ hz₁; exact absurd ⟨z₁, hz₁⟩ hxy

/-- The simple directed `n`-cycle `0 → 1 → ... → n - 1 → 0` on `Fin n` (`n ≥ 1`). -/
def cycleDigraph (n : ℕ) (_hn : 1 ≤ n) : Digraph (Fin n) where
  edge i j := j.val = (i.val + 1) % n

/-- Reachability by `k` steps along `cycleDigraph n`. -/
theorem cycleDigraph_reaches_steps {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ∀ k : ℕ, (cycleDigraph n hn).Reaches i ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩ := by
  intro k
  induction k with
  | zero =>
    have heq : (⟨(i.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    rw [heq]
    exact reaches_refl _ i
  | succ k ih =>
    have hedge : (cycleDigraph n hn).edge ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩
        ⟨(i.val + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
      simp [cycleDigraph, Nat.add_assoc]
    exact reaches_trans _ ih (reaches_of_edge _ hedge)

/-- `cycleDigraph n` is strongly connected for every `n ≥ 1`. -/
theorem cycleDigraph_scEquiv {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (cycleDigraph n hn).scEquiv i j := by
  have hreach : ∀ a b : Fin n, (cycleDigraph n hn).Reaches a b := by
    intro a b
    have h := cycleDigraph_reaches_steps hn a ((b.val + n - a.val) % n)
    have hmod : (a.val + (b.val + n - a.val) % n) % n = b.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : a.val + (b.val + n - a.val) = b.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    simpa [Fin.ext_iff, hmod] using h
  exact ⟨hreach i j, hreach j i⟩

/-- **Mandatory `x ≠ y` Guard Counterexample on `C₄`:** the single-letter cyclic rotation
`x ↦ (x + 1) mod 4` on `cycleDigraph 4` respects intervals (with the `x ≠ y` guard in `(iii)`),
yet violates the unguarded version of `(iii)` at `x = y = 0` because `[0, 0] = Fin 4` has image
of size `4 > 1`. -/
theorem cycle4_unguarded_iii_fails :
    let D := cycleDigraph 4 (by omega)
    let rot : DetAuto (Fin 4) Unit :=
      ⟨fun i _ => ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩⟩
    RespectsIntervals rot D ∧
    (∃ z₁ ∈ D.interval ⟨0, by omega⟩ ⟨0, by omega⟩,
      ∃ z₂ ∈ D.interval ⟨0, by omega⟩ ⟨0, by omega⟩,
      rot.step z₁ () ≠ rot.step z₂ ()) := by
  dsimp only
  let D := cycleDigraph 4 (by omega)
  let rot : DetAuto (Fin 4) Unit :=
    ⟨fun i _ => ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩⟩
  have hmap_path : ∀ p : List (Fin 4), D.IsPath p →
      D.IsPath (p.map (fun i => rot.step i ())) := by
    intro p hp
    induction hp with
    | single x => exact IsPath.single _
    | @cons x y rest hxy hrest ih =>
      refine IsPath.cons ?_ ih
      simp only [D, cycleDigraph, rot] at hxy ⊢
      omega
  have hrot_inj : Function.Injective (fun i : Fin 4 => rot.step i ()) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp [rot] at h ⊢
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro _ x y _
      exact (D.interval_nonempty_iff _ _).mpr (cycleDigraph_scEquiv (by omega) _ _).1
    · intro _ x y _ _ z ⟨p, ⟨hp, hh, hl, hxnot, hynot⟩, hzp⟩
      refine ⟨p.map (fun i => rot.step i ()), ⟨hmap_path p hp, ?_, ?_, ?_, ?_⟩,
        List.mem_map_of_mem hzp⟩
      · cases p with
        | nil => simp at hh
        | cons a t => simp only [List.head?_cons, Option.some.injEq] at hh; simp [hh, rot]
      · rw [List.getLast?_map, hl]; rfl
      · intro hmem
        have hint_map : internalVerts (p.map (fun i => rot.step i ())) =
            (internalVerts p).map (fun i => rot.step i ()) := by
          unfold internalVerts
          rw [← List.map_tail, List.map_dropLast]
        rw [hint_map, List.mem_map] at hmem
        obtain ⟨u, hu, heq⟩ := hmem
        exact hxnot (hrot_inj heq ▸ hu)
      · intro hmem
        have hint_map : internalVerts (p.map (fun i => rot.step i ())) =
            (internalVerts p).map (fun i => rot.step i ()) := by
          unfold internalVerts
          rw [← List.map_tail, List.map_dropLast]
        rw [hint_map, List.mem_map] at hmem
        obtain ⟨u, hu, heq⟩ := hmem
        exact hynot (hrot_inj heq ▸ hu)
    · intro _ x y hne hmerge
      exact absurd (hrot_inj hmerge) hne
  · refine ⟨⟨0, by omega⟩, (D.mem_interval_self_iff _ _).mpr (cycleDigraph_scEquiv (by omega) _ _),
      ⟨1, by omega⟩, (D.mem_interval_self_iff _ _).mpr (cycleDigraph_scEquiv (by omega) _ _), ?_⟩
    decide

/-- A directed graph `D` is **scc-dense** if for all `x, y, z` in the same strongly connected
component of `D`, either `z ∈ [x, y]` or `z ∈ [y, x]` (Grech–Kisielewicz Section 2). -/
def IsSccDense (D : Digraph Q) : Prop :=
  ∀ x y z : Q, D.scEquiv x y → D.scEquiv x z → z ∈ D.interval x y ∨ z ∈ D.interval y x

/-- Graph reversal preserves `IsSccDense`. -/
theorem isSccDense_reverse_iff (D : Digraph Q) : D.reverse.IsSccDense ↔ D.IsSccDense := by
  simp only [IsSccDense, scEquiv_reverse, mem_interval_reverse]
  constructor
  · intro h x y z hxy hxz
    exact (h x y z hxy hxz).symm
  · intro h x y z hxy hxz
    exact (h x y z hxy hxz).symm

/-- A vertex `z` in an sc-component `C` is a **check-point** for `x, y ∈ C` (`x, y ≠ z`) if every
directed path from `x` to `y` contains `z` and every directed path from `y` to `x` contains `z`. -/
def IsCheckPoint (D : Digraph Q) (z x y : Q) : Prop :=
  D.scEquiv x y ∧ D.scEquiv x z ∧ x ≠ z ∧ y ≠ z ∧
    ¬ D.AvoidsReaches z x y ∧ ¬ D.AvoidsReaches z y x

/-- Helper for Lemma 2.3: if `x` reaches `z` (`x ≠ y`), it is impossible for every path `x → z`
to hit `y` and every path `y → z` to hit `x`. -/
private theorem avoids_pair_impossible {D : Digraph Q} {x y z : Q}
    (hxy_ne : x ≠ y) (hxz : D.Reaches x z)
    (ha : ¬ D.AvoidsReaches y x z) (hc : ¬ D.AvoidsReaches x y z) : False := by
  obtain ⟨p, hp, hh, hl⟩ := hxz
  obtain ⟨_, p₂, _, hp₂, _, _, hh₂, hl₂, hxnot, _⟩ := isPath_split_last hp (List.mem_of_head? hh)
  have hyp₂ : y ∈ p₂ := by
    by_contra hny
    exact ha ⟨p₂, hp₂, hh₂, hl₂.trans hl, hny⟩
  obtain ⟨q₁, q₂, hq₁, hq₂, _, _, hhq₂, hlq₂, _, happ₂⟩ := isPath_split_first hp₂ hyp₂
  have hxnot_q₂ : x ∉ q₂ := by
    intro hxq
    cases q₂ with
    | nil => simp at hxq
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhq₂
      subst hhq₂
      rcases List.mem_cons.mp hxq with rfl | ht
      · exact hxy_ne rfl
      · cases q₁ with
        | nil => exact absurd rfl (isPath_ne_nil hq₁)
        | cons c u =>
          have htail := congrArg List.tail happ₂
          simp only [List.cons_append, List.tail_cons] at htail
          exact hxnot (htail ▸ List.mem_append_right _ ht)
  exact hc ⟨q₂, hq₂, hhq₂, hlq₂.trans (hl₂.trans hl), hxnot_q₂⟩

/-- **Lemma 2.3 (Grech–Kisielewicz):** a directed graph `D` is `scc-dense` iff no sc-component of
`D` contains a check-point. -/
theorem lemma2_3_sccDense_iff_no_checkPoint (D : Digraph Q) :
    D.IsSccDense ↔ ∀ z x y : Q, ¬ D.IsCheckPoint z x y := by
  constructor
  · intro hDense z x y ⟨hxy, hxz, hxz_ne, hyz_ne, hno_xy, hno_yx⟩
    have hxy_ne : x ≠ y := by
      intro heq
      subst heq
      exact hno_xy (D.avoidsReaches_refl hxz_ne)
    have hzy : D.scEquiv z y := D.scEquiv_equivalence.trans (D.scEquiv_equivalence.symm hxz) hxy
    rcases hDense z x y (D.scEquiv_equivalence.symm hxz) hzy with hy1 | hy2
    · exact hno_yx ((D.mem_interval_iff_avoidsReaches (Ne.symm hxz_ne) hyz_ne (Ne.symm hxy_ne)).mp
        hy1).2
    · exact hno_xy ((D.mem_interval_iff_avoidsReaches hxz_ne (Ne.symm hxy_ne) hyz_ne).mp hy2).1
  · intro hNoCP x y z hxy hxz
    by_cases hzx : z = x
    · subst hzx
      exact Or.inl ((D.left_mem_interval_iff z y).mpr hxy.1)
    by_cases hzy : z = y
    · subst hzy
      exact Or.inl ((D.right_mem_interval_iff x z).mpr hxy.1)
    by_cases hxy_ne : x = y
    · subst hxy_ne
      exact Or.inl ((D.mem_interval_self_iff x z).mpr hxz)
    by_contra hneither
    push Not at hneither
    obtain ⟨hnot1, hnot2⟩ := hneither
    rw [D.mem_interval_iff_avoidsReaches hxy_ne hzx hzy] at hnot1
    rw [D.mem_interval_iff_avoidsReaches (Ne.symm hxy_ne) hzy hzx] at hnot2
    have h1 : ¬ D.AvoidsReaches y x z ∨ ¬ D.AvoidsReaches x z y := by tauto
    have h2 : ¬ D.AvoidsReaches x y z ∨ ¬ D.AvoidsReaches y z x := by tauto
    have hyz : D.scEquiv y z := D.scEquiv_equivalence.trans (D.scEquiv_equivalence.symm hxy) hxz
    rcases h1 with ha | hb <;> rcases h2 with hc | hd
    · exact avoids_pair_impossible hxy_ne hxz.1 ha hc
    · exact hNoCP y x z ⟨hxz, hxy, hxy_ne, hzy, ha, hd⟩
    · exact hNoCP x y z ⟨hyz, D.scEquiv_equivalence.symm hxy, Ne.symm hxy_ne, hzx, hc, hb⟩
    · exact avoids_pair_impossible (D := D.reverse) (Ne.symm hxy_ne)
        ((D.reaches_reverse_iff z y).mpr hyz.2)
        (fun h => hb ((D.avoidsReaches_reverse_iff x z y).mp h))
        (fun h => hd ((D.avoidsReaches_reverse_iff y z x).mp h))

/-- Interval enlargement under `scc-dense`: if `x, y, z` lie in the same sc-component with
`z ∉ [x, y]` and `D` is `scc-dense`, then `[x, y] ⊆ [x, z]` and `[x, y] ⊆ [z, y]`. -/
theorem interval_subset_enlarge_of_sccDense {D : Digraph Q} (hDense : D.IsSccDense)
    {x y z : Q} (hxy : D.scEquiv x y) (hxz : D.scEquiv x z) (hz : z ∉ D.interval x y) :
    D.interval x y ⊆ D.interval x z ∧ D.interval x y ⊆ D.interval z y := by
  have hzx : z ≠ x := fun h => hz (h ▸ (D.left_mem_interval_iff x y).mpr hxy.1)
  have hzy : z ≠ y := fun h => hz (h ▸ (D.right_mem_interval_iff x y).mpr hxy.1)
  have hxy_ne : x ≠ y := fun h => hz (h ▸ (D.mem_interval_self_iff x z).mpr hxz)
  have hzyx : z ∈ D.interval y x := (hDense x y z hxy hxz).resolve_left hz
  have hdecomp := (D.mem_interval_iff_avoidsReaches (Ne.symm hxy_ne) hzy hzx).mp hzyx
  have hyz_av_x : D.AvoidsReaches x y z := hdecomp.1
  have hzx_av_y : D.AvoidsReaches y z x := hdecomp.2
  have hxy_av_z : D.AvoidsReaches z x y := avoidsReaches_of_not_mem_interval hxy.1 hz
  constructor
  · intro w hw
    have hwz : w ≠ z := fun h => hz (h ▸ hw)
    by_cases hwx : w = x
    · subst hwx; exact (D.left_mem_interval_iff w z).mpr hxz.1
    · by_cases hwy : w = y
      · subst hwy
        exact (D.mem_interval_iff_avoidsReaches (Ne.symm hzx) (Ne.symm hxy_ne) (Ne.symm hzy)).mpr
          ⟨hxy_av_z, hyz_av_x⟩
      · obtain ⟨p, ⟨hp, hh, hl, hxnot, hynot⟩, hwp⟩ := hw
        have hznotp : z ∉ p := fun hzp => hz ⟨p, ⟨hp, hh, hl, hxnot, hynot⟩, hzp⟩
        obtain ⟨p₁, p₂, hp₁, hp₂, hh₁, hl₁, hh₂, hl₂, _, happ⟩ := isPath_split_first hp hwp
        have hxw_av_z : D.AvoidsReaches z x w :=
          ⟨p₁, hp₁, hh₁.trans hh, hl₁, fun hzp₁ => hznotp (happ ▸ List.mem_append_left _ hzp₁)⟩
        have hwy_av_x : D.AvoidsReaches x w y :=
          ((D.mem_interval_iff_avoidsReaches hxy_ne hwx hwy).mp
            ⟨p, ⟨hp, hh, hl, hxnot, hynot⟩, hwp⟩).2
        have hwz_av_x : D.AvoidsReaches x w z := D.avoidsReaches_trans hwy_av_x hyz_av_x
        exact (D.mem_interval_iff_avoidsReaches (Ne.symm hzx) hwx hwz).mpr ⟨hxw_av_z, hwz_av_x⟩
  · intro w hw
    have hwz : w ≠ z := fun h => hz (h ▸ hw)
    by_cases hwy : w = y
    · subst hwy
      exact (D.right_mem_interval_iff z w).mpr
        (D.reaches_trans hxz.2 hxy.1)
    · by_cases hwx : w = x
      · subst hwx
        exact (D.mem_interval_iff_avoidsReaches hzy (Ne.symm hzx) hxy_ne).mpr
          ⟨hzx_av_y, hxy_av_z⟩
      · obtain ⟨p, ⟨hp, hh, hl, hxnot, hynot⟩, hwp⟩ := hw
        have hznotp : z ∉ p := fun hzp => hz ⟨p, ⟨hp, hh, hl, hxnot, hynot⟩, hzp⟩
        obtain ⟨p₁, p₂, hp₁, hp₂, hh₁, hl₁, hh₂, hl₂, _, happ⟩ := isPath_split_first hp hwp
        have hwy_av_z : D.AvoidsReaches z w y := by
          refine ⟨p₂, hp₂, hh₂, hl₂.trans hl, fun hzp₂ => ?_⟩
          cases p₂ with
          | nil => simp at hzp₂
          | cons a t =>
            simp only [List.head?_cons, Option.some.injEq] at hh₂
            subst hh₂
            rcases List.mem_cons.mp hzp₂ with rfl | hzt
            · exact hwz rfl
            · exact hznotp (happ ▸ List.mem_append_right _ hzt)
        have hxw_av_y : D.AvoidsReaches y x w :=
          ((D.mem_interval_iff_avoidsReaches hxy_ne hwx hwy).mp
            ⟨p, ⟨hp, hh, hl, hxnot, hynot⟩, hwp⟩).1
        have hzw_av_y : D.AvoidsReaches y z w := D.avoidsReaches_trans hzx_av_y hxw_av_y
        exact (D.mem_interval_iff_avoidsReaches hzy hwz hwy).mpr ⟨hzw_av_y, hwy_av_z⟩

/-- Helper for Lemma 2.4: if `[x, y]`, `[z, x]`, and `[y, z]` all collapse under `w`, and some
`t ∈ [x, z]` has `A.run t w ≠ A.run x w`, then there is a path `x → z` avoiding `y`. -/
private theorem lemma2_4_avoids_aux {α : Type*} {A : DetAuto Q α} {D : Digraph Q}
    (hDense : D.IsSccDense) {x y z t : Q} {w : List α}
    (hxy : D.scEquiv x y) (hxz : D.scEquiv x z)
    (hxy_ne : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hcol_xy : A.Collapses (D.interval x y) w)
    (hcol_zx : A.Collapses (D.interval z x) w)
    (hcol_yz : A.Collapses (D.interval y z) w)
    (ht_mem : t ∈ D.interval x z) (ht_ne : A.run t w ≠ A.run x w) :
    D.AvoidsReaches y x z := by
  have hx_eq_y : A.run x w = A.run y w :=
    hcol_xy x ((D.left_mem_interval_iff x y).mpr hxy.1)
      y ((D.right_mem_interval_iff x y).mpr hxy.1)
  have hz_eq_x : A.run z w = A.run x w :=
    hcol_zx z ((D.left_mem_interval_iff z x).mpr hxz.2)
      x ((D.right_mem_interval_iff z x).mpr hxz.2)
  have htx : t ≠ x := fun h => ht_ne (by rw [h])
  have htz : t ≠ z := fun h => ht_ne (by rw [h, hz_eq_x])
  have hty : t ≠ y := fun h => ht_ne (by rw [h, ← hx_eq_y])
  have ht_decomp := (D.mem_interval_iff_avoidsReaches (Ne.symm hzx) htx htz).mp ht_mem
  have hxt_av_z : D.AvoidsReaches z x t := ht_decomp.1
  have htz_av_x : D.AvoidsReaches x t z := ht_decomp.2
  have hnoCP := (D.lemma2_3_sccDense_iff_no_checkPoint).mp hDense
  have hxt_sc : D.scEquiv x t :=
    ⟨reaches_of_avoidsReaches hxt_av_z, D.reaches_trans (reaches_of_avoidsReaches htz_av_x) hxz.2⟩
  have htz_sc : D.scEquiv t z :=
    D.scEquiv_equivalence.trans (D.scEquiv_equivalence.symm hxt_sc) hxz
  by_cases h1 : D.AvoidsReaches y x t
  · by_cases h2 : D.AvoidsReaches y t z
    · exact D.avoidsReaches_trans h1 h2
    · -- Every path `t → z` hits `y`; apply to `htz_av_x` (which avoids `x`) to get `t → y` avoiding `x`.
      obtain ⟨p, hp, hh, hl, hxnot⟩ := htz_av_x
      have hyp : y ∈ p := by
        by_contra hny
        exact h2 ⟨p, hp, hh, hl, hny⟩
      obtain ⟨p₁, _, hp₁, _, hh₁, hl₁, _, _, _, happ⟩ := isPath_split_first hp hyp
      have hty_av_x : D.AvoidsReaches x t y :=
        ⟨p₁, hp₁, hh₁.trans hh, hl₁, fun hxp₁ => hxnot (happ ▸ List.mem_append_left _ hxp₁)⟩
      have ht_in_xy : t ∈ D.interval x y :=
        (D.mem_interval_iff_avoidsReaches hxy_ne htx hty).mpr ⟨h1, hty_av_x⟩
      exact absurd (hcol_xy t ht_in_xy x ((D.left_mem_interval_iff x y).mpr hxy.1)) ht_ne
  · by_cases h2 : D.AvoidsReaches y t z
    · -- Every path `x → t` hits `y`; apply to `hxt_av_z` (which avoids `z`) to get `y → t` avoiding `z`.
      obtain ⟨p, hp, hh, hl, hznot⟩ := hxt_av_z
      have hyp : y ∈ p := by
        by_contra hny
        exact h1 ⟨p, hp, hh, hl, hny⟩
      obtain ⟨_, p₂, _, hp₂, _, _, hh₂, hl₂, _, happ⟩ := isPath_split_first hp hyp
      have hyt_av_z : D.AvoidsReaches z y t := by
        refine ⟨p₂, hp₂, hh₂, hl₂.trans hl, fun hzp₂ => ?_⟩
        cases p₂ with
        | nil => simp at hzp₂
        | cons a r =>
          simp only [List.head?_cons, Option.some.injEq] at hh₂
          subst hh₂
          rcases List.mem_cons.mp hzp₂ with rfl | hzr
          · exact hzy rfl
          · exact hznot (happ ▸ List.mem_append_right _ hzr)
      have ht_in_yz : t ∈ D.interval y z :=
        (D.mem_interval_iff_avoidsReaches (Ne.symm hzy) hty htz).mpr ⟨hyt_av_z, h2⟩
      have hty_eq : A.run t w = A.run y w :=
        hcol_yz t ht_in_yz y ((D.left_mem_interval_iff y z).mpr (D.reaches_trans hxy.2 hxz.1))
      exact absurd (hty_eq.trans hx_eq_y.symm) ht_ne
    · -- Neither `AvoidsReaches y x t` nor `AvoidsReaches y t z`. Since `y` is not a check-point,
      -- we obtain `t → x` avoiding `y` (hence also avoiding `z`) and `z → t` avoiding `y` (hence `x`).
      have htx_av_y : D.AvoidsReaches y t x := by
        by_contra hno
        exact hnoCP y x t ⟨hxt_sc, hxy, hxy_ne, hty, h1, hno⟩
      have hzt_av_y : D.AvoidsReaches y z t := by
        by_contra hno
        exact hnoCP y t z ⟨htz_sc,
          D.scEquiv_equivalence.trans (D.scEquiv_equivalence.symm hxt_sc) hxy,
          hty, hzy, h2, hno⟩
      have htx_av_z : D.AvoidsReaches z t x := by
        obtain ⟨p, hp, hh, hl, hynot⟩ := htx_av_y
        refine ⟨p, hp, hh, hl, fun hzp => ?_⟩
        obtain ⟨p₁, _, hp₁, _, hh₁, hl₁, _, _, _, happ⟩ := isPath_split_first hp hzp
        exact h2 ⟨p₁, hp₁, hh₁.trans hh, hl₁, fun hyp₁ => hynot (happ ▸ List.mem_append_left _ hyp₁)⟩
      have hzt_av_x : D.AvoidsReaches x z t := by
        obtain ⟨p, hp, hh, hl, hynot⟩ := hzt_av_y
        refine ⟨p, hp, hh, hl, fun hxp => ?_⟩
        obtain ⟨_, p₂, _, hp₂, _, _, hh₂, hl₂, _, happ⟩ := isPath_split_first hp hxp
        have hynot₂ : y ∉ p₂ := by
          intro hyp₂
          cases p₂ with
          | nil => simp at hyp₂
          | cons a r =>
            simp only [List.head?_cons, Option.some.injEq] at hh₂
            subst hh₂
            rcases List.mem_cons.mp hyp₂ with rfl | hyr
            · exact hxy_ne rfl
            · exact hynot (happ ▸ List.mem_append_right _ hyr)
        exact h1 ⟨p₂, hp₂, hh₂, hl₂.trans hl, hynot₂⟩
      have ht_in_zx : t ∈ D.interval z x :=
        (D.mem_interval_iff_avoidsReaches hzx htz htx).mpr ⟨hzt_av_x, htx_av_z⟩
      exact absurd (hcol_zx t ht_in_zx x ((D.right_mem_interval_iff z x).mpr hxz.2)) ht_ne

/-- **Lemma 2.4 (Grech–Kisielewicz):** let `A` respect the intervals of an `scc-dense` digraph `D`.
If `X` is a finite subset of an sc-component of `D` with `|X| > 1` that collapses under `w`, then
there exist distinct `x, y ∈ X` such that `X ⊆ [x, y]` and `[x, y]` collapses under `w`. -/
theorem lemma2_4_collapsing_subset_in_interval {α : Type*} [DecidableEq Q]
    {A : DetAuto Q α} {D : Digraph Q}
    (hDense : D.IsSccDense) (hResp : RespectsIntervals A D)
    {X : Finset Q} {w : List α}
    (hcard : 1 < X.card)
    (hscc : ∀ x ∈ X, ∀ y ∈ X, D.scEquiv x y)
    (hcol : A.Collapses (X : Set Q) w) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧
      (∀ z ∈ X, z ∈ D.interval x y) ∧ A.Collapses (D.interval x y) w := by
  classical
  have hword := lemma2_1_respectsIntervals_word hResp w
  induction hlen : X.card using Nat.strong_induction_on generalizing X with
  | _ k ih =>
    subst hlen
    by_cases hk2 : X.card = 2
    · obtain ⟨x, y, hxy_ne, rfl⟩ := Finset.card_eq_two.mp hk2
      have hsc_xy : D.scEquiv x y := hscc x (by simp) y (by simp)
      have hmerge : A.run x w = A.run y w := hcol x (by simp) y (by simp)
      rcases hword.2.2 x y hxy_ne hmerge with hcol_xy | hcol_yx
      · refine ⟨x, by simp, y, by simp, hxy_ne, ?_, hcol_xy⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (D.left_mem_interval_iff z y).mpr hsc_xy.1
        · exact (D.right_mem_interval_iff x z).mpr hsc_xy.1
      · refine ⟨y, by simp, x, by simp, Ne.symm hxy_ne, ?_, hcol_yx⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (D.right_mem_interval_iff y z).mpr hsc_xy.2
        · exact (D.left_mem_interval_iff z x).mpr hsc_xy.2
    · have hk3 : 3 ≤ X.card := by omega
      obtain ⟨z, hzX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      let X' := X.erase z
      have hX'card : X'.card = X.card - 1 := Finset.card_erase_of_mem hzX
      have hX'lt : X'.card < X.card := by omega
      have hX'gt1 : 1 < X'.card := by omega
      have hX'sub : X' ⊆ X := Finset.erase_subset z X
      obtain ⟨x, hxX', y, hyX', hxy_ne, hX'in, hcol_xy⟩ :=
        ih X'.card hX'lt hX'gt1
          (fun a ha b hb => hscc a (hX'sub ha) b (hX'sub hb))
          (A.collapses_subset (by exact_mod_cast hX'sub) hcol) rfl
      have hxX : x ∈ X := hX'sub hxX'
      have hyX : y ∈ X := hX'sub hyX'
      have hzx : z ≠ x := (Finset.mem_erase.mp hxX').1.symm
      have hzy : z ≠ y := (Finset.mem_erase.mp hyX').1.symm
      by_cases hz_in : z ∈ D.interval x y
      · refine ⟨x, hxX, y, hyX, hxy_ne, ?_, hcol_xy⟩
        intro u hu
        by_cases huz : u = z
        · exact huz ▸ hz_in
        · exact hX'in u (Finset.mem_erase.mpr ⟨huz, hu⟩)
      · have hsc_xy : D.scEquiv x y := hscc x hxX y hyX
        have hsc_xz : D.scEquiv x z := hscc x hxX z hzX
        have hsc_zy : D.scEquiv z y := hscc z hzX y hyX
        obtain ⟨hsub_xz, hsub_zy⟩ := interval_subset_enlarge_of_sccDense hDense hsc_xy hsc_xz hz_in
        by_cases hcol_xz : A.Collapses (D.interval x z) w
        · refine ⟨x, hxX, z, hzX, Ne.symm hzx, ?_, hcol_xz⟩
          intro u hu
          by_cases huz : u = z
          · exact huz ▸ (D.right_mem_interval_iff x z).mpr hsc_xz.1
          · exact hsub_xz (hX'in u (Finset.mem_erase.mpr ⟨huz, hu⟩))
        · by_cases hcol_zy : A.Collapses (D.interval z y) w
          · refine ⟨z, hzX, y, hyX, hzy, ?_, hcol_zy⟩
            intro u hu
            by_cases huz : u = z
            · exact huz ▸ (D.left_mem_interval_iff z y).mpr hsc_zy.1
            · exact hsub_zy (hX'in u (Finset.mem_erase.mpr ⟨huz, hu⟩))
          · -- Neither `[x, z]` nor `[z, y]` collapses, so by Lemma 2.1 `(iii)` both `[z, x]` and
            -- `[y, z]` collapse; apply `lemma2_4_avoids_aux` on `D` and `D.reverse`!
            have hcol_zx : A.Collapses (D.interval z x) w :=
              (hword.2.2 x z (Ne.symm hzx) (hcol x hxX z hzX)).resolve_left hcol_xz
            have hcol_yz : A.Collapses (D.interval y z) w :=
              (hword.2.2 z y hzy (hcol z hzX y hyX)).resolve_left hcol_zy
            have ht_ex : ∃ t ∈ D.interval x z, A.run t w ≠ A.run x w := by
              by_contra hall
              push Not at hall
              exact hcol_xz (fun u hu v hv => (hall u hu).trans (hall v hv).symm)
            have hs_ex : ∃ s ∈ D.interval z y, A.run s w ≠ A.run y w := by
              by_contra hall
              push Not at hall
              exact hcol_zy (fun u hu v hv => (hall u hu).trans (hall v hv).symm)
            obtain ⟨t, ht_mem, ht_ne⟩ := ht_ex
            obtain ⟨s, hs_mem, hs_ne⟩ := hs_ex
            have hav1 : D.AvoidsReaches y x z :=
              lemma2_4_avoids_aux hDense hsc_xy hsc_xz hxy_ne hzx hzy
                hcol_xy hcol_zx hcol_yz ht_mem ht_ne
            -- Reversal duality for `D.AvoidsReaches x z y`!
            have hcol_xy_rev : A.Collapses (D.reverse.interval y x) w := by
              intro a ha b hb
              exact hcol_xy a ((D.mem_interval_reverse y x a).mp ha)
                b ((D.mem_interval_reverse y x b).mp hb)
            have hcol_zy_rev : A.Collapses (D.reverse.interval z y) w := by
              intro a ha b hb
              exact hcol_yz a ((D.mem_interval_reverse z y a).mp ha)
                b ((D.mem_interval_reverse z y b).mp hb)
            have hcol_xz_rev : A.Collapses (D.reverse.interval x z) w := by
              intro a ha b hb
              exact hcol_zx a ((D.mem_interval_reverse x z a).mp ha)
                b ((D.mem_interval_reverse x z b).mp hb)
            have hav2_rev : D.reverse.AvoidsReaches x y z :=
              lemma2_4_avoids_aux ((D.isSccDense_reverse_iff).mpr hDense)
                ((D.scEquiv_reverse y x).mpr (D.scEquiv_equivalence.symm hsc_xy))
                ((D.scEquiv_reverse y z).mpr (D.scEquiv_equivalence.symm hsc_zy))
                (Ne.symm hxy_ne) hzy hzx
                hcol_xy_rev hcol_zy_rev hcol_xz_rev
                ((D.mem_interval_reverse y z s).mpr hs_mem) hs_ne
            have hav2 : D.AvoidsReaches x z y := (D.avoidsReaches_reverse_iff x z y).mp hav2_rev
            exact absurd ((D.mem_interval_iff_avoidsReaches hxy_ne hzx hzy).mpr ⟨hav1, hav2⟩) hz_in

end Digraph

end PNP.GK12DigraphIntervalCore
