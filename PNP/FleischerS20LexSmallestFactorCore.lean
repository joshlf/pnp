/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ang87DFAMyhillNerodeCore
import PNP.RS59FiniteAutomataCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographically Smallest Words & Repaired Factor Structure (Fleischer & Shallit 2020)

This module develops the radix-order foundations, thin languages, simple-cycle DFA factorizations,
pure-`ℕ` Fine–Wilf periodicity, and the repaired periodic-ray tuple representation from Sections
2–3 of:
- Lukas Fleischer and Jeffrey Shallit, *The State Complexity of Lexicographically Smallest Words
  and Computing Successors*, DLT 2020 (`doi:10.1007/978-3-030-48516-0_7`), IJFCS 2021
  (`doi:10.1142/s0129054121420028`), `arXiv:2003.08249` (`doi:10.48550/arXiv.2003.08249`).

## Main Contents

1. **Radix Order, `S(L)`, `B(L)`, and Thin Languages (`Section 1`):**
   Defines decidable lexicographic and radix orders (`lexLt`, `radixLt`, `radixLe`), proves
   strict linear-order and concatenation-congruence properties, defines `lexSmallest` (`S(L)`),
   `lexLargest` (`B(L)`), and `IsThin`, establishes `OrderDual` symmetry between `S(L)` and
   `B(L)`, and proves sandwich invariance (`S(L) ⊆ L' ⊆ L → S(L') = S(L)`).
2. **Lemma 1 (`Section 2`):**
   Word-exchange dichotomy `x u u y z < x u y v z ∨ x y v v z < x u y v z ∨ equal` for
   `|u| = |v|`.
3. **Repaired Lemma 2 & Lemma 3 (`Section 3`, `[FS20-E1]`):**
   Maximal-strip simple-cycle factorization of any DFA run with corrected current-state trace
   `stateTrace M q w`, explicit `v_j ≠ []` non-prefix guard, `1 ≤ n` bound, and carried
   simple-cycle invariant (`(cycleStates M q v).card = v.length`), yielding the Lemma 3
   `x y^i z` decomposition with `|x z| ≤ n^3` and `|y| ≤ n` for `n ≥ 3`.
4. **Repaired Lemma 4 (`Section 4`, `[FS20-E2]`):**
   Cycle-disjointness elimination with explicit base case `y = [] ∨ y' = []` and length bound
   `n^3 + n^2`.
5. **Pure-`ℕ` Fine–Wilf Periodicity & Periodic Rays (`Section 5`):**
   Proves pure-`ℕ` Fine–Wilf (`p + q ≤ N`) and ray-agreement rigidity, showing that two
   cycle-disjoint simple-cycle tuples with identical periodic rays have identical cycle length.
6. **Repaired Lemma 5 & Literal Counterexamples (`Section 6`, `[FS20-E3]`):**
   Refutes both literal elimination bullets of the published Lemma 5 via concrete counterexamples
   and proves the repaired periodic-ray dominance theorem keeping at most `2n^3 + n + 1` short
   singletons and at most `n` cycle-disjoint simple-cycle periodic tuples (at most one per
   `(p, r)` with `∑_{p ∈ Y} p ≤ n`).
-/

set_option autoImplicit false

namespace PNP.FleischerS20LexSmallestFactorCore

open PNP.Ang87DFAMyhillNerodeCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Radix Order, `lexSmallest`, `lexLargest`, and Thin Languages -/

/-- Decidable Boolean lexicographic comparison on words over a linearly ordered alphabet `α`. -/
def lexLtBool {α : Type} [LinearOrder α] : List α → List α → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => if a < b then true else if a = b then lexLtBool u v else false

/-- Strict lexicographic order on words over a linearly ordered alphabet `α`. -/
def lexLt {α : Type} [LinearOrder α] (u v : List α) : Prop :=
  lexLtBool u v = true

instance instDecidableRelLexLt {α : Type} [LinearOrder α] : DecidableRel (lexLt (α := α)) :=
  fun u v => inferInstanceAs (Decidable (lexLtBool u v = true))

/-- Strict radix (length-lexicographic) order on words: shorter words precede longer words,
and equal-length words are compared lexicographically. -/
def radixLt {α : Type} [LinearOrder α] (u v : List α) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ lexLt u v)

/-- Non-strict radix order `u ≤ v`. -/
def radixLe {α : Type} [LinearOrder α] (u v : List α) : Prop :=
  u = v ∨ radixLt u v

/-- Decidable Boolean version of `radixLt`. -/
def radixLtBool {α : Type} [LinearOrder α] (u v : List α) : Bool :=
  decide (u.length < v.length) || (decide (u.length = v.length) && lexLtBool u v)

/-- Decidable Boolean version of `radixLe`. -/
def radixLeBool {α : Type} [LinearOrder α] (u v : List α) : Bool :=
  decide (u = v) || radixLtBool u v

/-- `radixLtBool u v = true` iff `radixLt u v`. -/
theorem radixLtBool_eq_true_iff {α : Type} [LinearOrder α] (u v : List α) :
    radixLtBool u v = true ↔ radixLt u v := by
  simp [radixLtBool, radixLt, lexLt]

/-- `radixLeBool u v = true` iff `radixLe u v`. -/
theorem radixLeBool_eq_true_iff {α : Type} [LinearOrder α] (u v : List α) :
    radixLeBool u v = true ↔ radixLe u v := by
  simp [radixLeBool, radixLe, radixLtBool_eq_true_iff]

instance instDecidableRelRadixLt {α : Type} [LinearOrder α] : DecidableRel (radixLt (α := α)) :=
  fun u v => decidable_of_iff (radixLtBool u v = true) (radixLtBool_eq_true_iff u v)

instance instDecidableRelRadixLe {α : Type} [LinearOrder α] : DecidableRel (radixLe (α := α)) :=
  fun u v => decidable_of_iff (radixLeBool u v = true) (radixLeBool_eq_true_iff u v)

/-- Characterization of `lexLt` on empty lists. -/
@[simp] theorem lexLt_nil_nil {α : Type} [LinearOrder α] : ¬ lexLt ([] : List α) [] := by
  simp [lexLt, lexLtBool]

/-- Characterization of `lexLt` on cons cells. -/
theorem lexLt_cons_cons {α : Type} [LinearOrder α] (a b : α) (u v : List α) :
    lexLt (a :: u) (b :: v) ↔ a < b ∨ (a = b ∧ lexLt u v) := by
  change (if a < b then true else if a = b then lexLtBool u v else false) = true ↔ _
  split_ifs with h1 h2
  · exact ⟨fun _ => Or.inl h1, fun _ => rfl⟩
  · subst h2
    exact ⟨fun h => Or.inr ⟨rfl, h⟩,
      fun h => by rcases h with hlt | ⟨_, h'⟩; exact absurd hlt h1; exact h'⟩
  · constructor
    · intro h; simp at h
    · rintro (hlt | ⟨heq, _⟩)
      · exact absurd hlt h1
      · exact absurd heq h2

/-- `lexLt` is irreflexive. -/
theorem lexLt_irrefl {α : Type} [LinearOrder α] (u : List α) : ¬ lexLt u u := by
  induction u with
  | nil => exact lexLt_nil_nil
  | cons a u ih =>
      rw [lexLt_cons_cons]
      rintro (hlt | ⟨_, h⟩)
      · exact lt_irrefl a hlt
      · exact ih h

/-- `lexLt` is transitive. -/
theorem lexLt_trans {α : Type} [LinearOrder α] {u v w : List α}
    (h1 : lexLt u v) (h2 : lexLt v w) : lexLt u w := by
  induction u generalizing v w with
  | nil =>
      cases v with
      | nil => exact False.elim (lexLt_nil_nil h1)
      | cons b v =>
          cases w with
          | nil => simp [lexLt, lexLtBool] at h2
          | cons c w => simp [lexLt, lexLtBool]
  | cons a u ih =>
      cases v with
      | nil => simp [lexLt, lexLtBool] at h1
      | cons b v =>
          cases w with
          | nil => simp [lexLt, lexLtBool] at h2
          | cons c w =>
              rw [lexLt_cons_cons] at h1 h2 ⊢
              rcases h1 with hab | ⟨rfl, huv⟩
              · rcases h2 with hbc | ⟨rfl, _⟩
                · exact Or.inl (lt_trans hab hbc)
                · exact Or.inl hab
              · rcases h2 with hbc | ⟨rfl, hvw⟩
                · exact Or.inl hbc
                · exact Or.inr ⟨rfl, ih huv hvw⟩

/-- `lexLt` is asymmetric. -/
theorem lexLt_asymm {α : Type} [LinearOrder α] {u v : List α}
    (h : lexLt u v) : ¬ lexLt v u := fun h' =>
  lexLt_irrefl u (lexLt_trans h h')

/-- `lexLt` is trichotomous on all words. -/
theorem lexLt_trichotomous {α : Type} [LinearOrder α] (u v : List α) :
    lexLt u v ∨ u = v ∨ lexLt v u := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => exact Or.inr (Or.inl rfl)
      | cons b v => exact Or.inl (by simp [lexLt, lexLtBool])
  | cons a u ih =>
      cases v with
      | nil => exact Or.inr (Or.inr (by simp [lexLt, lexLtBool]))
      | cons b v =>
          rcases lt_trichotomy a b with hab | rfl | hba
          · exact Or.inl ((lexLt_cons_cons a b u v).mpr (Or.inl hab))
          · rcases ih v with huv | rfl | hvu
            · exact Or.inl ((lexLt_cons_cons a a u v).mpr (Or.inr ⟨rfl, huv⟩))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ((lexLt_cons_cons a a v u).mpr (Or.inr ⟨rfl, hvu⟩)))
          · exact Or.inr (Or.inr ((lexLt_cons_cons b a v u).mpr (Or.inl hba)))

/-- `radixLt` is irreflexive. -/
theorem radixLt_irrefl {α : Type} [LinearOrder α] (u : List α) : ¬ radixLt u u := by
  rintro (hlt | ⟨_, hlex⟩)
  · exact Nat.lt_irrefl _ hlt
  · exact lexLt_irrefl u hlex

/-- `radixLt` is transitive. -/
theorem radixLt_trans {α : Type} [LinearOrder α] {u v w : List α}
    (h1 : radixLt u v) (h2 : radixLt v w) : radixLt u w := by
  rcases h1 with hlen1 | ⟨heq1, hlex1⟩
  · rcases h2 with hlen2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans hlen1 hlen2)
    · exact Or.inl (heq2 ▸ hlen1)
  · rcases h2 with hlen2 | ⟨heq2, hlex2⟩
    · exact Or.inl (heq1 ▸ hlen2)
    · exact Or.inr ⟨heq1.trans heq2, lexLt_trans hlex1 hlex2⟩

/-- `radixLt` is asymmetric. -/
theorem radixLt_asymm {α : Type} [LinearOrder α] {u v : List α}
    (h : radixLt u v) : ¬ radixLt v u := fun h' =>
  radixLt_irrefl u (radixLt_trans h h')

/-- `radixLt` is trichotomous on `List α`. -/
theorem radixLt_trichotomous {α : Type} [LinearOrder α] (u v : List α) :
    radixLt u v ∨ u = v ∨ radixLt v u := by
  rcases Nat.lt_trichotomy u.length v.length with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lexLt_trichotomous u v with huv | rfl | hvu
    · exact Or.inl (Or.inr ⟨heq, huv⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hvu⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- `radixLe` is reflexive. -/
theorem radixLe_refl {α : Type} [LinearOrder α] (u : List α) : radixLe u u :=
  Or.inl rfl

/-- `radixLe` is transitive. -/
theorem radixLe_trans {α : Type} [LinearOrder α] {u v w : List α}
    (h1 : radixLe u v) (h2 : radixLe v w) : radixLe u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (radixLt_trans h1 h2)

/-- `radixLe` is antisymmetric. -/
theorem radixLe_antisymm {α : Type} [LinearOrder α] {u v : List α}
    (h1 : radixLe u v) (h2 : radixLe v u) : u = v := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact False.elim (radixLt_asymm h1 h2)

/-- `radixLe` is total. -/
theorem radixLe_total {α : Type} [LinearOrder α] (u v : List α) :
    radixLe u v ∨ radixLe v u := by
  rcases radixLt_trichotomous u v with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

/-- `radixLe u v` holds iff `¬ radixLt v u`. -/
theorem radixLe_iff_not_radixLt {α : Type} [LinearOrder α] (u v : List α) :
    radixLe u v ↔ ¬ radixLt v u := by
  constructor
  · rintro (rfl | h)
    · exact radixLt_irrefl u
    · exact radixLt_asymm h
  · intro h
    rcases radixLt_trichotomous u v with h1 | rfl | h2
    · exact Or.inr h1
    · exact Or.inl rfl
    · exact False.elim (h h2)

/-- `radixLe u v` implies `u.length ≤ v.length`. -/
theorem radixLe_length_le {α : Type} [LinearOrder α] {u v : List α} (h : radixLe u v) :
    u.length ≤ v.length := by
  rcases h with rfl | (hlt | ⟨heq, _⟩)
  · exact le_rfl
  · exact Nat.le_of_lt hlt
  · exact le_of_eq heq

/-- Left prefix congruence for `lexLt`. -/
theorem lexLt_append_left {α : Type} [LinearOrder α] (x : List α) {u v : List α}
    (h : lexLt u v) : lexLt (x ++ u) (x ++ v) := by
  induction x with
  | nil => exact h
  | cons a x ih => exact (lexLt_cons_cons a a _ _).mpr (Or.inr ⟨rfl, ih⟩)

/-- Left prefix cancellation for `lexLt`. -/
theorem lexLt_of_append_left {α : Type} [LinearOrder α] (x : List α) {u v : List α}
    (h : lexLt (x ++ u) (x ++ v)) : lexLt u v := by
  induction x with
  | nil => exact h
  | cons a x ih =>
      rw [List.cons_append, List.cons_append, lexLt_cons_cons] at h
      rcases h with hlt | ⟨_, hrest⟩
      · exact False.elim (lt_irrefl a hlt)
      · exact ih hrest

/-- Right suffix congruence for `lexLt` on equal-length prefixes (with arbitrary suffixes). -/
theorem lexLt_append_right_of_length_eq {α : Type} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) (h : lexLt u v) (z₁ z₂ : List α) :
    lexLt (u ++ z₁) (v ++ z₂) := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => exact False.elim (lexLt_nil_nil h)
      | cons _ _ => simp at hlen
  | cons a u ih =>
      cases v with
      | nil => simp at hlen
      | cons b v =>
          rw [List.cons_append, List.cons_append, lexLt_cons_cons]
          rw [lexLt_cons_cons] at h
          rcases h with hab | ⟨rfl, huv⟩
          · exact Or.inl hab
          · exact Or.inr ⟨rfl, ih (Nat.succ.inj hlen) huv⟩

/-- Equal-length `lexLt` characterization by first differing letter factorization. -/
theorem lexLt_iff_factor {α : Type} [LinearOrder α] {u v : List α} (hlen : u.length = v.length) :
    lexLt u v ↔ ∃ x a b y z, u = x ++ a :: y ∧ v = x ++ b :: z ∧ y.length = z.length ∧ a < b := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil =>
          simp only [lexLt_nil_nil, false_iff, not_exists, not_and]
          intro x a b y z h
          cases x <;> simp at h
      | cons _ _ => simp at hlen
  | cons a u ih =>
      cases v with
      | nil => simp at hlen
      | cons b v =>
          have hlen' : u.length = v.length := Nat.succ.inj hlen
          rw [lexLt_cons_cons, ih hlen']
          constructor
          · rintro (hab | ⟨rfl, x, a', b', y, z, rfl, rfl, hyz, ha'b'⟩)
            · exact ⟨[], a, b, u, v, rfl, rfl, hlen', hab⟩
            · exact ⟨a :: x, a', b', y, z, rfl, rfl, hyz, ha'b'⟩
          · rintro ⟨x, a', b', y, z, hu, hv, hyz, hab⟩
            cases x with
            | nil =>
                simp only [List.nil_append, List.cons.injEq] at hu hv
                rcases hu with ⟨rfl, rfl⟩
                rcases hv with ⟨rfl, rfl⟩
                exact Or.inl hab
            | cons c x =>
                simp only [List.cons_append, List.cons.injEq] at hu hv
                rcases hu with ⟨rfl, rfl⟩
                rcases hv with ⟨rfl, rfl⟩
                exact Or.inr ⟨rfl, x, a', b', y, z, rfl, rfl, hyz, hab⟩

/-- Paper characterization of `radixLt` (`Fleischer & Shallit 2020`, Section 2). -/
theorem radixLt_iff_factor {α : Type} [LinearOrder α] (u v : List α) :
    radixLt u v ↔ u.length < v.length ∨
      ∃ x a b y z, u = x ++ a :: y ∧ v = x ++ b :: z ∧ y.length = z.length ∧ a < b := by
  unfold radixLt
  constructor
  · rintro (hlt | ⟨heq, hlex⟩)
    · exact Or.inl hlt
    · exact Or.inr ((lexLt_iff_factor heq).mp hlex)
  · rintro (hlt | ⟨x, a, b, y, z, rfl, rfl, hyz, hab⟩)
    · exact Or.inl hlt
    · have hlen : (x ++ a :: y).length = (x ++ b :: z).length := by simp [hyz]
      exact Or.inr ⟨hlen, (lexLt_iff_factor hlen).mpr ⟨x, a, b, y, z, rfl, rfl, hyz, hab⟩⟩

/-- Index-level characterization of `lexLt` for equal-length words: there is a first position `d`
where `u` and `v` differ, and `u[d] < v[d]`. -/
theorem lexLt_iff_exists_diff {α : Type} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) :
    lexLt u v ↔ ∃ (d : ℕ) (h1 : d < u.length) (h2 : d < v.length),
      (∀ (j : ℕ) (hj : j < d), u[j]'(Nat.lt_trans hj h1) = v[j]'(Nat.lt_trans hj h2)) ∧
      u[d]'h1 < v[d]'h2 := by
  rw [lexLt_iff_factor hlen]
  constructor
  · rintro ⟨x, a, b, y, z, rfl, rfl, hyz, hab⟩
    refine ⟨x.length, by simp, by simp, ?_, ?_⟩
    · intro j hj
      simp [List.getElem_append_left hj]
    · simp [List.getElem_append_right le_rfl, hab]
  · rintro ⟨d, h1, h2, hpre, hlt⟩
    refine ⟨u.take d, u[d]'h1, v[d]'h2, u.drop (d + 1), v.drop (d + 1), ?_, ?_, ?_, hlt⟩
    · conv_lhs => rw [← List.take_append_drop d u]
      congr 1
      rw [List.drop_eq_getElem_cons h1]
    · have htake : u.take d = v.take d := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (Nat.le_of_lt h1), Nat.min_eq_left (Nat.le_of_lt h2)]
        · intro j hj1 hj2
          have hj : j < d := by simpa [Nat.min_eq_left (Nat.le_of_lt h1)] using hj1
          simpa [List.getElem_take] using hpre j hj
      rw [htake]
      conv_lhs => rw [← List.take_append_drop d v]
      congr 1
      rw [List.drop_eq_getElem_cons h2]
    · simp [hlen]

/-- The set `S(L)` of lexicographically smallest words of each length in `L`. -/
def lexSmallest {α : Type} [LinearOrder α] (L : List α → Prop) (u : List α) : Prop :=
  L u ∧ ∀ v : List α, L v → v.length = u.length → radixLe u v

/-- The set `B(L)` of lexicographically largest words of each length in `L`. -/
def lexLargest {α : Type} [LinearOrder α] (L : List α → Prop) (u : List α) : Prop :=
  L u ∧ ∀ v : List α, L v → v.length = u.length → radixLe v u

/-- Paper definition equivalence for `S(L)`: `u ∈ L` and every `v ∈ L` with `v < u` has `|v| < |u|`. -/
theorem lexSmallest_iff_paper {α : Type} [LinearOrder α] (L : List α → Prop) (u : List α) :
    lexSmallest L u ↔ L u ∧ ∀ v : List α, L v → radixLt v u → v.length < u.length := by
  unfold lexSmallest
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h v hv hvu
    rcases hvu with hlt | ⟨heq, hlex⟩
    · exact hlt
    · exact False.elim ((radixLe_iff_not_radixLt u v).mp (h v hv heq) (Or.inr ⟨heq, hlex⟩))
  · intro h v hv heq
    rw [radixLe_iff_not_radixLt]
    intro hvu
    have := h v hv hvu
    omega

/-- Paper definition equivalence for `B(L)`: `u ∈ L` and every `v ∈ L` with `u < v` has `|u| < |v|`. -/
theorem lexLargest_iff_paper {α : Type} [LinearOrder α] (L : List α → Prop) (u : List α) :
    lexLargest L u ↔ L u ∧ ∀ v : List α, L v → radixLt u v → u.length < v.length := by
  unfold lexLargest
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h v hv huv
    rcases huv with hlt | ⟨heq, hlex⟩
    · exact hlt
    · exact False.elim ((radixLe_iff_not_radixLt v u).mp (h v hv heq.symm) (Or.inr ⟨heq, hlex⟩))
  · intro h v hv heq
    rw [radixLe_iff_not_radixLt]
    intro huv
    have := h v hv huv
    omega

/-- A language is thin iff it contains at most one word of each length. -/
def IsThin {α : Type} (L : List α → Prop) : Prop :=
  ∀ u v : List α, L u → L v → u.length = v.length → u = v

/-- `S(L)` is always thin. -/
theorem lexSmallest_isThin {α : Type} [LinearOrder α] (L : List α → Prop) :
    IsThin (lexSmallest L) := by
  intro u v hu hv hlen
  exact radixLe_antisymm (hu.2 v hv.1 hlen.symm) (hv.2 u hu.1 hlen)

/-- `B(L)` is always thin. -/
theorem lexLargest_isThin {α : Type} [LinearOrder α] (L : List α → Prop) :
    IsThin (lexLargest L) := by
  intro u v hu hv hlen
  exact radixLe_antisymm (hv.2 u hu.1 hlen) (hu.2 v hv.1 hlen.symm)

-- Helper: finite non-empty set of words of a fixed length `m` has a `radixLe`-minimum.
private theorem exists_min_radixLe_finset {α : Type} [LinearOrder α] (S : Finset (List α))
    (hne : S.Nonempty) : ∃ u ∈ S, ∀ v ∈ S, radixLe u v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨u, hu, hmin⟩ := ih hs
        rcases radixLe_total a u with hau | hua
        · refine ⟨a, Finset.mem_insert_self a s, fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvs
          · exact radixLe_refl v
          · exact radixLe_trans hau (hmin v hvs)
        · refine ⟨u, Finset.mem_insert_of_mem hu, fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvs
          · exact hua
          · exact hmin v hvs
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact ⟨a, Finset.mem_singleton_self a, fun v hv => by
          rw [Finset.mem_singleton.mp hv]; exact radixLe_refl a⟩

-- Helper: every `Fin m → α` converts to a length-`m` list, surjecting onto `{w | w.length = m}`.
private def finFunToList {α : Type} {m : ℕ} (f : Fin m → α) : List α :=
  List.ofFn f

-- Helper: `finFunToList` is surjective onto lists of length `m`.
private theorem exists_finFunToList_eq {α : Type} {m : ℕ} (w : List α) (hw : w.length = m) :
    ∃ f : Fin m → α, finFunToList f = w := by
  refine ⟨fun i => w[i.val]'(hw ▸ i.isLt), ?_⟩
  apply List.ext_getElem
  · simp [finFunToList, hw]
  · intro i hi1 hi2
    simp [finFunToList]

/-- Over a finite linearly ordered alphabet, every word `w ∈ L` is dominated by a unique
`lexSmallest L` word `u` of the same length. -/
theorem exists_lexSmallest_of_mem {α : Type} [Fintype α] [LinearOrder α]
    {L : List α → Prop} {w : List α} (hw : L w) :
    ∃ u : List α, lexSmallest L u ∧ u.length = w.length ∧ radixLe u w := by
  classical
  let allM : Finset (List α) := Finset.univ.image (finFunToList (α := α) (m := w.length))
  let S : Finset (List α) := allM.filter fun v => L v
  have hw_mem : w ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨?_, hw⟩
    obtain ⟨f, hf⟩ := exists_finFunToList_eq w rfl
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, hf⟩
  obtain ⟨u, huS, hmin⟩ := exists_min_radixLe_finset S ⟨w, hw_mem⟩
  have hu_all : u ∈ allM ∧ L u := Finset.mem_filter.mp huS
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hu_all.1
  have hulen : u.length = w.length := by rw [← hf]; simp [finFunToList]
  refine ⟨u, ⟨hu_all.2, fun v hv hvlen => ?_⟩, hulen, hmin w hw_mem⟩
  have hv_mem : v ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨?_, hv⟩
    obtain ⟨g, hg⟩ := exists_finFunToList_eq v (hvlen.trans hulen)
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, hg⟩
  exact hmin v hv_mem

/-- Sandwich invariance for `S(L)`: if `S(L) ⊆ L' ⊆ L`, then `S(L') = S(L)`. -/
theorem lexSmallest_eq_of_sandwich {α : Type} [Fintype α] [LinearOrder α]
    {L L' : List α → Prop} (hsub1 : ∀ w, lexSmallest L w → L' w) (hsub2 : ∀ w, L' w → L w) :
    ∀ w : List α, lexSmallest L' w ↔ lexSmallest L w := by
  intro w
  constructor
  · intro hw'
    obtain ⟨u, huS, hulen, huw⟩ := exists_lexSmallest_of_mem (hsub2 w hw'.1)
    have huL' : L' u := hsub1 u huS
    have hwu : radixLe w u := hw'.2 u huL' hulen
    have heq : u = w := radixLe_antisymm huw hwu
    rwa [← heq]
  · intro hw
    exact ⟨hsub1 w hw, fun v hv hlen => hw.2 v (hsub2 v hv) hlen⟩

/-- Maps a word over `α` to the order-dual alphabet `OrderDual α`. -/
def toDualWord {α : Type} (w : List α) : List (OrderDual α) :=
  w.map OrderDual.toDual

/-- Maps a word over `OrderDual α` back to `α`. -/
def ofDualWord {α : Type} (w : List (OrderDual α)) : List α :=
  w.map OrderDual.ofDual

/-- `ofDualWord (toDualWord w) = w`. -/
@[simp] theorem ofDualWord_toDualWord {α : Type} (w : List α) :
    ofDualWord (toDualWord w) = w := by
  simp [ofDualWord, toDualWord]

/-- `toDualWord (ofDualWord w) = w`. -/
@[simp] theorem toDualWord_ofDualWord {α : Type} (w : List (OrderDual α)) :
    toDualWord (ofDualWord w) = w := by
  simp [ofDualWord, toDualWord]

/-- `toDualWord` preserves word length. -/
@[simp] theorem toDualWord_length {α : Type} (w : List α) :
    (toDualWord w).length = w.length := by
  simp [toDualWord]

/-- `lexLt` on `OrderDual α` reverses `lexLt` for equal-length words. -/
theorem lexLt_toDualWord_iff {α : Type} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) :
    lexLt (toDualWord u) (toDualWord v) ↔ lexLt v u := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => simp [toDualWord]
      | cons _ _ => simp at hlen
  | cons a u ih =>
      cases v with
      | nil => simp at hlen
      | cons b v =>
          simp only [toDualWord, List.map_cons, lexLt_cons_cons]
          have h1 : (OrderDual.toDual a < OrderDual.toDual b) ↔ b < a := Iff.rfl
          have h2 : (OrderDual.toDual a = OrderDual.toDual b) ↔ b = a := by
            constructor <;> intro h <;> exact h.symm
          change (OrderDual.toDual a < OrderDual.toDual b ∨
            OrderDual.toDual a = OrderDual.toDual b ∧ lexLt (toDualWord u) (toDualWord v)) ↔ _
          rw [h1, h2, ih (Nat.succ.inj hlen)]

/-- `radixLe` on `OrderDual α` reverses `radixLe` for equal-length words. -/
theorem radixLe_toDualWord_iff {α : Type} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) :
    radixLe (toDualWord u) (toDualWord v) ↔ radixLe v u := by
  unfold radixLe radixLt
  simp only [toDualWord_length, hlen, lt_self_iff_false, false_or, true_and]
  rw [lexLt_toDualWord_iff hlen]
  constructor
  · rintro (heq | hlex)
    · have : u = v := by simpa using congrArg ofDualWord heq
      exact Or.inl this.symm
    · exact Or.inr hlex
  · rintro (rfl | hlex)
    · exact Or.inl rfl
    · exact Or.inr hlex

/-- Exact duality between `B(L)` over `α` and `S(L_dual)` over `OrderDual α`. -/
theorem lexLargest_iff_lexSmallest_dual {α : Type} [LinearOrder α]
    (L : List α → Prop) (u : List α) :
    lexLargest L u ↔ lexSmallest (fun w : List (OrderDual α) => L (ofDualWord w)) (toDualWord u) := by
  unfold lexLargest lexSmallest
  simp only [ofDualWord_toDualWord, toDualWord_length]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h v hv hvlen
    have hv' := h (ofDualWord v) hv (by simpa [ofDualWord] using hvlen)
    have hdu := (radixLe_toDualWord_iff (u := u) (v := ofDualWord v)
      (by simpa [ofDualWord] using hvlen.symm)).mpr hv'
    simpa [toDualWord_ofDualWord] using hdu
  · intro h v hv hvlen
    have hdu := h (toDualWord v) (by simpa using hv) (by simpa using hvlen)
    exact (radixLe_toDualWord_iff hvlen.symm).mp hdu

/-- Propositional language accepted by an `AngDFA`. -/
def dfaLangProp {α Q : Type} (M : AngDFA α Q) (w : List α) : Prop :=
  M.lang w = true

/-- `m`-fold concatenation `y^m` of a word `y`. -/
def repeatWord {α : Type} (y : List α) : ℕ → List α
  | 0 => []
  | m + 1 => y ++ repeatWord y m

/-- `repeatWord y 0 = []`. -/
@[simp] theorem repeatWord_zero {α : Type} (y : List α) : repeatWord y 0 = [] := rfl

/-- `repeatWord y (m + 1) = y ++ repeatWord y m`. -/
@[simp] theorem repeatWord_succ {α : Type} (y : List α) (m : ℕ) :
    repeatWord y (m + 1) = y ++ repeatWord y m := rfl

/-- `repeatWord y 1 = y`. -/
@[simp] theorem repeatWord_one {α : Type} (y : List α) : repeatWord y 1 = y := by
  simp [repeatWord]

/-- `repeatWord` satisfies the additive law `y^(a + b) = y^a ++ y^b`. -/
theorem repeatWord_add {α : Type} (y : List α) (a b : ℕ) :
    repeatWord y (a + b) = repeatWord y a ++ repeatWord y b := by
  induction a with
  | zero => simp
  | succ a ih => simp [Nat.succ_add, ih, List.append_assoc]

/-- Right-unfolding of `repeatWord`: `y^(m + 1) = y^m ++ y`. -/
theorem repeatWord_succ_right {α : Type} (y : List α) (m : ℕ) :
    repeatWord y (m + 1) = repeatWord y m ++ y := by
  rw [repeatWord_add, repeatWord_one]

/-- Length of `repeatWord y m` is `m * y.length`. -/
@[simp] theorem repeatWord_length {α : Type} (y : List α) (m : ℕ) :
    (repeatWord y m).length = m * y.length := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [repeatWord_succ, List.length_append, ih]
      ring

/-- `repeatWord [] m = []`. -/
@[simp] theorem repeatWord_nil {α : Type} (m : ℕ) : repeatWord ([] : List α) m = [] := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Indexing into `repeatWord y m` wraps modulo `y.length`. -/
theorem repeatWord_getElem {α : Type} {y : List α} (hy : y ≠ []) (m : ℕ)
    (k : ℕ) (hk : k < (repeatWord y m).length) :
    (repeatWord y m)[k]'hk = y[k % y.length]'(Nat.mod_lt k (List.length_pos_of_ne_nil hy)) := by
  induction m generalizing k with
  | zero => simp at hk
  | succ m ih =>
      simp only [repeatWord_succ]
      by_cases hlt : k < y.length
      · rw [List.getElem_append_left hlt]
        simp [Nat.mod_eq_of_lt hlt]
      · have hge : y.length ≤ k := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right hge]
        have hk' : k - y.length < (repeatWord y m).length := by
          simp only [repeatWord_length] at hk ⊢
          have : (m + 1) * y.length = y.length + m * y.length := by ring
          omega
        rw [ih (k - y.length) hk']
        congr 1
        have : k = (k - y.length) + y.length := (Nat.sub_add_cancel hge).symm
        conv_rhs => rw [this, Nat.add_mod_right]

/-- A DFA loop `M.runFrom q y = q` stays at `q` after any `repeatWord y m`. -/
theorem runFrom_repeatWord {α Q : Type} (M : AngDFA α Q) {q : Q} {y : List α}
    (hloop : M.runFrom q y = q) (m : ℕ) :
    M.runFrom q (repeatWord y m) = q := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatWord_succ, AngDFA.runFrom_append, hloop, ih]

/-- Rotation identity: `repeatWord (u ++ v) (m + 1) = u ++ repeatWord (v ++ u) m ++ v`. -/
theorem repeatWord_rotate {α : Type} (u v : List α) (m : ℕ) :
    repeatWord (u ++ v) (m + 1) = u ++ repeatWord (v ++ u) m ++ v := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        repeatWord (u ++ v) (m + 2) = (u ++ v) ++ repeatWord (u ++ v) (m + 1) := rfl
        _ = (u ++ v) ++ (u ++ repeatWord (v ++ u) m ++ v) := by rw [ih]
        _ = u ++ ((v ++ u) ++ repeatWord (v ++ u) m) ++ v := by simp [List.append_assoc]
        _ = u ++ repeatWord (v ++ u) (m + 1) ++ v := rfl

/-! ## Section 2: Lemma 1 (Word-Exchange Dichotomy) -/

/-- **Lemma 1 (`Fleischer & Shallit 2020`, p. 4):**
For any words `x, u, y, v, z` with `|u| = |v|`, either `x u u y z < x u y v z`, or
`x y v v z < x u y v z`, or all three words are equal. -/
theorem fleischerS20_lemma1 {α : Type} [LinearOrder α] (x u y v z : List α)
    (huv : u.length = v.length) :
    radixLt (x ++ u ++ u ++ y ++ z) (x ++ u ++ y ++ v ++ z) ∨
      radixLt (x ++ y ++ v ++ v ++ z) (x ++ u ++ y ++ v ++ z) ∨
      (x ++ u ++ u ++ y ++ z = x ++ u ++ y ++ v ++ z ∧
       x ++ u ++ y ++ v ++ z = x ++ y ++ v ++ v ++ z) := by
  have hlen_uy : (u ++ y).length = (y ++ v).length := by simp [huv]; ring
  have hlen1 : (x ++ u ++ u ++ y ++ z).length = (x ++ u ++ y ++ v ++ z).length := by
    simp [huv]; ring
  have hlen2 : (x ++ y ++ v ++ v ++ z).length = (x ++ u ++ y ++ v ++ z).length := by
    simp [huv]; ring
  rcases lexLt_trichotomous (u ++ y) (y ++ v) with hlt | heq | hgt
  · left
    refine Or.inr ⟨hlen1, ?_⟩
    have h1 : lexLt ((x ++ u) ++ (u ++ y) ++ z) ((x ++ u) ++ (y ++ v) ++ z) := by
      have hcore := lexLt_append_right_of_length_eq hlen_uy hlt z z
      simpa [List.append_assoc] using lexLt_append_left (x ++ u) hcore
    simpa [List.append_assoc] using h1
  · right; right
    constructor
    · calc
        x ++ u ++ u ++ y ++ z = x ++ u ++ (u ++ y) ++ z := by simp [List.append_assoc]
        _ = x ++ u ++ (y ++ v) ++ z := by rw [heq]
        _ = x ++ u ++ y ++ v ++ z := by simp [List.append_assoc]
    · calc
        x ++ u ++ y ++ v ++ z = x ++ (u ++ y) ++ v ++ z := by simp [List.append_assoc]
        _ = x ++ (y ++ v) ++ v ++ z := by rw [heq]
        _ = x ++ y ++ v ++ v ++ z := by simp [List.append_assoc]
  · right; left
    refine Or.inr ⟨hlen2, ?_⟩
    have h2 : lexLt (x ++ (y ++ v) ++ (v ++ z)) (x ++ (u ++ y) ++ (v ++ z)) := by
      have hcore := lexLt_append_right_of_length_eq hlen_uy.symm hgt (v ++ z) (v ++ z)
      simpa [List.append_assoc] using lexLt_append_left x hcore
    simpa [List.append_assoc] using h2

/-- Prefix consequence of equality in Lemma 1: if `x u u y z = x u y v z`, then `u` is a prefix
of `y ++ v ++ z`. -/
theorem fleischerS20_lemma1_eq_imp_prefix {α : Type} {x u y v z : List α}
    (heq : x ++ u ++ u ++ y ++ z = x ++ u ++ y ++ v ++ z) :
    u <+: (y ++ v ++ z) := by
  have h1 : (x ++ u) ++ (u ++ (y ++ z)) = (x ++ u) ++ (y ++ v ++ z) := by
    simpa [List.append_assoc] using heq
  have h2 : u ++ (y ++ z) = y ++ v ++ z := List.append_cancel_left h1
  exact ⟨y ++ z, h2⟩

/-! ## Section 3: State Traces, Simple Cycles, Repaired Lemma 2 (`[FS20-E1]`), and Lemma 3 -/

/-- Sequence of states visited by `M` starting at `q` while reading `w`:
`stateTrace M q (a₁ ⋯ aₘ) = [q, q·a₁, …, q·a₁⋯aₘ]`. -/
def stateTrace {α Q : Type} (M : AngDFA α Q) : Q → List α → List Q
  | q, [] => [q]
  | q, a :: w => q :: stateTrace M (M.step q a) w

/-- `stateTrace M q w` has length `w.length + 1`. -/
@[simp] theorem stateTrace_length {α Q : Type} (M : AngDFA α Q) (q : Q) (w : List α) :
    (stateTrace M q w).length = w.length + 1 := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [stateTrace, ih]

/-- Entry `i` of `stateTrace M q w` equals `M.runFrom q (w.take i)`. -/
theorem stateTrace_getElem {α Q : Type} (M : AngDFA α Q) (q : Q) (w : List α)
    (i : ℕ) (hi : i < (stateTrace M q w).length) :
    (stateTrace M q w)[i]'hi = M.runFrom q (w.take i) := by
  induction w generalizing q i with
  | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; rfl
  | cons a w ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [stateTrace, List.getElem_cons_succ, List.take_succ_cons, AngDFA.runFrom_cons]
          exact ih (M.step q a) i (by simp at hi ⊢; omega)

/-- Membership in `stateTrace M q w` iff `q' = M.runFrom q (w.take i)` for some `i ≤ w.length`. -/
theorem mem_stateTrace_iff {α Q : Type} (M : AngDFA α Q) (q : Q) (w : List α) (s : Q) :
    s ∈ stateTrace M q w ↔ ∃ i ≤ w.length, M.runFrom q (w.take i) = s := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, ?_, (stateTrace_getElem M q w i hi).symm⟩
    rw [stateTrace_length] at hi; omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by rw [stateTrace_length]; omega, ?_⟩
    exact stateTrace_getElem M q w i (by rw [stateTrace_length]; omega)

/-- `stateTrace` along a concatenation `u ++ v` joins `dropLast` of `u` with the trace of `v`. -/
theorem stateTrace_append {α Q : Type} (M : AngDFA α Q) (q : Q) (u v : List α) :
    stateTrace M q (u ++ v) = (stateTrace M q u).dropLast ++ stateTrace M (M.runFrom q u) v := by
  induction u generalizing q with
  | nil => simp [stateTrace]
  | cons a u ih =>
      simp only [List.cons_append, stateTrace, AngDFA.runFrom_cons]
      have hne : stateTrace M (M.step q a) u ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ih (M.step q a)]

/-- The finite set of states visited on `stateTrace M q y`. -/
def cycleStates {α Q : Type} [DecidableEq Q] (M : AngDFA α Q) (q : Q) (y : List α) : Finset Q :=
  (stateTrace M q y).toFinset

/-- A word `v` traces a simple cycle at state `q` in `M` iff `v ≠ []`, `M.runFrom q v = q`,
and all intermediate states `(stateTrace M q v).dropLast` are pairwise distinct. -/
def IsSimpleCycle {α Q : Type} (M : AngDFA α Q) (q : Q) (v : List α) : Prop :=
  v ≠ [] ∧ M.runFrom q v = q ∧ (stateTrace M q v).dropLast.Nodup

/-- Every simple cycle of length `|v|` visits exactly `|v|` distinct states. -/
theorem cycleStates_card_of_isSimpleCycle {α Q : Type} [DecidableEq Q] (M : AngDFA α Q)
    {q : Q} {v : List α} (h : IsSimpleCycle M q v) :
    (cycleStates M q v).card = v.length := by
  rcases h with ⟨hv, hloop, hnodup⟩
  have hdl_len : (stateTrace M q v).dropLast.length = v.length := by
    simp [List.length_dropLast]
  have hset_eq : (stateTrace M q v).toFinset = (stateTrace M q v).dropLast.toFinset := by
    ext s
    simp only [List.mem_toFinset]
    constructor
    · intro hs
      rw [mem_stateTrace_iff] at hs
      rcases hs with ⟨i, hi, rfl⟩
      by_cases hilt : i < v.length
      · rw [List.mem_iff_getElem]
        refine ⟨i, by rw [hdl_len]; exact hilt, ?_⟩
        rw [List.getElem_dropLast]
        exact stateTrace_getElem M q v i (by rw [stateTrace_length]; omega)
      · have hiv : i = v.length := by omega
        subst hiv
        rw [List.take_length, hloop]
        rw [List.mem_iff_getElem]
        refine ⟨0, by rw [hdl_len]; exact List.length_pos_of_ne_nil hv, ?_⟩
        rw [List.getElem_dropLast]
        simpa using stateTrace_getElem M q v 0 (by simp)
    · intro hs
      exact List.dropLast_subset _ hs
  unfold cycleStates
  rw [hset_eq, List.toFinset_card_of_nodup hnodup, hdl_len]

/-- If `stateTrace M q w` is `Nodup`, then `w.length < Fintype.card Q`. -/
theorem length_lt_card_of_nodup_stateTrace {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) {q : Q} {w : List α} (h : (stateTrace M q w).Nodup) :
    w.length < Fintype.card Q := by
  have hcard : (stateTrace M q w).length ≤ Fintype.card Q := by
    rw [← List.toFinset_card_of_nodup h]
    exact Finset.card_le_univ _
  rw [stateTrace_length] at hcard
  omega

-- Helper: if `stateTrace M q w` has a duplicate, there is a minimal prefix `x` with a duplicate
-- whose proper prefix is `Nodup`, yielding a simple cycle `x = u ++ v`.
private theorem exists_first_simple_cycle {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) (q : Q) (w : List α) (hdup : ¬ (stateTrace M q w).Nodup) :
    ∃ u v rem : List α,
      w = u ++ v ++ rem ∧
      v ≠ [] ∧
      M.runFrom q u = M.runFrom q (u ++ v) ∧
      (u ++ v).length ≤ Fintype.card Q ∧
      IsSimpleCycle M (M.runFrom q u) v := by
  classical
  have hex : ∃ m : ℕ, m ≤ w.length ∧ ¬ (stateTrace M q (w.take m)).Nodup :=
    ⟨w.length, le_rfl, by simpa using hdup⟩
  let m := Nat.find hex
  have hm_spec : m ≤ w.length ∧ ¬ (stateTrace M q (w.take m)).Nodup := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0] at hm_spec
    simp [stateTrace] at hm_spec
  let x := w.take m
  let x' := w.take (m - 1)
  have hx_len : x.length = m := by simp [x, Nat.min_eq_left hm_spec.1]
  have hx'_nodup : (stateTrace M q x').Nodup := by
    have hlt : m - 1 < m := by omega
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    exact hnot (by omega)
  have hm_lt : m - 1 < w.length := by omega
  have hx_eq : x = x' ++ [w[m - 1]'hm_lt] := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => simp only [x]; rw [this, List.take_succ_eq_append_getElem hm_lt]
  let q_end := M.runFrom q x
  have htr_x : stateTrace M q x = stateTrace M q x' ++ [q_end] := by
    rw [hx_eq, stateTrace_append]
    have hdl : (stateTrace M q x').dropLast ++ [M.runFrom q x'] = stateTrace M q x' := by
      have hne : stateTrace M q x' ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      conv_rhs => rw [← List.dropLast_append_getLast hne]
      congr 1
      have hlast : (stateTrace M q x').getLast hne = M.runFrom q x' := by
        rw [List.getLast_eq_getElem]
        have h := stateTrace_getElem M q x' x'.length (by simp)
        simpa [stateTrace_length] using h
      rw [hlast]
    have hstep : stateTrace M (M.runFrom q x') [w[m - 1]'hm_lt] =
        [M.runFrom q x', M.step (M.runFrom q x') (w[m - 1]'hm_lt)] := rfl
    rw [hstep, show [M.runFrom q x', M.step (M.runFrom q x') (w[m - 1]'hm_lt)] =
      [M.runFrom q x'] ++ [M.step (M.runFrom q x') (w[m - 1]'hm_lt)] from rfl,
      ← List.append_assoc, hdl]
    simp [q_end, hx_eq, AngDFA.runFrom_append]
  have hmem_end : q_end ∈ stateTrace M q x' := by
    by_contra hnotmem
    have hnodup_x : (stateTrace M q x).Nodup := by
      rw [htr_x, List.nodup_append]
      refine ⟨hx'_nodup, List.nodup_singleton q_end, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      intro heq
      exact hnotmem (heq ▸ ha)
    exact hm_spec.2 hnodup_x
  rw [mem_stateTrace_iff] at hmem_end
  rcases hmem_end with ⟨i, hi_le, hi_eq⟩
  have hx'_len : x'.length = m - 1 := by simp [x', Nat.min_eq_left (by omega : m - 1 ≤ w.length)]
  have hi_lt_m : i < m := by omega
  let u := x.take i
  let v := x.drop i
  let rem := w.drop m
  have huv_eq : u ++ v = x := List.take_append_drop i x
  have hu_eq : u = x'.take i := by
    dsimp only [u]
    rw [hx_eq, List.take_append_of_le_length (by omega)]
  have hv_ne : v ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [v, hx_len] at this
    omega
  have hloop : M.runFrom q u = M.runFrom q (u ++ v) := by
    rw [huv_eq, hu_eq]
    exact hi_eq
  have huv_len : (u ++ v).length ≤ Fintype.card Q := by
    have hlt := length_lt_card_of_nodup_stateTrace M hx'_nodup
    rw [huv_eq, hx_len]
    rw [hx'_len] at hlt
    omega
  have hsimp : IsSimpleCycle M (M.runFrom q u) v := by
    refine ⟨hv_ne, ?_, ?_⟩
    · rw [← AngDFA.runFrom_append, ← hloop]
    · have htr_split : stateTrace M q x' =
          (stateTrace M q u).dropLast ++ (stateTrace M (M.runFrom q u) v).dropLast := by
        have h1 : (stateTrace M q x).dropLast = stateTrace M q x' := by
          rw [htr_x, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          simp
        rw [← h1, ← huv_eq, stateTrace_append]
        have hne_v : stateTrace M (M.runFrom q u) v ≠ [] := by
          intro h; have := congrArg List.length h; simp at this
        rw [List.dropLast_append_of_ne_nil hne_v]
      rw [htr_split, List.nodup_append] at hx'_nodup
      exact hx'_nodup.2.1
  refine ⟨u, v, rem, ?_, hv_ne, hloop, huv_len, hsimp⟩
  rw [huv_eq]
  exact (List.take_append_drop m w).symm

-- Helper: strip maximally many copies of nonempty `v` from the front of `rem`.
private theorem strip_max_copies {α : Type} (v : List α) (hv : v ≠ []) :
    ∀ rem : List α, ∃ (k : ℕ) (rem' : List α),
      rem = repeatWord v k ++ rem' ∧ ¬ (v <+: rem') := by
  intro rem
  induction hlen : rem.length using Nat.strong_induction_on generalizing rem with
  | h n ih =>
      classical
      by_cases hpre : v <+: rem
      · rcases hpre with ⟨rest, rfl⟩
        have hlt : rest.length < (v ++ rest).length := by
          simp only [List.length_append]
          have := List.length_pos_of_ne_nil hv
          omega
        obtain ⟨k, rem', hrem', hnot⟩ := ih rest.length (hlen ▸ hlt) rest rfl
        refine ⟨k + 1, rem', ?_, hnot⟩
        simp only [repeatWord_succ, List.append_assoc, hrem']
      · exact ⟨0, rem, by simp, hpre⟩

/-- A single factor block `u · v^exp` in Lemma 2's decomposition. -/
structure FactorBlock (α : Type) where
  -- Connecting prefix before the cycle `v`.
  u : List α
  -- Cycle word (empty only in the final trailing block).
  v : List α
  -- Positive repetition count (`exp ≥ 1`).
  exp : ℕ
  deriving DecidableEq

/-- The word generated by a single `FactorBlock`: `u ++ v^exp`. -/
def FactorBlock.word {α : Type} (b : FactorBlock α) : List α :=
  b.u ++ repeatWord b.v b.exp

/-- Concatenation of all blocks in a Lemma 2 factorization. -/
def blocksWord {α : Type} (bs : List (FactorBlock α)) : List α :=
  (bs.map FactorBlock.word).flatten

/-- `blocksWord` distributes over list append. -/
theorem blocksWord_append {α : Type} (bs₁ bs₂ : List (FactorBlock α)) :
    blocksWord (bs₁ ++ bs₂) = blocksWord bs₁ ++ blocksWord bs₂ := by
  simp [blocksWord]

/-- `blocksWord` on a cons cell. -/
@[simp] theorem blocksWord_cons {α : Type} (b : FactorBlock α) (bs : List (FactorBlock α)) :
    blocksWord (b :: bs) = b.word ++ blocksWord bs := by
  simp [blocksWord]

/-- `blocksWord [] = []`. -/
@[simp] theorem blocksWord_nil {α : Type} : blocksWord ([] : List (FactorBlock α)) = [] := rfl

-- Helper: recursive maximal-strip simple-cycle factorization from arbitrary state `q`.
private theorem lemma2_construct {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) :
    ∀ (len : ℕ) (q : Q) (w : List α), w.length = len →
      ∃ bs : List (FactorBlock α),
        blocksWord bs = w ∧
        (∀ j (hj : j < bs.length),
          1 ≤ (bs[j]'hj).exp ∧
          M.runFrom q (blocksWord (bs.take j) ++ (bs[j]'hj).u) =
            M.runFrom q (blocksWord (bs.take j) ++ (bs[j]'hj).u ++ (bs[j]'hj).v) ∧
          ((bs[j]'hj).u ++ (bs[j]'hj).v).length ≤ Fintype.card Q ∧
          ((bs[j]'hj).v ≠ [] → ¬ ((bs[j]'hj).v <+: blocksWord (bs.drop (j + 1)))) ∧
          ((bs[j]'hj).v ≠ [] →
            IsSimpleCycle M (M.runFrom q (blocksWord (bs.take j) ++ (bs[j]'hj).u)) (bs[j]'hj).v) ∧
          ((bs[j]'hj).v = [] → j + 1 = bs.length ∧ (bs[j]'hj).exp = 1)) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
      intro q w hwlen
      by_cases hw0 : w = []
      · subst hw0
        refine ⟨[], rfl, fun j hj => by simp at hj⟩
      · by_cases hnod : (stateTrace M q w).Nodup
        · refine ⟨[⟨w, [], 1⟩], by simp [FactorBlock.word], fun j hj => ?_⟩
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          refine ⟨le_rfl, by simp, ?_, fun h => absurd rfl h, fun h => absurd rfl h,
            fun _ => ⟨rfl, rfl⟩⟩
          have hlt := length_lt_card_of_nodup_stateTrace M hnod
          simp; omega
        · obtain ⟨u, v, rem, hw_eq, hv_ne, hloop, huv_len, hsimp⟩ :=
            exists_first_simple_cycle M q w hnod
          obtain ⟨k, rem', hrem_eq, hnotpre⟩ := strip_max_copies v hv_ne rem
          let b0 : FactorBlock α := ⟨u, v, k + 1⟩
          have hw_decomp : w = b0.word ++ rem' := by
            simp only [b0, FactorBlock.word, repeatWord_succ, List.append_assoc]
            rw [hw_eq, hrem_eq]; simp [List.append_assoc]
          have hrem'_lt : rem'.length < len := by
            rw [← hwlen, hw_decomp, List.length_append]
            have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
            simp only [b0, FactorBlock.word, List.length_append, repeatWord_length]
            nlinarith
          let q' := M.runFrom q b0.word
          have hq'_eq : q' = M.runFrom q u := by
            dsimp only [q', b0, FactorBlock.word]
            rw [AngDFA.runFrom_append]
            have hv_loop : M.runFrom (M.runFrom q u) v = M.runFrom q u := by
              rw [← AngDFA.runFrom_append, ← hloop]
            exact runFrom_repeatWord M hv_loop (k + 1)
          obtain ⟨bs', hbs'_word, hbs'_prop⟩ := ih rem'.length hrem'_lt q' rem' rfl
          refine ⟨b0 :: bs', ?_, fun j hj => ?_⟩
          · rw [blocksWord_cons, hbs'_word, hw_decomp]
          · cases j with
            | zero =>
                simp only [List.getElem_cons_zero, List.take_zero, blocksWord_nil, List.nil_append,
                  List.drop_succ_cons, List.drop_zero, hbs'_word]
                refine ⟨by dsimp only [b0]; omega, hloop, huv_len, fun _ => hnotpre, fun _ => hsimp,
                  fun h => absurd h hv_ne⟩
            | succ j =>
                have hj' : j < bs'.length := by simp at hj; omega
                obtain ⟨hexp, hlp, hlenb, hnp, hsc, hnil⟩ := hbs'_prop j hj'
                simp only [List.getElem_cons_succ, List.take_succ_cons, blocksWord_cons,
                  List.drop_succ_cons]
                have hrun_shift : ∀ s : List α,
                    M.runFrom q (b0.word ++ blocksWord (bs'.take j) ++ s) =
                      M.runFrom q' (blocksWord (bs'.take j) ++ s) := fun s => by
                  rw [List.append_assoc, AngDFA.runFrom_append]
                refine ⟨hexp, ?_, hlenb, hnp, ?_, ?_⟩
                · rw [hrun_shift, List.append_assoc (b0.word ++ blocksWord (bs'.take j)),
                    hrun_shift]
                  simpa [List.append_assoc] using hlp
                · intro hne
                  have h1 : M.runFrom q (b0.word ++ blocksWord (bs'.take j) ++ (bs'[j]'hj').u) =
                      M.runFrom q' (blocksWord (bs'.take j) ++ (bs'[j]'hj').u) :=
                    hrun_shift (bs'[j]'hj').u
                  rw [h1]
                  exact hsc hne
                · intro hveq
                  obtain ⟨hlast, he1⟩ := hnil hveq
                  exact ⟨by simp [hlast], he1⟩

-- Helper: replacing exponents at indices `a < b` in `blocksWord bs` preserves `M.run`.
private theorem run_blocksWord_replace_exps {α Q : Type} (M : AngDFA α Q)
    (bs : List (FactorBlock α))
    (hloop : ∀ j (hj : j < bs.length),
      M.run (blocksWord (bs.take j) ++ (bs[j]'hj).u) =
        M.run (blocksWord (bs.take j) ++ (bs[j]'hj).u ++ (bs[j]'hj).v))
    (f : ℕ → ℕ) :
    let bs' : List (FactorBlock α) :=
      (List.range bs.length).map fun j =>
        if hj : j < bs.length then ⟨(bs[j]'hj).u, (bs[j]'hj).v, f j⟩ else ⟨[], [], 0⟩
    M.run (blocksWord bs') = M.run (blocksWord bs) := by
  intro bs'
  have haux : ∀ k (hk : k ≤ bs.length),
      M.run (blocksWord (bs'.take k)) = M.run (blocksWord (bs.take k)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hklt : k < bs.length := by omega
        have hk_le : k ≤ bs.length := by omega
        have htake_bs : bs.take (k + 1) = bs.take k ++ [bs[k]'hklt] :=
          List.take_succ_eq_append_getElem hklt
        have hbs'_len : bs'.length = bs.length := by simp [bs']
        have htake_bs' : bs'.take (k + 1) = bs'.take k ++ [bs'[k]'(hbs'_len ▸ hklt)] :=
          List.take_succ_eq_append_getElem (hbs'_len ▸ hklt)
        have hb'_eq : bs'[k]'(hbs'_len ▸ hklt) = ⟨(bs[k]'hklt).u, (bs[k]'hklt).v, f k⟩ := by
          simp [bs', hklt]
        rw [htake_bs, htake_bs', hb'_eq, blocksWord_append, blocksWord_append,
          blocksWord_cons, blocksWord_nil, List.append_nil,
          blocksWord_cons, blocksWord_nil, List.append_nil]
        simp only [FactorBlock.word, AngDFA.run_append, ih hk_le]
        have hlp := hloop k hklt
        have hloop_v : M.runFrom (M.run (blocksWord (bs.take k) ++ (bs[k]'hklt).u))
            (bs[k]'hklt).v = M.run (blocksWord (bs.take k) ++ (bs[k]'hklt).u) := by
          rw [← AngDFA.run_append, ← hlp]
        simp only [AngDFA.runFrom_append, ← AngDFA.run_append]
        have hrep : ∀ m : ℕ,
            M.run (blocksWord (bs.take k) ++ (bs[k]'hklt).u ++ repeatWord (bs[k]'hklt).v m) =
              M.run (blocksWord (bs.take k) ++ (bs[k]'hklt).u) := fun m => by
          rw [AngDFA.run_append, runFrom_repeatWord M hloop_v m]
        rw [hrep (f k), hrep (bs[k]'hklt).exp]
  have hlen' : bs'.length = bs.length := by simp [bs']
  have h1 := haux bs.length le_rfl
  rwa [List.take_length, show bs'.take bs.length = bs' by rw [← hlen', List.take_length]] at h1

-- Helper: split `blocksWord bs` around two indices `a < b`.
private theorem blocksWord_split_two {α : Type} (bs : List (FactorBlock α))
    {a b : ℕ} (hab : a < b) (hb : b < bs.length) :
    blocksWord bs =
      blocksWord (bs.take a) ++ (bs[a]'(Nat.lt_trans hab hb)).word ++
      blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
      (bs[b]'hb).word ++ blocksWord (bs.drop (b + 1)) := by
  have ha : a < bs.length := Nat.lt_trans hab hb
  have h1 : bs = bs.take a ++ [bs[a]'ha] ++ bs.drop (a + 1) := by
    have := (List.take_append_drop (a + 1) bs).symm
    rw [List.take_succ_eq_append_getElem ha] at this
    exact this
  have hba_lt : b - (a + 1) < (bs.drop (a + 1)).length := by
    simp only [List.length_drop]; omega
  have h2 : bs.drop (a + 1) = (bs.drop (a + 1)).take (b - (a + 1)) ++
      [(bs.drop (a + 1))[b - (a + 1)]'hba_lt] ++ (bs.drop (a + 1)).drop (b - (a + 1) + 1) := by
    have := (List.take_append_drop (b - (a + 1) + 1) (bs.drop (a + 1))).symm
    rw [List.take_succ_eq_append_getElem hba_lt] at this
    exact this
  have hget : (bs.drop (a + 1))[b - (a + 1)]'hba_lt = bs[b]'hb := by
    simp only [List.getElem_drop]
    congr 1; omega
  have hdrop : (bs.drop (a + 1)).drop (b - (a + 1) + 1) = bs.drop (b + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [h2, hget, hdrop] at h1
  conv_lhs => rw [h1]
  simp only [blocksWord_append, blocksWord_cons, blocksWord_nil, List.append_nil, List.append_assoc]

-- Helper: suffix `blocksWord (bs.drop (a + 1))` expanded past `b > a`.
private theorem blocksWord_drop_split {α : Type} (bs : List (FactorBlock α))
    {a b : ℕ} (hab : a < b) (hb : b < bs.length) :
    blocksWord (bs.drop (a + 1)) =
      blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
      (bs[b]'hb).word ++ blocksWord (bs.drop (b + 1)) := by
  have hba_lt : b - (a + 1) < (bs.drop (a + 1)).length := by
    simp only [List.length_drop]; omega
  have h2 : bs.drop (a + 1) = (bs.drop (a + 1)).take (b - (a + 1)) ++
      [(bs.drop (a + 1))[b - (a + 1)]'hba_lt] ++ (bs.drop (a + 1)).drop (b - (a + 1) + 1) := by
    have := (List.take_append_drop (b - (a + 1) + 1) (bs.drop (a + 1))).symm
    rw [List.take_succ_eq_append_getElem hba_lt] at this
    exact this
  have hget : (bs.drop (a + 1))[b - (a + 1)]'hba_lt = bs[b]'hb := by
    simp only [List.getElem_drop]; congr 1; omega
  have hdrop : (bs.drop (a + 1)).drop (b - (a + 1) + 1) = bs.drop (b + 1) := by
    rw [List.drop_drop]; congr 1; omega
  conv_lhs => rw [h2, hget, hdrop]
  simp only [blocksWord_append, blocksWord_cons, blocksWord_nil, List.append_nil, List.append_assoc]

-- Helper: replacing two exponents at `a < b` produces the exact swapped word in `L(M)`.
private theorem blocksWord_swap_mem_lang {α Q : Type} (M : AngDFA α Q)
    (bs : List (FactorBlock α))
    (hloop : ∀ j (hj : j < bs.length),
      M.run (blocksWord (bs.take j) ++ (bs[j]'hj).u) =
        M.run (blocksWord (bs.take j) ++ (bs[j]'hj).u ++ (bs[j]'hj).v))
    (hmem : M.lang (blocksWord bs) = true)
    {a b : ℕ} (hab : a < b) (hb : b < bs.length) (ea eb : ℕ) :
    let ha : a < bs.length := Nat.lt_trans hab hb
    M.lang (blocksWord (bs.take a) ++ (bs[a]'ha).u ++ repeatWord (bs[a]'ha).v ea ++
      blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
      (bs[b]'hb).u ++ repeatWord (bs[b]'hb).v eb ++ blocksWord (bs.drop (b + 1))) = true := by
  intro ha
  let f : ℕ → ℕ := fun j =>
    if j = a then ea else if j = b then eb else if hj : j < bs.length then (bs[j]'hj).exp else 0
  let bs' : List (FactorBlock α) :=
    (List.range bs.length).map fun j =>
      if hj : j < bs.length then ⟨(bs[j]'hj).u, (bs[j]'hj).v, f j⟩ else ⟨[], [], 0⟩
  have hrun := run_blocksWord_replace_exps M bs hloop f
  have hlen' : bs'.length = bs.length := by simp [bs']
  have htake_a : bs'.take a = bs.take a := by
    apply List.ext_getElem
    · simp [hlen']
    · intro j hj1 hj2
      have hjlt : j < a := by simp [hlen'] at hj1; omega
      have hjb : j < bs.length := by omega
      simp [bs', f, hjb, Nat.ne_of_lt hjlt, Nat.ne_of_lt (Nat.lt_trans hjlt hab)]
  have hmid : (bs'.drop (a + 1)).take (b - (a + 1)) = (bs.drop (a + 1)).take (b - (a + 1)) := by
    apply List.ext_getElem
    · simp [hlen']
    · intro j hj1 hj2
      have hjlt : j < b - (a + 1) := by simp [hlen'] at hj1; omega
      have hidx_gt : a < a + 1 + j := by omega
      have hidx_lt : a + 1 + j < b := by omega
      have hidx_b : a + 1 + j < bs.length := by omega
      simp [bs', f, hidx_b, Nat.ne_of_gt hidx_gt, Nat.ne_of_lt hidx_lt]
  have hdrop_b : bs'.drop (b + 1) = bs.drop (b + 1) := by
    apply List.ext_getElem
    · simp [hlen']
    · intro j hj1 hj2
      have hidx_b : b + 1 + j < bs.length := by simp [hlen'] at hj1; omega
      have hne_a : b + 1 + j ≠ a := by omega
      have hne_b : b + 1 + j ≠ b := by omega
      simp [bs', f, hidx_b, hne_a, hne_b]
  have hword_eq : blocksWord bs' =
      blocksWord (bs.take a) ++ (bs[a]'ha).u ++ repeatWord (bs[a]'ha).v ea ++
      blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
      (bs[b]'hb).u ++ repeatWord (bs[b]'hb).v eb ++ blocksWord (bs.drop (b + 1)) := by
    rw [blocksWord_split_two bs' hab (hlen' ▸ hb), htake_a, hmid, hdrop_b]
    have hga : bs'[a]'(hlen' ▸ ha) = ⟨(bs[a]'ha).u, (bs[a]'ha).v, ea⟩ := by
      simp [bs', f, ha]
    have hgb : bs'[b]'(hlen' ▸ hb) = ⟨(bs[b]'hb).u, (bs[b]'hb).v, eb⟩ := by
      simp [bs', f, hb, Nat.ne_of_gt hab]
    rw [hga, hgb]
    simp [FactorBlock.word, List.append_assoc]
  rw [← hword_eq]
  change M.accept (M.run (blocksWord bs')) = true
  rw [hrun]
  exact hmem

/-- **Repaired Lemma 2 (`Fleischer & Shallit 2020`, p. 4, `[FS20-E1]`):**
For every `n`-state DFA `M` and every word `w`, there is a simple-cycle block factorization
`w = u₁ v₁^{i₁} ⋯ uₖ vₖ^{iₖ}` satisfying Properties (a)–(c) (with corrected current-state trace,
explicit `vⱼ ≠ []` guard, and simple-cycle invariant); if moreover `w ∈ S(L(M))`, then
(d) the cycle lengths `|vⱼ|` are pairwise distinct and (e) at most one index has `iⱼ > n`. -/
theorem fleischerS20_lemma2 {α Q : Type} [LinearOrder α] [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) (w : List α) :
    ∃ bs : List (FactorBlock α),
      blocksWord bs = w ∧
      (∀ j (hj : j < bs.length),
        1 ≤ (bs[j]'hj).exp ∧
        M.run (blocksWord (bs.take j) ++ (bs[j]'hj).u) =
          M.run (blocksWord (bs.take j) ++ (bs[j]'hj).u ++ (bs[j]'hj).v) ∧
        ((bs[j]'hj).u ++ (bs[j]'hj).v).length ≤ Fintype.card Q ∧
        ((bs[j]'hj).v ≠ [] → ¬ ((bs[j]'hj).v <+: blocksWord (bs.drop (j + 1)))) ∧
        ((bs[j]'hj).v ≠ [] →
          IsSimpleCycle M (M.run (blocksWord (bs.take j) ++ (bs[j]'hj).u)) (bs[j]'hj).v) ∧
        ((bs[j]'hj).v = [] → j + 1 = bs.length ∧ (bs[j]'hj).exp = 1)) ∧
      (lexSmallest (dfaLangProp M) w →
        (∀ a b (ha : a < bs.length) (hb : b < bs.length), a < b →
          (bs[a]'ha).v.length ≠ (bs[b]'hb).v.length) ∧
        (∀ a b (ha : a < bs.length) (hb : b < bs.length), a < b →
          Fintype.card Q < (bs[a]'ha).exp → ¬ (Fintype.card Q < (bs[b]'hb).exp))) := by
  obtain ⟨bs, hbs_word, hbs_prop⟩ := lemma2_construct M w.length M.start w rfl
  have hloop_all : ∀ j (hj : j < bs.length),
      M.run (blocksWord (bs.take j) ++ (bs[j]'hj).u) =
        M.run (blocksWord (bs.take j) ++ (bs[j]'hj).u ++ (bs[j]'hj).v) :=
    fun j hj => (hbs_prop j hj).2.1
  refine ⟨bs, hbs_word, hbs_prop, fun hmin => ⟨?_, ?_⟩⟩
  · -- Property (d): pairwise distinct `|v_j|`
    intro a b ha hb hab hveq
    have hva_ne : (bs[a]'ha).v ≠ [] := by
      intro h0
      have hlast := ((hbs_prop a ha).2.2.2.2.2 h0).1
      omega
    have hea_pos : 1 ≤ (bs[a]'ha).exp := (hbs_prop a ha).1
    have heb_pos : 1 ≤ (bs[b]'hb).exp := (hbs_prop b hb).1
    let X := blocksWord (bs.take a) ++ (bs[a]'ha).u ++ repeatWord (bs[a]'ha).v ((bs[a]'ha).exp - 1)
    let U := (bs[a]'ha).v
    let Y := blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
      (bs[b]'hb).u ++ repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - 1)
    let V := (bs[b]'hb).v
    let Z := blocksWord (bs.drop (b + 1))
    have hw_eq : X ++ U ++ Y ++ V ++ Z = w := by
      rw [← hbs_word, blocksWord_split_two bs hab hb]
      simp only [X, U, Y, V, Z, FactorBlock.word]
      have ha1 : repeatWord (bs[a]'ha).v (bs[a]'ha).exp =
          repeatWord (bs[a]'ha).v ((bs[a]'ha).exp - 1) ++ (bs[a]'ha).v := by
        conv_lhs => rw [show (bs[a]'ha).exp = ((bs[a]'ha).exp - 1) + 1 by omega]
        exact repeatWord_succ_right _ _
      have hb1 : repeatWord (bs[b]'hb).v (bs[b]'hb).exp =
          repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - 1) ++ (bs[b]'hb).v := by
        conv_lhs => rw [show (bs[b]'hb).exp = ((bs[b]'hb).exp - 1) + 1 by omega]
        exact repeatWord_succ_right _ _
      rw [ha1, hb1]; simp [List.append_assoc]
    have hw'_mem : dfaLangProp M (X ++ U ++ U ++ Y ++ Z) := by
      have h1 := blocksWord_swap_mem_lang M bs hloop_all (hbs_word.symm ▸ hmin.1) hab hb
        ((bs[a]'ha).exp + 1) ((bs[b]'hb).exp - 1)
      have heq : X ++ U ++ U ++ Y ++ Z =
          blocksWord (bs.take a) ++ (bs[a]'ha).u ++ repeatWord (bs[a]'ha).v ((bs[a]'ha).exp + 1) ++
          blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
          (bs[b]'hb).u ++ repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - 1) ++
          blocksWord (bs.drop (b + 1)) := by
        simp only [X, U, Y, Z]
        have : repeatWord (bs[a]'ha).v ((bs[a]'ha).exp + 1) =
            repeatWord (bs[a]'ha).v ((bs[a]'ha).exp - 1) ++ (bs[a]'ha).v ++ (bs[a]'ha).v := by
          rw [show (bs[a]'ha).exp + 1 = ((bs[a]'ha).exp - 1) + 1 + 1 by omega,
            repeatWord_succ_right, repeatWord_succ_right]
        rw [this]; simp [List.append_assoc]
      rwa [heq]
    have hw''_mem : dfaLangProp M (X ++ Y ++ V ++ V ++ Z) := by
      have h1 := blocksWord_swap_mem_lang M bs hloop_all (hbs_word.symm ▸ hmin.1) hab hb
        ((bs[a]'ha).exp - 1) ((bs[b]'hb).exp + 1)
      have heq : X ++ Y ++ V ++ V ++ Z =
          blocksWord (bs.take a) ++ (bs[a]'ha).u ++ repeatWord (bs[a]'ha).v ((bs[a]'ha).exp - 1) ++
          blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
          (bs[b]'hb).u ++ repeatWord (bs[b]'hb).v ((bs[b]'hb).exp + 1) ++
          blocksWord (bs.drop (b + 1)) := by
        simp only [X, Y, V, Z]
        have : repeatWord (bs[b]'hb).v ((bs[b]'hb).exp + 1) =
            repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - 1) ++ (bs[b]'hb).v ++ (bs[b]'hb).v := by
          rw [show (bs[b]'hb).exp + 1 = ((bs[b]'hb).exp - 1) + 1 + 1 by omega,
            repeatWord_succ_right, repeatWord_succ_right]
        rw [this]; simp [List.append_assoc]
      rwa [heq]
    have hmin_eq : X ++ U ++ U ++ Y ++ Z = X ++ U ++ Y ++ V ++ Z := by
      rcases fleischerS20_lemma1 X U Y V Z hveq with hlt1 | hlt2 | ⟨heq1, _⟩
      · have hlen : (X ++ U ++ U ++ Y ++ Z).length = w.length := by
          rw [← hw_eq]; simp only [List.length_append]; dsimp only [U, V]; rw [hveq]; ring
        exact False.elim ((radixLe_iff_not_radixLt _ _).mp (hmin.2 _ hw'_mem hlen) (hw_eq ▸ hlt1))
      · have hlen : (X ++ Y ++ V ++ V ++ Z).length = w.length := by
          rw [← hw_eq]; simp only [List.length_append]; dsimp only [U, V]; rw [hveq]; ring
        exact False.elim ((radixLe_iff_not_radixLt _ _).mp (hmin.2 _ hw''_mem hlen) (hw_eq ▸ hlt2))
      · exact heq1
    have hpre : U <+: Y ++ V ++ Z := fleischerS20_lemma1_eq_imp_prefix hmin_eq
    have hrem_eq : Y ++ V ++ Z = blocksWord (bs.drop (a + 1)) := by
      rw [blocksWord_drop_split bs hab hb]
      simp only [Y, V, Z, FactorBlock.word]
      have hb1 : repeatWord (bs[b]'hb).v (bs[b]'hb).exp =
          repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - 1) ++ (bs[b]'hb).v := by
        conv_lhs => rw [show (bs[b]'hb).exp = ((bs[b]'hb).exp - 1) + 1 by omega]
        exact repeatWord_succ_right _ _
      rw [hb1]; simp [List.append_assoc]
    rw [hrem_eq] at hpre
    exact (hbs_prop a ha).2.2.2.1 hva_ne hpre
  · -- Property (e): at most one `j` with `exp > n`
    intro a b ha hb hab hea heb
    have hn_pos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
    have hva_ne : (bs[a]'ha).v ≠ [] := by
      intro h0
      have hlast := ((hbs_prop a ha).2.2.2.2.2 h0).1
      omega
    have hvb_ne : (bs[b]'hb).v ≠ [] := by
      intro h0
      have he1 := ((hbs_prop b hb).2.2.2.2.2 h0).2
      omega
    have hva_le : (bs[a]'ha).v.length ≤ Fintype.card Q := by
      have := (hbs_prop a ha).2.2.1; simp at this; omega
    have hvb_le : (bs[b]'hb).v.length ≤ Fintype.card Q := by
      have := (hbs_prop b hb).2.2.1; simp at this; omega
    have hvb_pos : 1 ≤ (bs[b]'hb).v.length := List.length_pos_of_ne_nil hvb_ne
    let p := (bs[a]'ha).v.length
    let r := (bs[b]'hb).v.length
    let X := blocksWord (bs.take a) ++ (bs[a]'ha).u ++ repeatWord (bs[a]'ha).v ((bs[a]'ha).exp - r)
    let U := repeatWord (bs[a]'ha).v r
    let Y := blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
      (bs[b]'hb).u ++ repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - p)
    let V := repeatWord (bs[b]'hb).v p
    let Z := blocksWord (bs.drop (b + 1))
    have hUV : U.length = V.length := by simp [U, V, p, r]; ring
    have hw_eq : X ++ U ++ Y ++ V ++ Z = w := by
      rw [← hbs_word, blocksWord_split_two bs hab hb]
      simp only [X, U, Y, V, Z, FactorBlock.word]
      have ha1 : repeatWord (bs[a]'ha).v (bs[a]'ha).exp =
          repeatWord (bs[a]'ha).v ((bs[a]'ha).exp - r) ++ repeatWord (bs[a]'ha).v r := by
        rw [← repeatWord_add]; congr 1; omega
      have hb1 : repeatWord (bs[b]'hb).v (bs[b]'hb).exp =
          repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - p) ++ repeatWord (bs[b]'hb).v p := by
        rw [← repeatWord_add]; congr 1; omega
      rw [ha1, hb1]; simp [List.append_assoc]
    have hw'_mem : dfaLangProp M (X ++ U ++ U ++ Y ++ Z) := by
      have h1 := blocksWord_swap_mem_lang M bs hloop_all (hbs_word.symm ▸ hmin.1) hab hb
        ((bs[a]'ha).exp + r) ((bs[b]'hb).exp - p)
      have heq : X ++ U ++ U ++ Y ++ Z =
          blocksWord (bs.take a) ++ (bs[a]'ha).u ++ repeatWord (bs[a]'ha).v ((bs[a]'ha).exp + r) ++
          blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
          (bs[b]'hb).u ++ repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - p) ++
          blocksWord (bs.drop (b + 1)) := by
        simp only [X, U, Y, Z]
        have : repeatWord (bs[a]'ha).v ((bs[a]'ha).exp + r) =
            repeatWord (bs[a]'ha).v ((bs[a]'ha).exp - r) ++
            repeatWord (bs[a]'ha).v r ++ repeatWord (bs[a]'ha).v r := by
          rw [← repeatWord_add, ← repeatWord_add]; congr 1; omega
        rw [this]; simp [List.append_assoc]
      rwa [heq]
    have hw''_mem : dfaLangProp M (X ++ Y ++ V ++ V ++ Z) := by
      have h1 := blocksWord_swap_mem_lang M bs hloop_all (hbs_word.symm ▸ hmin.1) hab hb
        ((bs[a]'ha).exp - r) ((bs[b]'hb).exp + p)
      have heq : X ++ Y ++ V ++ V ++ Z =
          blocksWord (bs.take a) ++ (bs[a]'ha).u ++ repeatWord (bs[a]'ha).v ((bs[a]'ha).exp - r) ++
          blocksWord ((bs.drop (a + 1)).take (b - (a + 1))) ++
          (bs[b]'hb).u ++ repeatWord (bs[b]'hb).v ((bs[b]'hb).exp + p) ++
          blocksWord (bs.drop (b + 1)) := by
        simp only [X, Y, V, Z]
        have : repeatWord (bs[b]'hb).v ((bs[b]'hb).exp + p) =
            repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - p) ++
            repeatWord (bs[b]'hb).v p ++ repeatWord (bs[b]'hb).v p := by
          rw [← repeatWord_add, ← repeatWord_add]; congr 1; omega
        rw [this]; simp [List.append_assoc]
      rwa [heq]
    have hmin_eq : X ++ U ++ U ++ Y ++ Z = X ++ U ++ Y ++ V ++ Z := by
      rcases fleischerS20_lemma1 X U Y V Z hUV with hlt1 | hlt2 | ⟨heq1, _⟩
      · have hlen : (X ++ U ++ U ++ Y ++ Z).length = w.length := by
          rw [← hw_eq]; simp [hUV]; ring
        exact False.elim ((radixLe_iff_not_radixLt _ _).mp (hmin.2 _ hw'_mem hlen) (hw_eq ▸ hlt1))
      · have hlen : (X ++ Y ++ V ++ V ++ Z).length = w.length := by
          rw [← hw_eq]; simp [hUV]; ring
        exact False.elim ((radixLe_iff_not_radixLt _ _).mp (hmin.2 _ hw''_mem hlen) (hw_eq ▸ hlt2))
      · exact heq1
    have hpreU : U <+: Y ++ V ++ Z := fleischerS20_lemma1_eq_imp_prefix hmin_eq
    have hva_pre_U : (bs[a]'ha).v <+: U := by
      refine ⟨repeatWord (bs[a]'ha).v (r - 1), ?_⟩
      dsimp only [U]
      have hrr : repeatWord (bs[a]'ha).v r = (bs[a]'ha).v ++ repeatWord (bs[a]'ha).v (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        exact repeatWord_succ _ _
      exact hrr.symm
    have hpre_va : (bs[a]'ha).v <+: blocksWord (bs.drop (a + 1)) := by
      have hrem_eq : Y ++ V ++ Z = blocksWord (bs.drop (a + 1)) := by
        rw [blocksWord_drop_split bs hab hb]
        simp only [Y, V, Z, FactorBlock.word]
        have hb1 : repeatWord (bs[b]'hb).v (bs[b]'hb).exp =
            repeatWord (bs[b]'hb).v ((bs[b]'hb).exp - p) ++ repeatWord (bs[b]'hb).v p := by
          rw [← repeatWord_add]; congr 1; omega
        rw [hb1]; simp [List.append_assoc]
      rw [← hrem_eq]
      exact hva_pre_U.trans hpreU
    exact (hbs_prop a ha).2.2.2.1 hva_ne hpre_va

/-- A triple `(x, y, z)` representing the periodic family `x y^* z`. -/
structure FactorTuple (α : Type) where
  -- Prefix before the loop.
  x : List α
  -- Loop word (may be empty for finite singleton tuples).
  y : List α
  -- Suffix after the loop.
  z : List α
  deriving DecidableEq

/-- The `m`-th word `x y^m z` generated by a `FactorTuple`. -/
def FactorTuple.word {α : Type} (t : FactorTuple α) (m : ℕ) : List α :=
  t.x ++ repeatWord t.y m ++ t.z

/-- Length of `t.word m` is `(t.x ++ t.z).length + m * t.y.length`. -/
@[simp] theorem FactorTuple.word_length {α : Type} (t : FactorTuple α) (m : ℕ) :
    (t.word m).length = (t.x ++ t.z).length + m * t.y.length := by
  simp only [FactorTuple.word, List.length_append, repeatWord_length]
  ring

/-- A `FactorTuple` is valid with simple-cycle invariant for `M` iff `y` loops at `M.run x`,
`x ++ z ∈ L(M)`, and whenever `y ≠ []`, `y` traces a simple cycle at `M.run x`. -/
def ValidSimpleTuple {α Q : Type} (M : AngDFA α Q) (t : FactorTuple α) : Prop :=
  M.run (t.x ++ t.y) = M.run t.x ∧
    M.lang (t.x ++ t.z) = true ∧
    (t.y ≠ [] → IsSimpleCycle M (M.run t.x) t.y)

/-- Every word `t.word m` of a `ValidSimpleTuple` is accepted by `M`. -/
theorem ValidSimpleTuple.mem_lang {α Q : Type} {M : AngDFA α Q} {t : FactorTuple α}
    (ht : ValidSimpleTuple M t) (m : ℕ) : M.lang (t.word m) = true := by
  have hloop : M.runFrom (M.run t.x) t.y = M.run t.x := by
    rw [← AngDFA.run_append]; exact ht.1
  change M.accept (M.run (t.x ++ repeatWord t.y m ++ t.z)) = true
  rw [AngDFA.run_append, AngDFA.run_append, runFrom_repeatWord M hloop m, ← AngDFA.run_append]
  exact ht.2.1

-- Helper: arithmetic upper bound `∑_{ℓ=0}^n (n + (n - 1) * ℓ) ≤ n^3` for `n ≥ 3`.
private theorem sum_distinct_block_lengths_le_cube {n : ℕ} (hn : 3 ≤ n) :
    (∑ ℓ ∈ Finset.range (n + 1), (n + (n - 1) * ℓ)) ≤ n ^ 3 := by
  have h2sum : 2 * (∑ ℓ ∈ Finset.range (n + 1), (n + (n - 1) * ℓ)) =
      2 * n * (n + 1) + (n - 1) * (n * (n + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.mul_add]
    have htri : ∀ m : ℕ, 2 * (∑ ℓ ∈ Finset.range (m + 1), ℓ) = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, Nat.mul_add, ih]
          ring
    calc
      2 * ((n + 1) * n) + 2 * ((n - 1) * ∑ ℓ ∈ Finset.range (n + 1), ℓ)
          = 2 * n * (n + 1) + (n - 1) * (2 * ∑ ℓ ∈ Finset.range (n + 1), ℓ) := by ring
      _ = 2 * n * (n + 1) + (n - 1) * (n * (n + 1)) := by rw [htri n]
  have hle2 : 2 * (∑ ℓ ∈ Finset.range (n + 1), (n + (n - 1) * ℓ)) ≤ 2 * n ^ 3 := by
    rw [h2sum]
    have hn1 : 1 ≤ n := by omega
    have hstep : 2 * n * (n + 1) + (n - 1) * (n * (n + 1)) + n * (n * (n - 3) + (n - 1)) =
        2 * n ^ 3 := by
      zify [hn1, hn]; ring
    omega
  omega

-- Helper: sum of block lengths over a set of indices with pairwise distinct `|v_j| ≤ n`
-- and `|u_j| + |v_j| ≤ n`, where each block contributes at most `n + (n - 1) * |v_j|`.
private theorem sum_blocks_le_cube {α : Type} (n : ℕ) (hn : 3 ≤ n)
    (bs : List (FactorBlock α))
    (hdist : ∀ a b (ha : a < bs.length) (hb : b < bs.length), a < b →
      (bs[a]'ha).v.length ≠ (bs[b]'hb).v.length)
    (hbound : ∀ j (hj : j < bs.length), ((bs[j]'hj).u ++ (bs[j]'hj).v).length ≤ n)
    (wfn : Fin bs.length → ℕ)
    (hwfn : ∀ j : Fin bs.length, wfn j ≤ n + (n - 1) * (bs[j.val]'j.isLt).v.length) :
    (∑ j : Fin bs.length, wfn j) ≤ n ^ 3 := by
  let g : Fin bs.length → ℕ := fun j => (bs[j.val]'j.isLt).v.length
  have hinj : Function.Injective g := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact hdist a.val b.val a.isLt b.isLt hlt hab
    · exact hne (Fin.ext heq)
    · exact hdist b.val a.val b.isLt a.isLt hgt hab.symm
  have hsub : Finset.univ.image g ⊆ Finset.range (n + 1) := by
    intro ℓ hℓ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hℓ
    have hb := hbound j.val j.isLt
    simp only [List.length_append] at hb
    exact Finset.mem_range.mpr (by dsimp only [g]; omega)
  calc
    ∑ j : Fin bs.length, wfn j
        ≤ ∑ j : Fin bs.length, (n + (n - 1) * g j) := Finset.sum_le_sum fun j _ => hwfn j
    _ = ∑ ℓ ∈ Finset.univ.image g, (n + (n - 1) * ℓ) :=
        (Finset.sum_image (f := fun ℓ => n + (n - 1) * ℓ) (fun a _ b _ h => hinj h)).symm
    _ ≤ ∑ ℓ ∈ Finset.range (n + 1), (n + (n - 1) * ℓ) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ n ^ 3 := sum_distinct_block_lengths_le_cube hn

-- Helper: length of `blocksWord bs` equals sum of `FactorBlock.word` lengths over `Fin bs.length`.
private theorem blocksWord_length_eq_sum {α : Type} (bs : List (FactorBlock α)) :
    (blocksWord bs).length = ∑ j : Fin bs.length, (bs[j.val]'j.isLt).word.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      rw [blocksWord_cons, List.length_append, ih]
      change b.word.length + ∑ j : Fin bs.length, (bs[j.val]'j.isLt).word.length =
        ∑ j : Fin (bs.length + 1), ((b :: bs)[j.val]'j.isLt).word.length
      rw [Fin.sum_univ_succ]
      rfl

/-- **Lemma 3 (`Fleischer & Shallit 2020`, p. 5, with simple-cycle invariant):**
Let `M` be a DFA with `n ≥ 3` states and let `w ∈ S(L(M))`. Then there exist a valid simple-cycle
tuple `t = (x, y, z)` and `m : ℕ` such that `w = t.word m`, `|x ++ z| ≤ n^3`, and `|y| ≤ n`. -/
theorem fleischerS20_lemma3 {α Q : Type} [LinearOrder α] [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) (hn : 3 ≤ Fintype.card Q) {w : List α}
    (hw : lexSmallest (dfaLangProp M) w) :
    ∃ (t : FactorTuple α) (m : ℕ),
      t.word m = w ∧
      ValidSimpleTuple M t ∧
      (t.x ++ t.z).length ≤ Fintype.card Q ^ 3 ∧
      t.y.length ≤ Fintype.card Q := by
  set n := Fintype.card Q
  obtain ⟨bs, hbs_word, hbs_prop, hmin_prop⟩ := fleischerS20_lemma2 M w
  obtain ⟨hdist, huniq_big⟩ := hmin_prop hw
  by_cases hbig : ∃ j : Fin bs.length, n < (bs[j.val]'j.isLt).exp
  · obtain ⟨j0, hj0_big⟩ := hbig
    have hj0_vne : (bs[j0.val]'j0.isLt).v ≠ [] := by
      intro h0
      have he1 := ((hbs_prop j0.val j0.isLt).2.2.2.2.2 h0).2
      omega
    let x := blocksWord (bs.take j0.val) ++ (bs[j0.val]'j0.isLt).u
    let y := (bs[j0.val]'j0.isLt).v
    let z := blocksWord (bs.drop (j0.val + 1))
    let t : FactorTuple α := ⟨x, y, z⟩
    have ht_word : t.word (bs[j0.val]'j0.isLt).exp = w := by
      have hsplit : bs = bs.take j0.val ++ [bs[j0.val]'j0.isLt] ++ bs.drop (j0.val + 1) := by
        have := (List.take_append_drop (j0.val + 1) bs).symm
        rwa [List.take_succ_eq_append_getElem j0.isLt] at this
      rw [← hbs_word]
      conv_rhs => rw [hsplit]
      simp only [t, FactorTuple.word, x, y, z, blocksWord_append, blocksWord_cons, blocksWord_nil,
        List.append_nil, FactorBlock.word, List.append_assoc]
    have ht_valid : ValidSimpleTuple M t := by
      refine ⟨(hbs_prop j0.val j0.isLt).2.1.symm, ?_,
        fun _ => (hbs_prop j0.val j0.isLt).2.2.2.2.1 hj0_vne⟩
      have hloop : M.runFrom (M.run x) y = M.run x := by
        rw [← AngDFA.run_append]; exact (hbs_prop j0.val j0.isLt).2.1.symm
      have hrun_eq : M.run (x ++ z) = M.run w := by
        rw [← ht_word]
        simp only [t, FactorTuple.word, AngDFA.run_append, runFrom_repeatWord M hloop]
      change M.accept (M.run (x ++ z)) = true
      rw [hrun_eq]
      exact hw.1
    have hxz_le : (x ++ z).length ≤ n ^ 3 := by
      let wfn : Fin bs.length → ℕ := fun j =>
        if j = j0 then (bs[j.val]'j.isLt).u.length else (bs[j.val]'j.isLt).word.length
      have hsum_eq : (x ++ z).length = ∑ j : Fin bs.length, wfn j := by
        have hsplit : bs = bs.take j0.val ++ [bs[j0.val]'j0.isLt] ++ bs.drop (j0.val + 1) := by
          have := (List.take_append_drop (j0.val + 1) bs).symm
          rwa [List.take_succ_eq_append_getElem j0.isLt] at this
        have htotal : (blocksWord bs).length = (blocksWord (bs.take j0.val)).length +
            (bs[j0.val]'j0.isLt).word.length + (blocksWord (bs.drop (j0.val + 1))).length := by
          conv_lhs => rw [hsplit]
          simp only [blocksWord_append, blocksWord_cons, blocksWord_nil, List.append_nil,
            List.length_append, Nat.add_assoc]
        have hsum_diff : (∑ j : Fin bs.length, wfn j) +
            ((bs[j0.val]'j0.isLt).exp * (bs[j0.val]'j0.isLt).v.length) =
            ∑ j : Fin bs.length, (bs[j.val]'j.isLt).word.length := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j0)]
          conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j0)]
          have herase : ∑ j ∈ Finset.univ.erase j0, wfn j =
              ∑ j ∈ Finset.univ.erase j0, (bs[j.val]'j.isLt).word.length :=
            Finset.sum_congr rfl fun j hj => by
              simp [wfn, (Finset.mem_erase.mp hj).1]
          rw [herase, Nat.add_assoc]
          congr 1
          simp [wfn, FactorBlock.word]
        rw [← blocksWord_length_eq_sum] at hsum_diff
        simp only [x, z, List.length_append]
        have hbw : (bs[j0.val]'j0.isLt).word.length =
            (bs[j0.val]'j0.isLt).u.length +
            (bs[j0.val]'j0.isLt).exp * (bs[j0.val]'j0.isLt).v.length := by
          simp [FactorBlock.word]
        omega
      rw [hsum_eq]
      refine sum_blocks_le_cube n hn bs hdist (fun j hj => (hbs_prop j hj).2.2.1) wfn fun j => ?_
      have hjb := (hbs_prop j.val j.isLt).2.2.1
      simp only [List.length_append] at hjb
      by_cases hjj : j = j0
      · simp only [wfn, hjj, ↓reduceIte]
        have : (bs[j0.val]'j0.isLt).u.length ≤ n := by
          have := (hbs_prop j0.val j0.isLt).2.2.1; simp at this; omega
        omega
      · simp only [wfn, hjj, ↓reduceIte, FactorBlock.word, List.length_append, repeatWord_length]
        have hexp_le : (bs[j.val]'j.isLt).exp ≤ n := by
          by_contra hgt
          have hgt' : n < (bs[j.val]'j.isLt).exp := by omega
          rcases Nat.lt_trichotomy j.val j0.val with hlt | heq | hgt2
          · exact huniq_big j.val j0.val j.isLt j0.isLt hlt hgt' hj0_big
          · exact hjj (Fin.ext heq)
          · exact huniq_big j0.val j.val j0.isLt j.isLt hgt2 hj0_big hgt'
        have hmul : (bs[j.val]'j.isLt).exp * (bs[j.val]'j.isLt).v.length ≤
            n * (bs[j.val]'j.isLt).v.length := Nat.mul_le_mul_right _ hexp_le
        have hsum_le : n * (bs[j.val]'j.isLt).v.length =
            (bs[j.val]'j.isLt).v.length + (n - 1) * (bs[j.val]'j.isLt).v.length := by
          have hn1 : 1 ≤ n := by omega
          zify [hn1]; ring
        omega
    have hy_le : y.length ≤ n := by
      dsimp only [y]
      have := (hbs_prop j0.val j0.isLt).2.2.1; simp at this; omega
    exact ⟨t, (bs[j0.val]'j0.isLt).exp, ht_word, ht_valid, hxz_le, hy_le⟩
  · push Not at hbig
    have hw_le : w.length ≤ n ^ 3 := by
      rw [← hbs_word, blocksWord_length_eq_sum]
      refine sum_blocks_le_cube n hn bs hdist (fun j hj => (hbs_prop j hj).2.2.1)
        (fun j => (bs[j.val]'j.isLt).word.length) fun j => ?_
      have hjb := (hbs_prop j.val j.isLt).2.2.1
      simp only [List.length_append] at hjb
      simp only [FactorBlock.word, List.length_append, repeatWord_length]
      have hmul : (bs[j.val]'j.isLt).exp * (bs[j.val]'j.isLt).v.length ≤
          n * (bs[j.val]'j.isLt).v.length := Nat.mul_le_mul_right _ (hbig j)
      have hsum_le : n * (bs[j.val]'j.isLt).v.length =
          (bs[j.val]'j.isLt).v.length + (n - 1) * (bs[j.val]'j.isLt).v.length := by
        have hn1 : 1 ≤ n := by omega
        zify [hn1]; ring
      omega
    refine ⟨⟨w, [], []⟩, 0, by simp [FactorTuple.word], ?_, by simpa using hw_le, by simp⟩
    exact ⟨by simp, by simpa [dfaLangProp] using hw.1, fun h => absurd rfl h⟩

/-! ## Section 4: Cycle-Disjointness and Repaired Lemma 4 (`[FS20-E2]`) -/

/-- Two tuples `t₁, t₂` are cycle-disjoint with respect to `M` iff the state sets visited by
their cycles `tr(q₀ · x, y)` and `tr(q₀ · x', y')` are either equal or disjoint. -/
def CycleDisjoint {α Q : Type} [DecidableEq Q] (M : AngDFA α Q)
    (t₁ t₂ : FactorTuple α) : Prop :=
  cycleStates M (M.run t₁.x) t₁.y = cycleStates M (M.run t₂.x) t₂.y ∨
    Disjoint (cycleStates M (M.run t₁.x) t₁.y) (cycleStates M (M.run t₂.x) t₂.y)

-- Helper: `cycleStates M q (repeatWord w r) = cycleStates M q w` for any loop `w` and `r ≥ 1`.
private theorem cycleStates_repeatWord {α Q : Type} [DecidableEq Q] (M : AngDFA α Q)
    {q : Q} {w : List α} (hloop : M.runFrom q w = q) {r : ℕ} (hr : 1 ≤ r) :
    cycleStates M q (repeatWord w r) = cycleStates M q w := by
  ext s
  simp only [cycleStates, List.mem_toFinset, mem_stateTrace_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hw0 : w = []
    · subst hw0
      simp only [repeatWord_nil, List.length_nil] at hi
      exact ⟨0, le_rfl, by simp⟩
    · have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw0
      let q_div := i / w.length
      let rem := i % w.length
      have htake : (repeatWord w r).take i = repeatWord w q_div ++ w.take rem := by
        apply List.ext_getElem
        · have hle : i ≤ r * w.length := by simpa [repeatWord_length] using hi
          have hqle : q_div * w.length + rem = i := by
            simpa [q_div, rem, Nat.mul_comm] using Nat.div_add_mod i w.length
          have hrem_lt : rem < w.length := Nat.mod_lt i hwpos
          simp [List.length_take, repeatWord_length, Nat.min_eq_left hle,
            Nat.min_eq_left (Nat.le_of_lt hrem_lt), hqle]
        · intro k hk1 hk2
          have hle : i ≤ r * w.length := by simpa [repeatWord_length] using hi
          have hki : k < i := by
            simp only [List.length_take, repeatWord_length, Nat.min_eq_left hle] at hk1
            exact hk1
          have hk_rw : k < (repeatWord w r).length := Nat.lt_of_lt_of_le hki hi
          rw [List.getElem_take, repeatWord_getElem hw0 r k hk_rw]
          by_cases hk_div : k < q_div * w.length
          · rw [List.getElem_append_left (by simpa [repeatWord_length] using hk_div)]
            exact (repeatWord_getElem hw0 q_div k (by simpa [repeatWord_length] using hk_div)).symm
          · have hge : q_div * w.length ≤ k := Nat.le_of_not_lt hk_div
            rw [List.getElem_append_right (by simpa [repeatWord_length] using hge), List.getElem_take]
            congr 1
            simp only [repeatWord_length]
            have hk_sub : k - q_div * w.length < w.length := by
              have : q_div * w.length + rem = i := by
                simpa [q_div, rem, Nat.mul_comm] using Nat.div_add_mod i w.length
              have : rem < w.length := Nat.mod_lt i hwpos
              omega
            have hmod : k = (k - q_div * w.length) + q_div * w.length := (Nat.sub_add_cancel hge).symm
            conv_lhs => rw [hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk_sub]
      refine ⟨rem, Nat.le_of_lt (Nat.mod_lt i hwpos), ?_⟩
      rw [htake, AngDFA.runFrom_append, runFrom_repeatWord M hloop q_div]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by rw [repeatWord_length]; nlinarith, ?_⟩
    have htake : (repeatWord w r).take i = w.take i := by
      rw [show r = (r - 1) + 1 by omega, repeatWord_succ, List.take_append_of_le_length hi]
    rw [htake]

-- Helper: rotating a cycle `u ++ v` at intermediate state `q' = M.runFrom q u` preserves `cycleStates`.
private theorem cycleStates_rotate {α Q : Type} [DecidableEq Q] (M : AngDFA α Q)
    {q : Q} {u v : List α} (hloop : M.runFrom q (u ++ v) = q) :
    cycleStates M (M.runFrom q u) (v ++ u) = cycleStates M q (u ++ v) := by
  ext s
  simp only [cycleStates, List.mem_toFinset, mem_stateTrace_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hiv : i ≤ v.length
    · refine ⟨u.length + i, by simp at hi ⊢; omega, ?_⟩
      rw [List.take_append_of_le_length hiv, List.take_append,
        List.take_of_length_le (Nat.le_add_right _ _),
        show u.length + i - u.length = i by omega, AngDFA.runFrom_append]
    · have hgt : v.length ≤ i := by omega
      have hiu : i - v.length ≤ u.length := by simp at hi; omega
      refine ⟨i - v.length, by simp; omega, ?_⟩
      rw [List.take_append_of_le_length hiu, List.take_append, List.take_of_length_le hgt,
        AngDFA.runFrom_append (u := v), ← AngDFA.runFrom_append (q := q), hloop]
  · rintro ⟨i, hi, rfl⟩
    by_cases hiu : i ≤ u.length
    · refine ⟨v.length + i, by simp at hi ⊢; omega, ?_⟩
      rw [List.take_append_of_le_length hiu, List.take_append,
        List.take_of_length_le (Nat.le_add_right _ _),
        show v.length + i - v.length = i by omega,
        AngDFA.runFrom_append (u := v), ← AngDFA.runFrom_append (q := q), hloop]
    · have hgt : u.length ≤ i := by omega
      have hiv : i - u.length ≤ v.length := by simp at hi; omega
      refine ⟨i - u.length, by simp; omega, ?_⟩
      rw [List.take_append_of_le_length hiv, List.take_append, List.take_of_length_le hgt,
        AngDFA.runFrom_append]

/-- **Repaired Lemma 4 (`Fleischer & Shallit 2020`, p. 6, `[FS20-E2]`):**
Let `M` have `n ≥ 3` states and let `t₁ = (x, y, z)` and `t₂ = (x', y', z')` be non-cycle-disjoint
looping tuples with `|x z|, |x' z'| ≤ n^3` and `|y|, |y'| ≤ n`. Then either every word in
`t₁` meeting `S(L(M))` has length `≤ n^3 + n^2`, or every word in `t₂` meeting `S(L(M))` has
length `≤ n^3 + n^2` (explicitly handling the `y = [] ∨ y' = []` base case). -/
theorem fleischerS20_lemma4 {α Q : Type} [LinearOrder α] [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) {t₁ t₂ : FactorTuple α}
    (hnotdisj : ¬ CycleDisjoint M t₁ t₂)
    (hloop₁ : M.run (t₁.x ++ t₁.y) = M.run t₁.x)
    (hloop₂ : M.run (t₂.x ++ t₂.y) = M.run t₂.x)
    (hxz₁ : (t₁.x ++ t₁.z).length ≤ Fintype.card Q ^ 3)
    (hxz₂ : (t₂.x ++ t₂.z).length ≤ Fintype.card Q ^ 3)
    (hy₁ : t₁.y.length ≤ Fintype.card Q)
    (hy₂ : t₂.y.length ≤ Fintype.card Q) :
    (∀ m : ℕ, lexSmallest (dfaLangProp M) (t₁.word m) →
      (t₁.word m).length ≤ Fintype.card Q ^ 3 + Fintype.card Q ^ 2) ∨
    (∀ m : ℕ, lexSmallest (dfaLangProp M) (t₂.word m) →
      (t₂.word m).length ≤ Fintype.card Q ^ 3 + Fintype.card Q ^ 2) := by
  set n := Fintype.card Q
  -- Explicit base case `[FS20-E2]`: `y = [] ∨ y' = []`
  by_cases hy1_nil : t₁.y = []
  · left
    intro m _
    simp only [FactorTuple.word_length, hy1_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  by_cases hy2_nil : t₂.y = []
  · right
    intro m _
    simp only [FactorTuple.word_length, hy2_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  have hy1_pos : 1 ≤ t₁.y.length := List.length_pos_of_ne_nil hy1_nil
  have hy2_pos : 1 ≤ t₂.y.length := List.length_pos_of_ne_nil hy2_nil
  -- Extract a common state `qc` in both cycle state sets
  have hne_set : cycleStates M (M.run t₁.x) t₁.y ≠ cycleStates M (M.run t₂.x) t₂.y :=
    fun h => hnotdisj (Or.inl h)
  have hnot_disj : ¬ Disjoint (cycleStates M (M.run t₁.x) t₁.y) (cycleStates M (M.run t₂.x) t₂.y) :=
    fun h => hnotdisj (Or.inr h)
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨qc, hqc1, hqc2⟩ := hnot_disj
  simp only [cycleStates, List.mem_toFinset, mem_stateTrace_iff] at hqc1 hqc2
  obtain ⟨i₁, hi₁, hrun₁⟩ := hqc1
  obtain ⟨i₂, hi₂, hrun₂⟩ := hqc2
  let u₁ := t₁.y.take i₁
  let v₁ := t₁.y.drop i₁
  let u₂ := t₂.y.take i₂
  let v₂ := t₂.y.drop i₂
  have huv₁ : u₁ ++ v₁ = t₁.y := List.take_append_drop i₁ t₁.y
  have huv₂ : u₂ ++ v₂ = t₂.y := List.take_append_drop i₂ t₂.y
  have hqc_eq₁ : M.run (t₁.x ++ u₁) = qc := by rw [AngDFA.run_append]; exact hrun₁
  have hqc_eq₂ : M.run (t₂.x ++ u₂) = qc := by rw [AngDFA.run_append]; exact hrun₂
  have hlp₁ : M.runFrom (M.run t₁.x) (u₁ ++ v₁) = M.run t₁.x := by
    rw [huv₁, ← AngDFA.run_append]; exact hloop₁
  have hlp₂ : M.runFrom (M.run t₂.x) (u₂ ++ v₂) = M.run t₂.x := by
    rw [huv₂, ← AngDFA.run_append]; exact hloop₂
  have hvu_lp₁ : M.runFrom qc (v₁ ++ u₁) = qc := by
    rw [← hrun₁]
    change M.runFrom (M.runFrom (M.run t₁.x) u₁) (v₁ ++ u₁) = M.runFrom (M.run t₁.x) u₁
    rw [AngDFA.runFrom_append (u := v₁), ← AngDFA.runFrom_append (q := M.run t₁.x), hlp₁]
  have hvu_lp₂ : M.runFrom qc (v₂ ++ u₂) = qc := by
    rw [← hrun₂]
    change M.runFrom (M.runFrom (M.run t₂.x) u₂) (v₂ ++ u₂) = M.runFrom (M.run t₂.x) u₂
    rw [AngDFA.runFrom_append (u := v₂), ← AngDFA.runFrom_append (q := M.run t₂.x), hlp₂]
  let w₁ := repeatWord (v₁ ++ u₁) t₂.y.length
  let w₂ := repeatWord (v₂ ++ u₂) t₁.y.length
  have hw_len : w₁.length = w₂.length := by
    have h1 : (v₁ ++ u₁).length = t₁.y.length := by
      rw [← huv₁, List.length_append, List.length_append]; ring
    have h2 : (v₂ ++ u₂).length = t₂.y.length := by
      rw [← huv₂, List.length_append, List.length_append]; ring
    simp [w₁, w₂, h1, h2]; ring
  have hw_ne : w₁ ≠ w₂ := by
    intro hweq
    have hc1 : cycleStates M qc w₁ = cycleStates M (M.run t₁.x) t₁.y := by
      rw [cycleStates_repeatWord M hvu_lp₁ hy2_pos, ← hrun₁, cycleStates_rotate M hlp₁, huv₁]
    have hc2 : cycleStates M qc w₂ = cycleStates M (M.run t₂.x) t₂.y := by
      rw [cycleStates_repeatWord M hvu_lp₂ hy1_pos, ← hrun₂, cycleStates_rotate M hlp₂, huv₂]
    exact hne_set (by rw [← hc1, hweq, hc2])
  -- Helper proving that `lexLt w₁ w₂` bounds `t₂` (and symmetrically `lexLt w₂ w₁` bounds `t₁`).
  have hkill : ∀ (ta tb : FactorTuple α) (ua va ub vb : List α),
      ua ++ va = ta.y → ub ++ vb = tb.y →
      M.run (ta.x ++ ua) = qc → M.run (tb.x ++ ub) = qc →
      M.runFrom qc (va ++ ua) = qc → M.runFrom qc (vb ++ ub) = qc →
      (tb.x ++ tb.z).length ≤ n ^ 3 → ta.y.length ≤ n → tb.y.length ≤ n →
      lexLt (repeatWord (va ++ ua) tb.y.length) (repeatWord (vb ++ ub) ta.y.length) →
      ∀ m : ℕ, lexSmallest (dfaLangProp M) (tb.word m) → (tb.word m).length ≤ n ^ 3 + n ^ 2 := by
    intro ta tb ua va ub vb hau hbu hqa hqb hlpa hlpb hxb hya hyb hlt_w m hmin_b
    by_cases hm : m ≤ ta.y.length
    · rw [FactorTuple.word_length]
      have hmul : m * tb.y.length ≤ n * n := Nat.mul_le_mul (hm.trans hya) hyb
      have : n * n = n ^ 2 := by ring
      omega
    · exfalso
      have hm_gt : ta.y.length + 1 ≤ m := by omega
      have hwb : tb.word m = tb.x ++ ub ++ repeatWord (vb ++ ub) ta.y.length ++
          repeatWord (vb ++ ub) (m - 1 - ta.y.length) ++ vb ++ tb.z := by
        unfold FactorTuple.word
        rw [← hbu, show m = (m - 1) + 1 by omega, repeatWord_rotate ub vb (m - 1),
          show m - 1 = ta.y.length + (m - 1 - ta.y.length) by omega, repeatWord_add]
        simp [List.append_assoc]
      let w_alt := tb.x ++ ub ++ repeatWord (va ++ ua) tb.y.length ++
        repeatWord (vb ++ ub) (m - 1 - ta.y.length) ++ vb ++ tb.z
      have hlen_ab : (repeatWord (va ++ ua) tb.y.length).length =
          (repeatWord (vb ++ ub) ta.y.length).length := by
        have h1 : (va ++ ua).length = ta.y.length := by
          rw [← hau, List.length_append, List.length_append]; ring
        have h2 : (vb ++ ub).length = tb.y.length := by
          rw [← hbu, List.length_append, List.length_append]; ring
        simp [h1, h2]; ring
      have halt_len : w_alt.length = (tb.word m).length := by
        rw [hwb]; simp [w_alt, hlen_ab]
      have halt_mem : dfaLangProp M w_alt := by
        have hrun_eq : M.run w_alt = M.run (tb.word m) := by
          rw [hwb]
          simp only [w_alt, AngDFA.run_append, hqb,
            runFrom_repeatWord M hlpa, runFrom_repeatWord M hlpb]
        change M.accept (M.run w_alt) = true
        rw [hrun_eq]
        exact hmin_b.1
      have halt_lt : radixLt w_alt (tb.word m) := by
        refine Or.inr ⟨halt_len, ?_⟩
        rw [hwb]
        have hcore := lexLt_append_right_of_length_eq hlen_ab hlt_w
          (repeatWord (vb ++ ub) (m - 1 - ta.y.length) ++ vb ++ tb.z)
          (repeatWord (vb ++ ub) (m - 1 - ta.y.length) ++ vb ++ tb.z)
        simpa [w_alt, List.append_assoc] using lexLt_append_left (tb.x ++ ub) hcore
      exact (radixLe_iff_not_radixLt _ _).mp (hmin_b.2 w_alt halt_mem halt_len) halt_lt
  rcases lexLt_trichotomous w₁ w₂ with hlt | heq | hgt
  · exact Or.inr (hkill t₁ t₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hqc_eq₁ hqc_eq₂ hvu_lp₁ hvu_lp₂
      hxz₂ hy₁ hy₂ hlt)
  · exact False.elim (hw_ne heq)
  · exact Or.inl (hkill t₂ t₁ u₂ v₂ u₁ v₁ huv₂ huv₁ hqc_eq₂ hqc_eq₁ hvu_lp₂ hvu_lp₁
      hxz₁ hy₂ hy₁ hgt)

/-! ## Section 5: Pure-`ℕ` Fine–Wilf Periodicity & Periodic Rays -/

/-- **Pure-`ℕ` Fine–Wilf Periodicity Lemma:**
If a sequence `f : ℕ → α` has positive periods `p` and `q` on `[0, N)` with `p + q ≤ N`,
then `f` has period `Nat.gcd p q` on `[0, N)`. -/
theorem fine_wilf_nat {α : Type} (f : ℕ → α) (N : ℕ) :
    ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → p + q ≤ N →
      (∀ i : ℕ, i + p < N → f i = f (i + p)) →
      (∀ i : ℕ, i + q < N → f i = f (i + q)) →
      ∀ i : ℕ, i + Nat.gcd p q < N → f i = f (i + Nat.gcd p q) := by
  intro p q
  induction hsum : p + q using Nat.strong_induction_on generalizing p q with
  | h s ih =>
      intro hp hq hle hfp hfq
      rcases Nat.lt_trichotomy p q with hlt | rfl | hgt
      · have hdiff : ∀ i : ℕ, i + (q - p) < N → f i = f (i + (q - p)) := by
          intro i hi
          by_cases hiq : i + q < N
          · have h1 := hfq i hiq
            have h2 := hfp (i + (q - p)) (by omega)
            rw [show i + (q - p) + p = i + q by omega] at h2
            exact h1.trans h2.symm
          · have hpi : p ≤ i := by omega
            have h1 := hfp (i - p) (by omega)
            rw [show i - p + p = i by omega] at h1
            have h2 := hfq (i - p) (by omega)
            rw [show i - p + q = i + (q - p) by omega] at h2
            exact h1.symm.trans h2
        have hgcd : Nat.gcd p (q - p) = Nat.gcd p q := by
          rw [Nat.gcd_comm, Nat.gcd_sub_self_left (Nat.le_of_lt hlt), Nat.gcd_comm]
        rw [← hgcd]
        exact ih (p + (q - p)) (by omega) p (q - p) rfl hp (by omega) (by omega) hfp hdiff
      · simpa [Nat.gcd_self] using hfp
      · have hdiff : ∀ i : ℕ, i + (p - q) < N → f i = f (i + (p - q)) := by
          intro i hi
          by_cases hip : i + p < N
          · have h1 := hfp i hip
            have h2 := hfq (i + (p - q)) (by omega)
            rw [show i + (p - q) + q = i + p by omega] at h2
            exact h1.trans h2.symm
          · have hqi : q ≤ i := by omega
            have h1 := hfq (i - q) (by omega)
            rw [show i - q + q = i by omega] at h1
            have h2 := hfp (i - q) (by omega)
            rw [show i - q + p = i + (p - q) by omega] at h2
            exact h1.symm.trans h2
        have hgcd : Nat.gcd (p - q) q = Nat.gcd p q :=
          Nat.gcd_sub_self_left (Nat.le_of_lt hgt)
        rw [← hgcd]
        exact ih ((p - q) + q) (by omega) (p - q) q rfl (by omega) hq (by omega) hdiff hfq

-- Helper: a sequence with period `p ≥ 1` on `[a, ∞)` satisfies `f k = f (a + (k - a) % p)`.
private theorem periodic_from_eq_mod {α : Type} {f : ℕ → α} {a p : ℕ} (_hp : 1 ≤ p)
    (hper : ∀ k : ℕ, a ≤ k → f (k + p) = f k) :
    ∀ k : ℕ, a ≤ k → f k = f (a + (k - a) % p) := by
  intro k hk
  have haux : ∀ q r : ℕ, f (a + (r + q * p)) = f (a + r) := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
        intro r
        rw [show a + (r + (q + 1) * p) = (a + (r + q * p)) + p by ring,
          hper (a + (r + q * p)) (by omega), ih r]
  have hdiv : (k - a) % p + (k - a) / p * p = k - a := by
    have := Nat.div_add_mod (k - a) p
    linarith
  conv_lhs => rw [show k = a + ((k - a) % p + (k - a) / p * p) by omega]
  exact haux ((k - a) / p) ((k - a) % p)

/-- **Periodic-Ray Rigidity (Fine–Wilf Corollary):**
If `f₁` has period `p ≥ 1` on `[a, ∞)`, `f₂` has period `q ≥ 1` on `[a, ∞)`, and `f₁, f₂`
agree on `[a, a + p + q)`, then `f₁ k = f₂ k` for ALL `k ≥ a`. -/
theorem periodic_ray_eq_of_agree {α : Type} {f₁ f₂ : ℕ → α} {a p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hper₁ : ∀ k : ℕ, a ≤ k → f₁ (k + p) = f₁ k)
    (hper₂ : ∀ k : ℕ, a ≤ k → f₂ (k + q) = f₂ k)
    (hagree : ∀ k : ℕ, a ≤ k → k < a + p + q → f₁ k = f₂ k) :
    ∀ k : ℕ, a ≤ k → f₁ k = f₂ k := by
  let g : ℕ → α := fun i => f₁ (a + i)
  have hgp : ∀ i : ℕ, i + p < p + q → g i = g (i + p) := fun i _ => by
    dsimp only [g]
    rw [show a + (i + p) = (a + i) + p by ring, hper₁ (a + i) (by omega)]
  have hgq : ∀ i : ℕ, i + q < p + q → g i = g (i + q) := fun i hi => by
    dsimp only [g]
    rw [hagree (a + i) (by omega) (by omega),
      hagree (a + (i + q)) (by omega) (by omega),
      show a + (i + q) = (a + i) + q by ring, hper₂ (a + i) (by omega)]
  let d := Nat.gcd p q
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left q hp
  have hgd : ∀ i : ℕ, i + d < p + q → g i = g (i + d) :=
    fine_wilf_nat g (p + q) p q hp hq le_rfl hgp hgq
  -- Show `f₁` has global period `d` on `[a, ∞)` (and similarly `f₂`).
  have hf1_d : ∀ k : ℕ, a ≤ k → f₁ (k + d) = f₁ k := by
    intro k hk
    have h1 := periodic_from_eq_mod hp hper₁ (k + d) (by omega)
    have h2 := periodic_from_eq_mod hp hper₁ k hk
    rw [h1, h2]
    let r := (k - a) % p
    have hr_lt : r < p := Nat.mod_lt _ hp
    have hd_le_q : d ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
    have hmod_step : (k + d - a) % p = (r + d) % p := by
      rw [show k + d - a = (k - a) + d by omega]
      simp [r, Nat.add_mod]
    rw [hmod_step]
    have hstep_g : g (r + d) = g r := (hgd r (by omega)).symm
    have hwrap : f₁ (a + (r + d) % p) = f₁ (a + (r + d)) := by
      have h0 := periodic_from_eq_mod hp hper₁ (a + (r + d)) (by omega)
      simpa only [Nat.add_sub_cancel_left] using h0.symm
    rw [hwrap]
    exact hstep_g
  have hf2_d : ∀ k : ℕ, a ≤ k → f₂ (k + d) = f₂ k := by
    intro k hk
    have h1 := periodic_from_eq_mod hq hper₂ (k + d) (by omega)
    have h2 := periodic_from_eq_mod hq hper₂ k hk
    rw [h1, h2]
    let r := (k - a) % q
    have hr_lt : r < q := Nat.mod_lt _ hq
    have hd_le_p : d ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
    have hmod_step : (k + d - a) % q = (r + d) % q := by
      rw [show k + d - a = (k - a) + d by omega]
      simp [r, Nat.add_mod]
    rw [hmod_step]
    have hwrap : f₂ (a + (r + d) % q) = f₂ (a + (r + d)) := by
      have h0 := periodic_from_eq_mod hq hper₂ (a + (r + d)) (by omega)
      simpa only [Nat.add_sub_cancel_left] using h0.symm
    rw [hwrap, ← hagree (a + (r + d)) (by omega) (by omega),
      ← hagree (a + r) (by omega) (by omega)]
    exact (hgd r (by omega)).symm
  intro k hk
  rw [periodic_from_eq_mod hd_pos hf1_d k hk, periodic_from_eq_mod hd_pos hf2_d k hk]
  have hd_lt : (k - a) % d < p + q := by
    have hlt := Nat.mod_lt (k - a) hd_pos
    have hdp : d ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
    omega
  exact hagree (a + (k - a) % d) (by omega) (by omega)

/-- The infinite periodic ray `x y^ω` of a `FactorTuple` with `y ≠ []`. -/
def FactorTuple.ray {α : Type} (t : FactorTuple α) (hy : t.y ≠ []) (k : ℕ) : α :=
  if h : k < t.x.length then t.x[k]'h
  else t.y[(k - t.x.length) % t.y.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hy))

/-- The periodic ray `t.ray hy` is `|t.y|`-periodic on `[|t.x|, ∞)`. -/
theorem FactorTuple.ray_periodic {α : Type} (t : FactorTuple α) (hy : t.y ≠ [])
    {k : ℕ} (hk : t.x.length ≤ k) :
    t.ray hy (k + t.y.length) = t.ray hy k := by
  unfold FactorTuple.ray
  have h1 : ¬ (k + t.y.length < t.x.length) := by omega
  have h2 : ¬ (k < t.x.length) := by omega
  simp only [h1, h2, ↓reduceDIte]
  congr 1
  rw [show k + t.y.length - t.x.length = (k - t.x.length) + t.y.length by omega,
    Nat.add_mod_right]

/-- Shift-invariance of `t.ray hy`: any two indices `k₁, k₂ ≥ |t.x|` congruent modulo `|t.y|`
agree on `t.ray hy`. -/
theorem FactorTuple.ray_eq_of_mod_eq {α : Type} (t : FactorTuple α) (hy : t.y ≠ [])
    {k₁ k₂ : ℕ} (hk₁ : t.x.length ≤ k₁) (hk₂ : t.x.length ≤ k₂)
    (hmod : k₁ % t.y.length = k₂ % t.y.length) :
    t.ray hy k₁ = t.ray hy k₂ := by
  unfold FactorTuple.ray
  have h1 : ¬ (k₁ < t.x.length) := by omega
  have h2 : ¬ (k₂ < t.x.length) := by omega
  simp only [h1, h2, ↓reduceDIte]
  congr 1
  have hlen_pos : 0 < t.y.length := List.length_pos_of_ne_nil hy
  have hsub : ∀ a b : ℕ, t.x.length ≤ a → t.x.length ≤ b → a % t.y.length = b % t.y.length →
      (a - t.x.length) % t.y.length = (b - t.x.length) % t.y.length := by
    intro a b ha hb hab
    have hda := Nat.div_add_mod (a - t.x.length) t.y.length
    have hdb := Nat.div_add_mod (b - t.x.length) t.y.length
    have hma : ((a - t.x.length) % t.y.length + t.x.length) % t.y.length = a % t.y.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel ha]
    have hmb : ((b - t.x.length) % t.y.length + t.x.length) % t.y.length = b % t.y.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hb]
    have hrem_eq : ((a - t.x.length) % t.y.length + t.x.length) % t.y.length =
        ((b - t.x.length) % t.y.length + t.x.length) % t.y.length := by rw [hma, hmb, hab]
    have hlt1 : (a - t.x.length) % t.y.length < t.y.length := Nat.mod_lt _ hlen_pos
    have hlt2 : (b - t.x.length) % t.y.length < t.y.length := Nat.mod_lt _ hlen_pos
    let p := t.y.length
    let r1 := (a - t.x.length) % p
    let r2 := (b - t.x.length) % p
    have hr1_lt : r1 < p := hlt1
    have hr2_lt : r2 < p := hlt2
    have hstep : ((r1 + t.x.length % p) % p) = ((r2 + t.x.length % p) % p) := by
      simpa [p, r1, r2, Nat.add_mod] using hrem_eq
    have htx : t.x.length % p < p := Nat.mod_lt _ hlen_pos
    change r1 = r2
    by_cases hc1 : r1 + t.x.length % p < p <;> by_cases hc2 : r2 + t.x.length % p < p
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hstep; omega
    · rw [Nat.mod_eq_of_lt hc1,
        Nat.mod_eq_sub_mod (by omega : p ≤ r2 + t.x.length % p),
        Nat.mod_eq_of_lt (by omega : r2 + t.x.length % p - p < p)] at hstep
      omega
    · rw [Nat.mod_eq_of_lt hc2,
        Nat.mod_eq_sub_mod (by omega : p ≤ r1 + t.x.length % p),
        Nat.mod_eq_of_lt (by omega : r1 + t.x.length % p - p < p)] at hstep
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ r1 + t.x.length % p),
        Nat.mod_eq_of_lt (by omega : r1 + t.x.length % p - p < p),
        Nat.mod_eq_sub_mod (by omega : p ≤ r2 + t.x.length % p),
        Nat.mod_eq_of_lt (by omega : r2 + t.x.length % p - p < p)] at hstep
      omega
  exact hsub k₁ k₂ hk₁ hk₂ hmod

/-- The length-`k` prefix of `t.ray hy`. -/
def FactorTuple.rayTake {α : Type} (t : FactorTuple α) (hy : t.y ≠ []) (k : ℕ) : List α :=
  List.ofFn (fun i : Fin k => t.ray hy i.val)

/-- Length of `t.rayTake hy k` is `k`. -/
@[simp] theorem FactorTuple.rayTake_length {α : Type} (t : FactorTuple α) (hy : t.y ≠ []) (k : ℕ) :
    (t.rayTake hy k).length = k := by
  simp [FactorTuple.rayTake]

/-- Entry `i` of `t.rayTake hy k` is `t.ray hy i`. -/
@[simp] theorem FactorTuple.rayTake_getElem {α : Type} (t : FactorTuple α) (hy : t.y ≠ [])
    (k i : ℕ) (hi : i < (t.rayTake hy k).length) :
    (t.rayTake hy k)[i]'hi = t.ray hy i := by
  simp [FactorTuple.rayTake]

/-- Every character of `t.word m` before the final suffix `t.z` agrees with `t.ray hy`. -/
theorem FactorTuple.word_getElem_eq_ray {α : Type} (t : FactorTuple α) (hy : t.y ≠ [])
    (m k : ℕ) (hk : k < t.x.length + m * t.y.length) :
    (t.word m)[k]'(by simp [FactorTuple.word_length]; omega) = t.ray hy k := by
  unfold FactorTuple.word FactorTuple.ray
  have hk_xy : k < (t.x ++ repeatWord t.y m).length := by simp [hk]
  rw [List.getElem_append_left hk_xy]
  by_cases hkx : k < t.x.length
  · simp only [hkx, ↓reduceDIte]
    exact List.getElem_append_left hkx
  · simp only [hkx, ↓reduceDIte]
    have hge : t.x.length ≤ k := Nat.le_of_not_lt hkx
    rw [List.getElem_append_right hge]
    exact repeatWord_getElem hy m (k - t.x.length) (by simp; omega)

/-- Every character of `t.word m` inside the final suffix `t.z` equals the corresponding entry of `t.z`. -/
theorem FactorTuple.word_getElem_suffix {α : Type} (t : FactorTuple α) (m k : ℕ)
    (hlo : t.x.length + m * t.y.length ≤ k) (hhi : k < (t.word m).length) :
    (t.word m)[k]'hhi = t.z[k - (t.x.length + m * t.y.length)]'(by
      simp only [FactorTuple.word_length, List.length_append] at hhi; omega) := by
  have heq : t.word m = (t.x ++ repeatWord t.y m) ++ t.z := rfl
  have hge : (t.x ++ repeatWord t.y m).length ≤ k := by simp [hlo]
  have h1 : ((t.x ++ repeatWord t.y m) ++ t.z)[k]'(by simpa [heq] using hhi) =
      t.z[k - (t.x ++ repeatWord t.y m).length]'(by
        simp only [List.length_append, repeatWord_length] at hge ⊢
        simp only [FactorTuple.word_length, List.length_append] at hhi; omega) :=
    List.getElem_append_right hge
  simpa only [heq, List.length_append, repeatWord_length] using h1

/-- `t.x ++ repeatWord t.y m` equals `t.rayTake hy (t.x.length + m * t.y.length)`. -/
theorem FactorTuple.xy_eq_rayTake {α : Type} (t : FactorTuple α) (hy : t.y ≠ []) (m : ℕ) :
    t.x ++ repeatWord t.y m = t.rayTake hy (t.x.length + m * t.y.length) := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    rw [FactorTuple.rayTake_getElem]
    have hk' : k < t.x.length + m * t.y.length := by simpa using hk1
    have h := t.word_getElem_eq_ray hy m k hk'
    have h2 : ((t.x ++ repeatWord t.y m) ++ t.z)[k]'(by simp; omega) =
        (t.x ++ repeatWord t.y m)[k]'hk1 := List.getElem_append_left hk1
    exact h2.symm.trans h

/-- For any `k ≥ |t.x|`, running `M` along `t.rayTake hy k` lands inside `cycleStates M (M.run t.x) t.y`. -/
theorem run_rayTake_mem_cycleStates {α Q : Type} [DecidableEq Q] (M : AngDFA α Q)
    {t : FactorTuple α} (hy : t.y ≠ []) (hloop : M.run (t.x ++ t.y) = M.run t.x)
    {k : ℕ} (hk : t.x.length ≤ k) :
    M.run (t.rayTake hy k) ∈ cycleStates M (M.run t.x) t.y := by
  have hy_pos : 0 < t.y.length := List.length_pos_of_ne_nil hy
  let q_div := (k - t.x.length) / t.y.length
  let rem := (k - t.x.length) % t.y.length
  have hk_eq : k = t.x.length + q_div * t.y.length + rem := by
    have h1 : q_div * t.y.length + rem = k - t.x.length := by
      simpa [q_div, rem, Nat.mul_comm] using Nat.div_add_mod (k - t.x.length) t.y.length
    omega
  have htake_eq : t.rayTake hy k = t.x ++ repeatWord t.y q_div ++ t.y.take rem := by
    apply List.ext_getElem
    · have hrem_le : rem ≤ t.y.length := Nat.le_of_lt (Nat.mod_lt _ hy_pos)
      simp only [FactorTuple.rayTake_length, List.length_append, repeatWord_length,
        List.length_take, Nat.min_eq_left hrem_le]
      omega
    · intro i hi1 hi2
      rw [FactorTuple.rayTake_getElem]
      by_cases hixy : i < t.x.length + q_div * t.y.length
      · have hlen_xy : (t.x ++ repeatWord t.y q_div).length = t.x.length + q_div * t.y.length := by
          simp
        rw [List.getElem_append_left (by omega)]
        have hxy_get : (t.x ++ repeatWord t.y q_div)[i]'(by omega) = t.ray hy i := by
          have h := t.word_getElem_eq_ray hy q_div i hixy
          have h2 : ((t.x ++ repeatWord t.y q_div) ++ t.z)[i]'(by simp; omega) =
              (t.x ++ repeatWord t.y q_div)[i]'(by omega) := List.getElem_append_left (by omega)
          exact h2.symm.trans h
        exact hxy_get.symm
      · have hge_xy : (t.x ++ repeatWord t.y q_div).length ≤ i := by simp; omega
        rw [List.getElem_append_right hge_xy, List.getElem_take]
        have hix : ¬ (i < t.x.length) := by omega
        unfold FactorTuple.ray
        simp only [hix, ↓reduceDIte]
        congr 1
        have hsub : i - (t.x ++ repeatWord t.y q_div).length < t.y.length := by
          have hrem_lt : rem < t.y.length := Nat.mod_lt _ hy_pos
          simp only [List.length_append, repeatWord_length] at hge_xy ⊢
          simp only [FactorTuple.rayTake_length] at hi1
          omega
        have hmod : i - t.x.length = (i - (t.x ++ repeatWord t.y q_div).length) +
            q_div * t.y.length := by
          simp only [List.length_append, repeatWord_length] at hge_xy ⊢; omega
        rw [hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
  rw [htake_eq, AngDFA.run_append, AngDFA.run_append]
  have hloop_y : M.runFrom (M.run t.x) t.y = M.run t.x := by
    rw [← AngDFA.run_append]; exact hloop
  rw [runFrom_repeatWord M hloop_y q_div]
  simp only [cycleStates, List.mem_toFinset, mem_stateTrace_iff]
  exact ⟨rem, Nat.le_of_lt (Nat.mod_lt _ hy_pos), rfl⟩

/-- **Ray-Equality Period Rigidity:**
If two valid simple-cycle tuples `t₁, t₂` are `CycleDisjoint M t₁ t₂` and have identical
infinite rays `t₁.ray = t₂.ray`, then they have the EXACT same cycle length `|t₁.y| = |t₂.y|`. -/
theorem ray_eq_imp_period_eq {α Q : Type} [DecidableEq Q] (M : AngDFA α Q)
    {t₁ t₂ : FactorTuple α} (ht₁ : ValidSimpleTuple M t₁) (ht₂ : ValidSimpleTuple M t₂)
    (hdisj : CycleDisjoint M t₁ t₂) (hy₁ : t₁.y ≠ []) (hy₂ : t₂.y ≠ [])
    (hray : ∀ k : ℕ, t₁.ray hy₁ k = t₂.ray hy₂ k) :
    t₁.y.length = t₂.y.length := by
  let K := max t₁.x.length t₂.x.length
  have htake_eq : t₁.rayTake hy₁ K = t₂.rayTake hy₂ K := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp [hray i]
  have h1 : M.run (t₁.rayTake hy₁ K) ∈ cycleStates M (M.run t₁.x) t₁.y :=
    run_rayTake_mem_cycleStates M hy₁ ht₁.1 (le_max_left _ _)
  have h2 : M.run (t₁.rayTake hy₁ K) ∈ cycleStates M (M.run t₂.x) t₂.y := by
    rw [htake_eq]
    exact run_rayTake_mem_cycleStates M hy₂ ht₂.1 (le_max_right _ _)
  have hsets : cycleStates M (M.run t₁.x) t₁.y = cycleStates M (M.run t₂.x) t₂.y := by
    rcases hdisj with heq | hdj
    · exact heq
    · exact False.elim (Finset.disjoint_left.mp hdj h1 h2)
  rw [← cycleStates_card_of_isSimpleCycle M (ht₁.2.2 hy₁),
    ← cycleStates_card_of_isSimpleCycle M (ht₂.2.2 hy₂), hsets]

/-! ## Section 6: Repaired Lemma 5 (`[FS20-E3]`) & Literal Counterexamples -/

/-- **Counterexample refuting literal Lemma 5 Bullet 1 (`[FS20-E3]`):**
`t₁ = (ε, b, aa)` and `t₂ = (a, b, b)` (with `0 < 1` representing `a < b`) satisfy
`|x₁ z₁| = |x₂ z₂| = 2`, `y₁ = y₂ = b`, and `x₁ z₁ = aa < ab = x₂ z₂`, yet at `m = 1`
we have `x₂ y₂ z₂ = abb < baa = x₁ y₁ z₁`. -/
theorem lem5_bullet1_counterexample :
    let t₁ : FactorTuple (Fin 2) := ⟨[], [1], [0, 0]⟩
    let t₂ : FactorTuple (Fin 2) := ⟨[0], [1], [1]⟩
    (t₁.x ++ t₁.z).length = (t₂.x ++ t₂.z).length ∧
      t₁.y = t₂.y ∧
      radixLt (t₁.x ++ t₁.z) (t₂.x ++ t₂.z) ∧
      radixLt (t₂.word 1) (t₁.word 1) := by
  decide

/-- **Counterexample refuting literal Lemma 5 Bullet 2 (`[FS20-E3]`):**
`t₁ = (a, b, b)` and `t₂ = (ab, a, ε)` (with `0 < 1` representing `a < b`) satisfy
`|x₁ z₁| = |x₂ z₂| = 2`, `|y₁| = |y₂| = 1`, `y₁ ≠ y₂`, and `x₁ y₁ = ab < aba = x₂ y₂`,
yet at `m = 2` we have `x₂ y₂² z₂ = abaa < abbb = x₁ y₁² z₁`. -/
theorem lem5_bullet2_counterexample :
    let t₁ : FactorTuple (Fin 2) := ⟨[0], [1], [1]⟩
    let t₂ : FactorTuple (Fin 2) := ⟨[0, 1], [0], []⟩
    (t₁.x ++ t₁.z).length = (t₂.x ++ t₂.z).length ∧
      t₁.y.length = t₂.y.length ∧
      t₁.y ≠ t₂.y ∧
      radixLt (t₁.x ++ t₁.y) (t₂.x ++ t₂.y) ∧
      radixLt (t₂.word 2) (t₁.word 2) := by
  decide

-- Helper: finite set of all words of length `≤ B` over a finite alphabet `α`.
private theorem finite_words_length_le {α : Type} [Fintype α] (B : ℕ) :
    Set.Finite {w : List α | w.length ≤ B} := by
  let f : (Σ k : Fin (B + 1), Fin k.val → α) → List α := fun p => List.ofFn p.2
  refine (Set.finite_range f).subset fun w hw => ?_
  refine ⟨⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun i => w[i.val]'i.isLt⟩, ?_⟩
  apply List.ext_getElem
  · simp [f]
  · intro i hi1 hi2; simp [f]

-- Helper: finite set of all `FactorTuple α` with `|x ++ z| ≤ B₁` and `|y| ≤ B₂`.
private theorem finite_factorTuples_bounded {α : Type} [Fintype α] (B₁ B₂ : ℕ) :
    Set.Finite {t : FactorTuple α | (t.x ++ t.z).length ≤ B₁ ∧ t.y.length ≤ B₂} := by
  let W₁ := {w : List α | w.length ≤ B₁}
  let W₂ := {w : List α | w.length ≤ B₂}
  have hfin : ((W₁ ×ˢ W₂) ×ˢ W₁).Finite :=
    ((finite_words_length_le B₁).prod (finite_words_length_le B₂)).prod
      (finite_words_length_le B₁)
  let mk : (List α × List α) × List α → FactorTuple α := fun p => ⟨p.1.1, p.1.2, p.2⟩
  refine (hfin.image mk).subset fun t ht => ?_
  refine ⟨((t.x, t.y), t.z), ⟨⟨?_, ht.2⟩, ?_⟩, rfl⟩
  · show t.x.length ≤ B₁; have := ht.1; simp at this; omega
  · show t.z.length ≤ B₁; have := ht.1; simp at this; omega

-- Helper: same-period `(p, r)` ray comparison invariance for lengths `L > 2n^3 + n`.
private theorem same_period_order_invariant {α : Type} [LinearOrder α] (n p r : ℕ)
    (hp : 1 ≤ p) (hpn : p ≤ n)
    {t₁ t₂ : FactorTuple α} (hy₁ : t₁.y ≠ []) (hy₂ : t₂.y ≠ [])
    (hp₁ : t₁.y.length = p) (hp₂ : t₂.y.length = p)
    (hxz₁ : (t₁.x ++ t₁.z).length ≤ n ^ 3) (hxz₂ : (t₂.x ++ t₂.z).length ≤ n ^ 3)
    (hr₁ : (t₁.x ++ t₁.z).length % p = r) (hr₂ : (t₂.x ++ t₂.z).length % p = r)
    {L L' : ℕ} (hL : 2 * n ^ 3 + n < L) (hL' : 2 * n ^ 3 + n < L')
    (hLr : L % p = r) (hL'r : L' % p = r) :
    let w₁L := t₁.word ((L - (t₁.x ++ t₁.z).length) / p)
    let w₂L := t₂.word ((L - (t₂.x ++ t₂.z).length) / p)
    let w₁L' := t₁.word ((L' - (t₁.x ++ t₁.z).length) / p)
    let w₂L' := t₂.word ((L' - (t₂.x ++ t₂.z).length) / p)
    radixLe w₁L w₂L ↔ radixLe w₁L' w₂L' := by
  intro w₁L w₂L w₁L' w₂L'
  have hdiv : ∀ (t : FactorTuple α) (M : ℕ), (t.x ++ t.z).length ≤ M →
      (t.x ++ t.z).length % p = r → M % p = r →
      (t.x ++ t.z).length + (M - (t.x ++ t.z).length) / p * p = M := by
    intro t M hle htr hMr
    have hdvd : p ∣ (M - (t.x ++ t.z).length) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 := Nat.div_add_mod M p
      have h2 := Nat.div_add_mod (t.x ++ t.z).length p
      have hq : (t.x ++ t.z).length / p ≤ M / p := Nat.div_le_div_right hle
      have hsub : M - (t.x ++ t.z).length = p * (M / p - (t.x ++ t.z).length / p) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub, Nat.mul_mod_right]
    have hmul : (M - (t.x ++ t.z).length) / p * p = M - (t.x ++ t.z).length :=
      Nat.div_mul_cancel hdvd
    omega
  have hlen1L : w₁L.length = L := by
    simp only [w₁L, FactorTuple.word_length, hp₁]
    exact hdiv t₁ L (by omega) hr₁ hLr
  have hlen2L : w₂L.length = L := by
    simp only [w₂L, FactorTuple.word_length, hp₂]
    exact hdiv t₂ L (by omega) hr₂ hLr
  have hlen1L' : w₁L'.length = L' := by
    simp only [w₁L', FactorTuple.word_length, hp₁]
    exact hdiv t₁ L' (by omega) hr₁ hL'r
  have hlen2L' : w₂L'.length = L' := by
    simp only [w₂L', FactorTuple.word_length, hp₂]
    exact hdiv t₂ L' (by omega) hr₂ hL'r
  have hx1_le : t₁.x.length ≤ n ^ 3 := by simp at hxz₁; omega
  have hz1_le : t₁.z.length ≤ n ^ 3 := by simp at hxz₁; omega
  have hx2_le : t₂.x.length ≤ n ^ 3 := by simp at hxz₂; omega
  have hz2_le : t₂.z.length ≤ n ^ 3 := by simp at hxz₂; omega
  -- Helper proving `lexLt w_a(M) w_b(M) → lexLt w_a(M') w_b(M')` for any two `(p, r)` tuples.
  have hdir : ∀ (ta tb : FactorTuple α) (hya : ta.y ≠ []) (hyb : tb.y ≠ [])
      (hpa : ta.y.length = p) (hpb : tb.y.length = p)
      (hxza : (ta.x ++ ta.z).length ≤ n ^ 3) (hxzb : (tb.x ++ tb.z).length ≤ n ^ 3)
      (hra : (ta.x ++ ta.z).length % p = r) (hrb : (tb.x ++ tb.z).length % p = r)
      (M M' : ℕ), 2 * n ^ 3 + n < M → 2 * n ^ 3 + n < M' →
      M % p = r → M' % p = r →
      lexLt (ta.word ((M - (ta.x ++ ta.z).length) / p))
            (tb.word ((M - (tb.x ++ tb.z).length) / p)) →
      lexLt (ta.word ((M' - (ta.x ++ ta.z).length) / p))
            (tb.word ((M' - (tb.x ++ tb.z).length) / p)) := by
    intro ta tb hya hyb hpa hpb hxza hxzb hra hrb M M' hM hM' hMr hM'r hlt
    have hxa_le : ta.x.length ≤ n ^ 3 := by simp at hxza; omega
    have hza_le : ta.z.length ≤ n ^ 3 := by simp at hxza; omega
    have hxb_le : tb.x.length ≤ n ^ 3 := by simp at hxzb; omega
    have hzb_le : tb.z.length ≤ n ^ 3 := by simp at hxzb; omega
    let u₁ := ta.word ((M - (ta.x ++ ta.z).length) / p)
    let u₂ := tb.word ((M - (tb.x ++ tb.z).length) / p)
    let v₁ := ta.word ((M' - (ta.x ++ ta.z).length) / p)
    let v₂ := tb.word ((M' - (tb.x ++ tb.z).length) / p)
    have hu1 : u₁.length = M := by
      simp only [u₁, FactorTuple.word_length, hpa]; exact hdiv ta M (by omega) hra hMr
    have hu2 : u₂.length = M := by
      simp only [u₂, FactorTuple.word_length, hpb]; exact hdiv tb M (by omega) hrb hMr
    have hv1 : v₁.length = M' := by
      simp only [v₁, FactorTuple.word_length, hpa]; exact hdiv ta M' (by omega) hra hM'r
    have hv2 : v₂.length = M' := by
      simp only [v₂, FactorTuple.word_length, hpb]; exact hdiv tb M' (by omega) hrb hM'r
    have hsplit1M : ta.x.length + (M - (ta.x ++ ta.z).length) / p * ta.y.length = M - ta.z.length := by
      have := hu1; simp only [u₁, FactorTuple.word_length, List.length_append] at this ⊢; omega
    have hsplit2M : tb.x.length + (M - (tb.x ++ tb.z).length) / p * tb.y.length = M - tb.z.length := by
      have := hu2; simp only [u₂, FactorTuple.word_length, List.length_append] at this ⊢; omega
    have hsplit1M' : ta.x.length + (M' - (ta.x ++ ta.z).length) / p * ta.y.length = M' - ta.z.length := by
      have := hv1; simp only [v₁, FactorTuple.word_length, List.length_append] at this ⊢; omega
    have hsplit2M' : tb.x.length + (M' - (tb.x ++ tb.z).length) / p * tb.y.length = M' - tb.z.length := by
      have := hv2; simp only [v₂, FactorTuple.word_length, List.length_append] at this ⊢; omega
    by_cases hray_eq : ∀ k : ℕ, ta.ray hya k = tb.ray hyb k
    · -- Equal rays: difference lies strictly in the last `s = max |z_a| |z_b| ≤ n^3` positions.
      rw [lexLt_iff_exists_diff (hu1.trans hu2.symm)] at hlt
      rcases hlt with ⟨d, hd1, hd2, hpre, hlt_d⟩
      have hd_ge : M - max ta.z.length tb.z.length ≤ d := by
        by_contra hlt_m
        have hk1 : d < ta.x.length + (M - (ta.x ++ ta.z).length) / p * ta.y.length := by
          rw [hsplit1M]; omega
        have hk2 : d < tb.x.length + (M - (tb.x ++ tb.z).length) / p * tb.y.length := by
          rw [hsplit2M]; omega
        have e1 := ta.word_getElem_eq_ray hya _ d hk1
        have e2 := tb.word_getElem_eq_ray hyb _ d hk2
        have heq : u₁[d]'hd1 = u₂[d]'hd2 := e1.trans ((hray_eq d).trans e2.symm)
        exact lt_irrefl _ (heq ▸ hlt_d)
      let tail_off := M - d
      have htoff_pos : 1 ≤ tail_off := by omega
      have htoff_le : tail_off ≤ n ^ 3 := by omega
      let d' := M' - tail_off
      -- Value of `t.word` at distance `off ≤ n^3` from end depends only on `off` and `M mod p`.
      have htail_eq : ∀ (t : FactorTuple α) (hy : t.y ≠ []) (hpt : t.y.length = p)
          (hxzt : (t.x ++ t.z).length ≤ n ^ 3) (hrt : (t.x ++ t.z).length % p = r)
          (off : ℕ) (hoff1 : 1 ≤ off) (hoff2 : off ≤ n ^ 3),
          (t.word ((M - (t.x ++ t.z).length) / p))[M - off]'(by
            rw [FactorTuple.word_length, hpt, hdiv t M (by omega) hrt hMr]; omega) =
          (t.word ((M' - (t.x ++ t.z).length) / p))[M' - off]'(by
            rw [FactorTuple.word_length, hpt, hdiv t M' (by omega) hrt hM'r]; omega) := by
        intro t hy hpt hxzt hrt off hoff1 hoff2
        have hlenM : (t.word ((M - (t.x ++ t.z).length) / p)).length = M := by
          rw [FactorTuple.word_length, hpt]; exact hdiv t M (by omega) hrt hMr
        have hlenM' : (t.word ((M' - (t.x ++ t.z).length) / p)).length = M' := by
          rw [FactorTuple.word_length, hpt]; exact hdiv t M' (by omega) hrt hM'r
        have hspM : t.x.length + (M - (t.x ++ t.z).length) / p * t.y.length = M - t.z.length := by
          have := hlenM; simp only [FactorTuple.word_length, List.length_append] at this ⊢; omega
        have hspM' : t.x.length + (M' - (t.x ++ t.z).length) / p * t.y.length = M' - t.z.length := by
          have := hlenM'; simp only [FactorTuple.word_length, List.length_append] at this ⊢; omega
        by_cases hzs : off ≤ t.z.length
        · have h1 := t.word_getElem_suffix ((M - (t.x ++ t.z).length) / p) (M - off)
            (by rw [hspM]; omega) (by rw [hlenM]; omega)
          have h2 := t.word_getElem_suffix ((M' - (t.x ++ t.z).length) / p) (M' - off)
            (by rw [hspM']; omega) (by rw [hlenM']; omega)
          rw [h1, h2]
          congr 1
          have hzt : t.z.length ≤ n ^ 3 := by simp at hxzt; omega
          rw [hspM, hspM']; omega
        · have h1 := t.word_getElem_eq_ray hy ((M - (t.x ++ t.z).length) / p) (M - off)
            (by rw [hspM]; omega)
          have h2 := t.word_getElem_eq_ray hy ((M' - (t.x ++ t.z).length) / p) (M' - off)
            (by rw [hspM']; omega)
          rw [h1, h2]
          have htx : t.x.length ≤ n ^ 3 := by simp at hxzt; omega
          refine t.ray_eq_of_mod_eq hy (by omega) (by omega) ?_
          rw [hpt]
          have hmod_sub : (M - off) % p = (M' - off) % p := by
            have hle1 : off ≤ M := by omega
            have hle2 : off ≤ M' := by omega
            have hmod_eq : M % p = M' % p := hMr.trans hM'r.symm
            have hrem1 : ((M - off) % p + off % p) % p = M % p := by
              rw [← Nat.add_mod, Nat.sub_add_cancel hle1]
            have hrem2 : ((M' - off) % p + off % p) % p = M' % p := by
              rw [← Nat.add_mod, Nat.sub_add_cancel hle2]
            let a1 := (M - off) % p
            let a2 := (M' - off) % p
            let o := off % p
            have hstep : (a1 + o) % p = (a2 + o) % p := by
              dsimp only [a1, a2, o]; rw [hrem1, hrem2, hmod_eq]
            have ha1 : a1 < p := Nat.mod_lt _ hp
            have ha2 : a2 < p := Nat.mod_lt _ hp
            have ho : o < p := Nat.mod_lt _ hp
            change a1 = a2
            by_cases hc1 : a1 + o < p <;> by_cases hc2 : a2 + o < p
            · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hstep; omega
            · rw [Nat.mod_eq_of_lt hc1,
                Nat.mod_eq_sub_mod (by omega : p ≤ a2 + o),
                Nat.mod_eq_of_lt (by omega : a2 + o - p < p)] at hstep; omega
            · rw [Nat.mod_eq_of_lt hc2,
                Nat.mod_eq_sub_mod (by omega : p ≤ a1 + o),
                Nat.mod_eq_of_lt (by omega : a1 + o - p < p)] at hstep; omega
            · rw [Nat.mod_eq_sub_mod (by omega : p ≤ a1 + o),
                Nat.mod_eq_of_lt (by omega : a1 + o - p < p),
                Nat.mod_eq_sub_mod (by omega : p ≤ a2 + o),
                Nat.mod_eq_of_lt (by omega : a2 + o - p < p)] at hstep; omega
          exact hmod_sub
      rw [lexLt_iff_exists_diff (hv1.trans hv2.symm)]
      refine ⟨d', by rw [hv1]; omega, by rw [hv2]; omega, ?_, ?_⟩
      · intro j hj
        by_cases hj_lo : j < M' - n ^ 3
        · have e1 := ta.word_getElem_eq_ray hya _ j (by rw [hsplit1M']; omega)
          have e2 := tb.word_getElem_eq_ray hyb _ j (by rw [hsplit2M']; omega)
          exact e1.trans ((hray_eq j).trans e2.symm)
        · let off := M' - j
          have hoff1 : 1 ≤ off := by omega
          have hoff2 : off ≤ n ^ 3 := by omega
          have h1 := htail_eq ta hya hpa hxza hra off hoff1 hoff2
          have h2 := htail_eq tb hyb hpb hxzb hrb off hoff1 hoff2
          have hpre_j := hpre (M - off) (by omega)
          have hjeq : M' - off = j := by omega
          simpa [u₁, u₂, v₁, v₂, hjeq] using h1.symm.trans (hpre_j.trans h2)
      · have h1 := htail_eq ta hya hpa hxza hra tail_off htoff_pos htoff_le
        have h2 := htail_eq tb hyb hpb hxzb hrb tail_off htoff_pos htoff_le
        have hdeq : M - tail_off = d := by omega
        dsimp only [v₁, v₂, d']
        rw [← h1, ← h2]
        simpa [u₁, u₂, hdeq] using hlt_d
    · -- Unequal rays: first mismatch `d < n^3 + p ≤ n^3 + n < min(M - n^3, M' - n^3)`.
      push Not at hray_eq
      classical
      let d := Nat.find hray_eq
      have hd_ne : ta.ray hya d ≠ tb.ray hyb d := Nat.find_spec hray_eq
      have hd_pre : ∀ j < d, ta.ray hya j = tb.ray hyb j := fun j hj =>
        not_not.mp (Nat.find_min hray_eq hj)
      have hd_lt : d < n ^ 3 + p := by
        by_contra hge
        have hagree : ∀ k : ℕ, n ^ 3 ≤ k → k < n ^ 3 + p + p → ta.ray hya k = tb.ray hyb k := by
          intro k hk1 hk2
          by_cases hkp : k < n ^ 3 + p
          · exact hd_pre k (by omega)
          · have hper1 := ta.ray_periodic hya (k := k - p) (by omega)
            have hper2 := tb.ray_periodic hyb (k := k - p) (by omega)
            rw [hpa, show k - p + p = k by omega] at hper1
            rw [hpb, show k - p + p = k by omega] at hper2
            rw [hper1, hper2]
            exact hd_pre (k - p) (by omega)
        have hall := periodic_ray_eq_of_agree hp hp
          (fun k hk => by rw [← hpa]; exact ta.ray_periodic hya (by omega))
          (fun k hk => by rw [← hpb]; exact tb.ray_periodic hyb (by omega))
          hagree
        exact hd_ne (hall d (by omega))
      have hu1_d : u₁[d]'(by rw [hu1]; omega) = ta.ray hya d :=
        ta.word_getElem_eq_ray hya _ d (by rw [hsplit1M]; omega)
      have hu2_d : u₂[d]'(by rw [hu2]; omega) = tb.ray hyb d :=
        tb.word_getElem_eq_ray hyb _ d (by rw [hsplit2M]; omega)
      have hray_lt : ta.ray hya d < tb.ray hyb d := by
        rcases lt_trichotomy (ta.ray hya d) (tb.ray hyb d) with hlt' | heq' | hgt'
        · exact hlt'
        · exact False.elim (hd_ne heq')
        · exfalso
          have hrev : lexLt u₂ u₁ := by
            rw [lexLt_iff_exists_diff (hu2.trans hu1.symm)]
            refine ⟨d, by rw [hu2]; omega, by rw [hu1]; omega, ?_, ?_⟩
            · intro j hj
              have e1 := ta.word_getElem_eq_ray hya _ j (by rw [hsplit1M]; omega)
              have e2 := tb.word_getElem_eq_ray hyb _ j (by rw [hsplit2M]; omega)
              exact e2.trans ((hd_pre j hj).symm.trans e1.symm)
            · rw [hu1_d, hu2_d]; exact hgt'
          exact lexLt_asymm hlt hrev
      rw [lexLt_iff_exists_diff (hv1.trans hv2.symm)]
      refine ⟨d, by rw [hv1]; omega, by rw [hv2]; omega, ?_, ?_⟩
      · intro j hj
        have e1 := ta.word_getElem_eq_ray hya _ j (by rw [hsplit1M']; omega)
        have e2 := tb.word_getElem_eq_ray hyb _ j (by rw [hsplit2M']; omega)
        exact e1.trans ((hd_pre j hj).trans e2.symm)
      · have e1 := ta.word_getElem_eq_ray hya _ d (by rw [hsplit1M']; omega)
        have e2 := tb.word_getElem_eq_ray hyb _ d (by rw [hsplit2M']; omega)
        rw [e1, e2]; exact hray_lt
  -- Combine `hdir` on `(t₂, t₁)` in both directions using `radixLe_iff_not_radixLt`.
  rw [radixLe_iff_not_radixLt, radixLe_iff_not_radixLt]
  unfold radixLt
  simp only [hlen1L, hlen2L, hlen1L', hlen2L', lt_self_iff_false, false_or, true_and]
  constructor
  · intro hnot hlt'
    exact hnot (hdir t₂ t₁ hy₂ hy₁ hp₂ hp₁ hxz₂ hxz₁ hr₂ hr₁ L' L hL' hL hL'r hLr hlt')
  · intro hnot hlt
    exact hnot (hdir t₂ t₁ hy₂ hy₁ hp₂ hp₁ hxz₂ hxz₁ hr₂ hr₁ L L' hL hL' hLr hL'r hlt)

/-- Bundled structure for **Repaired Lemma 5 (`[FS20-E3]`)** over an `n`-state DFA `M`:
separates short lengths `≤ 2n^3 + n` into at most `2n^3 + n + 1` singleton tuples `shortTable`
and long lengths `> 2n^3 + n` into at most `n` pairwise cycle-disjoint simple-cycle periodic
tuples `periodicTuples` (at most one per `(p, r)` with `∑_{p ∈ Y} p ≤ n`). -/
structure RepairedLemma5Rep {α Q : Type} [LinearOrder α] [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) where
  -- Short singleton tuples `(w, [], [])` covering `S(L(M))` at lengths `≤ 2n^3 + n`.
  shortTable : Finset (FactorTuple α)
  -- Long periodic tuples covering `S(L(M))` at lengths `> 2n^3 + n`.
  periodicTuples : Finset (FactorTuple α)
  -- Size bound on the short singleton table.
  short_card : shortTable.card ≤ 2 * Fintype.card Q ^ 3 + Fintype.card Q + 1
  -- Properties of every short tuple.
  short_spec : ∀ t ∈ shortTable,
    t.y = [] ∧ (t.x ++ t.z).length ≤ 2 * Fintype.card Q ^ 3 + Fintype.card Q ∧
      M.lang (t.x ++ t.z) = true
  -- Properties of every periodic tuple (valid simple cycle, `|x z| ≤ n^3`, `1 ≤ |y| ≤ n`).
  periodic_spec : ∀ t ∈ periodicTuples,
    ValidSimpleTuple M t ∧ t.y ≠ [] ∧
      (t.x ++ t.z).length ≤ Fintype.card Q ^ 3 ∧ t.y.length ≤ Fintype.card Q
  -- Pairwise cycle-disjointness of all periodic tuples.
  periodic_disjoint : ∀ t₁ ∈ periodicTuples, ∀ t₂ ∈ periodicTuples, CycleDisjoint M t₁ t₂
  -- At most one periodic tuple per `(period, residue)` pair.
  periodic_unique_mod : ∀ t₁ ∈ periodicTuples, ∀ t₂ ∈ periodicTuples,
    t₁.y.length = t₂.y.length →
    (t₁.x ++ t₁.z).length % t₁.y.length = (t₂.x ++ t₂.z).length % t₂.y.length →
    t₁ = t₂
  -- Sum of distinct periods is at most `n`.
  period_sum_le : (∑ p ∈ periodicTuples.image (fun t => t.y.length), p) ≤ Fintype.card Q
  -- Total count of periodic tuples is at most `n`.
  periodic_card : periodicTuples.card ≤ Fintype.card Q
  -- Every `w ∈ S(L(M))` of length `≤ 2n^3 + n` appears in `shortTable`.
  covers_short : ∀ w : List α, lexSmallest (dfaLangProp M) w →
    w.length ≤ 2 * Fintype.card Q ^ 3 + Fintype.card Q →
    ∃ t ∈ shortTable, w = t.x ++ t.z
  -- Every `w ∈ S(L(M))` of length `> 2n^3 + n` is generated by some `t ∈ periodicTuples`.
  covers_long : ∀ w : List α, lexSmallest (dfaLangProp M) w →
    2 * Fintype.card Q ^ 3 + Fintype.card Q < w.length →
    ∃ t ∈ periodicTuples, ∃ m : ℕ, w = t.word m

/-- **Repaired Lemma 5 (`Fleischer & Shallit 2020`, p. 6–7, `[FS20-E3]`):**
Every DFA `M` with `n ≥ 3` states over a finite linearly ordered alphabet admits a
`RepairedLemma5Rep M` with `≤ 2n^3 + n + 1` short singletons and `≤ n` cycle-disjoint
simple-cycle periodic tuples (`∑_{p ∈ Y} p ≤ n`), sandwiching `S(L(M)) ⊆ L' ⊆ L(M)`. -/
theorem fleischerS20_lemma5_repaired {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) (hn : 3 ≤ Fintype.card Q) :
    Nonempty (RepairedLemma5Rep M) := by
  classical
  set n := Fintype.card Q
  set T₁ := 2 * n ^ 3 + n
  -- Step 1: Build the short singleton table `shortTable` (at most one word per length `≤ T₁`).
  let shortLens : Finset ℕ :=
    (Finset.range (T₁ + 1)).filter fun ℓ => ∃ w : List α, w.length = ℓ ∧ lexSmallest (dfaLangProp M) w
  let pickShort : ℕ → FactorTuple α := fun ℓ =>
    if h : ∃ w : List α, w.length = ℓ ∧ lexSmallest (dfaLangProp M) w then
      ⟨Classical.choose h, [], []⟩
    else ⟨[], [], []⟩
  let shortTable : Finset (FactorTuple α) := shortLens.image pickShort
  have hshort_card : shortTable.card ≤ T₁ + 1 :=
    (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))
  have hshort_spec : ∀ t ∈ shortTable, t.y = [] ∧ (t.x ++ t.z).length ≤ T₁ ∧ M.lang (t.x ++ t.z) = true := by
    intro t ht
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp ht
    have hℓf := Finset.mem_filter.mp hℓ
    have hℓ_le : ℓ ≤ T₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓf.1)
    have hspec := Classical.choose_spec hℓf.2
    have hpt : pickShort ℓ = ⟨Classical.choose hℓf.2, [], []⟩ := by
      dsimp only [pickShort]
      exact dite_eq_left_of_eq_true (eq_true hℓf.2)
    rw [hpt]
    exact ⟨rfl, by simpa using hspec.1.le.trans hℓ_le, by simpa [dfaLangProp] using hspec.2.1⟩
  have hcovers_short : ∀ w : List α, lexSmallest (dfaLangProp M) w → w.length ≤ T₁ →
      ∃ t ∈ shortTable, w = t.x ++ t.z := by
    intro w hw hlen
    have hmem : w.length ∈ shortLens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), ⟨w, rfl, hw⟩⟩
    refine ⟨pickShort w.length, Finset.mem_image_of_mem pickShort hmem, ?_⟩
    have hex : ∃ u : List α, u.length = w.length ∧ lexSmallest (dfaLangProp M) u := ⟨w, rfl, hw⟩
    have hspec := Classical.choose_spec hex
    simp only [pickShort, hex, ↓reduceDIte, List.append_nil]
    exact lexSmallest_isThin (dfaLangProp M) w (Classical.choose hex) hw hspec.2 hspec.1.symm
  -- Step 2: Filter bounded valid simple-cycle tuples to `U_inf` hitting `S(L(M))` above `T₁`.
  let U0 : Finset (FactorTuple α) := (finite_factorTuples_bounded (n ^ 3) n).toFinset
  let Uinf : Finset (FactorTuple α) := U0.filter fun t =>
    ValidSimpleTuple M t ∧ t.y ≠ [] ∧
      ∃ m : ℕ, T₁ < (t.word m).length ∧ lexSmallest (dfaLangProp M) (t.word m)
  have hUinf_props : ∀ t ∈ Uinf,
      ValidSimpleTuple M t ∧ t.y ≠ [] ∧ (t.x ++ t.z).length ≤ n ^ 3 ∧ t.y.length ≤ n := by
    intro t ht
    have h1 := Finset.mem_filter.mp ht
    have h0 := (Set.Finite.mem_toFinset _).mp h1.1
    exact ⟨h1.2.1, h1.2.2.1, h0.1, h0.2⟩
  -- Every two tuples in `Uinf` are automatically `CycleDisjoint` by Lemma 4!
  have hUinf_disj : ∀ t₁ ∈ Uinf, ∀ t₂ ∈ Uinf, CycleDisjoint M t₁ t₂ := by
    intro t₁ ht₁ t₂ ht₂
    by_contra hnot
    have hp1 := hUinf_props t₁ ht₁
    have hp2 := hUinf_props t₂ ht₂
    obtain ⟨m₁, hm1_gt, hm1_min⟩ := (Finset.mem_filter.mp ht₁).2.2.2
    obtain ⟨m₂, hm2_gt, hm2_min⟩ := (Finset.mem_filter.mp ht₂).2.2.2
    have hT1_ge : n ^ 3 + n ^ 2 ≤ T₁ := by
      dsimp only [T₁]
      have : n ^ 2 ≤ n ^ 3 := by nlinarith
      omega
    rcases fleischerS20_lemma4 M hnot hp1.1.1 hp2.1.1 hp1.2.2.1 hp2.2.2.1 hp1.2.2.2 hp2.2.2.2 with h1 | h2
    · have h1m : (t₁.word m₁).length ≤ n ^ 3 + n ^ 2 := h1 m₁ hm1_min
      omega
    · have h2m : (t₂.word m₂).length ≤ n ^ 3 + n ^ 2 := h2 m₂ hm2_min
      omega
  -- Step 3: Period sum bound `∑_{p ∈ Y} p ≤ n` via pairwise disjoint simple-cycle state sets.
  let Y : Finset ℕ := Uinf.image (fun t => t.y.length)
  have hY_sum : (∑ p ∈ Y, p) ≤ n := by
    have hpick : ∀ p ∈ Y, ∃ t ∈ Uinf, t.y.length = p := fun p hp => Finset.mem_image.mp hp
    let rep : ℕ → FactorTuple α := fun p =>
      if h : p ∈ Y then Classical.choose (hpick p h) else ⟨[], [], []⟩
    let C : ℕ → Finset Q := fun p => cycleStates M (M.run (rep p).x) (rep p).y
    have hC_card : ∀ p ∈ Y, (C p).card = p := by
      intro p hp
      have hspec := Classical.choose_spec (hpick p hp)
      have hmem : rep p ∈ Uinf := by simp only [rep, hp, ↓reduceDIte]; exact hspec.1
      have hlen : (rep p).y.length = p := by simp only [rep, hp, ↓reduceDIte]; exact hspec.2
      have hvp := hUinf_props (rep p) hmem
      calc
        (C p).card = (cycleStates M (M.run (rep p).x) (rep p).y).card := rfl
        _ = (rep p).y.length := cycleStates_card_of_isSimpleCycle M (hvp.1.2.2 hvp.2.1)
        _ = p := hlen
    have hC_disj : Set.PairwiseDisjoint (Y : Set ℕ) C := by
      intro p₁ hp₁ p₂ hp₂ hne
      have hm1 : rep p₁ ∈ Uinf := by
        simp only [rep, Finset.mem_coe.mp hp₁, ↓reduceDIte]
        exact (Classical.choose_spec (hpick p₁ hp₁)).1
      have hm2 : rep p₂ ∈ Uinf := by
        simp only [rep, Finset.mem_coe.mp hp₂, ↓reduceDIte]
        exact (Classical.choose_spec (hpick p₂ hp₂)).1
      rcases hUinf_disj (rep p₁) hm1 (rep p₂) hm2 with heq | hdj
      · exfalso
        have hc1 := hC_card p₁ hp₁
        have hc2 := hC_card p₂ hp₂
        have : (C p₁).card = (C p₂).card := congrArg Finset.card heq
        omega
      · exact hdj
    calc
      ∑ p ∈ Y, p = ∑ p ∈ Y, (C p).card := Finset.sum_congr rfl fun p hp => (hC_card p hp).symm
      _ = (Y.biUnion C).card := (Finset.card_biUnion hC_disj).symm
      _ ≤ Fintype.card Q := Finset.card_le_univ _
  -- Step 4: For each `(p, r)` with `p ∈ Y, r < p`, select ONE uniformly dominant tuple in `U_{p,r}`.
  let buckets : Finset (ℕ × ℕ) :=
    Uinf.image (fun t => (t.y.length, (t.x ++ t.z).length % t.y.length))
  let bucketSet : ℕ × ℕ → Finset (FactorTuple α) := fun pr =>
    Uinf.filter fun t => t.y.length = pr.1 ∧ (t.x ++ t.z).length % t.y.length = pr.2
  -- Canonical test length `L₀(p, r) > T₁` with `L₀(p, r) % p = r`.
  let testLen : ℕ × ℕ → ℕ := fun pr =>
    T₁ + 1 + (pr.2 + pr.1 - (T₁ + 1) % pr.1) % pr.1
  have htestLen_spec : ∀ pr ∈ buckets, T₁ < testLen pr ∧ testLen pr % pr.1 = pr.2 := by
    intro pr hpr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hpr
    have htp := hUinf_props t ht
    have hp : 1 ≤ t.y.length := List.length_pos_of_ne_nil htp.2.1
    have hr_lt : (t.x ++ t.z).length % t.y.length < t.y.length := Nat.mod_lt _ hp
    refine ⟨by dsimp only [testLen]; omega, ?_⟩
    dsimp only [testLen]
    set p := t.y.length
    set r := (t.x ++ t.z).length % p
    set a := (T₁ + 1) % p
    have ha_lt : a < p := Nat.mod_lt _ hp
    rw [Nat.add_mod]
    change (a + (r + p - a) % p % p) % p = r
    rw [Nat.mod_mod]
    by_cases har : a ≤ r
    · rw [show r + p - a = (r - a) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : r - a < p), show a + (r - a) = r by omega,
        Nat.mod_eq_of_lt hr_lt]
    · rw [Nat.mod_eq_of_lt (by omega : r + p - a < p),
        show a + (r + p - a) = r + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
  -- Pick a `radixLe`-minimal tuple in each nonempty bucket at `testLen pr`.
  have hpick_min : ∀ pr ∈ buckets, ∃ tStar ∈ bucketSet pr,
      ∀ t ∈ bucketSet pr,
        radixLe (tStar.word ((testLen pr - (tStar.x ++ tStar.z).length) / pr.1))
                (t.word ((testLen pr - (t.x ++ t.z).length) / pr.1)) := by
    intro pr hpr
    obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hpr
    have hne : (bucketSet (t0.y.length, (t0.x ++ t0.z).length % t0.y.length)).Nonempty :=
      ⟨t0, Finset.mem_filter.mpr ⟨ht0, rfl, rfl⟩⟩
    let evalW : FactorTuple α → List α := fun t =>
      t.word ((testLen (t0.y.length, (t0.x ++ t0.z).length % t0.y.length) -
        (t.x ++ t.z).length) / t0.y.length)
    obtain ⟨w, hw, hmin⟩ := exists_min_radixLe_finset
      ((bucketSet (t0.y.length, (t0.x ++ t0.z).length % t0.y.length)).image evalW)
      (hne.image evalW)
    obtain ⟨tStar, htStar, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨tStar, htStar, fun t ht => hmin (evalW t) (Finset.mem_image_of_mem evalW ht)⟩
  let pickWinner : ℕ × ℕ → FactorTuple α := fun pr =>
    if h : pr ∈ buckets then Classical.choose (hpick_min pr h) else ⟨[], [], []⟩
  let P : Finset (FactorTuple α) := buckets.image pickWinner
  have hP_sub : P ⊆ Uinf := by
    intro t ht
    obtain ⟨pr, hpr, rfl⟩ := Finset.mem_image.mp ht
    simp only [pickWinner, hpr, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Classical.choose_spec (hpick_min pr hpr)).1).1
  have hP_bucket : ∀ pr (hpr : pr ∈ buckets),
      pickWinner pr ∈ bucketSet pr := fun pr hpr => by
    simp only [pickWinner, hpr, ↓reduceDIte]
    exact (Classical.choose_spec (hpick_min pr hpr)).1
  have hP_uniq : ∀ t₁ ∈ P, ∀ t₂ ∈ P,
      t₁.y.length = t₂.y.length →
      (t₁.x ++ t₁.z).length % t₁.y.length = (t₂.x ++ t₂.z).length % t₂.y.length →
      t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hp_eq hr_eq
    obtain ⟨pr₁, hpr₁, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨pr₂, hpr₂, rfl⟩ := Finset.mem_image.mp ht₂
    have hb1 := (Finset.mem_filter.mp (hP_bucket pr₁ hpr₁)).2
    have hb2 := (Finset.mem_filter.mp (hP_bucket pr₂ hpr₂)).2
    have hpr_eq : pr₁ = pr₂ := Prod.ext (hb1.1.symm.trans (hp_eq.trans hb2.1))
      (hb1.2.symm.trans (hr_eq.trans hb2.2))
    rw [hpr_eq]
  have hP_period_sum : (∑ p ∈ P.image (fun t => t.y.length), p) ≤ n :=
    (Finset.sum_le_sum_of_subset (Finset.image_subset_image hP_sub)).trans hY_sum
  have hP_card : P.card ≤ n := by
    let YP := P.image (fun t => t.y.length)
    have hsub : buckets ⊆ Y.biUnion (fun p => (Finset.range p).image (fun r => (p, r))) := by
      intro pr hpr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hpr
      have htp := hUinf_props t ht
      have hp_pos : 0 < t.y.length := List.length_pos_of_ne_nil htp.2.1
      refine Finset.mem_biUnion.mpr ⟨t.y.length, Finset.mem_image_of_mem _ ht, ?_⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hp_pos))
    calc
      P.card ≤ buckets.card := Finset.card_image_le
      _ ≤ (Y.biUnion (fun p => (Finset.range p).image (fun r => (p, r)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Y, ((Finset.range p).image (fun r => (p, r))).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Y, p := Finset.sum_le_sum fun p _ => (Finset.card_image_le).trans (by simp)
      _ ≤ n := hY_sum
  -- Step 5: Coverage above `T₁` via uniform dominance!
  have hcovers_long : ∀ w : List α, lexSmallest (dfaLangProp M) w → T₁ < w.length →
      ∃ t ∈ P, ∃ m : ℕ, w = t.word m := by
    intro w hw hlen
    obtain ⟨t, m, htw, ht_valid, hxz_le, hy_le⟩ := fleischerS20_lemma3 M hn hw
    have hy_ne : t.y ≠ [] := by
      intro h0
      have : w.length ≤ n ^ 3 := by
        rw [← htw, FactorTuple.word_length, h0]; simpa using hxz_le
      dsimp only [T₁] at hlen; omega
    have ht_U0 : t ∈ U0 := (Set.Finite.mem_toFinset _).mpr ⟨hxz_le, hy_le⟩
    have ht_Uinf : t ∈ Uinf :=
      Finset.mem_filter.mpr ⟨ht_U0, ht_valid, hy_ne, ⟨m, htw.symm ▸ hlen, htw.symm ▸ hw⟩⟩
    let p := t.y.length
    let r := (t.x ++ t.z).length % p
    have hpr_mem : (p, r) ∈ buckets := Finset.mem_image_of_mem _ ht_Uinf
    let tStar := pickWinner (p, r)
    have htStar_P : tStar ∈ P := Finset.mem_image_of_mem pickWinner hpr_mem
    have htStar_b : tStar ∈ bucketSet (p, r) := hP_bucket (p, r) hpr_mem
    have htStar_Uinf : tStar ∈ Uinf := (Finset.mem_filter.mp htStar_b).1
    have htStar_props := hUinf_props tStar htStar_Uinf
    have htStar_pr := (Finset.mem_filter.mp htStar_b).2
    have htest := htestLen_spec (p, r) hpr_mem
    have hmin_test : radixLe (tStar.word ((testLen (p, r) - (tStar.x ++ tStar.z).length) / p))
        (t.word ((testLen (p, r) - (t.x ++ t.z).length) / p)) := by
      have hspec := (Classical.choose_spec (hpick_min (p, r) hpr_mem)).2
      have htb : t ∈ bucketSet (p, r) := Finset.mem_filter.mpr ⟨ht_Uinf, rfl, rfl⟩
      simpa [tStar, pickWinner, hpr_mem] using hspec t htb
    have hw_mod : w.length % p = r := by
      rw [← htw, FactorTuple.word_length]
      exact Nat.add_mul_mod_self_right _ _ _
    have hm_eq : (w.length - (t.x ++ t.z).length) / p = m := by
      have hp_pos : 0 < p := List.length_pos_of_ne_nil hy_ne
      rw [← htw, FactorTuple.word_length, Nat.add_sub_cancel_left]
      exact Nat.mul_div_cancel m hp_pos
    have htStar_r : (tStar.x ++ tStar.z).length % p = r := by
      have h2 := htStar_pr.2
      rwa [htStar_pr.1] at h2
    have hdom := (same_period_order_invariant n p r (List.length_pos_of_ne_nil hy_ne) hy_le
      htStar_props.2.1 hy_ne htStar_pr.1 rfl htStar_props.2.2.1 hxz_le
      htStar_r rfl hlen htest.1 hw_mod htest.2).mpr hmin_test
    rw [hm_eq, htw] at hdom
    let mStar := (w.length - (tStar.x ++ tStar.z).length) / p
    have hwStar_len : (tStar.word mStar).length = w.length := by
      simp only [FactorTuple.word_length, mStar, htStar_pr.1]
      have hdvd : p ∣ (w.length - (tStar.x ++ tStar.z).length) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h1 := Nat.div_add_mod w.length p
        have h2 := Nat.div_add_mod (tStar.x ++ tStar.z).length p
        have hle : (tStar.x ++ tStar.z).length ≤ w.length := by
          have := htStar_props.2.2.1; dsimp only [T₁] at hlen; omega
        have hq : (tStar.x ++ tStar.z).length / p ≤ w.length / p := Nat.div_le_div_right hle
        have hsub : w.length - (tStar.x ++ tStar.z).length =
            p * (w.length / p - (tStar.x ++ tStar.z).length / p) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hsub, Nat.mul_mod_right]
      have hmul := Nat.div_mul_cancel hdvd
      have := htStar_props.2.2.1; dsimp only [T₁] at hlen; omega
    have hwStar_mem : dfaLangProp M (tStar.word mStar) := htStar_props.1.mem_lang mStar
    have hle_back : radixLe w (tStar.word mStar) := hw.2 (tStar.word mStar) hwStar_mem hwStar_len
    exact ⟨tStar, htStar_P, mStar, radixLe_antisymm hle_back hdom⟩
  exact ⟨{
    shortTable := shortTable
    periodicTuples := P
    short_card := hshort_card
    short_spec := hshort_spec
    periodic_spec := fun t ht => hUinf_props t (hP_sub ht)
    periodic_disjoint := fun t₁ ht₁ t₂ ht₂ => hUinf_disj t₁ (hP_sub ht₁) t₂ (hP_sub ht₂)
    periodic_unique_mod := hP_uniq
    period_sum_le := hP_period_sum
    periodic_card := hP_card
    covers_short := hcovers_short
    covers_long := hcovers_long
  }⟩

end PNP.FleischerS20LexSmallestFactorCore
