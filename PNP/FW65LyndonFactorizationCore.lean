/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FW65WordPeriodicityCore
import Mathlib.Data.List.Lex

/-!
# Lexicographic Word Order, Lyndon Words, Chen–Fox–Lyndon Factorization, and Duval's Algorithm

This module formalizes the theory of Lyndon words, the Chen–Fox–Lyndon unique factorization
theorem, and Duval's linear-time factorization algorithm with an exact `≤ 2 * w.length`
character-comparison bound over any linearly ordered alphabet `[LinearOrder α]`:

1. **Strict & Weak Lexicographic Order on Words (`lexLt`, `lexLe`):**
   Strict linear order properties (irreflexivity, asymmetry, transitivity, trichotomy), prefix
   monotonicity (`lexLt_append_right`, `lexLt_append_left`), and mismatch-index characterization.
2. **Lyndon Words (`IsLyndon`):**
   Defined as nonempty words strictly smaller than every nonempty proper suffix. Proves:
   - Exact equivalence with strict minimality among all nontrivial cyclic rotations
     (`isLyndon_iff_lt_rotations`).
   - Every Lyndon word is primitive (`isLyndon_implies_primitive`).
   - Border-freeness (`isLyndon_no_nonempty_border`).
3. **Standard Factorization & Concatenation Lemma:**
   - Concatenation lemma (`lyndon_concat`): if `u` and `v` are Lyndon words with `lexLt u v`,
     then `u ++ v` is a Lyndon word.
   - Standard factorization (`lyndon_standard_factorization`): every Lyndon word of length `≥ 2`
     splits as `u ++ v` with `u, v` Lyndon and `lexLt u v`.
4. **Duval's Linear-Time Algorithm & Chen–Fox–Lyndon Unique Factorization
   (`fw65_chen_fox_lyndon_unique`):**
   - Computes the canonical Lyndon factorization via Duval's two-pointer scan (`duvalFactor w`),
     counting exact symbol comparisons in `duvalFactorWithCost w`.
   - Proves soundness (flattening equals `w`, every factor is Lyndon, consecutive factors are
     weakly decreasing under `lexLe`), exact uniqueness across all Lyndon factorizations of `w`,
     and the linear comparison bound `(duvalFactorWithCost w).2 ≤ 2 * w.length`.
-/

namespace PNP.FW65LyndonFactorizationCore

open PNP.FW65WordPeriodicityCore

/-! ## Section 1: Strict and Weak Lexicographic Order on Words -/

/-- Strict lexicographic order `u <_{lex} v` on words over `[LinearOrder α]`, defined via
Mathlib's `List.Lex (· < ·)`. -/
def lexLt {α : Type*} [LinearOrder α] (u v : List α) : Prop :=
  List.Lex (· < ·) u v

/-- Weak lexicographic order `u ≤_{lex} v`: either `u = v` or `lexLt u v`. -/
def lexLe {α : Type*} [LinearOrder α] (u v : List α) : Prop :=
  u = v ∨ lexLt u v

instance instDecidableLexLt {α : Type*} [LinearOrder α] (u v : List α) :
    Decidable (lexLt u v) :=
  List.Lex.decidableRel (· < ·) u v

instance instDecidableLexLe {α : Type*} [LinearOrder α] (u v : List α) :
    Decidable (lexLe u v) := by
  unfold lexLe
  infer_instance

/-- Irreflexivity of `lexLt`. -/
theorem lexLt_irrefl {α : Type*} [LinearOrder α] (u : List α) : ¬ lexLt u u := by
  induction u with
  | nil => intro h; cases h
  | cons a as ih =>
      intro h
      cases h with
      | rel hlt => exact lt_irrefl a hlt
      | cons h' => exact ih h'

/-- Asymmetry of `lexLt`. -/
theorem lexLt_asymm {α : Type*} [LinearOrder α] {u v : List α} (h : lexLt u v) : ¬ lexLt v u :=
  asymm (r := List.Lex (· < ·)) h

/-- Transitivity of `lexLt`. -/
theorem lexLt_trans {α : Type*} [LinearOrder α] {u v w : List α}
    (h1 : lexLt u v) (h2 : lexLt v w) : lexLt u w := by
  induction h1 generalizing w with
  | nil =>
      cases h2 with
      | rel _ => exact List.Lex.nil
      | cons _ => exact List.Lex.nil
  | rel hab =>
      cases h2 with
      | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
      | cons _ => exact List.Lex.rel hab
  | cons _ ih =>
      cases h2 with
      | rel hbc => exact List.Lex.rel hbc
      | cons h2' => exact List.Lex.cons (ih h2')

/-- Trichotomy of `lexLt`: for any two words `u, v`, `lexLt u v ∨ u = v ∨ lexLt v u`. -/
theorem lexLt_trichotomy {α : Type*} [LinearOrder α] (u v : List α) :
    lexLt u v ∨ u = v ∨ lexLt v u := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => exact Or.inr (Or.inl rfl)
      | cons _ _ => exact Or.inl List.Lex.nil
  | cons a as ih =>
      cases v with
      | nil => exact Or.inr (Or.inr List.Lex.nil)
      | cons b bs =>
          rcases lt_trichotomy a b with hab | rfl | hba
          · exact Or.inl (List.Lex.rel hab)
          · rcases ih bs with h1 | rfl | h2
            · exact Or.inl (List.Lex.cons h1)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (List.Lex.cons h2))
          · exact Or.inr (Or.inr (List.Lex.rel hba))

/-- Equivalence between `¬ lexLt v u` and `lexLe u v`. -/
theorem not_lexLt_iff_lexLe {α : Type*} [LinearOrder α] (u v : List α) :
    ¬ lexLt v u ↔ lexLe u v := by
  constructor
  · intro h
    rcases lexLt_trichotomy u v with h1 | rfl | h2
    · exact Or.inr h1
    · exact Or.inl rfl
    · exact absurd h2 h
  · rintro (rfl | h) hvu
    · exact lexLt_irrefl u hvu
    · exact lexLt_asymm h hvu

/-- Transitivity of `lexLe`. -/
theorem lexLe_trans {α : Type*} [LinearOrder α] {u v w : List α}
    (h1 : lexLe u v) (h2 : lexLe v w) : lexLe u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (lexLt_trans h1 h2)

/-- Mixed transitivity: `lexLt u v` and `lexLe v w` imply `lexLt u w`. -/
theorem lexLt_of_lexLt_of_lexLe {α : Type*} [LinearOrder α] {u v w : List α}
    (h1 : lexLt u v) (h2 : lexLe v w) : lexLt u w := by
  rcases h2 with rfl | h2
  · exact h1
  · exact lexLt_trans h1 h2

/-- Mixed transitivity: `lexLe u v` and `lexLt v w` imply `lexLt u w`. -/
theorem lexLt_of_lexLe_of_lexLt {α : Type*} [LinearOrder α] {u v w : List α}
    (h1 : lexLe u v) (h2 : lexLt v w) : lexLt u w := by
  rcases h1 with rfl | h1
  · exact h2
  · exact lexLt_trans h1 h2

/-- Appending any nonempty word on the right strictly increases a word in `lexLt`. -/
theorem lexLt_append_nonempty {α : Type*} [LinearOrder α] (u : List α) {v : List α}
    (hv : v ≠ []) : lexLt u (u ++ v) := by
  induction u with
  | nil =>
      cases v with
      | nil => exact absurd rfl hv
      | cons _ _ => exact List.Lex.nil
  | cons _ _ ih => exact List.Lex.cons ih

/-- Left cancellation / monotonicity for `lexLt`: `lexLt (s ++ u) (s ++ v) ↔ lexLt u v`. -/
theorem lexLt_append_left_iff {α : Type*} [LinearOrder α] (s u v : List α) :
    lexLt (s ++ u) (s ++ v) ↔ lexLt u v := by
  induction s with
  | nil => simp
  | cons a as ih =>
      constructor
      · intro h
        exact ih.mp (List.lex_cons_iff.mp h)
      · intro h
        exact List.Lex.cons (ih.mpr h)

/-- Right extension of the larger word preserves `lexLt`. -/
theorem lexLt_append_right {α : Type*} [LinearOrder α] {u v : List α} (t : List α)
    (h : lexLt u v) : lexLt u (v ++ t) :=
  List.Lex.append_right (· < ·) t h

/-- Strictly smaller non-prefix words stay strictly smaller after appending arbitrary suffixes. -/
theorem lexLt_append_of_not_prefix {α : Type*} [LinearOrder α] {u v : List α}
    (h : lexLt u v) (hnp : ¬ u <+: v) (s t : List α) : lexLt (u ++ s) (v ++ t) := by
  induction h with
  | nil =>
      exact absurd (List.nil_prefix) hnp
  | rel hab =>
      exact List.Lex.rel hab
  | @cons a l₁ l₂ h' ih =>
      apply List.Lex.cons
      apply ih
      intro hp
      exact hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

/-- Characterization of `lexLt u v` as either a strict prefix or a first mismatch `a < b`. -/
theorem lexLt_iff_prefix_or_mismatch {α : Type*} [LinearOrder α] (u v : List α) :
    lexLt u v ↔
      (∃ t : List α, t ≠ [] ∧ v = u ++ t) ∨
      (∃ (p u' v' : List α) (a b : α), a < b ∧ u = p ++ a :: u' ∧ v = p ++ b :: v') := by
  constructor
  · intro h
    induction h with
    | @nil b bs =>
        exact Or.inl ⟨b :: bs, List.cons_ne_nil _ _, rfl⟩
    | @rel a l₁ b l₂ hab =>
        exact Or.inr ⟨[], l₁, l₂, a, b, hab, rfl, rfl⟩
    | @cons a l₁ l₂ _ ih =>
        rcases ih with ⟨t, ht, rfl⟩ | ⟨p, u', v', c, d, hcd, rfl, rfl⟩
        · exact Or.inl ⟨t, ht, rfl⟩
        · exact Or.inr ⟨a :: p, u', v', c, d, hcd, rfl, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨p, u', v', a, b, hab, rfl, rfl⟩)
    · exact lexLt_append_nonempty u ht
    · exact (lexLt_append_left_iff p _ _).mpr (List.Lex.rel hab)

/-- If `u` and `v` are unequal and `u.length = v.length`, they differ at a first mismatch. -/
theorem lexLt_same_length_append {α : Type*} [LinearOrder α] {u v : List α}
    (h : lexLt u v) (hlen : u.length = v.length) (s t : List α) :
    lexLt (u ++ s) (v ++ t) := by
  apply lexLt_append_of_not_prefix h
  rintro ⟨r, rfl⟩
  have hr : r.length = 0 := by rw [List.length_append] at hlen; omega
  have hrnil : r = [] := List.length_eq_zero_iff.mp hr
  subst hrnil
  rw [List.append_nil] at h
  exact lexLt_irrefl u h

/-- Appending any suffix cannot make a word lexicographically smaller than itself. -/
theorem lexLt_of_append_lt_left {α : Type*} [LinearOrder α] {u v : List α}
    (h : lexLt (u ++ v) u) : False := by
  cases v with
  | nil =>
      rw [List.append_nil] at h
      exact lexLt_irrefl u h
  | cons a as =>
      exact lexLt_asymm (lexLt_append_nonempty u (List.cons_ne_nil a as)) h

/-- Weak monotonicity on the left: `lexLe (s ++ u) (s ++ v) ↔ lexLe u v`. -/
theorem lexLe_append_left_iff {α : Type*} [LinearOrder α] (s u v : List α) :
    lexLe (s ++ u) (s ++ v) ↔ lexLe u v := by
  unfold lexLe
  rw [List.append_right_inj, lexLt_append_left_iff]

/-- If `lexLe v u` and `u <+: v`, then `u = v`. -/
theorem eq_of_prefix_of_lexLe {α : Type*} [LinearOrder α] {u v : List α}
    (hpre : u <+: v) (hle : lexLe v u) : u = v := by
  rcases hpre with ⟨t, rfl⟩
  rcases hle with heq | hlt
  · exact heq.symm
  · exact absurd hlt lexLt_of_append_lt_left

/-! ## Section 2: Lyndon Words, Rotations, Primitivity, and Borders -/

/-- A word `w` over `[LinearOrder α]` is a **Lyndon word** iff it is nonempty and strictly
smaller lexicographically than every nonempty proper suffix of `w`. -/
def IsLyndon {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → lexLt w v

/-- Every single-letter word `[a]` is a Lyndon word. -/
theorem isLyndon_singleton {α : Type*} [LinearOrder α] (a : α) : IsLyndon [a] := by
  refine ⟨List.cons_ne_nil _ _, fun u v hu hv heq => ?_⟩
  have hlen := congrArg List.length heq
  rw [List.length_singleton, List.length_append] at hlen
  have hu1 : 0 < u.length := List.length_pos_iff.mpr hu
  have hv1 : 0 < v.length := List.length_pos_iff.mpr hv
  omega

/-- Decidable check for `IsLyndon w` via iterating over all proper split indices `1 ≤ i < w.length`. -/
theorem isLyndon_iff_drop {α : Type*} [LinearOrder α] (w : List α) :
    IsLyndon w ↔ w ≠ [] ∧ ∀ i : ℕ, 0 < i → i < w.length → lexLt w (w.drop i) := by
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun i hi hlt => ?_⟩
    have hpre : w.take i ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_take, List.length_nil] at this
      omega
    have hsuf : w.drop i ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_drop, List.length_nil] at this
      omega
    exact h (w.take i) (w.drop i) hpre hsuf (List.take_append_drop i w).symm
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun u v hu hv heq => ?_⟩
    subst heq
    have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
    have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
    have hlt : u.length < (u ++ v).length := by rw [List.length_append]; omega
    have hd := h u.length hu_pos hlt
    rw [List.drop_left] at hd
    exact hd

instance instDecidableIsLyndon {α : Type*} [LinearOrder α] (w : List α) :
    Decidable (IsLyndon w) := by
  refine decidable_of_iff
    (w ≠ [] ∧ ∀ i : Fin w.length, 0 < i.val → lexLt w (w.drop i.val)) ?_
  rw [isLyndon_iff_drop]
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun i hi hlt => h ⟨i, hlt⟩ hi⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun i hi => h i.val hi i.isLt⟩

/-- **Lyndon–Rotation Equivalence (`isLyndon_iff_lt_rotations`):**
A word `w` is a Lyndon word iff it is nonempty and strictly smaller lexicographically than every
nontrivial cyclic rotation `v ++ u` (with `w = u ++ v`, `u ≠ []`, `v ≠ []`). -/
theorem isLyndon_iff_lt_rotations {α : Type*} [LinearOrder α] (w : List α) :
    IsLyndon w ↔ w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → lexLt w (v ++ u) := by
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun u v hu hv heq => ?_⟩
    exact lexLt_append_right u (h u v hu hv heq)
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun u v hu hv heq => ?_⟩
    have hrot : lexLt (u ++ v) (v ++ u) := by
      rw [← heq]; exact h u v hu hv heq
    rcases lexLt_trichotomy (u ++ v) v with hlt | hEq | hgt
    · rw [heq]; exact hlt
    · have := congrArg List.length hEq
      rw [List.length_append] at this
      have := List.length_pos_iff.mpr hu
      omega
    · -- `v < u ++ v`, and `u ++ v < v ++ u`, so `v` must be a prefix of `u ++ v`!
      by_cases hpre : v <+: u ++ v
      · rcases hpre with ⟨r, hr⟩
        -- `u ++ v = v ++ r`, with `r.length = u.length > 0`.
        have hrne : r ≠ [] := by
          intro hr0
          subst hr0
          rw [List.append_nil] at hr
          have := congrArg List.length hr
          rw [List.length_append] at this
          have := List.length_pos_iff.mpr hu
          omega
        -- In `w = v ++ r`, `v ≠ []` and `r ≠ []`, so by `h`, `w < r ++ v`.
        have hrot_r : lexLt (v ++ r) (r ++ v) := by
          rw [hr, ← heq]
          exact h v r hv hrne (heq.trans hr.symm)
        -- From `v ++ r = u ++ v` and `u ++ v < v ++ u`, we get `v ++ r < v ++ u`, so `r < u`.
        have hru : lexLt r u := by
          rw [← hr] at hrot
          exact (lexLt_append_left_iff v r u).mp hrot
        -- Since `r.length = u.length`, `r < u` implies `r ++ v < u ++ v = v ++ r`, contradiction!
        have hrlen : r.length = u.length := by
          have := congrArg List.length hr
          rw [List.length_append, List.length_append] at this
          omega
        have hcontra : lexLt (r ++ v) (u ++ v) := lexLt_same_length_append hru hrlen v v
        rw [← hr] at hcontra
        exact absurd hcontra (lexLt_asymm hrot_r)
      · -- If `v` is not a prefix of `u ++ v`, then `v < u ++ v` implies `v ++ u < u ++ v ++ []`,
        -- contradicting `u ++ v < v ++ u`.
        have hcontra : lexLt (v ++ u) (u ++ v ++ []) := lexLt_append_of_not_prefix hgt hpre u []
        rw [List.append_nil] at hcontra
        exact absurd hcontra (lexLt_asymm hrot)

/-- Every Lyndon word is border-free: it admits no nonempty proper border. -/
theorem isLyndon_no_nonempty_border {α : Type*} [LinearOrder α] {w u : List α}
    (hw : IsLyndon w) (hu : u ≠ []) : ¬ IsBorder u w := by
  rintro ⟨⟨t, ht⟩, ⟨s, hs⟩, hlt⟩
  have hsne : s ≠ [] := by
    intro h0
    subst h0
    rw [List.nil_append] at hs
    rw [hs] at hlt
    exact lt_irrefl _ hlt
  have htne : t ≠ [] := by
    intro h0
    subst h0
    rw [List.append_nil] at ht
    rw [ht] at hlt
    exact lt_irrefl _ hlt
  have h1 : lexLt w u := hw.2 s u hsne hu hs.symm
  have h2 : lexLt u w := by
    rw [← ht]
    exact lexLt_append_nonempty u htne
  exact lexLt_asymm h1 h2

/-- **Every Lyndon word is primitive (`isLyndon_implies_primitive`):**
A Lyndon word cannot be written as `wordPow u k` with `k ≠ 1`. -/
theorem isLyndon_implies_primitive {α : Type*} [LinearOrder α] {w : List α}
    (hw : IsLyndon w) : IsPrimitive w := by
  rw [isPrimitive_iff_no_proper_power]
  refine ⟨hw.1, fun u k hk heq => ?_⟩
  have hune : u ≠ [] := by
    intro h0
    subst h0
    rw [wordPow_nil] at heq
    exact hw.1 heq
  have hrot := (isLyndon_iff_lt_rotations w).mp hw
  have hsplit : w = u ++ wordPow u (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simpa [wordPow] using heq
  have hpow_ne : wordPow u (k - 1) ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [wordPow_length, List.length_nil] at hl
    have : 0 < u.length := List.length_pos_iff.mpr hune
    have : 0 < k - 1 := by omega
    have : 0 < (k - 1) * u.length := Nat.mul_pos (by omega) (List.length_pos_iff.mpr hune)
    omega
  have hlt := hrot.2 u (wordPow u (k - 1)) hune hpow_ne hsplit
  rw [← wordPow_comm_single u (k - 1), ← hsplit] at hlt
  exact lexLt_irrefl w hlt

/-! ## Section 3: Concatenation Lemma and Standard Factorization -/

/-- **Lyndon Concatenation Lemma (`lyndon_concat`):**
If `u` and `v` are Lyndon words with `lexLt u v`, then `u ++ v` is a Lyndon word. -/
theorem lyndon_concat {α : Type*} [LinearOrder α] {u v : List α}
    (hu : IsLyndon u) (hv : IsLyndon v) (huv : lexLt u v) : IsLyndon (u ++ v) := by
  refine ⟨fun h0 => hu.1 (List.append_eq_nil_iff.mp h0).1, fun x y hx hy heq => ?_⟩
  rcases lt_trichotomy x.length u.length with hlt | hlen | hgt
  · -- Split falls inside `u`: `u = x ++ u₂` and `y = u₂ ++ v` with `u₂ ≠ []`.
    have hxpre : u.take x.length = x := by
      have h1 := congrArg (List.take x.length) heq
      rw [List.take_append_of_le_length (by omega), List.take_left] at h1
      exact h1
    set u₂ := u.drop x.length
    have hu_eq : u = x ++ u₂ := by
      simpa [hxpre, u₂] using (List.take_append_drop x.length u).symm
    have hu₂_ne : u₂ ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_drop, List.length_nil] at this
      omega
    have hy_eq : y = u₂ ++ v := by
      have h1 := heq
      rw [hu_eq, List.append_assoc] at h1
      exact (List.append_cancel_left h1).symm
    have hlt_u : lexLt u u₂ := hu.2 x u₂ hx hu₂_ne hu_eq
    have hnot_pre : ¬ u <+: u₂ := by
      rintro ⟨r, hr⟩
      have h1 := congrArg List.length hr
      rw [List.length_append] at h1
      have h2 := congrArg List.length hu_eq
      rw [List.length_append] at h2
      have : 0 < x.length := List.length_pos_iff.mpr hx
      omega
    rw [hy_eq]
    exact lexLt_append_of_not_prefix hlt_u hnot_pre v v
  · -- Split falls at the boundary between `u` and `v`: `x = u` and `y = v`.
    have hxu : x = u := by
      have h1 := congrArg (List.take u.length) heq
      rw [List.take_left, ← hlen, List.take_left] at h1
      exact h1.symm
    have hyv : y = v := by
      rw [hxu] at heq
      exact (List.append_cancel_left heq).symm
    rw [hyv]
    by_cases hpre : u <+: v
    · rcases hpre with ⟨r, rfl⟩
      have hrne : r ≠ [] := by
        intro h0
        subst h0
        rw [List.append_nil] at huv
        exact lexLt_irrefl u huv
      have hvr : lexLt (u ++ r) r := hv.2 u r hu.1 hrne rfl
      exact (lexLt_append_left_iff u (u ++ r) r).mpr hvr
    · simpa using lexLt_append_of_not_prefix huv hpre v []
  · -- Split falls strictly inside `v`: `v = v₁ ++ y` with `v₁ ≠ []` and `y ≠ []`.
    have hv1_eq : v.take (x.length - u.length) ++ y = v := by
      have hdrop := congrArg (List.drop u.length) heq
      rw [List.drop_left] at hdrop
      have hxdrop : (x ++ y).drop u.length = x.drop u.length ++ y :=
        List.drop_append_of_le_length (by omega)
      rw [hxdrop] at hdrop
      have hxlen : (x.drop u.length).length = x.length - u.length := List.length_drop
      have htake : v.take (x.length - u.length) = x.drop u.length := by
        rw [hdrop, ← hxlen, List.take_left]
      rw [htake]
      exact hdrop.symm
    set v₁ := v.take (x.length - u.length)
    have hv1_ne : v₁ ≠ [] := by
      intro h0
      have hlen1 := congrArg List.length h0
      rw [List.length_take, List.length_nil] at hlen1
      have hxy_len := congrArg List.length heq
      rw [List.length_append, List.length_append] at hxy_len
      have hy_pos : 0 < y.length := List.length_pos_iff.mpr hy
      omega
    have hvy : lexLt v y := hv.2 v₁ y hv1_ne hy hv1_eq.symm
    have huv_lt_v : lexLt (u ++ v) v := by
      by_cases hpre : u <+: v
      · rcases hpre with ⟨r, rfl⟩
        have hrne : r ≠ [] := by
          intro h0
          subst h0
          rw [List.append_nil] at huv
          exact lexLt_irrefl u huv
        exact (lexLt_append_left_iff u (u ++ r) r).mpr (hv.2 u r hu.1 hrne rfl)
      · simpa using lexLt_append_of_not_prefix huv hpre v []
    exact lexLt_trans huv_lt_v hvy

/-- **Standard Factorization of Lyndon Words (`lyndon_standard_factorization`):**
Every Lyndon word `w` of length `≥ 2` factors as `w = u ++ v` where `u` and `v` are Lyndon words
and `lexLt u v`. (Specifically, choosing `v` to be the lexicographically smallest nonempty proper
suffix of `w` yields both `IsLyndon v` and `IsLyndon u`.) -/
theorem lyndon_standard_factorization {α : Type*} [LinearOrder α] {w : List α}
    (hw : IsLyndon w) (hlen : 2 ≤ w.length) :
    ∃ u v : List α, w = u ++ v ∧ IsLyndon u ∧ IsLyndon v ∧ lexLt u v := by
  -- Pick `k ∈ {1, ..., w.length - 1}` minimizing `w.drop k` lexicographically.
  have hmin : ∀ m : ℕ, 1 ≤ m → m < w.length →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → lexLe (w.drop k) (w.drop j) := by
    intro m
    induction m with
    | zero => intro h1; omega
    | succ m' ih =>
        intro _ hmlt
        cases m' with
        | zero =>
            refine ⟨1, Nat.le_refl 1, Nat.le_refl 1, fun j hj1 hj2 => ?_⟩
            have hj : j = 1 := by omega
            subst hj
            exact Or.inl rfl
        | succ m'' =>
            obtain ⟨k, hk1, hkm, hkmin⟩ := ih (by omega) (by omega)
            rcases lexLt_trichotomy (w.drop (m'' + 2)) (w.drop k) with hlt | heq | hgt
            · refine ⟨m'' + 2, by omega, Nat.le_refl _, fun j hj1 hj2 => ?_⟩
              by_cases hjeq : j = m'' + 2
              · subst hjeq; exact Or.inl rfl
              · exact Or.inr (lexLt_of_lexLt_of_lexLe hlt (hkmin j hj1 (by omega)))
            · refine ⟨k, hk1, by omega, fun j hj1 hj2 => ?_⟩
              by_cases hjeq : j = m'' + 2
              · subst hjeq; exact Or.inl heq.symm
              · exact hkmin j hj1 (by omega)
            · refine ⟨k, hk1, by omega, fun j hj1 hj2 => ?_⟩
              by_cases hjeq : j = m'' + 2
              · subst hjeq; exact Or.inr hgt
              · exact hkmin j hj1 (by omega)
  obtain ⟨k, hk1, hkle, hkmin⟩ := hmin (w.length - 1) (by omega) (by omega)
  set u := w.take k
  set v := w.drop k
  have hw_eq : w = u ++ v := (List.take_append_drop k w).symm
  have hu_ne : u ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [List.length_take, List.length_nil] at hl
    omega
  have hv_ne : v ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [List.length_drop, List.length_nil] at hl
    omega
  -- `v` is Lyndon: any nonempty proper suffix of `v` is `w.drop (k + i)` with `i > 0`.
  have hv_lyn : IsLyndon v := by
    rw [isLyndon_iff_drop]
    refine ⟨hv_ne, fun i hi hilt => ?_⟩
    rw [List.length_drop] at hilt
    have hdrop_eq : v.drop i = w.drop (k + i) := List.drop_drop
    rw [hdrop_eq]
    have hle := hkmin (k + i) (by omega) (by omega)
    rcases hle with heq | hlt
    · have hl := congrArg List.length heq
      rw [List.length_drop, List.length_drop] at hl
      omega
    · exact hlt
  -- `u` is Lyndon: for any split `u = u₁ ++ u₂` (`u₁, u₂ ≠ []`), compare `u` with `u₂`.
  have hu_lyn : IsLyndon u := by
    refine ⟨hu_ne, fun u₁ u₂ hu₁ hu₂ hu_split => ?_⟩
    have hu₁_pos : 0 < u₁.length := List.length_pos_iff.mpr hu₁
    have hu₂_pos : 0 < u₂.length := List.length_pos_iff.mpr hu₂
    have hu_len : u.length = k := by rw [List.length_take]; omega
    have hu₁_lt : u₁.length < k := by
      have := congrArg List.length hu_split
      rw [List.length_append, hu_len] at this
      omega
    have hdrop_u1 : w.drop u₁.length = u₂ ++ v := by
      rw [hw_eq, hu_split, List.append_assoc, List.drop_left]
    -- `w = u₁ ++ (u₂ ++ v)` is Lyndon so `u ++ v < u₂ ++ v`.
    have hw_lt : lexLt (u ++ v) (u₂ ++ v) := by
      rw [← hw_eq]
      exact hw.2 u₁ (u₂ ++ v) hu₁ (fun h0 => hu₂ (List.append_eq_nil_iff.mp h0).1)
        (by rw [hw_eq, hu_split, List.append_assoc])
    -- Also `v ≤ u₂ ++ v` by minimality of `k`!
    have hv_le : lexLe v (u₂ ++ v) := by
      rw [← hdrop_u1]
      exact hkmin u₁.length hu₁_pos (by omega)
    rcases lexLt_trichotomy u u₂ with hlt | heq | hgt
    · exact hlt
    · have := congrArg List.length heq
      have h2 := congrArg List.length hu_split
      rw [List.length_append] at h2
      omega
    · -- `u₂ < u`. If `u₂` is not a prefix of `u`, then `u₂ ++ v < u ++ v`, contradicting `hw_lt`.
      by_cases hpre : u₂ <+: u
      · rcases hpre with ⟨r, hr⟩
        -- `u = u₂ ++ r` with `r ≠ []`, and `u₂ ++ r ++ v < u₂ ++ v`, so `r ++ v < v`.
        have hr_ne : r ≠ [] := by
          intro h0
          subst h0
          rw [List.append_nil] at hr
          have := congrArg List.length hr
          have h2 := congrArg List.length hu_split
          rw [List.length_append] at h2
          omega
        have hr_lt : lexLt (r ++ v) v := by
          rw [← hr, List.append_assoc] at hw_lt
          exact (lexLt_append_left_iff u₂ (r ++ v) v).mp hw_lt
        -- But `r ++ v = w.drop (u₂.length)`? No, `w = u₁ ++ u₂ ++ v = u₂ ++ r ++ v`,
        -- so `r ++ v = w.drop (u₂.length)`!
        have hdrop_u2 : w.drop u₂.length = r ++ v := by
          rw [hw_eq, ← hr, List.append_assoc, List.drop_left]
        have hu2_lt_k : u₂.length < k := by
          have := congrArg List.length hu_split
          rw [List.length_append, hu_len] at this
          omega
        have hmin_r : lexLe v (r ++ v) := by
          rw [← hdrop_u2]
          exact hkmin u₂.length hu₂_pos (by omega)
        exact absurd hr_lt ((not_lexLt_iff_lexLe v (r ++ v)).mpr hmin_r)
      · have hcontra : lexLt (u₂ ++ v) (u ++ v) := lexLt_append_of_not_prefix hgt hpre v v
        exact absurd hcontra (lexLt_asymm hw_lt)
  -- Finally, `lexLt u v` follows from `lexLt (u ++ v) v` and `lexLt u (u ++ v)`.
  have huv_lt : lexLt u v := lexLt_trans (lexLt_append_nonempty u hv_ne)
    (by rw [← hw_eq]; exact hw.2 u v hu_ne hv_ne hw_eq)
  exact ⟨u, v, hw_eq, hu_lyn, hv_lyn, huv_lt⟩

/-! ## Section 4: Weakly Decreasing Lyndon Factorizations and Uniqueness -/

/-- A list of words `fs : List (List α)` is weakly decreasing under `lexLe` iff every adjacent
pair `(f₁, f₂)` satisfies `lexLe f₂ f₁` (i.e., `f₁ ≥_{lex} f₂`). -/
def IsWeaklyDecreasing {α : Type*} [LinearOrder α] : List (List α) → Prop
  | [] => True
  | [_] => True
  | f₁ :: f₂ :: rest => lexLe f₂ f₁ ∧ IsWeaklyDecreasing (f₂ :: rest)

/-- Every element in the tail of a weakly decreasing list is `≤_{lex}` the head. -/
theorem isWeaklyDecreasing_head_ge {α : Type*} [LinearOrder α] :
    ∀ {f : List α} {fs : List (List α)},
      IsWeaklyDecreasing (f :: fs) → ∀ g ∈ fs, lexLe g f
  | _, [], _, _, hg => by cases hg
  | f, g₁ :: rest, ⟨hle, hrest⟩, g, hg => by
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact hle
      · exact lexLe_trans (isWeaklyDecreasing_head_ge hrest g hmem) hle

/-- Every nonempty word in a Lyndon factorization has a `lexLe`-bound on suffixes of its
concatenation: if `fs` is a weakly decreasing list of Lyndon words with `fs ≠ []` and
`f = fs.head`, then every nonempty proper suffix of `fs.flatten` is strictly greater than the
last factor, and in particular `fs.flatten` cannot be a Lyndon word when `fs.length ≥ 2`. -/
def IsLyndonFactorization {α : Type*} [LinearOrder α] (w : List α) (fs : List (List α)) : Prop :=
  fs.flatten = w ∧ (∀ f ∈ fs, IsLyndon f) ∧ IsWeaklyDecreasing fs

/-- Key structural lemma for Chen–Fox–Lyndon uniqueness: if `fs = f :: rest` is a weakly
decreasing list of Lyndon words, then `f` is the UNIQUE longest Lyndon prefix of `fs.flatten`. -/
theorem head_longest_lyndon_prefix {α : Type*} [LinearOrder α]
    {f : List α} {rest : List (List α)}
    (hlyn : ∀ g ∈ f :: rest, IsLyndon g)
    (hdec : IsWeaklyDecreasing (f :: rest))
    {u : List α} (hu : IsLyndon u) (hpre : u <+: (f :: rest).flatten) :
    u.length ≤ f.length := by
  by_contra hgt
  push Not at hgt
  -- Since `f.length < u.length`, `u` strictly extends `f` into `rest.flatten`.
  -- Inductively split `rest` to find the factor `g` where `u` terminates (as a nonempty prefix
  -- `g₁` of `g`), giving a nonempty proper suffix `g₁` of `u` with `g₁ ≤ g ≤ f < u`.
  have hprefix_suffix : ∀ (bs : List (List α)) (r : List α),
      (∀ g ∈ bs, IsLyndon g ∧ lexLe g f) →
      r ≠ [] → r <+: bs.flatten →
      ∃ s : List α, s ≠ [] ∧ s <:+ r ∧ lexLe s f := by
    intro bs
    induction bs with
    | nil =>
        intro r _ hrne hpre'
        rcases hpre' with ⟨t, ht⟩
        simp only [List.flatten_nil] at ht
        exact absurd (List.append_eq_nil_iff.mp ht).1 hrne
    | cons b bs' ih =>
        intro r hbs hrne hpre'
        have hb : IsLyndon b := (hbs b (List.mem_cons_self ..)).1
        have hbf : lexLe b f := (hbs b (List.mem_cons_self ..)).2
        by_cases hle : r.length ≤ b.length
        · -- `r` is a nonempty prefix of `b`: hence `r ≤ b ≤ f`.
          have hr_pre_b : r <+: b := by
            rcases hpre' with ⟨t, ht⟩
            have h1 := congrArg (List.take r.length) ht
            rw [List.take_left, List.flatten_cons, List.take_append_of_le_length hle] at h1
            exact ⟨b.drop r.length, by
              have h2 := List.take_append_drop r.length b
              rwa [← h1] at h2⟩
          have hr_le_b : lexLe r b := by
            rcases hr_pre_b with ⟨t, rfl⟩
            by_cases ht0 : t = []
            · subst ht0; exact Or.inl (by simp)
            · exact Or.inr (lexLt_append_nonempty r ht0)
          exact ⟨r, hrne, List.suffix_refl r, lexLe_trans hr_le_b hbf⟩
        · -- `b.length < r.length`, so `r = b ++ r'` with `r' ≠ []` and `r' <+: bs'.flatten`.
          rcases hpre' with ⟨t, ht⟩
          rw [List.flatten_cons] at ht
          have hb_pre_r : r.take b.length = b := by
            have h1 := congrArg (List.take b.length) ht
            rw [List.take_append_of_le_length (by omega), List.take_left] at h1
            exact h1
          set r' := r.drop b.length
          have hr_eq : r = b ++ r' := by
            simpa [hb_pre_r, r'] using (List.take_append_drop b.length r).symm
          have hr'_ne : r' ≠ [] := by
            intro h0
            have hl := congrArg List.length h0
            rw [List.length_drop, List.length_nil] at hl
            omega
          have hr'_pre : r' <+: bs'.flatten := by
            refine ⟨t, ?_⟩
            rw [hr_eq, List.append_assoc] at ht
            exact List.append_cancel_left ht
          obtain ⟨s, hsne, hssuf, hsf⟩ :=
            ih r' (fun g hg => hbs g (List.mem_cons_of_mem b hg)) hr'_ne hr'_pre
          exact ⟨s, hsne, hssuf.trans ⟨b, hr_eq.symm⟩, hsf⟩
  -- Write `u = f ++ r` with `r ≠ []` and `r <+: rest.flatten`.
  rcases hpre with ⟨t, ht⟩
  rw [List.flatten_cons] at ht
  have hf_pre_u : u.take f.length = f := by
    have h1 := congrArg (List.take f.length) ht
    rw [List.take_append_of_le_length (by omega), List.take_left] at h1
    exact h1
  set r := u.drop f.length
  have hu_eq : u = f ++ r := by
    simpa [hf_pre_u, r] using (List.take_append_drop f.length u).symm
  have hr_ne : r ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [List.length_drop, List.length_nil] at hl
    omega
  have hr_pre : r <+: rest.flatten := by
    refine ⟨t, ?_⟩
    rw [hu_eq, List.append_assoc] at ht
    exact List.append_cancel_left ht
  obtain ⟨s, hsne, hssuf, hsf⟩ :=
    hprefix_suffix rest r
      (fun g hg => ⟨hlyn g (List.mem_cons_of_mem f hg), isWeaklyDecreasing_head_ge hdec g hg⟩)
      hr_ne hr_pre
  -- Now `s` is a nonempty proper suffix of `u = f ++ r`.
  rcases hssuf with ⟨r₀, hr₀⟩
  have hu_split : u = (f ++ r₀) ++ s := by
    rw [hu_eq, ← hr₀, List.append_assoc]
  have hfr0_ne : f ++ r₀ ≠ [] := by
    intro h0
    exact (hlyn f (List.mem_cons_self ..)).1 (List.append_eq_nil_iff.mp h0).1
  have hu_lt_s : lexLt u s := hu.2 (f ++ r₀) s hfr0_ne hsne hu_split
  have hf_lt_u : lexLt f u := by
    rw [hu_eq]
    exact lexLt_append_nonempty f hr_ne
  have hf_lt_s : lexLt f s := lexLt_trans hf_lt_u hu_lt_s
  exact absurd hf_lt_s ((not_lexLt_iff_lexLe s f).mpr hsf)

/-- **Uniqueness of Chen–Fox–Lyndon Factorization (`lyndonFactorization_unique`):**
Any two weakly decreasing Lyndon factorizations of the same word `w` are identical. -/
theorem lyndonFactorization_unique {α : Type*} [LinearOrder α] {w : List α}
    {fs₁ fs₂ : List (List α)}
    (h1 : IsLyndonFactorization w fs₁) (h2 : IsLyndonFactorization w fs₂) :
    fs₁ = fs₂ := by
  induction fs₁ generalizing w fs₂ with
  | nil =>
      rcases h1 with ⟨hw1, _, _⟩
      simp only [List.flatten_nil] at hw1
      subst hw1
      cases fs₂ with
      | nil => rfl
      | cons g gs =>
          rcases h2 with ⟨hw2, hlyn2, _⟩
          have hgne := (hlyn2 g (List.mem_cons_self ..)).1
          rw [List.flatten_cons] at hw2
          exact absurd (List.append_eq_nil_iff.mp hw2).1 hgne
  | cons f₁ rest₁ ih =>
      cases fs₂ with
      | nil =>
          rcases h2 with ⟨hw2, _, _⟩
          simp only [List.flatten_nil] at hw2
          subst hw2
          rcases h1 with ⟨hw1, hlyn1, _⟩
          have hfne := (hlyn1 f₁ (List.mem_cons_self ..)).1
          rw [List.flatten_cons] at hw1
          exact absurd (List.append_eq_nil_iff.mp hw1).1 hfne
      | cons f₂ rest₂ =>
          rcases h1 with ⟨hw1, hlyn1, hdec1⟩
          rcases h2 with ⟨hw2, hlyn2, hdec2⟩
          have hf1_pre : f₁ <+: (f₂ :: rest₂).flatten := by
            rw [hw2, ← hw1, List.flatten_cons]
            exact List.prefix_append f₁ rest₁.flatten
          have hf2_pre : f₂ <+: (f₁ :: rest₁).flatten := by
            rw [hw1, ← hw2, List.flatten_cons]
            exact List.prefix_append f₂ rest₂.flatten
          have hle1 : f₁.length ≤ f₂.length :=
            head_longest_lyndon_prefix hlyn2 hdec2 (hlyn1 f₁ (List.mem_cons_self ..)) hf1_pre
          have hle2 : f₂.length ≤ f₁.length :=
            head_longest_lyndon_prefix hlyn1 hdec1 (hlyn2 f₂ (List.mem_cons_self ..)) hf2_pre
          have hlen_eq : f₁.length = f₂.length := Nat.le_antisymm hle1 hle2
          have hf_eq : f₁ = f₂ := by
            have hcat := hw1.trans hw2.symm
            rw [List.flatten_cons, List.flatten_cons] at hcat
            have h1 := congrArg (List.take f₁.length) hcat
            rw [List.take_left, hlen_eq, List.take_left] at h1
            exact h1
          subst hf_eq
          have hrest_flat : rest₁.flatten = rest₂.flatten := by
            have hcat := hw1.trans hw2.symm
            rw [List.flatten_cons, List.flatten_cons] at hcat
            exact List.append_cancel_left hcat
          have hdec1' : IsWeaklyDecreasing rest₁ := by
            cases rest₁ with
            | nil => trivial
            | cons _ _ => exact hdec1.2
          have hdec2' : IsWeaklyDecreasing rest₂ := by
            cases rest₂ with
            | nil => trivial
            | cons _ _ => exact hdec2.2
          have hrest_eq := ih (w := rest₁.flatten)
            ⟨rfl, fun g hg => hlyn1 g (List.mem_cons_of_mem f₁ hg), hdec1'⟩
            ⟨hrest_flat.symm, fun g hg => hlyn2 g (List.mem_cons_of_mem f₁ hg), hdec2'⟩
          rw [hrest_eq]

/-! ## Section 5: Duval's Linear-Time `O(n)` Algorithm and `≤ 2n` Comparison Bound -/

/-- A word `u` is a **pre-Lyndon** (simple/sesquipower) word of period `p` iff `0 < p ≤ u.length`,
`u.take p` is a Lyndon word, and `u` has period `p` (so `u = (u.take p)^q ++ prefix(u.take p)`). -/
def IsPreLyndon {α : Type*} [LinearOrder α] (u : List α) (p : ℕ) : Prop :=
  0 < p ∧ p ≤ u.length ∧ IsLyndon (u.take p) ∧ HasPeriod u p

/-- Every single-letter word `[a]` is pre-Lyndon with period `1`. -/
theorem isPreLyndon_singleton {α : Type*} [LinearOrder α] (a : α) : IsPreLyndon [a] 1 :=
  ⟨Nat.one_pos, Nat.le_refl 1, isLyndon_singleton a, hasPeriod_length (List.cons_ne_nil _ _)⟩

/-- Extending a pre-Lyndon word `u` (period `p`) by a matching symbol `a = u[u.length - p]`
preserves `IsPreLyndon (u ++ [a]) p`. -/
theorem isPreLyndon_extend_eq {α : Type*} [LinearOrder α] {u : List α} {p : ℕ}
    (hpre : IsPreLyndon u p) {a : α}
    (ha : u[u.length - p]? = some a) :
    IsPreLyndon (u ++ [a]) p := by
  rcases hpre with ⟨hp, hpu, hlyn, hper⟩
  refine ⟨hp, by simp; omega, ?_, ?_⟩
  · rw [List.take_append_of_le_length hpu]
    exact hlyn
  · rw [hasPeriod_iff_getElem?]
    refine ⟨hp, fun i hi => ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + p < u.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hlt]
      exact hasPeriod_getElem? hper hlt
    · have hi_eq : i + p = u.length := by omega
      have hi_sub : i = u.length - p := by omega
      rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
        hi_eq, Nat.sub_self, List.getElem?_cons_zero, hi_sub]
      exact ha

/-- Core Lyndon extension lemma of Duval (1983): if `u` is pre-Lyndon with period `p` and
`u[u.length - p] < a`, then `u ++ [a]` is itself a Lyndon word (hence pre-Lyndon with period
`(u ++ [a]).length`). -/
theorem isLyndon_extend_gt {α : Type*} [LinearOrder α] {u : List α} {p : ℕ}
    (hpre : IsPreLyndon u p) {a : α} {b : α}
    (hb : u[u.length - p]? = some b) (hba : b < a) :
    IsLyndon (u ++ [a]) := by
  rcases hpre with ⟨hp, hpu, hlyn, hper⟩
  set w := u ++ [a]
  have hwlen : w.length = u.length + 1 := by simp [w]
  rw [isLyndon_iff_drop]
  refine ⟨by simp [w], fun k hk hklt => ?_⟩
  rw [hwlen] at hklt
  -- Consider the remainder `r = k % p`.
  set r := k % p
  have hrlt : r < p := Nat.mod_lt k hp
  by_cases hr0 : r = 0
  · -- Case 1: `p ∣ k`, so `k ≤ u.length`. Compare `w` and `w.drop k` at index `u.length - k`:
    -- on all indices `j < u.length - k`, `w[j] = u[j] = u[j + k] = (w.drop k)[j]`,
    -- while at `j = u.length - k`, `w[j] = u[u.length - k] = u[u.length - p] = b < a = (w.drop k)[j]`.
    have hkdvd : p ∣ k := Nat.dvd_of_mod_eq_zero hr0
    rcases hkdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, Nat.mul_zero] at hq
      omega
    have hk_le_u : k ≤ u.length := by
      -- Since `k < u.length + 1`, `k ≤ u.length`.
      omega
    set m := u.length - k
    have hpre_eq : w.take m = (w.drop k).take m := by
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_take, List.getElem?_take]
      by_cases hj : j < m
      · simp only [hj, ↓reduceIte]
        rw [List.getElem?_drop]
        rw [show w = u ++ [a] from rfl,
          List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega)]
        rw [hq, Nat.mul_comm p q, Nat.add_comm (q * p) j]
        exact hasPeriod_add_mul hper q j (by rw [Nat.mul_comm q p, ← hq]; omega)
      · simp only [hj, ↓reduceIte]
    have hwm : w[m]? = some b := by
      rw [show w = u ++ [a] from rfl, List.getElem?_append_left (by omega)]
      have hm_eq : m + (q - 1) * p = u.length - p := by
        have hmul : (q - 1) * p = k - p := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hq]
        have hp_le_k : p ≤ k := by
          have : p * 1 ≤ p * q := Nat.mul_le_mul_left p hq_pos
          omega
        omega
      have hshift := hasPeriod_add_mul hper (q - 1) m (by rw [hm_eq]; omega)
      rw [hm_eq, hb] at hshift
      exact hshift
    have hdm : (w.drop k)[m]? = some a := by
      rw [List.getElem?_drop]
      have hkm : k + m = u.length := by omega
      rw [hkm, show w = u ++ [a] from rfl, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
    rw [lexLt_iff_prefix_or_mismatch]
    refine Or.inr ⟨w.take m, w.drop (m + 1), (w.drop k).drop (m + 1), b, a, hba, ?_, ?_⟩
    · have h1 := List.take_append_drop m w
      have h2 : w.drop m = b :: w.drop (m + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [hwlen]; omega)]
        congr 1
        rw [List.getElem?_eq_getElem (by rw [hwlen]; omega)] at hwm
        exact Option.some.inj hwm
      rw [← h2, h1]
    · rw [hpre_eq]
      have h1 := List.take_append_drop m (w.drop k)
      have h2 : (w.drop k).drop m = a :: (w.drop k).drop (m + 1) := by
        have hlen_d : m < (w.drop k).length := by rw [List.length_drop, hwlen]; omega
        rw [List.drop_eq_getElem_cons hlen_d]
        congr 1
        rw [List.getElem?_eq_getElem hlen_d] at hdm
        exact Option.some.inj hdm
      rw [← h2, h1]
  · -- Case 2: `0 < r < p`. Because `s = u.take p` is Lyndon, `s < s.drop r`.
    -- We compare `w` and `w.drop k` on the first `p - r` positions using `s < s.drop r`.
    set s := u.take p
    have hslen : s.length = p := by rw [List.length_take]; omega
    have hlt_s : lexLt s (s.drop r) :=
      ((isLyndon_iff_drop s).mp hlyn).2 r (by omega) (by omega)
    -- `s` cannot be a prefix of `s.drop r` because `(s.drop r).length = p - r < p = s.length`.
    -- Hence `s` and `s.drop r` have a first mismatch `c < d` at some index `j < p - r`.
    rw [lexLt_iff_prefix_or_mismatch] at hlt_s
    rcases hlt_s with ⟨t, _, ht⟩ | ⟨pref, s₁, s₂, c, d, hcd, hs_eq, hsr_eq⟩
    · have hl := congrArg List.length ht
      rw [List.length_drop, List.length_append, hslen] at hl
      omega
    · have hj_lt : pref.length < p - r := by
        have hl := congrArg List.length hsr_eq
        rw [List.length_drop, hslen, List.length_append, List.length_cons] at hl
        omega
      set j := pref.length
      -- Check whether `k + j < u.length` or `k + j = u.length`.
      by_cases hkj : k + j < u.length
      · -- Both `w[0..j-1]` and `(w.drop k)[0..j-1]` agree with `pref`, and at `j` we get `c < d`.
        have hpref_w : w.take j = pref := by
          apply List.ext_getElem?
          intro t
          rw [List.getElem?_take]
          by_cases ht : t < j
          · simp only [ht, ↓reduceIte]
            rw [show w = u ++ [a] from rfl, List.getElem?_append_left (by omega)]
            have hst : s[t]? = pref[t]? := by
              rw [hs_eq, List.getElem?_append_left ht]
            rw [← hst, show s = u.take p from rfl, List.getElem?_take]
            simp only [show t < p by omega, ↓reduceIte]
          · simp only [ht, ↓reduceIte]
            symm; exact List.getElem?_eq_none (by omega)
        have hpref_dk : (w.drop k).take j = pref := by
          apply List.ext_getElem?
          intro t
          rw [List.getElem?_take]
          by_cases ht : t < j
          · simp only [ht, ↓reduceIte]
            rw [List.getElem?_drop, show w = u ++ [a] from rfl,
              List.getElem?_append_left (by omega)]
            have hmod := hasPeriod_mod hper (i := k + t) (by omega)
            have hkt_mod : (k + t) % p = r + t := by
              rw [Nat.add_mod, ← show k % p = r from rfl,
                Nat.mod_eq_of_lt (by omega : t < p), Nat.mod_eq_of_lt (by omega)]
            rw [hmod, hkt_mod]
            have hst : (s.drop r)[t]? = pref[t]? := by
              rw [hsr_eq, List.getElem?_append_left ht]
            rw [← hst, List.getElem?_drop, show s = u.take p from rfl, List.getElem?_take]
            simp only [show r + t < p by omega, ↓reduceIte]
          · simp only [ht, ↓reduceIte]
            symm; exact List.getElem?_eq_none (by omega)
        have hwj : w[j]? = some c := by
          rw [show w = u ++ [a] from rfl, List.getElem?_append_left (by omega)]
          have hsc : s[j]? = some c := by
            rw [hs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero]
          rw [← hsc, show s = u.take p from rfl, List.getElem?_take]
          simp only [show j < p by omega, ↓reduceIte]
        have hdkj : (w.drop k)[j]? = some d := by
          rw [List.getElem?_drop, show w = u ++ [a] from rfl, List.getElem?_append_left hkj]
          have hmod := hasPeriod_mod hper hkj
          have hkj_mod : (k + j) % p = r + j := by
            rw [Nat.add_mod, ← show k % p = r from rfl,
              Nat.mod_eq_of_lt (by omega : j < p), Nat.mod_eq_of_lt (by omega)]
          rw [hmod, hkj_mod]
          have hsd : (s.drop r)[j]? = some d := by
            rw [hsr_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero]
          rw [← hsd, List.getElem?_drop, show s = u.take p from rfl, List.getElem?_take]
          simp only [show r + j < p by omega, ↓reduceIte]
        rw [lexLt_iff_prefix_or_mismatch]
        refine Or.inr ⟨pref, w.drop (j + 1), (w.drop k).drop (j + 1), c, d, hcd, ?_, ?_⟩
        · have h1 := List.take_append_drop j w
          have h2 : w.drop j = c :: w.drop (j + 1) := by
            rw [List.drop_eq_getElem_cons (by rw [hwlen]; omega)]
            congr 1
            rw [List.getElem?_eq_getElem (by rw [hwlen]; omega)] at hwj
            exact Option.some.inj hwj
          rw [hpref_w] at h1
          rw [← h2, h1]
        · have h1 := List.take_append_drop j (w.drop k)
          have hlen_d : j < (w.drop k).length := by rw [List.length_drop, hwlen]; omega
          have h2 : (w.drop k).drop j = d :: (w.drop k).drop (j + 1) := by
            rw [List.drop_eq_getElem_cons hlen_d]
            congr 1
            rw [List.getElem?_eq_getElem hlen_d] at hdkj
            exact Option.some.inj hdkj
          rw [hpref_dk] at h1
          rw [← h2, h1]
      · -- Otherwise `u.length ≤ k + j`, so the end of `u` is reached at `m = u.length - k ≤ j`!
        -- For every `t < m`, `w[t] = (w.drop k)[t]`. At `t = m`:
        --   `(w.drop k)[m] = a > b = u[u.length - p]`.
        -- Meanwhile `w[m] = u[m] = s[m]`, and `(u.length - p) % p = u.length % p = (k + m) % p = r + m`,
        -- so `b = u[u.length - p] = s[r + m]`!
        -- Since `m ≤ j`, either `m < j` (so `s[m] = pref[m] = s[r + m] = b < a`)
        -- or `m = j` (so `s[m] = c < d = s[r + m] = b < a`). Either way, `w[m] < a`!
        set m := u.length - k
        have hm_le_j : m ≤ j := by omega
        have hpref_eq : w.take m = (w.drop k).take m := by
          apply List.ext_getElem?
          intro t
          rw [List.getElem?_take, List.getElem?_take]
          by_cases ht : t < m
          · simp only [ht, ↓reduceIte]
            rw [List.getElem?_drop, show w = u ++ [a] from rfl,
              List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
            have hmod := hasPeriod_mod hper (i := k + t) (by omega)
            have hkt_mod : (k + t) % p = r + t := by
              rw [Nat.add_mod, ← show k % p = r from rfl,
                Nat.mod_eq_of_lt (by omega : t < p), Nat.mod_eq_of_lt (by omega)]
            rw [hmod, hkt_mod]
            have hs1 : s[t]? = pref[t]? := by
              rw [hs_eq, List.getElem?_append_left (by omega)]
            have hs2 : (s.drop r)[t]? = pref[t]? := by
              rw [hsr_eq, List.getElem?_append_left (by omega)]
            have hseq : s[t]? = (s.drop r)[t]? := hs1.trans hs2.symm
            rw [List.getElem?_drop, show s = u.take p from rfl, List.getElem?_take,
              List.getElem?_take] at hseq
            simp only [show t < p by omega, show r + t < p by omega, ↓reduceIte] at hseq
            exact hseq
          · simp only [ht, ↓reduceIte]
        have hb_eq_srm : u[r + m]? = some b := by
          have hmod_b := hasPeriod_mod hper (i := u.length - p) (by omega)
          have hsub_mod : (u.length - p) % p = r + m := by
            have h1 : (u.length - p) + p = k + m := by omega
            have h2 : (u.length - p) % p = ((u.length - p) + p) % p := (Nat.add_mod_right _ _).symm
            rw [h2, h1, Nat.add_mod, ← show k % p = r from rfl,
              Nat.mod_eq_of_lt (by omega : m < p), Nat.mod_eq_of_lt (by omega)]
          rw [hsub_mod] at hmod_b
          exact hmod_b.symm.trans hb
        have hwm_lt : ∃ c', w[m]? = some c' ∧ c' < a := by
          by_cases hmlt : m < j
          · refine ⟨b, ?_, hba⟩
            rw [show w = u ++ [a] from rfl, List.getElem?_append_left (by omega)]
            have hs1 : s[m]? = pref[m]? := by rw [hs_eq, List.getElem?_append_left hmlt]
            have hs2 : (s.drop r)[m]? = pref[m]? := by rw [hsr_eq, List.getElem?_append_left hmlt]
            have hseq : s[m]? = (s.drop r)[m]? := hs1.trans hs2.symm
            rw [List.getElem?_drop, show s = u.take p from rfl, List.getElem?_take,
              List.getElem?_take] at hseq
            simp only [show m < p by omega, show r + m < p by omega, ↓reduceIte] at hseq
            exact hseq.trans hb_eq_srm
          · have hmeq : m = j := by omega
            refine ⟨c, ?_, ?_⟩
            · rw [show w = u ++ [a] from rfl, List.getElem?_append_left (by omega)]
              have hsc : s[m]? = some c := by
                rw [hmeq, hs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero]
              rw [show s = u.take p from rfl, List.getElem?_take] at hsc
              simp only [show m < p by omega, ↓reduceIte] at hsc
              exact hsc
            · have hsd : (s.drop r)[m]? = some d := by
                rw [hmeq, hsr_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero]
              rw [List.getElem?_drop, show s = u.take p from rfl, List.getElem?_take] at hsd
              simp only [show r + m < p by omega, ↓reduceIte] at hsd
              have hdb : d = b := Option.some.inj (hsd.symm.trans hb_eq_srm)
              rw [← hdb] at hba
              exact lt_trans hcd hba
        rcases hwm_lt with ⟨c', hwm, hc'a⟩
        have hdm : (w.drop k)[m]? = some a := by
          rw [List.getElem?_drop]
          have hkm : k + m = u.length := by omega
          rw [hkm, show w = u ++ [a] from rfl, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero]
        rw [lexLt_iff_prefix_or_mismatch]
        refine Or.inr ⟨w.take m, w.drop (m + 1), (w.drop k).drop (m + 1), c', a, hc'a, ?_, ?_⟩
        · have h1 := List.take_append_drop m w
          have h2 : w.drop m = c' :: w.drop (m + 1) := by
            rw [List.drop_eq_getElem_cons (by rw [hwlen]; omega)]
            congr 1
            rw [List.getElem?_eq_getElem (by rw [hwlen]; omega)] at hwm
            exact Option.some.inj hwm
          rw [← h2, h1]
        · rw [hpref_eq]
          have h1 := List.take_append_drop m (w.drop k)
          have hlen_d : m < (w.drop k).length := by rw [List.length_drop, hwlen]; omega
          have h2 : (w.drop k).drop m = a :: (w.drop k).drop (m + 1) := by
            rw [List.drop_eq_getElem_cons hlen_d]
            congr 1
            rw [List.getElem?_eq_getElem hlen_d] at hdm
            exact Option.some.inj hdm
          rw [← h2, h1]

/-- Key termination lemma of Duval (1983): if `u` is pre-Lyndon with period `p`,
`u[u.length - p] = b`, and `a < b`, then `u.take p` is the first Lyndon factor of
`u ++ a :: rest`, and EVERY Lyndon prefix of `u ++ a :: rest` has length at most `p`.
Moreover, if `u` has at least one full copy of `s = u.take p`, we can emit `q = u.length / p`
copies of `s` at once, leaving the strictly shorter remainder `u.drop (q * p) ++ a :: rest`,
whose first Lyndon factor is strictly smaller than `s`! -/
theorem duval_drop_lt_period {α : Type*} [LinearOrder α] {u rest : List α} {p : ℕ}
    (hpre : IsPreLyndon u p) {a b : α}
    (hb : u[u.length - p]? = some b) (hab : a < b) :
    ∀ (g : List α), g ≠ [] → g <+: u.drop (u.length / p * p) ++ a :: rest →
      lexLt g (u.take p) := by
  rcases hpre with ⟨hp, hpu, hlyn, hper⟩
  set s := u.take p
  set q := u.length / p
  set r := u.length % p
  have hqp : q * p + r = u.length := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod u.length p
  have hrlt : r < p := Nat.mod_lt u.length hp
  have hrem_len : (u.drop (q * p)).length = r := by
    rw [List.length_drop]; omega
  -- `u.drop (q * p) = s.take r`!
  have hrem_eq : u.drop (q * p) = s.take r := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, List.getElem?_take]
    by_cases hi : i < r
    · simp only [hi, ↓reduceIte]
      have hmod := hasPeriod_mod hper (i := q * p + i) (by omega)
      have hqpi : (q * p + i) % p = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hqpi, show s = u.take p from rfl, List.getElem?_take]
      simp only [show i < p by omega, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      exact List.getElem?_eq_none (by omega)
  -- And `s[r]? = some b` because `(u.length - p) % p = r`!
  have hsr : s[r]? = some b := by
    have hmod := hasPeriod_mod hper (i := u.length - p) (by omega)
    have hsub : (u.length - p) % p = r := by
      have h1 : (u.length - p) + p = u.length := by omega
      have h2 : (u.length - p) % p = ((u.length - p) + p) % p := (Nat.add_mod_right _ _).symm
      rw [h2, h1]
    rw [hsub] at hmod
    rw [show s = u.take p from rfl, List.getElem?_take]
    simp only [hrlt, ↓reduceIte]
    exact hmod.symm.trans hb
  intro g hgne hgpre
  rw [hrem_eq] at hgpre
  by_cases hglt : g.length ≤ r
  · -- `g` is a proper prefix of `s.take r`, hence a proper prefix of `s`, so `g < s`.
    have hg_pre_s : g <+: s := by
      rcases hgpre with ⟨t, ht⟩
      have hsr_len : (s.take r).length = r := by rw [List.length_take, List.length_take]; omega
      have h1 := congrArg (List.take g.length) ht
      rw [List.take_left, List.take_append_of_le_length (by rw [hsr_len]; exact hglt),
        List.take_take, Nat.min_eq_left hglt] at h1
      exact ⟨s.drop g.length, by
        have h2 := List.take_append_drop g.length s
        rwa [← h1] at h2⟩
    rcases hg_pre_s with ⟨t', ht'⟩
    have ht'_ne : t' ≠ [] := by
      intro h0
      subst h0
      rw [List.append_nil] at ht'
      have hl := congrArg List.length ht'
      rw [List.length_take] at hl
      omega
    rw [← ht']
    exact lexLt_append_nonempty g ht'_ne
  · -- `r < g.length`: `g` starts with `s.take r ++ [a]`, while `s` starts with `s.take r ++ [b]`.
    rcases hgpre with ⟨t, ht⟩
    have htake_g : g.take r = s.take r := by
      have hsr_len : (s.take r).length = r := by rw [List.length_take, List.length_take]; omega
      have h1 := congrArg (List.take r) ht
      rw [List.take_append_of_le_length (by omega)] at h1
      have h2 : (s.take r ++ a :: rest).take r = s.take r := by
        simp [hsr_len]
      rw [h2] at h1
      exact h1
    have hgr : g[r]? = some a := by
      have h1 := congrArg (fun l => l[r]?) ht
      have hsr_len : (s.take r).length = r := by rw [List.length_take, List.length_take]; omega
      rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
        hsr_len, Nat.sub_self, List.getElem?_cons_zero] at h1
      exact h1
    rw [lexLt_iff_prefix_or_mismatch]
    refine Or.inr ⟨s.take r, g.drop (r + 1), s.drop (r + 1), a, b, hab, ?_, ?_⟩
    · have h1 := List.take_append_drop r g
      have h2 : g.drop r = a :: g.drop (r + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 1
        rw [List.getElem?_eq_getElem (by omega)] at hgr
        exact Option.some.inj hgr
      rw [htake_g] at h1
      rw [← h2, h1]
    · have h1 := List.take_append_drop r s
      have hslen : s.length = p := by rw [List.length_take]; omega
      have h2 : s.drop r = b :: s.drop (r + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 1
        rw [List.getElem?_eq_getElem (by omega)] at hsr
        exact Option.some.inj hsr
      rw [← h2, h1]

/-- Inner scanning loop of Duval's algorithm on `w` starting at index `k`, tracking exact
character-comparison cost. -/
def duvalStep {α : Type*} [LinearOrder α] (w : List α) (k : ℕ) :
    ℕ → ℕ → ℕ → ℕ × List (List α) × ℕ
  | i, j, cost =>
      if _ : j < w.length then
        match w[i]?, w[j]? with
        | some c, some d =>
            if c < d then
              duvalStep w k k (j + 1) (cost + 1)
            else if c = d then
              duvalStep w k (i + 1) (j + 1) (cost + 1)
            else
              let p := j - i
              let q := (j - k) / p
              let s := (w.drop k).take p
              (k + q * p, List.replicate q s, cost + 1)
        | _, _ => (w.length, [], cost)
      else
        let p := j - i
        let q := (j - k) / p
        let s := (w.drop k).take p
        (k + q * p, List.replicate q s, cost)
termination_by _ j _ => w.length - j
decreasing_by
  · omega
  · omega

/-- Outer loop of Duval's algorithm starting from position `k` with accumulated comparison count. -/
def duvalLoop {α : Type*} [LinearOrder α] (w : List α) (k cost : ℕ) : List (List α) × ℕ :=
  if _ : k < w.length then
    match duvalStep w k k (k + 1) cost with
    | (k', emitted, cost') =>
        if _ : k < k' then
          let tail := duvalLoop w k' cost'
          (emitted ++ tail.1, tail.2)
        else
          (emitted, cost')
  else
    ([], cost)
termination_by w.length - k
decreasing_by
  omega

/-- Computes the Chen–Fox–Lyndon factorization of `w` together with the exact number of symbol
comparisons performed by Duval's algorithm. -/
def duvalFactorWithCost {α : Type*} [LinearOrder α] (w : List α) : List (List α) × ℕ :=
  duvalLoop w 0 0

/-- Computes the canonical Chen–Fox–Lyndon factorization of `w` via Duval's linear-time algorithm. -/
def duvalFactor {α : Type*} [LinearOrder α] (w : List α) : List (List α) :=
  (duvalFactorWithCost w).1

private theorem replicate_flatten_take {α : Type*} (s : List α) (q : ℕ) :
    (List.replicate q s).flatten = wordPow s q := by
  induction q with
  | zero => rfl
  | succ q' ih =>
      rw [List.replicate_succ, List.flatten_cons, wordPow, ih]

private theorem isWeaklyDecreasing_replicate {α : Type*} [LinearOrder α] (s : List α) :
    ∀ q : ℕ, IsWeaklyDecreasing (List.replicate q s)
  | 0 => trivial
  | 1 => trivial
  | q + 2 => ⟨Or.inl rfl, isWeaklyDecreasing_replicate s (q + 1)⟩

/-- Sharp invariant for `duvalStep`: emits a nonempty block of equal Lyndon factors strictly
greater than every nonempty prefix of `w.drop k'`, while amortizing comparisons as
`cost' + (j - k) ≤ cost + 2 * (k' - k)`. -/
private theorem duvalStep_invariant {α : Type*} [LinearOrder α] (w : List α) (k : ℕ) :
    ∀ (m i j cost : ℕ), w.length - j = m →
      k ≤ i → i < j → j ≤ w.length →
      IsPreLyndon ((w.drop k).take (j - k)) (j - i) →
      let res := duvalStep w k i j cost
      let k' := res.1
      let emitted := res.2.1
      let cost' := res.2.2
      k < k' ∧ k' ≤ w.length ∧
      emitted.flatten = (w.drop k).take (k' - k) ∧
      (∀ s ∈ emitted, IsLyndon s) ∧
      IsWeaklyDecreasing emitted ∧
      (k' < w.length → ∀ s ∈ emitted, ∀ g : List α, g ≠ [] → g <+: w.drop k' → lexLt g s) ∧
      cost' + (j - k) ≤ cost + 2 * (k' - k) := by
  intro m
  induction m with
  | zero =>
      intro i j cost hm hki hij hjle hpre
      have hj_eq : j = w.length := by omega
      have hnot : ¬ j < w.length := by omega
      dsimp only
      rw [duvalStep]
      simp only [hnot, ↓reduceDIte]
      set p := j - i
      set q := (j - k) / p
      set s := (w.drop k).take p
      have hp_pos : 0 < p := by omega
      have hp_le : p ≤ j - k := by omega
      have hq_ge1 : 1 ≤ q := Nat.div_pos hp_le hp_pos
      have hqp_le : q * p ≤ j - k := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (j - k) p
      have hqp_pos : 0 < q * p := Nat.mul_pos hq_ge1 hp_pos
      have hu_len : ((w.drop k).take (j - k)).length = j - k := by
        rw [List.length_take, List.length_drop]; omega
      have hs_eq : ((w.drop k).take (j - k)).take p = s := by
        rw [List.take_take, Nat.min_eq_left hp_le]
      have hs_lyn : IsLyndon s := by
        rw [← hs_eq]; exact hpre.2.2.1
      have hrem_lt : (j - k) % p < p := Nat.mod_lt (j - k) hp_pos
      have hdiv_mod : q * p + (j - k) % p = j - k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (j - k) p
      have hp_le_qp : p ≤ q * p := by
        have := Nat.mul_le_mul_right p hq_ge1
        simpa using this
      refine ⟨by omega, by omega, ?_, ?_, isWeaklyDecreasing_replicate s q, ?_, by omega⟩
      · -- `emitted.flatten = (w.drop k).take (k' - k)`
        rw [replicate_flatten_take]
        have hsub : k + q * p - k = q * p := Nat.add_sub_cancel_left k (q * p)
        rw [hsub]
        have hper_qp : HasPeriod ((w.drop k).take (q * p)) p := by
          have h1 := hasPeriod_take hpre.2.2.2 (q * p)
          rw [List.take_take, Nat.min_eq_left hqp_le] at h1
          exact h1
        have hlen_qp : ((w.drop k).take (q * p)).length = q * p := by
          rw [List.length_take, List.length_drop]; omega
        have hdvd_qp : p ∣ ((w.drop k).take (q * p)).length := by
          rw [hlen_qp]; exact ⟨q, Nat.mul_comm q p⟩
        have hpow := eq_wordPow_take_of_hasPeriod_of_dvd hper_qp hdvd_qp
        rw [hlen_qp, Nat.mul_div_cancel q hp_pos, List.take_take, Nat.min_eq_left hp_le_qp] at hpow
        exact hpow.symm
      · intro x hx
        have := List.eq_of_mem_replicate hx
        subst this
        exact hs_lyn
      · intro hk'lt x hx g hgne hgpre
        -- `k' = k + q * p < w.length = j`, so `(w.drop k')` is a nonempty suffix of `u = w.drop k`
        -- of length `r = (j - k) % p < p`! Wait: `w.drop k' = s.take r`!
        have hx_eq : x = s := List.eq_of_mem_replicate hx
        subst hx_eq
        have hdrop_eq : w.drop (k + q * p) = s.take (j - k - q * p) := by
          apply List.ext_getElem?
          intro t
          rw [List.getElem?_drop, List.getElem?_take]
          by_cases ht : t < j - k - q * p
          · simp only [ht, ↓reduceIte]
            have hidx_lt : q * p + t < ((w.drop k).take (j - k)).length := by rw [hu_len]; omega
            have hmod := hasPeriod_mod hpre.2.2.2 hidx_lt
            have hqpt : (q * p + t) % p = t := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hqpt] at hmod
            rw [List.getElem?_take, List.getElem?_take] at hmod
            simp only [show q * p + t < j - k by omega, show t < j - k by omega,
              ↓reduceIte] at hmod
            rw [List.getElem?_drop, List.getElem?_drop] at hmod
            rw [show s = (w.drop k).take p from rfl, List.getElem?_take]
            simp only [show t < p by omega, ↓reduceIte]
            rw [List.getElem?_drop, Nat.add_assoc]
            exact hmod
          · simp only [ht, ↓reduceIte]
            exact List.getElem?_eq_none (by omega)
        rw [hdrop_eq] at hgpre
        have hg_pre_s : g <+: s := hgpre.trans (List.take_prefix _ _)
        rcases hg_pre_s with ⟨t', ht'⟩
        have ht'_ne : t' ≠ [] := by
          intro h0
          subst h0
          rw [List.append_nil] at ht'
          have hglen : g.length ≤ j - k - q * p := by
            have := hgpre.length_le
            rw [List.length_take] at this
            omega
          have hslen : s.length = p := by rw [List.length_take, List.length_drop]; omega
          have := congrArg List.length ht'
          omega
        rw [← ht']
        exact lexLt_append_nonempty g ht'_ne
  | succ m' ih =>
      intro i j cost hm hki hij hjle hpre
      have hjlt : j < w.length := by omega
      have hilt : i < w.length := by omega
      set u := (w.drop k).take (j - k)
      have hulen : u.length = j - k := by rw [List.length_take, List.length_drop]; omega
      set c := w[i]'hilt
      set d := w[j]'hjlt
      have hwi : w[i]? = some c := List.getElem?_eq_getElem hilt
      have hwj : w[j]? = some d := List.getElem?_eq_getElem hjlt
      have hu_sub : u[u.length - (j - i)]? = some c := by
        rw [hulen, show j - k - (j - i) = i - k by omega, show u = (w.drop k).take (j - k) from rfl,
          List.getElem?_take]
        simp only [show i - k < j - k by omega, ↓reduceIte]
        rw [List.getElem?_drop, show k + (i - k) = i by omega]
        exact hwi
      have hu_ext : (w.drop k).take (j + 1 - k) = u ++ [d] := by
        apply List.ext_getElem?
        intro t
        rw [List.getElem?_take]
        by_cases ht : t < j - k
        · simp only [show t < j + 1 - k by omega, ↓reduceIte]
          rw [List.getElem?_append_left (by rw [hulen]; exact ht),
            show u = (w.drop k).take (j - k) from rfl, List.getElem?_take]
          simp only [ht, ↓reduceIte]
        · by_cases hteq : t = j - k
          · subst hteq
            simp only [show j - k < j + 1 - k by omega, ↓reduceIte]
            rw [List.getElem?_append_right (by rw [hulen]), hulen, Nat.sub_self,
              List.getElem?_cons_zero, List.getElem?_drop, show k + (j - k) = j by omega]
            exact hwj
          · simp only [show ¬ t < j + 1 - k by omega, ↓reduceIte]
            symm
            exact List.getElem?_eq_none (by rw [List.length_append, hulen, List.length_singleton]; omega)
      dsimp only
      rw [duvalStep]
      simp only [hjlt, ↓reduceDIte, hwi, hwj]
      by_cases hcd : c < d
      · simp only [hcd, ↓reduceIte]
        have hlyn_ext : IsLyndon (u ++ [d]) := isLyndon_extend_gt hpre hu_sub hcd
        have hpre_next : IsPreLyndon ((w.drop k).take (j + 1 - k)) (j + 1 - k) := by
          rw [hu_ext]
          have hlen_ext : (u ++ [d]).length = j + 1 - k := by
            rw [List.length_append, hulen, List.length_singleton]; omega
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [← hlen_ext, List.take_length]; exact hlyn_ext
          · rw [← hlen_ext]; exact hasPeriod_length (by simp)
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
          ih k (j + 1) (cost + 1) (by omega) (Nat.le_refl k) (by omega) (by omega) hpre_next
        exact ⟨h1, h2, h3, h4, h5, h6, by omega⟩
      · simp only [hcd, ↓reduceIte]
        by_cases hceq : c = d
        · simp only [hceq, ↓reduceIte]
          have hpre_next : IsPreLyndon ((w.drop k).take (j + 1 - k)) (j + 1 - (i + 1)) := by
            rw [hu_ext, show j + 1 - (i + 1) = j - i by omega]
            exact isPreLyndon_extend_eq hpre (by rw [← hceq]; exact hu_sub)
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
            ih (i + 1) (j + 1) (cost + 1) (by omega) (by omega) (by omega) (by omega) hpre_next
          exact ⟨h1, h2, h3, h4, h5, h6, by omega⟩
        · simp only [hceq, ↓reduceIte]
          have hdc : d < c := lt_of_le_of_ne (le_of_not_gt hcd) (Ne.symm hceq)
          set p := j - i
          set q := (j - k) / p
          set s := (w.drop k).take p
          have hp_pos : 0 < p := by omega
          have hp_le : p ≤ j - k := by omega
          have hq_ge1 : 1 ≤ q := Nat.div_pos hp_le hp_pos
          have hqp_le : q * p ≤ j - k := by
            rw [Nat.mul_comm]; exact Nat.mul_div_le (j - k) p
          have hqp_pos : 0 < q * p := Nat.mul_pos hq_ge1 hp_pos
          have hs_eq : u.take p = s := by
            rw [show u = (w.drop k).take (j - k) from rfl, List.take_take, Nat.min_eq_left hp_le]
          have hs_lyn : IsLyndon s := by
            rw [← hs_eq]; exact hpre.2.2.1
          have hrem_lt : (j - k) % p < p := Nat.mod_lt (j - k) hp_pos
          have hdiv_mod : q * p + (j - k) % p = j - k := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod (j - k) p
          have hp_le_qp : p ≤ q * p := by
            have := Nat.mul_le_mul_right p hq_ge1
            simpa using this
          refine ⟨by omega, by omega, ?_, ?_, isWeaklyDecreasing_replicate s q, ?_, by omega⟩
          · rw [replicate_flatten_take]
            have hsub : k + q * p - k = q * p := Nat.add_sub_cancel_left k (q * p)
            rw [hsub]
            have hper_qp : HasPeriod ((w.drop k).take (q * p)) p := by
              have h1 := hasPeriod_take hpre.2.2.2 (q * p)
              rw [List.take_take, Nat.min_eq_left hqp_le] at h1
              exact h1
            have hlen_qp : ((w.drop k).take (q * p)).length = q * p := by
              rw [List.length_take, List.length_drop]; omega
            have hdvd_qp : p ∣ ((w.drop k).take (q * p)).length := by
              rw [hlen_qp]; exact ⟨q, Nat.mul_comm q p⟩
            have hpow := eq_wordPow_take_of_hasPeriod_of_dvd hper_qp hdvd_qp
            rw [hlen_qp, Nat.mul_div_cancel q hp_pos, List.take_take, Nat.min_eq_left hp_le_qp] at hpow
            exact hpow.symm
          · intro x hx
            have := List.eq_of_mem_replicate hx
            subst this
            exact hs_lyn
          · intro _ x hx g hgne hgpre
            have hx_eq : x = s := List.eq_of_mem_replicate hx
            subst hx_eq
            -- `w.drop (k + q * p) = u.drop (u.length / p * p) ++ d :: w.drop (j + 1)`
            have hdrop_split : w.drop (k + q * p) =
                u.drop (u.length / p * p) ++ d :: w.drop (j + 1) := by
              rw [hulen]
              apply List.ext_getElem?
              intro t
              rw [List.getElem?_drop]
              by_cases ht : t < j - k - q * p
              · have ht_u : t < (u.drop (q * p)).length := by rw [List.length_drop, hulen]; omega
                rw [List.getElem?_append_left ht_u, List.getElem?_drop,
                  show u = (w.drop k).take (j - k) from rfl, List.getElem?_take]
                simp only [show q * p + t < j - k by omega, ↓reduceIte]
                rw [List.getElem?_drop, Nat.add_assoc]
              · have ht_u : (u.drop (q * p)).length ≤ t := by rw [List.length_drop, hulen]; omega
                rw [List.getElem?_append_right ht_u, List.length_drop, hulen]
                by_cases hteq : t = j - k - q * p
                · subst hteq
                  rw [Nat.sub_self, List.getElem?_cons_zero,
                    show k + q * p + (j - k - q * p) = j by omega]
                  exact hwj
                · have hsucc : t - (j - k - q * p) = (t - (j - k - q * p) - 1) + 1 := by omega
                  rw [hsucc, List.getElem?_cons_succ, List.getElem?_drop]
                  congr 1; omega
            rw [hdrop_split] at hgpre
            have hlt := duval_drop_lt_period hpre hu_sub hdc g hgne hgpre
            rwa [hs_eq] at hlt

/-- Full inductive specification of `duvalLoop w k cost`. -/
private theorem duvalLoop_spec {α : Type*} [LinearOrder α] (w : List α) :
    ∀ (m k cost : ℕ), w.length - k = m → k ≤ w.length →
      let res := duvalLoop w k cost
      IsLyndonFactorization (w.drop k) res.1 ∧
      res.2 ≤ cost + 2 * (w.length - k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro k cost hm hkle
      by_cases hk : k < w.length
      · have hpre0 : IsPreLyndon ((w.drop k).take (k + 1 - k)) (k + 1 - k) := by
          have hsub : k + 1 - k = 1 := by omega
          rw [hsub]
          have h1 : (w.drop k).take 1 = [w[k]'hk] := by
            rw [List.drop_eq_getElem_cons hk]
            rfl
          rw [h1]
          exact isPreLyndon_singleton (w[k]'hk)
        obtain ⟨hklt, hk'le, hflat, hlyn, hdec, hnext_lt, hcost⟩ :=
          duvalStep_invariant w k (w.length - (k + 1)) k (k + 1) cost
            rfl (Nat.le_refl k) (by omega) (by omega) hpre0
        set res := duvalStep w k k (k + 1) cost
        set k' := res.1
        set emitted := res.2.1
        set cost' := res.2.2
        have hm' : w.length - k' < m := by omega
        obtain ⟨⟨htflat, htlyn, htdec⟩, htcost⟩ :=
          ih (w.length - k') hm' k' cost' rfl hk'le
        have hstep_eq : duvalLoop w k cost =
            (emitted ++ (duvalLoop w k' cost').1, (duvalLoop w k' cost').2) := by
          rw [duvalLoop]
          simp only [hk, ↓reduceDIte]
          change (match duvalStep w k k (k + 1) cost with
            | (k', emitted, cost') =>
                if k < k' then
                  let tail := duvalLoop w k' cost'
                  (emitted ++ tail.1, tail.2)
                else (emitted, cost')) = _
          simp only [show duvalStep w k k (k + 1) cost = (k', emitted, cost') from rfl,
            hklt, ↓reduceIte]
        dsimp only
        rw [hstep_eq]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · -- Flattening equals `w.drop k`:
          rw [List.flatten_append, hflat, htflat]
          have hdrop_split : (w.drop k).drop (k' - k) = w.drop k' := by
            rw [List.drop_drop, show k + (k' - k) = k' by omega]
          rw [← hdrop_split, List.take_append_drop]
        · -- Every factor is Lyndon:
          intro f hf
          rcases List.mem_append.mp hf with hf1 | hf2
          · exact hlyn f hf1
          · exact htlyn f hf2
        · -- Weakly decreasing across the join between `emitted` and `tail`:
          have hem_ne : emitted ≠ [] := by
            intro h0
            rw [h0, List.flatten_nil] at hflat
            have hl := congrArg List.length hflat
            rw [List.length_nil, List.length_take, List.length_drop] at hl
            omega
          -- Every element of `emitted` is identical (or even easier: prove helper for `l₁ ++ l₂`).
          have hjoin : ∀ {l₁ l₂ : List (List α)},
              IsWeaklyDecreasing l₁ → IsWeaklyDecreasing l₂ →
              (∀ x ∈ l₁, ∀ y rest, l₂ = y :: rest → lexLe y x) →
              IsWeaklyDecreasing (l₁ ++ l₂) := by
            intro l₁ l₂ h1 h2 hbridge
            induction l₁ with
            | nil => exact h2
            | cons a as ih1 =>
                cases as with
                | nil =>
                    cases l₂ with
                    | nil => trivial
                    | cons b bs =>
                        exact ⟨hbridge a (List.mem_cons_self ..) b bs rfl, h2⟩
                | cons a₂ as' =>
                    exact ⟨h1.1, ih1 h1.2 (fun x hx => hbridge x (List.mem_cons_of_mem a hx))⟩
          refine hjoin hdec htdec (fun s hs g rest htail => ?_)
          have hg_lyn : IsLyndon g := htlyn g (by rw [htail]; exact List.mem_cons_self ..)
          have hg_pre : g <+: w.drop k' := by
            rw [← htflat, htail, List.flatten_cons]
            exact List.prefix_append g rest.flatten
          have hk'lt : k' < w.length := by
            by_contra hge
            have hnil : w.drop k' = [] := List.drop_eq_nil_of_le (by omega)
            rw [hnil] at hg_pre
            rcases hg_pre with ⟨_, ht⟩
            exact hg_lyn.1 (List.append_eq_nil_iff.mp ht).1
          exact Or.inr (hnext_lt hk'lt s hs g hg_lyn.1 hg_pre)
        · -- Cost bound: `cost' + 1 ≤ cost + 2 * (k' - k)` and `tail.2 ≤ cost' + 2 * (w.length - k')`
          omega
      · have hkeq : k = w.length := by omega
        have hloop_eq : duvalLoop w k cost = ([], cost) := by
          rw [duvalLoop]
          simp only [hk, ↓reduceDIte]
        dsimp only
        rw [hloop_eq]
        refine ⟨⟨?_, ?_, trivial⟩, by omega⟩
        · simp [List.drop_eq_nil_of_le (by omega : w.length ≤ k)]
        · intro _ hf
          cases hf

/-- **Soundness of Duval's Algorithm (`duvalFactor_spec`):**
`duvalFactor w` produces a valid weakly decreasing Lyndon factorization of `w`. -/
theorem duvalFactor_spec {α : Type*} [LinearOrder α] (w : List α) :
    IsLyndonFactorization w (duvalFactor w) := by
  have h := (duvalLoop_spec w w.length 0 0 (Nat.sub_zero w.length) (Nat.zero_le _)).1
  simpa [duvalFactor, duvalFactorWithCost] using h

/-- **Linear Comparison Bound for Duval's Algorithm (`duvalFactor_cost_le`):**
Duval's algorithm performs at most `2 * w.length` symbol comparisons on every word `w`. -/
theorem duvalFactor_cost_le {α : Type*} [LinearOrder α] (w : List α) :
    (duvalFactorWithCost w).2 ≤ 2 * w.length := by
  have h := (duvalLoop_spec w w.length 0 0 (Nat.sub_zero w.length) (Nat.zero_le _)).2
  simpa [duvalFactorWithCost] using h

/-- **Flagship Theorem 2 — Chen–Fox–Lyndon Unique Factorization Theorem
(`fw65_chen_fox_lyndon_unique`):**
Every finite word `w : List α` over any linearly ordered alphabet `[LinearOrder α]` admits a
**unique** factorization `w = l₁ ++ l₂ ++ ⋯ ++ lₖ` into a weakly decreasing sequence of Lyndon
words, computed constructively by Duval's algorithm `duvalFactor w` in at most `2 * w.length`
character comparisons. -/
theorem fw65_chen_fox_lyndon_unique {α : Type*} [LinearOrder α] (w : List α) :
    IsLyndonFactorization w (duvalFactor w) ∧
    (∀ fs : List (List α), IsLyndonFactorization w fs → fs = duvalFactor w) ∧
    (duvalFactorWithCost w).2 ≤ 2 * w.length :=
  ⟨duvalFactor_spec w,
   fun _ hfs => lyndonFactorization_unique hfs (duvalFactor_spec w),
   duvalFactor_cost_le w⟩

/-- Every Lyndon word equals its own single-factor Chen–Fox–Lyndon factorization. -/
theorem duvalFactor_of_isLyndon {α : Type*} [LinearOrder α] {w : List α} (hw : IsLyndon w) :
    duvalFactor w = [w] := by
  have hsing : IsLyndonFactorization w [w] := by
    refine ⟨by simp, fun f hf => ?_, trivial⟩
    rw [List.mem_singleton.mp hf]
    exact hw
  exact (lyndonFactorization_unique hsing (duvalFactor_spec w)).symm

end PNP.FW65LyndonFactorizationCore
