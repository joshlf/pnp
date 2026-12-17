/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Multi-Sorted Non-Prenex QCSP Judgement Proof System (Chen 2014, Section 3)

This module formalizes the multi-sorted relational quantified constraint satisfaction problem (QCSP)
and Hubie Chen's constraint judgement proof system from:
- Hubie Chen, *"Beyond Q-Resolution and Prenex Form: A Proof System for Quantified Constraint
  Satisfaction"*, *Logical Methods in Computer Science* 10(4:14):1–21 (2014),
  `doi:10.2168/LMCS-10(4:14)2014` (`arXiv:1403.0222`).

## Main Components

1. **Canonical Sorted Sets (`SortedSet`, `VarSet`) and Key-Sorted Maps (`SortedMap`, `Assign`):**
   Generic strictly ordered list-backed sets and maps providing canonical extensionality
   (`SortedSet.ext`, `SortedMap.ext`), decidable equality, and computable set/map algebra for
   variable sets (`VarSet`), finite assignments (`Assign`), and assignment sets (`AssignSet`).
2. **Multi-Sorted Signatures (`QCSignature`), Finite Nonempty Structures (`QCStructure`), and
   Non-Prenex Formulas (`QCFormula`):**
   Every sort `s` is required to have a nonempty finite universe (`0 < B.domSize s`), repairing
   empty-sort unsoundness on vacuous universal quantifiers (`∀y R()` with `R^B = ∅` and
   `B_{s(y)} = ∅`). Formulas permit arbitrary finite-arity conjunctions (including `0`-ary `⊤`)
   and variable shadowing.
3. **Tree Paths, 1-Based DFS Location Indexing (`LocIdx`), and `substAtLoc` (`φ^{+θ}`):**
   A verified bijection between tree paths and 1-based DFS preorder indices `1 .. φ.nodeCount`,
   defining parent/ancestor relations and location-indexed formula augmentation `φ^{+θ}`.
4. **Constraint Judgement Rules (`JudgementProof`, Definition 3.3 + `(trivial)`):**
   Includes `(atom)`, `(trivial) (i, V, B^V)` (ensuring unique minimal `k`-derivable judgements
   exist even below maximum relation arity), `(projection)`, `(join)`, `(upward flow)`,
   `(∀-elimination)`, and `(downward flow)`.
5. **Key Equivalence Lemma (`Lemma 3.5`) and Soundness/Completeness (`Theorem 3.6`):**
   Proves `lemma35_judgement_gives_formula` and `theorem36_empty_judgement_iff_false` (explicitly
   branching to `(upward flow)` for vacuous `∀y` when `y ∉ free(φ(j))` and using `(trivial)` on
   `0`-ary conjunctions `⊤`).
-/

set_option autoImplicit false

namespace PNP.Chen14QCSPJudgementProofCore

/-! ## Section 1: Generic Canonical Sorted Sets (`SortedSet`) and Sorted Maps (`SortedMap`) -/

/-- Strict linear order typeclass supporting canonical duplicate-free sorted lists. -/
class StrictOrd (α : Type) where
  -- Strict order relation.
  lt : α → α → Prop
  -- Decidability of `lt`.
  decLt : DecidableRel lt
  -- Irreflexivity of `lt`.
  irrefl : ∀ a : α, ¬ lt a a
  -- Transitivity of `lt`.
  trans : ∀ {a b c : α}, lt a b → lt b c → lt a c
  -- Trichotomy of `lt`.
  trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a

instance instDecidableStrictOrdLt {α : Type} [StrictOrd α] : DecidableRel (StrictOrd.lt (α := α)) :=
  StrictOrd.decLt

/-- Asymmetry of `StrictOrd.lt`. -/
theorem StrictOrd.asymm {α : Type} [StrictOrd α] {a b : α}
    (h₁ : StrictOrd.lt a b) (h₂ : StrictOrd.lt b a) : False :=
  StrictOrd.irrefl a (StrictOrd.trans h₁ h₂)

instance : StrictOrd Nat where
  lt := (· < ·)
  decLt := inferInstance
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  trich := Nat.lt_trichotomy

private theorem sortedList_ext {α : Type} [StrictOrd α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise StrictOrd.lt) (h₂ : l₂.Pairwise StrictOrd.lt)
    (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y _ => exact False.elim (by have : y ∈ ([] : List α) := (heq y).mpr List.mem_cons_self; contradiction)
  | cons x xs ih =>
    cases l₂ with
    | nil => exact False.elim (by have : x ∈ ([] : List α) := (heq x).mp List.mem_cons_self; contradiction)
    | cons y ys =>
      rw [List.pairwise_cons] at h₁ h₂
      have hx : x = y ∨ x ∈ ys := by simpa [List.mem_cons] using (heq x).mp List.mem_cons_self
      have hy : y = x ∨ y ∈ xs := by simpa [List.mem_cons] using (heq y).mpr List.mem_cons_self
      have hxy : x = y := hx.elim id (fun hx_ys => hy.elim Eq.symm (fun hy_xs =>
        False.elim (StrictOrd.asymm (h₁.1 y hy_xs) (h₂.1 x hx_ys))))
      subst hxy; congr 1; refine ih h₁.2 h₂.2 (fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
      · rcases List.mem_cons.mp ((heq z).mp (List.mem_cons_of_mem x hz)) with rfl | hz'
        · exact False.elim (StrictOrd.irrefl z (h₁.1 z hz))
        · exact hz'
      · rcases List.mem_cons.mp ((heq z).mpr (List.mem_cons_of_mem x hz)) with rfl | hz'
        · exact False.elim (StrictOrd.irrefl z (h₂.1 z hz))
        · exact hz'

private theorem sortedList_card_le {α : Type} [StrictOrd α] {l₁ l₂ : List α}
    (hp₁ : l₁.Pairwise StrictOrd.lt) (hp₂ : l₂.Pairwise StrictOrd.lt)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    induction l₂ with
    | nil => exact False.elim (by have : a ∈ ([] : List α) := hsub a List.mem_cons_self; contradiction)
    | cons b bs ihb =>
      rw [List.pairwise_cons] at hp₁ hp₂
      rcases (by simpa [List.mem_cons] using hsub a List.mem_cons_self : a = b ∨ a ∈ bs) with rfl | ha_bs
      · refine Nat.succ_le_succ (ih hp₁.2 hp₂.2 fun x hx => ?_)
        rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hx_bs
        · exact False.elim (StrictOrd.irrefl x (hp₁.1 x hx))
        · exact hx_bs
      · refine Nat.le_trans (ihb hp₂.2 fun x hx => ?_) (Nat.le_succ _)
        rcases List.mem_cons.mp hx with rfl | hx_as
        · exact ha_bs
        · rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx_as)) with rfl | hx_bs
          · exact False.elim (StrictOrd.asymm (hp₁.1 x hx_as) (hp₂.1 a ha_bs))
          · exact hx_bs

/-- Canonical finite set represented as a strictly `StrictOrd.lt`-increasing list. -/
structure SortedSet (α : Type) [StrictOrd α] where
  -- Strictly sorted underlying element list.
  elems : List α
  -- Proof that `elems` is strictly increasing under `StrictOrd.lt`.
  sorted : elems.Pairwise StrictOrd.lt
  deriving Repr

instance {α : Type} [StrictOrd α] [DecidableEq α] : DecidableEq (SortedSet α) := fun a b =>
  match decEq a.elems b.elems with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg SortedSet.elems heq))

namespace SortedSet

section CoreOps

variable {α : Type} [StrictOrd α]

/-- Membership of an element in a `SortedSet`. -/
def mem (x : α) (s : SortedSet α) : Prop := x ∈ s.elems

instance : Membership α (SortedSet α) := ⟨fun s x => x ∈ s.elems⟩

/-- Membership reduces to list membership. -/
@[simp] theorem mem_iff (x : α) (s : SortedSet α) : x ∈ s ↔ x ∈ s.elems := Iff.rfl

instance [DecidableEq α] (x : α) (s : SortedSet α) : Decidable (x ∈ s) :=
  inferInstanceAs (Decidable (x ∈ s.elems))

/-- Cardinality of a `SortedSet`. -/
def card (s : SortedSet α) : Nat := s.elems.length

/-- Nonemptiness of a `SortedSet`. -/
def Nonempty (s : SortedSet α) : Prop := ∃ x, x ∈ s

/-- Executable Boolean emptiness check. -/
def isEmpty (s : SortedSet α) : Bool := s.elems.isEmpty

/-- `isEmpty = false` iff `Nonempty`. -/
theorem isEmpty_eq_false_iff {s : SortedSet α} : s.isEmpty = false ↔ s.Nonempty := by
  cases s with | mk e _ => cases e <;> simp [isEmpty, Nonempty]

/-- Subset relation on `SortedSet`. -/
def subset (s₁ s₂ : SortedSet α) : Prop := ∀ x, x ∈ s₁ → x ∈ s₂

/-- Executable Boolean subset check. -/
def subsetBool [DecidableEq α] (s₁ s₂ : SortedSet α) : Bool :=
  s₁.elems.all (fun x => decide (x ∈ s₂.elems))

/-- `subsetBool` agrees with `subset`. -/
theorem subsetBool_eq_true [DecidableEq α] {s₁ s₂ : SortedSet α} :
    s₁.subsetBool s₂ = true ↔ s₁.subset s₂ := by
  simp [subsetBool, subset, List.all_eq_true]

instance [DecidableEq α] (s₁ s₂ : SortedSet α) : Decidable (s₁.subset s₂) :=
  decidable_of_iff (s₁.subsetBool s₂ = true) subsetBool_eq_true

/-- Extensionality for `SortedSet`. -/
theorem ext {s₁ s₂ : SortedSet α} (h : ∀ x, x ∈ s₁ ↔ x ∈ s₂) : s₁ = s₂ := by
  cases s₁ with | mk e₁ p₁ => cases s₂ with | mk e₂ p₂ => cases sortedList_ext p₁ p₂ h; rfl

/-- Empty `SortedSet`. -/
def empty : SortedSet α := ⟨[], List.Pairwise.nil⟩

/-- Membership in `empty` is always false. -/
@[simp] theorem mem_empty (x : α) : ¬ (x ∈ (empty : SortedSet α)) := by simp [empty]

/-- Cardinality of `empty` is `0`. -/
@[simp] theorem card_empty : (empty : SortedSet α).card = 0 := rfl

/-- Singleton `SortedSet`. -/
def singleton (x : α) : SortedSet α := ⟨[x], List.pairwise_singleton _ _⟩

/-- Membership in `singleton x` iff equality with `x`. -/
@[simp] theorem mem_singleton (x y : α) : y ∈ singleton x ↔ y = x := by simp [singleton]

/-- Cardinality of `singleton x` is `1`. -/
@[simp] theorem card_singleton (x : α) : (singleton x).card = 1 := rfl

private def insertSorted [DecidableEq α] (v : α) : List α → List α
  | [] => [v]
  | x :: xs => if StrictOrd.lt v x then v :: x :: xs else if v = x then x :: xs else x :: insertSorted v xs

private theorem mem_insertSorted [DecidableEq α] (v u : α) (l : List α) :
    u ∈ insertSorted v l ↔ u = v ∨ u ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    simp only [insertSorted]
    by_cases h1 : StrictOrd.lt v x
    · simp [h1, List.mem_cons]
    · by_cases h2 : v = x
      · subst h2; simp only [h1, ↓reduceIte, List.mem_cons]
        exact ⟨fun h => h.elim (fun hr => Or.inl hr) (fun ht => Or.inr (Or.inr ht)),
          fun h => by rcases h with rfl | rfl | ht <;> simp [*]⟩
      · simp only [h1, h2, ↓reduceIte, List.mem_cons, ih]
        exact ⟨fun h => by rcases h with rfl | rfl | ht <;> simp [*],
          fun h => by rcases h with rfl | rfl | ht <;> simp [*]⟩

private theorem pairwise_insertSorted [DecidableEq α] (v : α) {l : List α} (hl : l.Pairwise StrictOrd.lt) :
    (insertSorted v l).Pairwise StrictOrd.lt := by
  induction l with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl; simp only [insertSorted]
    by_cases h1 : StrictOrd.lt v x
    · simp only [h1, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => (List.mem_cons.mp hz).elim (· ▸ h1) (fun hz' => StrictOrd.trans h1 (hl.1 z hz')),
        hl.1, hl.2⟩
    · by_cases h2 : v = x
      · subst h2; simp only [h1, ↓reduceIte, List.pairwise_cons]; exact ⟨hl.1, hl.2⟩
      · simp only [h1, h2, ↓reduceIte, List.pairwise_cons]; refine ⟨fun z hz => ?_, ih hl.2⟩
        rcases (mem_insertSorted v z xs).mp hz with rfl | hz'
        · rcases StrictOrd.trich x z with hxz | rfl | hzx
          · exact hxz
          · exact False.elim (h2 rfl)
          · exact False.elim (h1 hzx)
        · exact hl.1 z hz'

private theorem length_insertSorted_le [DecidableEq α] (v : α) (l : List α) :
    (insertSorted v l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [insertSorted]
  | cons _ _ ih =>
    simp only [insertSorted]; split
    · simp
    · split <;> simp [ih]

private theorem length_insertSorted_of_not_mem [DecidableEq α] (v : α) {l : List α} (hv : ¬ (v ∈ l)) :
    (insertSorted v l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    have hvx : v ≠ x := fun h => hv (h ▸ List.mem_cons_self)
    have hvxs : ¬ (v ∈ xs) := fun h => hv (List.mem_cons_of_mem x h)
    simp only [insertSorted]
    by_cases h1 : StrictOrd.lt v x
    · simp [h1]
    · simp [h1, hvx, ih hvxs]

/-- Inserts an element into a `SortedSet`. -/
def insert [DecidableEq α] (v : α) (s : SortedSet α) : SortedSet α :=
  ⟨insertSorted v s.elems, pairwise_insertSorted v s.sorted⟩

/-- Membership characterization for `SortedSet.insert`. -/
@[simp] theorem mem_insert [DecidableEq α] (v u : α) (s : SortedSet α) :
    u ∈ s.insert v ↔ u = v ∨ u ∈ s :=
  mem_insertSorted v u s.elems

/-- Filters a `SortedSet` by a decidable predicate. -/
def filter (s : SortedSet α) (p : α → Bool) : SortedSet α :=
  ⟨s.elems.filter p, s.sorted.filter _⟩

/-- Membership characterization for `SortedSet.filter`. -/
@[simp] theorem mem_filter (s : SortedSet α) (p : α → Bool) (u : α) :
    u ∈ s.filter p ↔ u ∈ s ∧ p u = true := List.mem_filter

/-- Removes an element from a `SortedSet`. -/
def erase [DecidableEq α] (v : α) (s : SortedSet α) : SortedSet α :=
  s.filter (fun x => x != v)

/-- Membership characterization for `SortedSet.erase`. -/
@[simp] theorem mem_erase [DecidableEq α] (v u : α) (s : SortedSet α) :
    u ∈ s.erase v ↔ u ≠ v ∧ u ∈ s := by
  simp only [erase, mem_filter, bne_iff_ne]; exact and_comm

private theorem pairwise_foldl_insertSorted [DecidableEq α] (l acc : List α)
    (ha : acc.Pairwise StrictOrd.lt) : (l.foldl (fun a v => insertSorted v a) acc).Pairwise StrictOrd.lt := by
  induction l generalizing acc with | nil => exact ha | cons x _ ih => exact ih _ (pairwise_insertSorted x ha)

/-- Union of two `SortedSet`s. -/
def union [DecidableEq α] (s₁ s₂ : SortedSet α) : SortedSet α :=
  ⟨s₁.elems.foldl (fun acc v => insertSorted v acc) s₂.elems, pairwise_foldl_insertSorted s₁.elems s₂.elems s₂.sorted⟩

private theorem mem_foldl_insertSorted [DecidableEq α] (l acc : List α) (u : α) :
    u ∈ l.foldl (fun a v => insertSorted v a) acc ↔ u ∈ l ∨ u ∈ acc := by
  induction l generalizing acc with
  | nil => simp
  | cons x _ ih =>
    simp only [List.foldl_cons, ih, mem_insertSorted, List.mem_cons]
    exact ⟨fun h => by rcases h with h | rfl | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h,
      fun h => by rcases h with (rfl | h) | h; exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h)⟩

/-- Membership characterization for `SortedSet.union`. -/
@[simp] theorem mem_union [DecidableEq α] (s₁ s₂ : SortedSet α) (u : α) :
    u ∈ s₁.union s₂ ↔ u ∈ s₁ ∨ u ∈ s₂ :=
  mem_foldl_insertSorted s₁.elems s₂.elems u

/-- Intersection of two `SortedSet`s. -/
def inter [DecidableEq α] (s₁ s₂ : SortedSet α) : SortedSet α :=
  s₁.filter (fun v => decide (v ∈ s₂.elems))

/-- Membership characterization for `SortedSet.inter`. -/
@[simp] theorem mem_inter [DecidableEq α] (s₁ s₂ : SortedSet α) (u : α) :
    u ∈ s₁.inter s₂ ↔ u ∈ s₁ ∧ u ∈ s₂ := by
  change u ∈ (s₁.filter (fun v => decide (v ∈ s₂.elems))) ↔ u ∈ s₁ ∧ u ∈ s₂
  rw [mem_filter, decide_eq_true_eq]
  rfl

/-- Set difference `s₁ \ s₂`. -/
def diff [DecidableEq α] (s₁ s₂ : SortedSet α) : SortedSet α :=
  s₁.filter (fun v => !decide (v ∈ s₂.elems))

/-- Membership characterization for `SortedSet.diff`. -/
@[simp] theorem mem_diff [DecidableEq α] (s₁ s₂ : SortedSet α) (u : α) :
    u ∈ s₁.diff s₂ ↔ u ∈ s₁ ∧ ¬ (u ∈ s₂) := by
  change u ∈ (s₁.filter (fun v => !decide (v ∈ s₂.elems))) ↔ u ∈ s₁ ∧ ¬ (u ∈ s₂)
  rw [mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  rfl

/-- Constructs a `SortedSet` from an arbitrary `List α`. -/
def ofList [DecidableEq α] (l : List α) : SortedSet α :=
  l.foldl (fun acc v => acc.insert v) empty

/-- Membership characterization for `SortedSet.ofList`. -/
@[simp] theorem mem_ofList [DecidableEq α] (l : List α) (u : α) :
    u ∈ (ofList l : SortedSet α) ↔ u ∈ l := by
  have h : ∀ (xs : List α) (acc : SortedSet α),
      u ∈ xs.foldl (fun a v => a.insert v) acc ↔ u ∈ xs ∨ u ∈ acc := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, mem_insert, List.mem_cons]
      constructor
      · intro h'
        rcases h' with h' | rfl | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h'
      · intro h'
        rcases h' with (rfl | h') | h'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
  have hl := h l empty
  simp only [mem_empty, or_false] at hl
  exact hl

/-- Cardinality of `ofList l` is at most `l.length`. -/
theorem card_ofList_le [DecidableEq α] (l : List α) :
    (ofList l : SortedSet α).card ≤ l.length := by
  have h : ∀ (xs : List α) (acc : SortedSet α),
      (xs.foldl (fun a v => a.insert v) acc).card ≤ acc.card + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (acc.insert x)
      have h2 : (acc.insert x).card ≤ acc.card + 1 := length_insertSorted_le x acc.elems
      omega
  simpa [ofList, card_empty] using h l empty

/-- Subset reflexivity. -/
theorem subset_refl (s : SortedSet α) : s.subset s := fun _ h => h

/-- Subset transitivity. -/
theorem subset_trans {s₁ s₂ s₃ : SortedSet α} (h₁ : s₁.subset s₂) (h₂ : s₂.subset s₃) :
    s₁.subset s₃ := fun v hv => h₂ v (h₁ v hv)

/-- Subset antisymmetry. -/
theorem subset_antisymm {s₁ s₂ : SortedSet α} (h₁ : s₁.subset s₂) (h₂ : s₂.subset s₁) :
    s₁ = s₂ :=
  ext fun v => ⟨h₁ v, h₂ v⟩

/-- `erase v s` is a subset of `s`. -/
theorem erase_subset [DecidableEq α] (v : α) (s : SortedSet α) : (s.erase v).subset s :=
  fun u hu => ((mem_erase v u s).mp hu).2

/-- `s₁` is a subset of `s₁.union s₂`. -/
theorem subset_union_left [DecidableEq α] (s₁ s₂ : SortedSet α) : s₁.subset (s₁.union s₂) :=
  fun u hu => (mem_union s₁ s₂ u).mpr (Or.inl hu)

/-- `s₂` is a subset of `s₁.union s₂`. -/
theorem subset_union_right [DecidableEq α] (s₁ s₂ : SortedSet α) : s₂.subset (s₁.union s₂) :=
  fun u hu => (mem_union s₁ s₂ u).mpr (Or.inr hu)

/-- If `s₁ ⊆ t` and `s₂ ⊆ t`, then `s₁.union s₂ ⊆ t`. -/
theorem union_subset [DecidableEq α] {s₁ s₂ t : SortedSet α}
    (h₁ : s₁.subset t) (h₂ : s₂.subset t) : (s₁.union s₂).subset t :=
  fun u hu => ((mem_union s₁ s₂ u).mp hu).elim (h₁ u) (h₂ u)

/-- `union` is commutative. -/
theorem union_comm [DecidableEq α] (s₁ s₂ : SortedSet α) : s₁.union s₂ = s₂.union s₁ :=
  ext fun v => by simp only [mem_union]; exact or_comm

/-- `union` is idempotent. -/
@[simp] theorem union_self [DecidableEq α] (s : SortedSet α) : s.union s = s :=
  ext fun v => by simp only [mem_union, or_self]

/-- Only `empty` is a subset of `empty`. -/
theorem eq_empty_of_subset_empty {s : SortedSet α} (h : s.subset empty) : s = empty :=
  ext fun v => ⟨fun hv => False.elim (mem_empty v (h v hv)), fun hv => False.elim (mem_empty v hv)⟩

/-- Cardinality is monotone under `subset`. -/
theorem card_le_of_subset {s₁ s₂ : SortedSet α} (h : s₁.subset s₂) : s₁.card ≤ s₂.card :=
  sortedList_card_le s₁.sorted s₂.sorted h

/-- Cardinality of `filter` is at most the original cardinality. -/
theorem card_filter_le (s : SortedSet α) (p : α → Bool) : (s.filter p).card ≤ s.card :=
  List.length_filter_le p s.elems

/-- Cardinality of `inter` is at most the left operand's cardinality. -/
theorem card_inter_le_left [DecidableEq α] (s₁ s₂ : SortedSet α) : (s₁.inter s₂).card ≤ s₁.card :=
  s₁.card_filter_le _

/-- `inter` is a subset of the left operand. -/
theorem inter_subset_left [DecidableEq α] (s₁ s₂ : SortedSet α) : (s₁.inter s₂).subset s₁ :=
  fun x hx => ((mem_inter s₁ s₂ x).mp hx).1

/-- `inter` is a subset of the right operand. -/
theorem inter_subset_right [DecidableEq α] (s₁ s₂ : SortedSet α) : (s₁.inter s₂).subset s₂ :=
  fun x hx => ((mem_inter s₁ s₂ x).mp hx).2

/-- Strict subset implies strictly smaller cardinality. -/
theorem card_lt_of_ssubset [DecidableEq α] {s₁ s₂ : SortedSet α}
    (hsub : s₁.subset s₂) (hne : s₁ ≠ s₂) : s₁.card < s₂.card := by
  have hex : ∃ x, x ∈ s₂ ∧ ¬ (x ∈ s₁) := by
    by_cases hcontra : ∀ x, x ∈ s₂ → x ∈ s₁
    · exact False.elim (hne (ext fun x => ⟨hsub x, hcontra x⟩))
    · obtain ⟨x, hx⟩ := Classical.not_forall.mp hcontra; exact ⟨x, Classical.not_imp.mp hx⟩
  obtain ⟨x, hx₂, hx₁⟩ := hex
  have hsub_ins : (s₁.insert x).subset s₂ := fun y hy => ((mem_insert x y s₁).mp hy).elim (· ▸ hx₂) (hsub y)
  have h1 : (s₁.insert x).card = s₁.card + 1 := length_insertSorted_of_not_mem x hx₁
  have h2 : (s₁.insert x).card ≤ s₂.card := card_le_of_subset hsub_ins
  omega

/-- Erasing an element present in `s` reduces cardinality by `1`. -/
theorem card_erase_of_mem [DecidableEq α] {v : α} {s : SortedSet α} (hv : v ∈ s) :
    (s.erase v).card + 1 = s.card := by
  have hlt : (s.erase v).card < s.card := card_lt_of_ssubset (erase_subset v s) fun heq =>
    ((mem_erase v v s).mp (heq.symm ▸ hv)).1 rfl
  have hins : s.subset ((s.erase v).insert v) := fun u hu => by
    by_cases huv : u = v
    · exact (mem_insert v u (s.erase v)).mpr (Or.inl huv)
    · exact (mem_insert v u (s.erase v)).mpr (Or.inr ((mem_erase v u s).mpr ⟨huv, hu⟩))
  have hle : s.card ≤ ((s.erase v).insert v).card := card_le_of_subset hins
  have hcard : ((s.erase v).insert v).card = (s.erase v).card + 1 :=
    length_insertSorted_of_not_mem v fun hm => ((mem_erase v v s).mp hm).1 rfl
  omega

/-- If `v ∉ s`, then `s.erase v = s`. -/
theorem erase_of_not_mem [DecidableEq α] {v : α} {s : SortedSet α} (hv : ¬ (v ∈ s)) :
    s.erase v = s :=
  ext fun u => ⟨fun h => ((mem_erase v u s).mp h).2, fun hu => (mem_erase v u s).mpr ⟨fun he => hv (he ▸ hu), hu⟩⟩

/-- Erasing `v` from `s.insert v` when `v ∉ s` recovers `s`. -/
theorem erase_insert_of_not_mem [DecidableEq α] {v : α} {s : SortedSet α} (hv : ¬ (v ∈ s)) :
    (s.insert v).erase v = s := ext fun u => by
  simp only [mem_erase, mem_insert]
  exact ⟨fun ⟨hne, h⟩ => h.elim (fun hr => False.elim (hne hr)) id, fun hu => ⟨fun he => hv (he ▸ hu), Or.inr hu⟩⟩

/-- Inserting `v` into `s.erase v` when `v ∈ s` recovers `s`. -/
theorem insert_erase_of_mem [DecidableEq α] {v : α} {s : SortedSet α} (hv : v ∈ s) :
    (s.erase v).insert v = s := ext fun u => by
  simp only [mem_insert, mem_erase]
  exact ⟨fun h => h.elim (· ▸ hv) (fun p => p.2),
    fun hu => if h : u = v then Or.inl h else Or.inr ⟨h, hu⟩⟩

end CoreOps

end SortedSet

/-- Canonical variable set `VarSet` backed by `SortedSet Nat`. -/
abbrev VarSet := SortedSet Nat

private theorem pairwise_fst_lt_ext {Val : Type} {l₁ l₂ : List (Nat × Val)}
    (h₁ : l₁.Pairwise (fun a b => a.1 < b.1)) (h₂ : l₂.Pairwise (fun a b => a.1 < b.1))
    (hdom : l₁.map Prod.fst = l₂.map Prod.fst)
    (heval : ∀ v ∈ l₁.map Prod.fst,
      (l₁.find? (fun p => p.1 == v)).map Prod.snd = (l₂.find? (fun p => p.1 == v)).map Prod.snd) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => simp at hdom
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hdom
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hdom; obtain ⟨hkey, htail⟩ := hdom
      rw [List.pairwise_cons] at h₁ h₂
      have hval := heval a.1 (by simp)
      simp only [List.find?_cons, beq_self_eq_true, hkey, Option.map_some] at hval
      cases Prod.ext hkey (Option.some.inj hval); congr 1
      refine ih h₁.2 h₂.2 htail fun v hv => ?_
      have hne : (a.1 == v) = false := beq_false_of_ne (Nat.ne_of_lt (by
        rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩; exact h₁.1 p hp))
      simpa [List.find?_cons, hne] using heval v (by simp [hv])

/-- Canonical finite partial map with `Nat` keys stored in strictly increasing key order. -/
structure SortedMap (Val : Type) where
  -- Key-sorted association list.
  pairs : List (Nat × Val)
  -- Proof that keys are strictly increasing.
  sorted : pairs.Pairwise (fun a b => a.1 < b.1)
  deriving Repr

instance {Val : Type} [DecidableEq Val] : DecidableEq (SortedMap Val) := fun a b =>
  match decEq a.pairs b.pairs with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg SortedMap.pairs heq))

namespace SortedMap

section MapOps

variable {Val : Type}

private theorem map_fst_pairwise {l : List (Nat × Val)}
    (hl : l.Pairwise (fun a b => a.1 < b.1)) : (l.map Prod.fst).Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.pairwise_cons] at hl; rw [List.map_cons, List.pairwise_cons]
    exact ⟨fun k hk => by rcases List.mem_map.mp hk with ⟨p, hp_as, rfl⟩; exact hl.1 p hp_as, ih hl.2⟩

/-- Domain of a `SortedMap` as a `VarSet`. -/
def dom (f : SortedMap Val) : VarSet :=
  ⟨f.pairs.map Prod.fst, map_fst_pairwise f.sorted⟩

/-- Looks up the value mapped to key `v`, returning `none` if `v ∉ f.dom`. -/
def lookup? (f : SortedMap Val) (v : Nat) : Option Val :=
  (f.pairs.find? (fun p => p.1 == v)).map Prod.snd

/-- `lookup? v` is `some _` iff `v ∈ f.dom`. -/
theorem isSome_lookup_iff_mem_dom (f : SortedMap Val) (v : Nat) :
    (f.lookup? v).isSome = true ↔ v ∈ f.dom := by
  change ((f.pairs.find? (fun p => p.1 == v)).map Prod.snd).isSome = true ↔ v ∈ f.pairs.map Prod.fst
  cases hf : f.pairs.find? (fun p => p.1 == v) with
  | none =>
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff, List.mem_map]
    rintro ⟨p, hp, rfl⟩; exact by have hnone := List.find?_eq_none.mp hf p hp; simp at hnone
  | some p =>
    have hp := List.find?_some hf
    have hp_mem : p ∈ f.pairs := List.mem_of_find?_eq_some hf
    have hp_key : p.1 = v := beq_iff_eq.mp hp
    simp only [Option.map_some, Option.isSome_some, true_iff, List.mem_map]; exact ⟨p, hp_mem, hp_key⟩

/-- Extensionality for `SortedMap`: identical domains and pointwise lookups imply equality. -/
theorem ext {f₁ f₂ : SortedMap Val} (hdom : f₁.dom = f₂.dom)
    (hlook : ∀ v ∈ f₁.dom, f₁.lookup? v = f₂.lookup? v) : f₁ = f₂ := by
  cases f₁ with | mk p₁ s₁ => cases f₂ with | mk p₂ s₂ =>
    have hp := pairwise_fst_lt_ext s₁ s₂ (congrArg SortedSet.elems hdom) (fun v hv => hlook v hv)
    subst hp; rfl

/-- Empty `SortedMap`. -/
def empty : SortedMap Val := ⟨[], List.Pairwise.nil⟩

/-- Domain of `empty` is `SortedSet.empty`. -/
@[simp] theorem dom_empty : (empty : SortedMap Val).dom = SortedSet.empty := rfl

/-- Uniqueness of maps on the empty domain. -/
theorem eq_empty_of_dom_empty {f : SortedMap Val} (h : f.dom = SortedSet.empty) : f = empty :=
  ext h (fun v hv => by rw [h] at hv; exact False.elim (SortedSet.mem_empty v hv))

private def insertPair (v : Nat) (b : Val) : List (Nat × Val) → List (Nat × Val)
  | [] => [(v, b)]
  | p :: ps => if v < p.1 then (v, b) :: p :: ps else if v = p.1 then (v, b) :: ps else p :: insertPair v b ps

private theorem mem_map_fst_insertPair (v : Nat) (b : Val) (u : Nat) (l : List (Nat × Val)) :
    u ∈ (insertPair v b l).map Prod.fst ↔ u = v ∨ u ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [insertPair]
  | cons p ps ih =>
    simp only [insertPair]
    by_cases h1 : v < p.1
    · simp [h1, List.map_cons, List.mem_cons]
    · by_cases h2 : v = p.1
      · subst h2; simp only [h1, ↓reduceIte, List.map_cons, List.mem_cons]
        exact ⟨fun h => h.elim (fun hr => Or.inl hr) (fun ht => Or.inr (Or.inr ht)),
          fun h => by rcases h with rfl | rfl | ht <;> simp [*]⟩
      · simp only [h1, h2, ↓reduceIte, List.map_cons, List.mem_cons, ih]
        exact ⟨fun h => by rcases h with rfl | rfl | ht <;> simp [*],
          fun h => by rcases h with rfl | rfl | ht <;> simp [*]⟩

private theorem pairwise_insertPair (v : Nat) (b : Val) {l : List (Nat × Val)}
    (hl : l.Pairwise (fun x y => x.1 < y.1)) : (insertPair v b l).Pairwise (fun x y => x.1 < y.1) := by
  induction l with
  | nil => simp [insertPair]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hl; simp only [insertPair]
    by_cases h1 : v < p.1
    · simp only [h1, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun q hq => (List.mem_cons.mp hq).elim (· ▸ h1) (fun hq' => Nat.lt_trans h1 (hl.1 q hq')),
        hl.1, hl.2⟩
    · by_cases h2 : v = p.1
      · subst h2; simp only [h1, ↓reduceIte, List.pairwise_cons]; exact ⟨hl.1, hl.2⟩
      · simp only [h1, h2, ↓reduceIte, List.pairwise_cons]; refine ⟨fun q hq => ?_, ih hl.2⟩
        have hq_fst : q.1 ∈ (insertPair v b ps).map Prod.fst := List.mem_map_of_mem hq
        rw [mem_map_fst_insertPair] at hq_fst
        rcases hq_fst with hqv | hqps
        · rw [hqv]; exact Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) (Ne.symm h2)
        · rcases List.mem_map.mp hqps with ⟨r, hr, hrq⟩; rw [← hrq]; exact hl.1 r hr

/-- Inserts or updates `(v ↦ b)` in a `SortedMap`. -/
def insert (f : SortedMap Val) (v : Nat) (b : Val) : SortedMap Val :=
  ⟨insertPair v b f.pairs, pairwise_insertPair v b f.sorted⟩

/-- Domain of `f.insert v b` is `f.dom.insert v`. -/
@[simp] theorem dom_insert (f : SortedMap Val) (v : Nat) (b : Val) :
    (f.insert v b).dom = f.dom.insert v :=
  SortedSet.ext fun u => by rw [SortedSet.mem_insert]; exact mem_map_fst_insertPair v b u f.pairs

private theorem lookup_insertPair (v : Nat) (b : Val) (u : Nat) (l : List (Nat × Val)) :
    ((insertPair v b l).find? (fun p => p.1 == u)).map Prod.snd =
    if u = v then some b else (l.find? (fun p => p.1 == u)).map Prod.snd := by
  induction l with
  | nil =>
    simp only [insertPair, List.find?_cons, List.find?_nil]
    by_cases h : u = v
    · subst h; simp
    · simp [h, beq_false_of_ne (Ne.symm h)]
  | cons p ps ih =>
    simp only [insertPair]
    by_cases h1 : v < p.1
    · simp only [h1, ↓reduceIte, List.find?_cons]
      by_cases h : u = v
      · subst h; simp
      · simp [h, beq_false_of_ne (Ne.symm h)]
    · by_cases h2 : v = p.1
      · subst h2; simp only [h1, ↓reduceIte, List.find?_cons]
        by_cases h : u = p.1
        · subst h; simp
        · simp [h, beq_false_of_ne (Ne.symm h)]
      · simp only [h1, h2, ↓reduceIte, List.find?_cons]
        by_cases hp : p.1 == u
        · have huv : u ≠ v := fun heq => h2 (heq ▸ beq_iff_eq.mp hp).symm; simp [hp, huv]
        · simp [hp, ih]

/-- Lookup on `f.insert v b`. -/
@[simp] theorem lookup_insert (f : SortedMap Val) (v : Nat) (b : Val) (u : Nat) :
    (f.insert v b).lookup? u = if u = v then some b else f.lookup? u :=
  lookup_insertPair v b u f.pairs

/-- Removes key `v` from a `SortedMap`. -/
def erase (f : SortedMap Val) (v : Nat) : SortedMap Val :=
  ⟨f.pairs.filter (fun p => p.1 != v), f.sorted.filter _⟩

/-- Restricts a `SortedMap` to keys in `U`. -/
def restrict (f : SortedMap Val) (U : VarSet) : SortedMap Val :=
  ⟨f.pairs.filter (fun p => decide (p.1 ∈ U)), f.sorted.filter _⟩

private theorem mem_map_fst_filter {l : List (Nat × Val)} (pred : (Nat × Val) → Bool) (u : Nat) :
    u ∈ (l.filter pred).map Prod.fst ↔ ∃ p ∈ l, p.1 = u ∧ pred p = true := by
  simp only [List.mem_map, List.mem_filter]
  exact ⟨fun ⟨p, ⟨hpl, hpred⟩, hr⟩ => ⟨p, hpl, hr, hpred⟩, fun ⟨p, hpl, hr, hpred⟩ => ⟨p, ⟨hpl, hpred⟩, hr⟩⟩

/-- Domain of `f.restrict U` is `f.dom.inter U`. -/
@[simp] theorem dom_restrict (f : SortedMap Val) (U : VarSet) :
    (f.restrict U).dom = f.dom.inter U := SortedSet.ext fun u => by
  rw [SortedSet.mem_inter]
  change u ∈ (f.pairs.filter (fun p => decide (p.1 ∈ U))).map Prod.fst ↔
    u ∈ f.pairs.map Prod.fst ∧ u ∈ U.elems
  rw [mem_map_fst_filter]
  exact ⟨fun ⟨_, hp, hr, hU⟩ => ⟨hr ▸ List.mem_map_of_mem hp, decide_eq_true_eq.mp (hr ▸ hU)⟩,
    fun ⟨hu_dom, hu_U⟩ => by rcases List.mem_map.mp hu_dom with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl, decide_eq_true hu_U⟩⟩

/-- Domain of `f.erase v` is `f.dom.erase v`. -/
@[simp] theorem dom_erase (f : SortedMap Val) (v : Nat) :
    (f.erase v).dom = f.dom.erase v := SortedSet.ext fun u => by
  rw [SortedSet.mem_erase]
  change u ∈ (f.pairs.filter (fun p => p.1 != v)).map Prod.fst ↔ u ≠ v ∧ u ∈ f.pairs.map Prod.fst
  rw [mem_map_fst_filter]
  exact ⟨fun ⟨_, hp, hr, hne⟩ => ⟨bne_iff_ne.mp (hr ▸ hne), hr ▸ List.mem_map_of_mem hp⟩,
    fun ⟨hne, hu⟩ => by rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl, bne_iff_ne.mpr hne⟩⟩

private theorem lookup_filter_eq {l : List (Nat × Val)} {pred : (Nat × Val) → Bool}
    {v : Nat} (hpred : ∀ p ∈ l, p.1 = v → pred p = true) :
    ((l.filter pred).find? (fun p => p.1 == v)).map Prod.snd = (l.find? (fun p => p.1 == v)).map Prod.snd := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases ha : pred a = true
    · simp only [List.filter_cons, ha, ↓reduceIte, List.find?_cons]
      by_cases hav : a.1 == v
      · simp [hav]
      · simp only [hav]; exact ih (fun p hp' => hpred p (List.mem_cons_of_mem a hp'))
    · have hne : (a.1 == v) = false := beq_false_of_ne fun heq => ha (hpred a List.mem_cons_self heq)
      simp only [List.filter_cons, Bool.eq_false_iff.mpr ha, List.find?_cons, hne]
      exact ih (fun p hp' => hpred p (List.mem_cons_of_mem a hp'))

/-- Lookup of `f.restrict U` on `v ∈ U` equals `f.lookup? v`. -/
@[simp] theorem lookup_restrict_of_mem {f : SortedMap Val} {U : VarSet} {v : Nat} (hv : v ∈ U) :
    (f.restrict U).lookup? v = f.lookup? v := by
  simp only [lookup?, restrict]; exact lookup_filter_eq (fun _ _ hpv => decide_eq_true (hpv ▸ hv))

/-- Lookup of `f.erase v` on `u ≠ v` equals `f.lookup? u`. -/
@[simp] theorem lookup_erase_of_ne {f : SortedMap Val} {v u : Nat} (hne : u ≠ v) :
    (f.erase v).lookup? u = f.lookup? u := by
  simp only [lookup?, erase]; exact lookup_filter_eq (fun _ _ hpu => bne_iff_ne.mpr (hpu ▸ hne))

/-- Restricting `f` to its own domain yields `f`. -/
@[simp] theorem restrict_self (f : SortedMap Val) : f.restrict f.dom = f := by
  refine ext (by
    rw [dom_restrict]
    exact SortedSet.ext fun x => (SortedSet.mem_inter f.dom f.dom x).trans ⟨(·.1), fun h => ⟨h, h⟩⟩)
    (fun v hv => lookup_restrict_of_mem ((SortedSet.mem_inter f.dom f.dom v).mp (by simpa using hv)).1)

/-- Restriction of a restriction on nested sets collapses to the smaller set. -/
theorem restrict_restrict {f : SortedMap Val} {U₁ U₂ : VarSet} (h : U₁.subset U₂) :
    (f.restrict U₂).restrict U₁ = f.restrict U₁ := by
  refine ext (SortedSet.ext fun v => by simp only [dom_restrict, SortedSet.mem_inter]; exact
    ⟨fun ⟨⟨hf, _⟩, hu₁⟩ => ⟨hf, hu₁⟩, fun ⟨hf, hu₁⟩ => ⟨⟨hf, h v hu₁⟩, hu₁⟩⟩) fun v hv => ?_
  have hv₁ : v ∈ U₁ := ((SortedSet.mem_inter _ _ _).mp (by simpa using hv)).2
  rw [lookup_restrict_of_mem hv₁, lookup_restrict_of_mem (h v hv₁), lookup_restrict_of_mem hv₁]

/-- Restricting `f.insert y b` to `U` when `y ∉ U` equals `f.restrict U`. -/
theorem restrict_insert_of_not_mem {f : SortedMap Val} {U : VarSet} {y : Nat} {b : Val}
    (hy : ¬ (y ∈ U)) : (f.insert y b).restrict U = f.restrict U := by
  refine ext (SortedSet.ext fun v => by
    simp only [dom_restrict, dom_insert, SortedSet.mem_inter, SortedSet.mem_insert]
    exact ⟨fun ⟨hf, hvU⟩ => ⟨hf.elim (fun h => False.elim (hy (h ▸ hvU))) id, hvU⟩,
      fun ⟨hf, hvU⟩ => ⟨Or.inr hf, hvU⟩⟩) fun v hv => ?_
  have hvU : v ∈ U := ((SortedSet.mem_inter _ _ _).mp (by simpa using hv)).2
  have hvy : v ≠ y := fun h => hy (h ▸ hvU)
  simp [lookup_restrict_of_mem hvU, lookup_insert, hvy]

/-- Evaluates variable `v` under a `Nat`-valued map (defaulting to `0` outside `f.dom`). -/
def evalNat (f : SortedMap Nat) (v : Nat) : Nat := (f.lookup? v).getD 0

/-- Total environment extension of a `Nat`-valued map. -/
def toEnv (f : SortedMap Nat) : Nat → Nat := fun v => f.evalNat v

/-- Extensionality for `SortedMap Nat` via `evalNat`. -/
theorem evalNat_ext {f₁ f₂ : SortedMap Nat} (hdom : f₁.dom = f₂.dom)
    (heval : ∀ v ∈ f₁.dom, f₁.evalNat v = f₂.evalNat v) : f₁ = f₂ := by
  refine ext hdom fun v hv => ?_
  have h1 := (f₁.isSome_lookup_iff_mem_dom v).mpr hv
  have h2 := (f₂.isSome_lookup_iff_mem_dom v).mpr (hdom ▸ hv)
  cases hlk₁ : f₁.lookup? v with
  | none => simp [hlk₁] at h1
  | some _ => cases hlk₂ : f₂.lookup? v with
    | none => simp [hlk₂] at h2
    | some _ => have he := heval v hv; simp only [evalNat, hlk₁, hlk₂, Option.getD_some] at he; simp [he]

/-- Evaluation of `f.insert v b` at variable `u`. -/
@[simp] theorem evalNat_insert (f : SortedMap Nat) (v b u : Nat) :
    (f.insert v b).evalNat u = if u = v then b else f.evalNat u := by simp only [evalNat, lookup_insert]; split <;> simp

/-- Evaluation of `f.restrict U` on `v ∈ U` equals `f.evalNat v`. -/
@[simp] theorem evalNat_restrict_of_mem {f : SortedMap Nat} {U : VarSet} {v : Nat} (hv : v ∈ U) :
    (f.restrict U).evalNat v = f.evalNat v := by
  simp [evalNat, lookup_restrict_of_mem hv]

/-- Evaluation of `f.erase v` on `u ≠ v` equals `f.evalNat u`. -/
@[simp] theorem evalNat_erase_of_ne {f : SortedMap Nat} {v u : Nat} (hne : u ≠ v) :
    (f.erase v).evalNat u = f.evalNat u := by
  simp [evalNat, lookup_erase_of_ne hne]

end MapOps

end SortedMap

/-- Canonical finite variable assignment `Assign` mapping variables to `Nat` values. -/
abbrev Assign := SortedMap Nat

namespace Assign

/-- Alias for `SortedMap.evalNat`. -/
abbrev eval (f : Assign) (v : Nat) : Nat := SortedMap.evalNat f v

/-- Alias for `SortedMap.toEnv`. -/
abbrev toEnv (f : Assign) : Nat → Nat := SortedMap.toEnv f

/-- Extensionality for `Assign` via `eval`. -/
theorem eval_ext {f₁ f₂ : Assign} (hdom : f₁.dom = f₂.dom)
    (heval : ∀ v ∈ f₁.dom, f₁.eval v = f₂.eval v) : f₁ = f₂ :=
  SortedMap.evalNat_ext hdom heval

private def pairsCmp : List (Nat × Nat) → List (Nat × Nat) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (k₁, v₁) :: t₁, (k₂, v₂) :: t₂ =>
    match compare k₁ k₂ with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      match compare v₁ v₂ with
      | .lt => .lt
      | .gt => .gt
      | .eq => pairsCmp t₁ t₂

/-- Strict total order on `Assign`. -/
def lt (a b : Assign) : Prop := pairsCmp a.pairs b.pairs = .lt

instance (a b : Assign) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (pairsCmp a.pairs b.pairs = .lt))

private theorem pairsCmp_eq_iff (l₁ l₂ : List (Nat × Nat)) : pairsCmp l₁ l₂ = .eq ↔ l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [pairsCmp]
  | cons p₁ t₁ ih =>
    cases l₂ with
    | nil => simp [pairsCmp]
    | cons p₂ t₂ =>
      rcases p₁ with ⟨k₁, v₁⟩; rcases p₂ with ⟨k₂, v₂⟩; simp only [pairsCmp]
      cases hck : compare k₁ k₂
      · exact ⟨fun h => by simp at h, fun h => by cases h; simp at hck⟩
      · simp only [Nat.compare_eq_eq] at hck; subst hck
        cases hcv : compare v₁ v₂
        · exact ⟨fun h => by simp at h, fun h => by cases h; simp at hcv⟩
        · simp only [Nat.compare_eq_eq] at hcv; subst hcv; simp [ih t₂]
        · exact ⟨fun h => by simp at h, fun h => by cases h; simp at hcv⟩
      · exact ⟨fun h => by simp at h, fun h => by cases h; simp at hck⟩

private theorem pairsCmp_gt_iff_lt (l₁ l₂ : List (Nat × Nat)) :
    pairsCmp l₁ l₂ = .gt ↔ pairsCmp l₂ l₁ = .lt := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [pairsCmp]
  | cons p₁ t₁ ih =>
    cases l₂ with
    | nil => simp [pairsCmp]
    | cons p₂ t₂ =>
      rcases p₁ with ⟨k₁, v₁⟩; rcases p₂ with ⟨k₂, v₂⟩; simp only [pairsCmp]
      cases hck : compare k₁ k₂
      · simp [Nat.compare_eq_gt.mpr (Nat.compare_eq_lt.mp hck)]
      · simp only [Nat.compare_eq_eq] at hck; subst hck; simp only [Nat.compare_eq_eq.mpr rfl]
        cases hcv : compare v₁ v₂
        · simp [Nat.compare_eq_gt.mpr (Nat.compare_eq_lt.mp hcv)]
        · simp only [Nat.compare_eq_eq] at hcv; subst hcv; simp only [Nat.compare_eq_eq.mpr rfl]; exact ih t₂
        · simp [Nat.compare_eq_lt.mpr (Nat.compare_eq_gt.mp hcv)]
      · simp [Nat.compare_eq_lt.mpr (Nat.compare_eq_gt.mp hck)]

private theorem pairsCmp_cons_lt_iff (k₁ v₁ k₂ v₂ : Nat) (t₁ t₂ : List (Nat × Nat)) :
    pairsCmp ((k₁, v₁) :: t₁) ((k₂, v₂) :: t₂) = .lt ↔
      k₁ < k₂ ∨ (k₁ = k₂ ∧ (v₁ < v₂ ∨ (v₁ = v₂ ∧ pairsCmp t₁ t₂ = .lt))) := by
  simp only [pairsCmp]
  cases hck : compare k₁ k₂
  · simp [Nat.compare_eq_lt.mp hck]
  · simp only [Nat.compare_eq_eq.mp hck, Nat.lt_irrefl, false_or, true_and]
    cases hcv : compare v₁ v₂
    · simp [Nat.compare_eq_lt.mp hcv]
    · simp [Nat.compare_eq_eq.mp hcv]
    · have hvgt := Nat.compare_eq_gt.mp hcv; simp [Nat.not_lt_of_gt hvgt, Nat.ne_of_gt hvgt]
  · have hkgt := Nat.compare_eq_gt.mp hck; simp [Nat.not_lt_of_gt hkgt, Nat.ne_of_gt hkgt]

private theorem pairsCmp_lt_trans {l₁ l₂ l₃ : List (Nat × Nat)}
    (h₁ : pairsCmp l₁ l₂ = .lt) (h₂ : pairsCmp l₂ l₃ = .lt) : pairsCmp l₁ l₃ = .lt := by
  induction l₁ generalizing l₂ l₃ with
  | nil => cases l₂ with | nil => simp [pairsCmp] at h₁ | cons _ _ =>
      cases l₃ with | nil => simp [pairsCmp] at h₂ | cons _ _ => rfl
  | cons p₁ t₁ ih => cases l₂ with | nil => simp [pairsCmp] at h₁ | cons p₂ t₂ =>
      cases l₃ with | nil => simp [pairsCmp] at h₂ | cons p₃ t₃ =>
        rcases p₁ with ⟨k₁, v₁⟩; rcases p₂ with ⟨k₂, v₂⟩; rcases p₃ with ⟨k₃, v₃⟩
        rw [pairsCmp_cons_lt_iff] at h₁ h₂ ⊢
        rcases h₁ with hk12 | ⟨rfl, hv12 | ⟨rfl, ht12⟩⟩ <;> rcases h₂ with hk23 | ⟨rfl, hv23 | ⟨rfl, ht23⟩⟩
        · exact Or.inl (Nat.lt_trans hk12 hk23)
        · exact Or.inl hk12
        · exact Or.inl hk12
        · exact Or.inl hk23
        · exact Or.inr ⟨rfl, Or.inl (Nat.lt_trans hv12 hv23)⟩
        · exact Or.inr ⟨rfl, Or.inl hv12⟩
        · exact Or.inl hk23
        · exact Or.inr ⟨rfl, Or.inl hv23⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨rfl, ih ht12 ht23⟩⟩

/-- `Assign.lt` is irreflexive. -/
theorem lt_irrefl (a : Assign) : ¬ lt a a := fun h => by
  have hgt := (pairsCmp_gt_iff_lt a.pairs a.pairs).mpr h; rw [h] at hgt; contradiction

/-- `Assign.lt` is transitive. -/
theorem lt_trans {a b c : Assign} (h₁ : lt a b) (h₂ : lt b c) : lt a c := pairsCmp_lt_trans h₁ h₂

/-- Trichotomy for `Assign.lt`. -/
theorem lt_trichotomy (a b : Assign) : lt a b ∨ a = b ∨ lt b a := by
  cases h : pairsCmp a.pairs b.pairs
  · exact Or.inl h
  · exact Or.inr (Or.inl (by
      cases a; cases b
      have hp := (pairsCmp_eq_iff _ _).mp h
      subst hp; rfl))
  · exact Or.inr (Or.inr ((pairsCmp_gt_iff_lt _ _).mp h))

end Assign

instance : StrictOrd Assign where
  lt := Assign.lt
  decLt := inferInstance
  irrefl := Assign.lt_irrefl
  trans := Assign.lt_trans
  trich := Assign.lt_trichotomy

/-- Canonical sorted finite set of `Assign`s (`F`). -/
abbrev AssignSet := SortedSet Assign

/-! ## Section 2: Multi-Sorted Signatures (`QCSignature`), Structures (`QCStructure`), and `QCFormula` -/

/-- Multi-sorted relational signature pairing variables with sort IDs and relations with sort arities. -/
structure QCSignature where
  -- Sort identifier assigned to each variable `v : Nat`.
  varSort : Nat → Nat
  -- Sort tuple arity `ar(R) ∈ S^*` of each relation symbol `R : Nat`.
  relArity : Nat → List Nat

/-- Finite multi-sorted relational structure where every sort universe is nonempty (`0 < domSize s`).
Nonemptiness of every sort repairs empty-sort unsoundness on vacuous universal quantifiers. -/
structure QCStructure (sig : QCSignature) where
  -- Finite universe size `|B_s|` for each sort `s`.
  domSize : Nat → Nat
  -- Every sort universe is nonempty (`B_s.Nonempty`).
  domSize_pos : ∀ s, 0 < domSize s
  -- Uniform upper bound on sort universe sizes (`|B|`).
  domBound : Nat
  -- Every sort universe size is at most `domBound`.
  domSize_le : ∀ s, domSize s ≤ domBound
  -- Interpretation `R^B` of relation symbol `R` on tuples of domain elements.
  relInterp : Nat → List Nat → Bool

/-- Predicate expressing that total environment `env` maps every variable into its sort's universe. -/
def ValidEnv (sig : QCSignature) (B : QCStructure sig) (env : Nat → Nat) : Prop :=
  ∀ v, env v < B.domSize (sig.varSort v)

/-- Default total environment mapping every variable to `0` (valid since every sort is nonempty). -/
def defaultEnv (_sig : QCSignature) : Nat → Nat := fun _ => 0

/-- `defaultEnv` is always a `ValidEnv` because every sort universe is nonempty. -/
theorem validEnv_defaultEnv (sig : QCSignature) (B : QCStructure sig) :
    ValidEnv sig B (defaultEnv sig) :=
  fun v => B.domSize_pos (sig.varSort v)

/-- Updating a `ValidEnv` at variable `x` with `b < B.domSize (sig.varSort x)` preserves `ValidEnv`. -/
theorem validEnv_update {sig : QCSignature} {B : QCStructure sig} {env : Nat → Nat}
    (henv : ValidEnv sig B env) {x b : Nat} (hb : b < B.domSize (sig.varSort x)) :
    ValidEnv sig B (fun v => if v == x then b else env v) := by
  intro v
  by_cases hv : v = x
  · subst hv; simp [hb]
  · have hbe : (v == x) = false := beq_false_of_ne hv
    simp [hbe, henv v]

namespace Assign

/-- Predicate expressing that assignment `f` has exact domain `V` and valid sort values in `B`. -/
def Valid (sig : QCSignature) (B : QCStructure sig) (V : VarSet) (f : Assign) : Prop :=
  f.dom = V ∧ ∀ p ∈ f.pairs, p.2 < B.domSize (sig.varSort p.1)

/-- Executable Boolean validity check for assignments on `(V, B)`. -/
def validBool (sig : QCSignature) (B : QCStructure sig) (V : VarSet) (f : Assign) : Bool :=
  decide (f.dom = V) && f.pairs.all (fun p => decide (p.2 < B.domSize (sig.varSort p.1)))

/-- `validBool` agrees with `Assign.Valid`. -/
theorem validBool_eq_true {sig : QCSignature} {B : QCStructure sig} {V : VarSet} {f : Assign} :
    f.validBool sig B V = true ↔ f.Valid sig B V := by
  simp [validBool, Valid, Bool.and_eq_true, List.all_eq_true]

instance (sig : QCSignature) (B : QCStructure sig) (V : VarSet) (f : Assign) :
    Decidable (f.Valid sig B V) :=
  decidable_of_iff (f.validBool sig B V = true) validBool_eq_true

/-- A valid assignment's total extension `f.toEnv` satisfies `ValidEnv`. -/
theorem valid_toEnv {sig : QCSignature} {B : QCStructure sig} {V : VarSet} {f : Assign}
    (hf : Assign.Valid sig B V f) : ValidEnv sig B (Assign.toEnv f) := by
  intro v
  by_cases hv : v ∈ f.dom
  · rcases List.mem_map.mp hv with ⟨p, _, rfl⟩
    cases hlk : f.lookup? p.1 with
    | none =>
      have hsome := (f.isSome_lookup_iff_mem_dom p.1).mpr hv
      simp [hlk] at hsome
    | some val =>
      have hpair : (p.1, val) ∈ f.pairs := by
        cases hfd : f.pairs.find? (fun q => q.1 == p.1) with
        | none => simp [SortedMap.lookup?, hfd] at hlk
        | some q =>
          simp only [SortedMap.lookup?, hfd, Option.map_some, Option.some.injEq] at hlk
          have hqmem := List.mem_of_find?_eq_some hfd
          have hqsat : (q.1 == p.1) = true := List.find?_some (p := fun q : Nat × Nat => q.1 == p.1) hfd
          have hqk : q.1 = p.1 := beq_iff_eq.mp hqsat
          have hqe : q = (p.1, val) := Prod.ext hqk hlk
          exact hqe ▸ hqmem
      have hlt := hf.2 (p.1, val) hpair
      change (f.lookup? p.1).getD 0 < B.domSize (sig.varSort p.1)
      simpa [hlk] using hlt
  · have hnone : f.lookup? v = none := by
      cases hlk : f.lookup? v with
      | none => rfl
      | some _ =>
        exfalso
        exact hv ((f.isSome_lookup_iff_mem_dom v).mp (by simp [hlk]))
    change (f.lookup? v).getD 0 < B.domSize (sig.varSort v)
    rw [hnone]
    exact B.domSize_pos (sig.varSort v)

/-- Validity on a union of two domains restricts to validity on each component. -/
theorem valid_restrict {sig : QCSignature} {B : QCStructure sig} {V U : VarSet} {f : Assign}
    (hf : Assign.Valid sig B V f) (hUV : U.subset V) : Assign.Valid sig B U (f.restrict U) := by
  refine ⟨?_, ?_⟩
  · rw [SortedMap.dom_restrict, hf.1]
    apply SortedSet.ext
    intro v
    simp only [SortedSet.mem_inter]
    exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨hUV v hu, hu⟩⟩
  · intro p hp
    exact hf.2 p (List.mem_filter.mp hp).1

/-- Inserting `(v, b)` into a valid assignment on `V` preserves validity on `V.insert v`. -/
theorem valid_insert {sig : QCSignature} {B : QCStructure sig} {V : VarSet} {f : Assign}
    (hf : Assign.Valid sig B V f) {v b : Nat} (hb : b < B.domSize (sig.varSort v)) :
    Assign.Valid sig B (V.insert v) (f.insert v b) := by
  refine ⟨by simp [hf.1], ?_⟩
  intro p hp
  by_cases hpv : p.1 = v
  · have hlk : (f.insert v b).lookup? v = some b := by simp
    have huniq : ∀ {l : List (Nat × Nat)}, l.Pairwise (fun x y => x.1 < y.1) →
        p ∈ l → (l.find? (fun q => q.1 == p.1)).map Prod.snd = some p.2 := by
      intro l; induction l with
      | nil => intro _ h; contradiction
      | cons a as ih =>
        intro hpw hmem; rw [List.pairwise_cons] at hpw
        rcases List.mem_cons.mp hmem with rfl | hmem_as
        · simp
        · simp [beq_false_of_ne (Nat.ne_of_lt (hpw.1 p hmem_as)), ih hpw.2 hmem_as]
    have hlookup_eq : (f.insert v b).lookup? p.1 = some p.2 := huniq (f.insert v b).sorted hp
    rw [hpv, hlk, Option.some.injEq] at hlookup_eq; rw [← hlookup_eq, hpv]; exact hb
  · have haux : ∀ {l : List (Nat × Nat)}, p ∈ SortedMap.insertPair v b l → p.1 ≠ v → p ∈ l := by
      intro l; induction l with
      | nil => intro hm hne; simp only [SortedMap.insertPair, List.mem_singleton] at hm
               exact False.elim (hne (congrArg Prod.fst hm))
      | cons a as ih =>
        intro hm hne; simp only [SortedMap.insertPair] at hm
        rcases Nat.lt_trichotomy v a.1 with h1 | rfl | h1
        · simp only [h1, ↓reduceIte] at hm
          exact (List.mem_cons.mp hm).elim (fun r => False.elim (hne (r ▸ rfl))) id
        · have hlt : ¬ (a.1 < a.1) := Nat.lt_irrefl a.1
          have hm' : p ∈ (a.1, b) :: as := by simpa [hlt] using hm
          exact (List.mem_cons.mp hm').elim (fun r => False.elim (hne (r ▸ rfl))) (List.mem_cons_of_mem a)
        · simp only [Nat.not_lt_of_gt h1, Nat.ne_of_gt h1, ↓reduceIte] at hm
          exact (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun hm' => List.mem_cons_of_mem a (ih hm' hne))
    exact hf.2 p (haux hp hpv)

/-- Erasing `y` from a valid assignment on `V` gives a valid assignment on `V.erase y`. -/
theorem valid_erase {sig : QCSignature} {B : QCStructure sig} {V : VarSet} {f : Assign}
    (hf : Assign.Valid sig B V f) (y : Nat) : Assign.Valid sig B (V.erase y) (f.erase y) :=
  ⟨by rw [SortedMap.dom_erase, hf.1], fun p hp => hf.2 p (List.mem_filter.mp hp).1⟩

/-- Restricting a `ValidEnv` to `V` produces a valid `Assign` on `V`. -/
def ofEnvOn (env : Nat → Nat) (V : VarSet) : Assign :=
  ⟨V.elems.map (fun v => (v, env v)), by
    have h : ∀ {l : List Nat}, l.Pairwise (· < ·) →
        (l.map (fun v => (v, env v))).Pairwise (fun a b => a.1 < b.1) := by
      intro l; induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons x xs ih =>
        intro hp; rw [List.pairwise_cons] at hp; rw [List.map_cons, List.pairwise_cons]
        exact ⟨fun p hp' => by rcases List.mem_map.mp hp' with ⟨y, hy, rfl⟩; exact hp.1 y hy, ih hp.2⟩
    exact h V.sorted⟩

/-- Domain of `ofEnvOn env V` is `V`. -/
@[simp] theorem dom_ofEnvOn (env : Nat → Nat) (V : VarSet) : (ofEnvOn env V).dom = V :=
  SortedSet.ext fun v => by
    change v ∈ (V.elems.map (fun x => (x, env x))).map Prod.fst ↔ v ∈ V.elems; simp [List.mem_map]

/-- Evaluation of `ofEnvOn env V` on `v ∈ V` equals `env v`. -/
@[simp] theorem eval_ofEnvOn_of_mem {env : Nat → Nat} {V : VarSet} {v : Nat} (hv : v ∈ V) :
    Assign.eval (ofEnvOn env V) v = env v := by
  have h : ∀ {l : List Nat}, l.Pairwise (· < ·) → v ∈ l →
      ((l.map (fun x => (x, env x))).find? (fun p => p.1 == v)).map Prod.snd = some (env v) := by
    intro l; induction l with
    | nil => intro _ h'; contradiction
    | cons x xs ih =>
      intro hp hmem; rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp hmem with rfl | h_xs
      · simp
      · have hpred : ((x, env x).1 == v) = false := beq_false_of_ne (Nat.ne_of_lt (hp.1 v h_xs))
        change Option.map Prod.snd (List.find? (fun p => p.1 == v)
          ((x, env x) :: List.map (fun x => (x, env x)) xs)) = some (env v)
        rw [List.find?_cons]; simp only [hpred]; exact ih hp.2 h_xs
  change Option.getD ((V.elems.map (fun x => (x, env x))).find? (fun p => p.1 == v) |>.map Prod.snd) 0 =
    env v
  rw [h V.sorted hv]; rfl

/-- `ofEnvOn env V` is valid whenever `env` is a `ValidEnv`. -/
theorem valid_ofEnvOn {sig : QCSignature} {B : QCStructure sig} {env : Nat → Nat}
    (henv : ValidEnv sig B env) (V : VarSet) : Assign.Valid sig B V (ofEnvOn env V) := by
  refine ⟨dom_ofEnvOn env V, ?_⟩
  intro p hp
  rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
  exact henv v

end Assign

/-- Raw list enumerating all valid assignments over variable list `vs`. -/
def allAssignsList (sig : QCSignature) (B : QCStructure sig) : List Nat → List Assign
  | [] => [SortedMap.empty]
  | v :: vs =>
    (List.range (B.domSize (sig.varSort v))).flatMap fun b =>
      (allAssignsList sig B vs).map fun f => f.insert v b

/-- Canonical `AssignSet` of all valid assignments `V → B`. -/
def allAssigns (sig : QCSignature) (B : QCStructure sig) (V : VarSet) : AssignSet :=
  SortedSet.ofList (allAssignsList sig B V.elems)

private theorem insertPair_cons_lt {Val : Type} (v : Nat) (b : Val) (l : List (Nat × Val))
    (hlt : ∀ p ∈ l, v < p.1) : SortedMap.insertPair v b l = (v, b) :: l := by
  cases l with
  | nil => rfl
  | cons p ps =>
    have h : v < p.1 := hlt p List.mem_cons_self
    simp [SortedMap.insertPair, h]

private theorem mem_allAssignsList {sig : QCSignature} {B : QCStructure sig}
    {l : List Nat} (hl : l.Pairwise (· < ·)) (f : Assign) :
    f ∈ allAssignsList sig B l ↔
      f.pairs.map Prod.fst = l ∧ ∀ p ∈ f.pairs, p.2 < B.domSize (sig.varSort p.1) := by
  induction l generalizing f with
  | nil =>
    simp only [allAssignsList, List.mem_singleton]
    constructor
    · rintro rfl; simp [SortedMap.empty]
    · rintro ⟨hf, _⟩
      cases f with | mk ps sp =>
      cases ps with
      | nil => rfl
      | cons _ _ => simp at hf
  | cons v vs ih =>
    rw [List.pairwise_cons] at hl
    simp only [allAssignsList, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨b, hb, g, hg, rfl⟩
      obtain ⟨hg_dom, hg_bd⟩ := (ih hl.2 g).mp hg
      have hlt_g : ∀ p ∈ g.pairs, v < p.1 := by
        intro p hp
        have hp_fst : p.1 ∈ vs := hg_dom ▸ List.mem_map_of_mem hp
        exact hl.1 p.1 hp_fst
      have hins : (g.insert v b).pairs = (v, b) :: g.pairs :=
        insertPair_cons_lt v b g.pairs hlt_g
      refine ⟨?_, ?_⟩
      · simp [hins, hg_dom]
      · intro p hp
        rw [hins, List.mem_cons] at hp
        rcases hp with rfl | hp_g
        · exact hb
        · exact hg_bd p hp_g
    · rintro ⟨hdom, hbd⟩
      cases f with | mk ps sp =>
      cases ps with
      | nil => simp at hdom
      | cons p0 rest =>
        simp only [List.map_cons, List.cons.injEq] at hdom
        obtain ⟨hp0, hrest⟩ := hdom
        rcases p0 with ⟨k0, b⟩
        dsimp only at hp0
        subst hp0
        rw [List.pairwise_cons] at sp
        let g : Assign := ⟨rest, sp.2⟩
        have hg : g ∈ allAssignsList sig B vs := by
          apply (ih hl.2 g).mpr
          exact ⟨hrest, fun q hq => hbd q (List.mem_cons_of_mem (k0, b) hq)⟩
        refine ⟨b, hbd (k0, b) List.mem_cons_self, g, hg, ?_⟩
        have hins : (g.insert k0 b).pairs = (k0, b) :: rest :=
          insertPair_cons_lt k0 b rest sp.1
        apply SortedMap.ext
        · apply SortedSet.ext
          intro u
          change u ∈ (g.insert k0 b).pairs.map Prod.fst ↔ u ∈ ((k0, b) :: rest).map Prod.fst
          rw [hins]
        · intro u _
          change ((g.insert k0 b).pairs.find? (fun p => p.1 == u)).map Prod.snd =
            (((k0, b) :: rest).find? (fun p => p.1 == u)).map Prod.snd
          rw [hins]

/-- Membership characterization for `allAssigns`: `f ∈ allAssigns sig B V ↔ f.Valid sig B V`. -/
@[simp] theorem mem_allAssigns {sig : QCSignature} {B : QCStructure sig}
    {V : VarSet} {f : Assign} :
    f ∈ allAssigns sig B V ↔ f.Valid sig B V := by
  simp only [allAssigns, SortedSet.mem_ofList]
  rw [mem_allAssignsList V.sorted]
  constructor
  · rintro ⟨hdom, hbd⟩
    refine ⟨?_, hbd⟩
    apply SortedSet.ext
    intro v
    change v ∈ f.pairs.map Prod.fst ↔ v ∈ V.elems
    rw [hdom]
  · rintro ⟨hdom, hbd⟩
    exact ⟨congrArg SortedSet.elems hdom, hbd⟩

/-- `allAssigns sig B V` is always nonempty because every sort universe is nonempty. -/
theorem allAssigns_nonempty (sig : QCSignature) (B : QCStructure sig) (V : VarSet) :
    (allAssigns sig B V).Nonempty := by
  refine ⟨Assign.ofEnvOn (defaultEnv sig) V, mem_allAssigns.mpr ?_⟩
  exact Assign.valid_ofEnvOn (validEnv_defaultEnv sig B) V

/-- Cardinality of `allAssigns sig B V` is bounded by `B.domBound ^ V.card`. -/
theorem card_allAssigns_le (sig : QCSignature) (B : QCStructure sig) (V : VarSet) :
    (allAssigns sig B V).card ≤ B.domBound ^ V.card := by
  have hlen : ∀ (l : List Nat), (allAssignsList sig B l).length ≤ B.domBound ^ l.length := by
    intro l
    induction l with
    | nil => simp [allAssignsList]
    | cons v vs ih =>
      simp only [allAssignsList, List.length_cons, Nat.pow_succ]
      have hflat : ((List.range (B.domSize (sig.varSort v))).flatMap
          (fun b => (allAssignsList sig B vs).map (fun f => f.insert v b))).length ≤
          B.domSize (sig.varSort v) * (allAssignsList sig B vs).length := by
        have hsum : ∀ (xs : List Nat),
            (xs.flatMap (fun b => (allAssignsList sig B vs).map (fun f => f.insert v b))).length =
            xs.length * (allAssignsList sig B vs).length := by
          intro xs
          induction xs with
          | nil => simp
          | cons _ xs ihxs =>
            simp [List.flatMap_cons, List.length_append, List.length_map, ihxs,
              Nat.succ_mul, Nat.add_comm]
        rw [hsum, List.length_range]
        exact Nat.le_refl _
      have h1 : B.domSize (sig.varSort v) * (allAssignsList sig B vs).length ≤
          B.domBound * B.domBound ^ vs.length := by
        exact Nat.mul_le_mul (B.domSize_le (sig.varSort v)) ih
      exact Nat.le_trans hflat (by simpa [Nat.mul_comm] using h1)
  exact Nat.le_trans (SortedSet.card_ofList_le _) (hlen V.elems)

/-- Quantified-conjunctive first-order formulas (non-prenex, arbitrary finite conjunction arity). -/
inductive QCFormula where
  -- Relational atom `R(v₁, ..., v_k)`.
  | atom (rel : Nat) (args : List Nat)
  -- Arbitrary finite-arity conjunction (`conj []` represents `⊤`).
  | conj (children : List QCFormula)
  -- Existential quantification `∃ x, body`.
  | ex (x : Nat) (body : QCFormula)
  -- Universal quantification `∀ y, body`.
  | all (y : Nat) (body : QCFormula)
  deriving Repr

namespace QCFormula

mutual
/-- Structural Boolean equality on `QCFormula`. -/
def beq : QCFormula → QCFormula → Bool
  | .atom r₁ a₁, .atom r₂ a₂ => (r₁ == r₂) && (a₁ == a₂)
  | .conj c₁, .conj c₂ => beqList c₁ c₂
  | .ex x₁ b₁, .ex x₂ b₂ => (x₁ == x₂) && beq b₁ b₂
  | .all y₁ b₁, .all y₂ b₂ => (y₁ == y₂) && beq b₁ b₂
  | _, _ => false

/-- Structural Boolean equality on `List QCFormula`. -/
def beqList : List QCFormula → List QCFormula → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqList xs ys
  | _, _ => false
end

/-- `beq` characterizes syntactic equality on `QCFormula`. -/
theorem beq_eq_true_iff (φ ψ : QCFormula) : beq φ ψ = true ↔ φ = ψ := by
  revert ψ
  refine QCFormula.rec
    (motive_1 := fun φ => ∀ ψ, beq φ ψ = true ↔ φ = ψ)
    (motive_2 := fun l₁ => ∀ l₂, beqList l₁ l₂ = true ↔ l₁ = l₂)
    (fun _ _ ψ => by cases ψ <;> simp [beq])
    (fun _ ih ψ => by cases ψ with | conj c₂ => simp [beq, ih c₂] | _ => simp [beq])
    (fun _ _ ih ψ => by cases ψ with | ex _ b₂ => simp [beq, ih b₂] | _ => simp [beq])
    (fun _ _ ih ψ => by cases ψ with | all _ b₂ => simp [beq, ih b₂] | _ => simp [beq])
    (fun l₂ => by cases l₂ <;> simp [beqList])
    (fun _ _ ih_hd ih_tl l₂ => by
      cases l₂ with | nil => simp [beqList] | cons hd' tl' => simp [beqList, ih_hd hd', ih_tl tl'])
    φ

instance : DecidableEq QCFormula := fun a b =>
  decidable_of_iff (beq a b = true) (beq_eq_true_iff a b)

mutual
/-- Free variable set `free(φ)` of a `QCFormula`. -/
def freeVars : QCFormula → VarSet
  | .atom _ args => SortedSet.ofList args
  | .conj cs => freeVarsList cs
  | .ex x body => (freeVars body).erase x
  | .all y body => (freeVars body).erase y

/-- Union of `freeVars` across a list of conjuncts. -/
def freeVarsList : List QCFormula → VarSet
  | [] => SortedSet.empty
  | c :: cs => (freeVars c).union (freeVarsList cs)
end

mutual
/-- Number of AST nodes `|I_φ|` in a `QCFormula` (`≥ 1`). -/
def nodeCount : QCFormula → Nat
  | .atom _ _ => 1
  | .conj cs => 1 + nodeCountList cs
  | .ex _ body => 1 + nodeCount body
  | .all _ body => 1 + nodeCount body

/-- Sum of `nodeCount` across a list of conjuncts. -/
def nodeCountList : List QCFormula → Nat
  | [] => 0
  | c :: cs => nodeCount c + nodeCountList cs
end

/-- Every `QCFormula` has at least one node. -/
theorem nodeCount_pos (φ : QCFormula) : 0 < φ.nodeCount := by
  cases φ <;> simp [nodeCount] <;> omega

mutual
/-- Width of a `QCFormula`: maximum of `|free(ψ)|` over all subformulas `ψ`. -/
def width : QCFormula → Nat
  | .atom r args => (freeVars (.atom r args)).card
  | .conj cs => max (freeVars (.conj cs)).card (widthList cs)
  | .ex x body => max (freeVars (.ex x body)).card (width body)
  | .all y body => max (freeVars (.all y body)).card (width body)

/-- Maximum `width` across a list of conjuncts. -/
def widthList : List QCFormula → Nat
  | [] => 0
  | c :: cs => max (width c) (widthList cs)
end

/-- `|free(φ)| ≤ width φ`. -/
theorem freeVars_card_le_width (φ : QCFormula) : φ.freeVars.card ≤ φ.width := by
  cases φ <;> simp [width, Nat.le_max_left]

mutual
/-- Maximum relation arity (number of arguments) appearing in atoms of `φ`. -/
def maxArity : QCFormula → Nat
  | .atom _ args => args.length
  | .conj cs => maxArityList cs
  | .ex _ body => maxArity body
  | .all _ body => maxArity body

/-- Maximum relation arity across a list of conjuncts. -/
def maxArityList : List QCFormula → Nat
  | [] => 0
  | c :: cs => max (maxArity c) (maxArityList cs)
end

mutual
/-- Decidable truth evaluation `B, env ⊨ φ` of a `QCFormula` over a nonempty finite structure. -/
def evalQC (sig : QCSignature) (B : QCStructure sig) (env : Nat → Nat) : QCFormula → Bool
  | .atom r args => B.relInterp r (args.map env)
  | .conj cs => evalQCList sig B env cs
  | .ex x body =>
    (List.range (B.domSize (sig.varSort x))).any fun b =>
      evalQC sig B (fun v => if v == x then b else env v) body
  | .all y body =>
    (List.range (B.domSize (sig.varSort y))).all fun b =>
      evalQC sig B (fun v => if v == y then b else env v) body

/-- Conjunction evaluation over a list of conjuncts. -/
def evalQCList (sig : QCSignature) (B : QCStructure sig) (env : Nat → Nat) :
    List QCFormula → Bool
  | [] => true
  | c :: cs => evalQC sig B env c && evalQCList sig B env cs
end

/-- `evalQCList` equals `true` iff every conjunct evaluates to `true`. -/
theorem evalQCList_eq_true {sig : QCSignature} {B : QCStructure sig} {env : Nat → Nat}
    {cs : List QCFormula} :
    evalQCList sig B env cs = true ↔ ∀ c ∈ cs, evalQC sig B env c = true := by
  induction cs with
  | nil => simp [evalQCList]
  | cons c _ ih =>
    simp only [evalQCList, Bool.and_eq_true, ih, List.mem_cons]
    exact ⟨fun ⟨hc, hcs⟩ x hx => hx.elim (· ▸ hc) (hcs x), fun h => ⟨h c (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩⟩

/-- Semantics of `QCFormula` depends only on the assignment to its free variables. -/
theorem evalQC_congr {sig : QCSignature} {B : QCStructure sig} :
    ∀ (φ : QCFormula) (env₁ env₂ : Nat → Nat),
      (∀ v ∈ φ.freeVars, env₁ v = env₂ v) → evalQC sig B env₁ φ = evalQC sig B env₂ φ := by
  refine QCFormula.rec
    (motive_1 := fun φ => ∀ env₁ env₂ : Nat → Nat,
      (∀ v ∈ φ.freeVars, env₁ v = env₂ v) → evalQC sig B env₁ φ = evalQC sig B env₂ φ)
    (motive_2 := fun cs => ∀ env₁ env₂ : Nat → Nat,
      (∀ v ∈ freeVarsList cs, env₁ v = env₂ v) → evalQCList sig B env₁ cs = evalQCList sig B env₂ cs)
    (fun _ args _ _ h => by
      simp only [evalQC]; congr 1
      exact List.map_congr_left fun v hv => h v ((SortedSet.mem_ofList args v).mpr hv))
    (fun _ ih env₁ env₂ h => ih env₁ env₂ h)
    (fun x body ih env₁ env₂ h => by
      simp only [evalQC]; congr 1; funext b; apply ih; intro v hv
      by_cases hvx : v = x
      · subst hvx; simp
      · simp only [beq_false_of_ne hvx]; exact h v ((SortedSet.mem_erase x v body.freeVars).mpr ⟨hvx, hv⟩))
    (fun y body ih env₁ env₂ h => by
      simp only [evalQC]; congr 1; funext b; apply ih; intro v hv
      by_cases hvy : v = y
      · subst hvy; simp
      · simp only [beq_false_of_ne hvy]; exact h v ((SortedSet.mem_erase y v body.freeVars).mpr ⟨hvy, hv⟩))
    (fun _ _ _ => rfl)
    (fun _ _ ihc ihcs env₁ env₂ h => by
      simp only [evalQCList]
      rw [ihc env₁ env₂ (fun v hv => h v ((SortedSet.mem_union _ _ v).mpr (Or.inl hv))),
        ihcs env₁ env₂ (fun v hv => h v ((SortedSet.mem_union _ _ v).mpr (Or.inr hv)))])

/-- Vacuous existential quantification over `x ∉ body.freeVars` equals `body` on nonempty sorts. -/
theorem evalQC_ex_of_not_mem {sig : QCSignature} {B : QCStructure sig} {env : Nat → Nat}
    {x : Nat} {body : QCFormula} (hx : ¬ (x ∈ body.freeVars)) :
    evalQC sig B env (.ex x body) = evalQC sig B env body := by
  have heq : ∀ b, evalQC sig B (fun v => if v == x then b else env v) body = evalQC sig B env body := fun b =>
    evalQC_congr body (fun v => if v == x then b else env v) env fun v hv => by
      have hvx : v ≠ x := fun h => hx (h ▸ hv); simp [beq_false_of_ne hvx]
  cases hres : evalQC sig B env body
  · apply Bool.eq_false_iff.mpr; intro h; simp only [evalQC, List.any_eq_true] at h
    rcases h with ⟨b, _, hb⟩; rw [heq b, hres] at hb; contradiction
  · simp only [evalQC, List.any_eq_true, List.mem_range]
    refine ⟨0, B.domSize_pos (sig.varSort x), ?_⟩; rw [heq 0, hres]

/-- Vacuous universal quantification over `y ∉ body.freeVars` equals `body` on nonempty sorts. -/
theorem evalQC_all_of_not_mem {sig : QCSignature} {B : QCStructure sig} {env : Nat → Nat}
    {y : Nat} {body : QCFormula} (hy : ¬ (y ∈ body.freeVars)) :
    evalQC sig B env (.all y body) = evalQC sig B env body := by
  have heq : ∀ b, evalQC sig B (fun v => if v == y then b else env v) body = evalQC sig B env body := fun b =>
    evalQC_congr body (fun v => if v == y then b else env v) env fun v hv => by
      have hvy : v ≠ y := fun h => hy (h ▸ hv); simp [beq_false_of_ne hvy]
  cases hres : evalQC sig B env body
  · apply Bool.eq_false_iff.mpr; intro h; simp only [evalQC, List.all_eq_true, List.mem_range] at h
    have h0 := h 0 (B.domSize_pos (sig.varSort y)); rw [heq 0, hres] at h0; contradiction
  · simp only [evalQC, List.all_eq_true, List.mem_range]; intro b _; rw [heq b, hres]

end QCFormula

/-! ## Section 3: Tree Paths, 1-Based DFS `LocIdx`, and `substAtLoc` (`φ^{+θ}`) -/

/-- Tree path identifying a subformula occurrence by 0-based child branch indices from root. -/
abbrev TreePath := List Nat

/-- 1-based DFS preorder location index (`1 .. φ.nodeCount`), matching Chen (2014) Example 3.1. -/
abbrev LocIdx := Nat

namespace QCFormula

/-- Checks whether `p : TreePath` points to a valid subformula occurrence in `φ`. -/
def validPath : QCFormula → TreePath → Bool
  | _, [] => true
  | .conj cs, k :: rest =>
    match cs[k]? with
    | some c => validPath c rest
    | none => false
  | .ex _ body, 0 :: rest => validPath body rest
  | .all _ body, 0 :: rest => validPath body rest
  | _, _ => false

/-- Returns the subformula occurrence at `p : TreePath`. -/
def subformulaAtPath : QCFormula → TreePath → QCFormula
  | φ, [] => φ
  | .conj cs, k :: rest =>
    match cs[k]? with
    | some c => subformulaAtPath c rest
    | none => .conj []
  | .ex _ body, 0 :: rest => subformulaAtPath body rest
  | .all _ body, 0 :: rest => subformulaAtPath body rest
  | _, _ => .conj []

mutual
/-- DFS preorder list of all valid `TreePath`s of `φ`. -/
def dfsPaths : QCFormula → List TreePath
  | .atom _ _ => [[]]
  | .conj cs => [] :: dfsPathsList 0 cs
  | .ex _ body => [] :: (dfsPaths body).map (0 :: ·)
  | .all _ body => [] :: (dfsPaths body).map (0 :: ·)

/-- Helper accumulating DFS paths across a list of conjuncts starting at index `idx`. -/
def dfsPathsList (idx : Nat) : List QCFormula → List TreePath
  | [] => []
  | c :: cs => (dfsPaths c).map (idx :: ·) ++ dfsPathsList (idx + 1) cs
end

/-- `dfsPaths φ` has length equal to `φ.nodeCount`. -/
theorem dfsPaths_length (φ : QCFormula) : (dfsPaths φ).length = φ.nodeCount := by
  refine QCFormula.rec
      (motive_1 := fun φ => (dfsPaths φ).length = φ.nodeCount)
      (motive_2 := fun cs => ∀ idx, (dfsPathsList idx cs).length = nodeCountList cs)
      ?_ ?_ ?_ ?_ ?_ ?_ φ
  · intro _ _; rfl
  · intro cs ih; simp [dfsPaths, nodeCount, ih 0]; omega
  · intro _ body ih; simp [dfsPaths, nodeCount, ih]; omega
  · intro _ body ih; simp [dfsPaths, nodeCount, ih]; omega
  · intro _; rfl
  · intro c cs ihc ihcs idx
    simp [dfsPathsList, nodeCountList, ihc, ihcs (idx + 1)]

private theorem mem_dfsPathsList_iff (cs : List QCFormula) (idx : Nat) (p : TreePath) :
    p ∈ dfsPathsList idx cs ↔
      ∃ k rest c, cs[k]? = some c ∧ p = (idx + k) :: rest ∧ rest ∈ dfsPaths c := by
  induction cs generalizing idx with
  | nil => simp [dfsPathsList]
  | cons hd tl ih =>
    simp only [dfsPathsList, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨rest, hrest, rfl⟩ | htl)
      · exact ⟨0, rest, hd, rfl, by simp, hrest⟩
      · have hrec := (ih (idx + 1)).mp htl
        rcases hrec with ⟨k, rest, c, hget, hp, hrest⟩
        exact ⟨k + 1, rest, c, by simpa using hget, by rw [hp, Nat.add_assoc, Nat.add_comm 1 k], hrest⟩
    · rintro ⟨k, rest, c, hget, hp, hrest⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact Or.inl ⟨rest, hrest, by simpa using hp.symm⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hget
        refine Or.inr ((ih (idx + 1)).mpr ⟨k', rest, c, hget, ?_, hrest⟩)
        rw [hp]
        congr 1
        omega

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact hl.imp (fun hne heq => hne (hinj _ _ heq))

/-- Membership in `dfsPaths φ` characterizes `validPath φ p = true`. -/
theorem mem_dfsPaths_iff (φ : QCFormula) : ∀ p : TreePath,
    p ∈ dfsPaths φ ↔ validPath φ p = true := by
  refine QCFormula.rec
      (motive_1 := fun φ => ∀ p : TreePath, p ∈ dfsPaths φ ↔ validPath φ p = true)
      (motive_2 := fun cs => ∀ c ∈ cs, ∀ rest : TreePath,
        rest ∈ dfsPaths c ↔ validPath c rest = true)
      ?_ ?_ ?_ ?_ ?_ ?_ φ
  · intro _ _ p; cases p <;> simp [dfsPaths, validPath]
  · intro cs ih p
    cases p with
    | nil => simp [dfsPaths, validPath]
    | cons k rest =>
      simp only [dfsPaths, List.mem_cons, reduceCtorEq, false_or, validPath]
      rw [mem_dfsPathsList_iff]
      simp only [Nat.zero_add]
      constructor
      · rintro ⟨k', rest', c, hget, heq, hrest⟩
        injection heq with hk hrest_eq
        subst hk; subst hrest_eq
        rw [hget]
        exact (ih c (List.mem_of_getElem? hget) rest).mp hrest
      · cases hget : cs[k]? with
        | none => intro h; contradiction
        | some c =>
          intro hv
          exact ⟨k, rest, c, hget, rfl, (ih c (List.mem_of_getElem? hget) rest).mpr hv⟩
  · intro _ body ih p; cases p with
    | nil => simp [dfsPaths, validPath]
    | cons k rest =>
      cases k with
      | zero => simpa [dfsPaths, validPath] using ih rest
      | succ _ => simp [dfsPaths, validPath]
  · intro _ body ih p; cases p with
    | nil => simp [dfsPaths, validPath]
    | cons k rest =>
      cases k with
      | zero => simpa [dfsPaths, validPath] using ih rest
      | succ _ => simp [dfsPaths, validPath]
  · intro _ h; simp at h
  · intro hd tl ih_hd ih_tl c hc rest
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ih_hd rest
    · exact ih_tl c hc' rest

/-- `dfsPaths φ` contains no duplicate paths. -/
theorem dfsPaths_nodup (φ : QCFormula) : (dfsPaths φ).Nodup := by
  refine QCFormula.rec
      (motive_1 := fun φ => (dfsPaths φ).Nodup)
      (motive_2 := fun cs => ∀ idx, (dfsPathsList idx cs).Nodup)
      ?_ ?_ ?_ ?_ ?_ ?_ φ
  · intro _ _; simp [dfsPaths]
  · intro cs ih; simp only [dfsPaths, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih 0⟩
    rcases (mem_dfsPathsList_iff cs 0 []).mp hmem with ⟨_, _, _, _, hcons, _⟩; contradiction
  · intro _ _ ih; simp only [dfsPaths, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨_, _, h⟩ => by contradiction, nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ih⟩
  · intro _ _ ih; simp only [dfsPaths, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨_, _, h⟩ => by contradiction, nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ih⟩
  · intro _; exact List.nodup_nil
  · intro c cs ihc ihcs idx; simp only [dfsPathsList, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ihc, ihcs (idx + 1), fun p hp1 q hp2 heq => ?_⟩
    rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases (mem_dfsPathsList_iff cs (idx + 1) q).mp hp2 with ⟨k, _, _, _, hq, _⟩
    subst heq; have hhead : idx = idx + 1 + k := (List.cons.inj hq).1; omega

private theorem nodup_getElem_inj {α : Type} {l : List α} (hn : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso; apply hn.1; rw [List.getElem_cons_zero] at heq; rw [heq]
        exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    | succ i' =>
      cases j with
      | zero =>
        exfalso; apply hn.1; rw [List.getElem_cons_zero] at heq; rw [← heq]
        exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
      | succ j' => congr 1; exact ih hn.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by simpa using heq)

/-- Predicate expressing that `i : LocIdx` is a valid 1-based DFS index of `φ`. -/
def ValidLoc (φ : QCFormula) (i : LocIdx) : Prop :=
  1 ≤ i ∧ i ≤ φ.nodeCount

instance (φ : QCFormula) (i : LocIdx) : Decidable (ValidLoc φ i) :=
  inferInstanceAs (Decidable (1 ≤ i ∧ i ≤ φ.nodeCount))

/-- Converts a 1-based `LocIdx` to its `TreePath` if valid. -/
def locToPath? (φ : QCFormula) (i : LocIdx) : Option TreePath :=
  if i = 0 then none else (dfsPaths φ)[i - 1]?

/-- Converts a `TreePath` to its 1-based `LocIdx` if valid. -/
def pathToLoc? (φ : QCFormula) (p : TreePath) : Option LocIdx :=
  let idx := (dfsPaths φ).findIdx (fun q => q == p)
  if idx < (dfsPaths φ).length then some (idx + 1) else none

/-- Root index `1` always maps to the root path `[]`. -/
theorem locToPath?_one (φ : QCFormula) : locToPath? φ 1 = some [] := by
  cases φ <;> simp [locToPath?, dfsPaths]

/-- `pathToLoc? φ []` is always `some 1`. -/
theorem pathToLoc?_nil (φ : QCFormula) : pathToLoc? φ [] = some 1 := by
  have hhead : ∃ rest, dfsPaths φ = [] :: rest := by
    cases φ with
    | atom _ _ => exact ⟨[], rfl⟩
    | conj cs => exact ⟨dfsPathsList 0 cs, rfl⟩
    | ex _ body => exact ⟨(dfsPaths body).map (0 :: ·), rfl⟩
    | all _ body => exact ⟨(dfsPaths body).map (0 :: ·), rfl⟩
  rcases hhead with ⟨rest, h⟩
  simp [pathToLoc?, h, List.findIdx_cons]

private theorem findIdx_getElem_self {α : Type} (l : List α) (p : α → Bool)
    (hlt : l.findIdx p < l.length) : p (l[l.findIdx p]) = true := by
  induction l with
  | nil => simp at hlt
  | cons a as ih =>
    cases hpa : p a
    · have hfind : (a :: as).findIdx p = as.findIdx p + 1 := by
        simp [List.findIdx_cons, hpa]
      have hlt' : as.findIdx p < as.length := by
        rw [hfind, List.length_cons] at hlt
        exact Nat.lt_of_succ_lt_succ hlt
      have hrec := ih hlt'
      simpa [hfind] using hrec
    · simp [List.findIdx_cons, hpa]

/-- Valid 1-based `LocIdx` maps to `some p` with `validPath φ p = true`. -/
theorem locToPath?_eq_some_of_valid {φ : QCFormula} {i : LocIdx} (hi : ValidLoc φ i) :
    ∃ p, locToPath? φ i = some p ∧ validPath φ p = true := by
  obtain ⟨hi1, hi2⟩ := hi
  have hne : i ≠ 0 := Nat.ne_of_gt hi1
  have hlt_nc : i - 1 < φ.nodeCount :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hi1 Nat.zero_lt_one) hi2
  have hlt : i - 1 < (dfsPaths φ).length := by
    rw [dfsPaths_length]; exact hlt_nc
  have hget : (dfsPaths φ)[i - 1]? = some (dfsPaths φ)[i - 1] := List.getElem?_eq_getElem hlt
  refine ⟨(dfsPaths φ)[i - 1], by simp [locToPath?, hne, hget], ?_⟩
  exact (mem_dfsPaths_iff φ _).mp (List.getElem_mem hlt)

/-- Valid `TreePath` maps to `some i` with `ValidLoc φ i` and `locToPath? φ i = some p`. -/
theorem pathToLoc?_eq_some_of_valid {φ : QCFormula} {p : TreePath} (hp : validPath φ p = true) :
    ∃ i, ValidLoc φ i ∧ pathToLoc? φ p = some i ∧ locToPath? φ i = some p := by
  have hmem : p ∈ dfsPaths φ := (mem_dfsPaths_iff φ p).mpr hp
  have hfind_lt : (dfsPaths φ).findIdx (fun q => q == p) < (dfsPaths φ).length :=
    List.findIdx_lt_length_of_exists ⟨p, hmem, beq_self_eq_true p⟩
  let idx := (dfsPaths φ).findIdx (fun q => q == p)
  have hvalid : ValidLoc φ (idx + 1) := by
    refine ⟨Nat.succ_pos idx, ?_⟩
    rw [← dfsPaths_length]
    exact hfind_lt
  have hget : (dfsPaths φ)[idx] = p :=
    beq_iff_eq.mp (findIdx_getElem_self (dfsPaths φ) (fun q => q == p) hfind_lt)
  refine ⟨idx + 1, hvalid, ?_, ?_⟩
  · simp [pathToLoc?, idx, hfind_lt]
  · simp only [locToPath?, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem hfind_lt, hget]

/-- `pathToLoc?` is a left inverse to `locToPath?`. -/
theorem pathToLoc?_of_locToPath? {φ : QCFormula} {i : LocIdx} {p : TreePath}
    (h : locToPath? φ i = some p) : pathToLoc? φ p = some i := by
  by_cases hi0 : i = 0
  · simp [locToPath?, hi0] at h
  · simp only [locToPath?, hi0, ↓reduceIte] at h
    have hlt : i - 1 < (dfsPaths φ).length := by
      cases hget : (dfsPaths φ)[i - 1]? with
      | none => rw [hget] at h; contradiction
      | some q => exact List.getElem?_eq_some_iff.mp hget |>.1
    have hp : (dfsPaths φ)[i - 1] = p := by
      rw [List.getElem?_eq_getElem hlt] at h
      exact Option.some.inj h
    have hmem : p ∈ dfsPaths φ := hp ▸ List.getElem_mem hlt
    have hv : validPath φ p = true := (mem_dfsPaths_iff φ p).mp hmem
    obtain ⟨j, hj, hpj, hlj⟩ := pathToLoc?_eq_some_of_valid hv
    obtain ⟨hj1, hj2⟩ := hj
    have hj0 : j ≠ 0 := Nat.ne_of_gt hj1
    have hj_nc : j - 1 < φ.nodeCount :=
      Nat.lt_of_lt_of_le (Nat.sub_lt hj1 Nat.zero_lt_one) hj2
    have hj_lt : j - 1 < (dfsPaths φ).length := by
      rw [dfsPaths_length]; exact hj_nc
    have hj_eq : (dfsPaths φ)[j - 1] = p := by
      simp only [locToPath?, hj0, ↓reduceIte, List.getElem?_eq_getElem hj_lt, Option.some.injEq] at hlj
      exact hlj
    have hidx_eq : j - 1 = i - 1 :=
      nodup_getElem_inj (dfsPaths_nodup φ) hj_lt hlt (hj_eq.trans hp.symm)
    have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hji : j = i := by
      rw [← Nat.sub_add_cancel hj1, ← Nat.sub_add_cancel hi_pos, hidx_eq]
    rwa [hji] at hpj

/-- Subformula occurrence at DFS location `i`. -/
def subformulaAt (φ : QCFormula) (i : LocIdx) : QCFormula :=
  match locToPath? φ i with
  | some p => subformulaAtPath φ p
  | none => .conj []

/-- `i` is the parent of `j` in `φ` (`i` and `j` valid, and `path(j) = path(i) ++ [k]`). -/
def isParent (φ : QCFormula) (i j : LocIdx) : Bool :=
  match locToPath? φ i, locToPath? φ j with
  | some pi, some pj =>
    match pj.reverse with
    | _ :: revPi => revPi.reverse == pi
    | [] => false
  | _, _ => false

/-- `isParent` characterization in terms of paths. -/
theorem isParent_eq_true_iff {φ : QCFormula} {i j : LocIdx} :
    isParent φ i j = true ↔
      ∃ pi pj k, locToPath? φ i = some pi ∧ locToPath? φ j = some pj ∧ pj = pi ++ [k] := by
  simp only [isParent]
  cases hi : locToPath? φ i with
  | none => simp
  | some pi =>
    cases hj : locToPath? φ j with
    | none => simp
    | some pj =>
      dsimp only
      cases hrev : pj.reverse with
      | nil => have : pj = [] := List.reverse_eq_nil_iff.mp hrev; subst this; simp
      | cons k revPi =>
        simp only [beq_iff_eq]; constructor
        · intro h; refine ⟨pi, pj, k, rfl, rfl, ?_⟩
          have hpj : pj = revPi.reverse ++ [k] := by simpa using congrArg List.reverse hrev
          rwa [h] at hpj
        · rintro ⟨_, _, k', hpi', hpj', hcat⟩
          injection hpi' with hpi_eq; injection hpj' with hpj_eq; subst hpi_eq; subst hpj_eq
          have hrev' : pj.reverse = k' :: pi.reverse := by rw [hcat]; simp
          rw [hrev'] at hrev; injection hrev with _ hr; rw [← hr, List.reverse_reverse]

/-- `i` is an ancestor of `j` (`i ≤_φ j`) in `φ`. -/
def isAncestor (φ : QCFormula) (i j : LocIdx) : Bool :=
  match locToPath? φ i, locToPath? φ j with
  | some pi, some pj => pi.isPrefixOf pj
  | _, _ => false

/-- Strict ancestor relation `i <_φ j`. -/
def isStrictAncestor (φ : QCFormula) (i j : LocIdx) : Bool :=
  isAncestor φ i j && (i != j)

mutual
/-- Replaces each occurrence `p` in `φ` with `φ(p) ∧ θ p` (`φ^{+θ}`). -/
def substAtPath : QCFormula → (TreePath → QCFormula) → QCFormula
  | .atom r args, θ => .conj [.atom r args, θ []]
  | .conj cs, θ => .conj [.conj (substAtPathList 0 cs θ), θ []]
  | .ex x body, θ => .conj [.ex x (substAtPath body (fun q => θ (0 :: q))), θ []]
  | .all y body, θ => .conj [.all y (substAtPath body (fun q => θ (0 :: q))), θ []]

/-- Helper applying `substAtPath` to each child formula in a conjunction starting at index `idx`. -/
def substAtPathList (idx : Nat) : List QCFormula → (TreePath → QCFormula) → List QCFormula
  | [], _ => []
  | c :: cs, θ => substAtPath c (fun q => θ (idx :: q)) :: substAtPathList (idx + 1) cs θ
end

mutual
/-- Conjoins `ψ` at tree path `target` inside `φ^{+θ}` (`φ^{+θ}[target →∧ ψ]`). -/
def substAndConjoinAtPath (φ : QCFormula) (θ : TreePath → QCFormula)
    (target : TreePath) (ψ : QCFormula) : QCFormula :=
  match target with
  | [] => .conj [substAtPath φ θ, ψ]
  | k :: rest =>
    let core := match φ with
      | .atom r args => .atom r args
      | .conj cs => .conj (substAndConjoinAtPathList 0 cs θ k rest ψ)
      | .ex x body =>
        .ex x (if k == 0 then substAndConjoinAtPath body (fun q => θ (0 :: q)) rest ψ
               else substAtPath body (fun q => θ (0 :: q)))
      | .all y body =>
        .all y (if k == 0 then substAndConjoinAtPath body (fun q => θ (0 :: q)) rest ψ
                else substAtPath body (fun q => θ (0 :: q)))
    .conj [core, θ []]

/-- Helper conjoining `ψ` into the `targetIdx`-th child of a conjunction inside `φ^{+θ}`. -/
def substAndConjoinAtPathList (idx : Nat) :
    List QCFormula → (TreePath → QCFormula) → Nat → TreePath → QCFormula → List QCFormula
  | [], _, _, _, _ => []
  | c :: cs, θ, targetIdx, rest, ψ =>
    (if idx == targetIdx then substAndConjoinAtPath c (fun q => θ (idx :: q)) rest ψ
     else substAtPath c (fun q => θ (idx :: q))) ::
      substAndConjoinAtPathList (idx + 1) cs θ targetIdx rest ψ
end

/-- Location-indexed `φ^{+θ}` (`substAtLoc φ θ`). -/
def substAtLoc (φ : QCFormula) (θ : LocIdx → QCFormula) : QCFormula :=
  substAtPath φ fun p => match pathToLoc? φ p with | some i => θ i | none => .conj []

/-- Location-indexed `φ^{+θ}[i →∧ ψ]` (`conjoinAtLocSubst`). -/
def conjoinAtLocSubst (φ : QCFormula) (θ : LocIdx → QCFormula) (i : LocIdx) (ψ : QCFormula) : QCFormula :=
  match locToPath? φ i with
  | some p => substAndConjoinAtPath φ (fun q => match pathToLoc? φ q with | some j => θ j | none => .conj []) p ψ
  | none => substAtLoc φ θ

end QCFormula

/-! ## Section 4: Constraints, Judgements, and `JudgementProof` (Definition 3.3 + `(trivial)`) -/

/-- A constraint `(V, F)` pairing a variable set with a canonical set of assignments. -/
structure Constraint where
  -- Variable set `V`.
  vars : VarSet
  -- Set `F` of assignments on `V`.
  tuples : AssignSet
  deriving DecidableEq, Repr

/-- A judgement `(i, V, F)` located at formula node `i`. -/
structure Judgement where
  -- Formula location index `i ∈ I_φ`.
  loc : LocIdx
  -- Constraint variable set `V`.
  vars : VarSet
  -- Constraint assignment set `F`.
  tuples : AssignSet
  deriving DecidableEq, Repr

namespace Judgement

/-- Whether a judgement has empty assignment set (`F = ∅`). -/
def isEmpty (j : Judgement) : Bool := j.tuples.isEmpty

/-- Width `|V|` of a judgement `(i, V, F)`. -/
def width (j : Judgement) : Nat := j.vars.card

/-- Validity invariant of a judgement relative to `(φ, B)`. -/
def Valid (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (j : Judgement) : Prop :=
  φ.ValidLoc j.loc ∧
    j.vars.subset (φ.subformulaAt j.loc).freeVars ∧
    ∀ f ∈ j.tuples, Assign.Valid sig B j.vars f

end Judgement

/-- Constraint tuples generated by an `(atom)` rule for `R(v₁, ..., v_k)`. -/
def atomConstraint (sig : QCSignature) (B : QCStructure sig) (r : Nat) (args : List Nat) :
    AssignSet :=
  (allAssigns sig B (SortedSet.ofList args)).filter fun f =>
    B.relInterp r (args.map f.eval)

/-- Constraint tuples generated by the sound `(trivial)` base rule `(i, V, B^V)`. -/
def trivialConstraint (sig : QCSignature) (B : QCStructure sig) (V : VarSet) : AssignSet :=
  allAssigns sig B V

/-- Constraint tuples generated by `(projection)` from `(i, V, F)` onto `U ⊆ V`. -/
def projConstraint (sig : QCSignature) (B : QCStructure sig) (U : VarSet) (F : AssignSet) :
    AssignSet :=
  (allAssigns sig B U).filter fun g => F.elems.any fun f => decide (f.restrict U = g)

/-- Constraint tuples generated by `(join)` of `(i, U₁, F₁)` and `(i, U₂, F₂)`. -/
def joinConstraint (sig : QCSignature) (B : QCStructure sig) (U₁ U₂ : VarSet)
    (F₁ F₂ : AssignSet) : AssignSet :=
  (allAssigns sig B (U₁.union U₂)).filter fun f =>
    decide (f.restrict U₁ ∈ F₁) && decide (f.restrict U₂ ∈ F₂)

/-- Constraint tuples generated by `(∀-elimination)` (`ε_y F`) from `(j, V, F)`. -/
def univElimConstraint (sig : QCSignature) (B : QCStructure sig) (y : Nat) (V : VarSet)
    (F : AssignSet) : AssignSet :=
  (allAssigns sig B (V.erase y)).filter fun g =>
    (List.range (B.domSize (sig.varSort y))).all fun b => decide (g.insert y b ∈ F)

/-- Membership in `atomConstraint`. -/
@[simp] theorem mem_atomConstraint {sig : QCSignature} {B : QCStructure sig}
    {r : Nat} {args : List Nat} {f : Assign} :
    f ∈ atomConstraint sig B r args ↔
      Assign.Valid sig B (SortedSet.ofList args) f ∧ B.relInterp r (args.map f.eval) = true := by
  rw [atomConstraint, SortedSet.mem_filter, mem_allAssigns]

/-- Membership in `trivialConstraint`. -/
@[simp] theorem mem_trivialConstraint {sig : QCSignature} {B : QCStructure sig}
    {V : VarSet} {f : Assign} : f ∈ trivialConstraint sig B V ↔ Assign.Valid sig B V f := mem_allAssigns

/-- Membership in `projConstraint`. -/
@[simp] theorem mem_projConstraint {sig : QCSignature} {B : QCStructure sig}
    {U : VarSet} {F : AssignSet} {g : Assign} :
    g ∈ projConstraint sig B U F ↔ Assign.Valid sig B U g ∧ ∃ f ∈ F, f.restrict U = g := by
  rw [projConstraint, SortedSet.mem_filter, mem_allAssigns]; simp only [List.any_eq_true, decide_eq_true_eq]; rfl

/-- Membership in `joinConstraint`. -/
@[simp] theorem mem_joinConstraint {sig : QCSignature} {B : QCStructure sig}
    {U₁ U₂ : VarSet} {F₁ F₂ : AssignSet} {f : Assign} :
    f ∈ joinConstraint sig B U₁ U₂ F₁ F₂ ↔
      Assign.Valid sig B (U₁.union U₂) f ∧ f.restrict U₁ ∈ F₁ ∧ f.restrict U₂ ∈ F₂ := by
  rw [joinConstraint, SortedSet.mem_filter, mem_allAssigns, Bool.and_eq_true]; simp only [decide_eq_true_eq]

/-- Membership in `univElimConstraint`. -/
@[simp] theorem mem_univElimConstraint {sig : QCSignature} {B : QCStructure sig}
    {y : Nat} {V : VarSet} {F : AssignSet} {g : Assign} :
    g ∈ univElimConstraint sig B y V F ↔
      Assign.Valid sig B (V.erase y) g ∧ ∀ b < B.domSize (sig.varSort y), g.insert y b ∈ F := by
  rw [univElimConstraint, SortedSet.mem_filter, mem_allAssigns]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]

/-- Joining two constraints on the same variable set `V` equals their set intersection `F₁ ∩ F₂`. -/
theorem joinConstraint_self {sig : QCSignature} {B : QCStructure sig} {V : VarSet}
    {F₁ F₂ : AssignSet} (h₁ : ∀ f ∈ F₁, Assign.Valid sig B V f) (_h₂ : ∀ f ∈ F₂, Assign.Valid sig B V f) :
    joinConstraint sig B V V F₁ F₂ = F₁.inter F₂ := SortedSet.ext fun f => by
  simp only [mem_joinConstraint, SortedSet.union_self, SortedSet.mem_inter]; constructor
  · rintro ⟨hf, hf₁, hf₂⟩
    have hrs : f.restrict V = f := by simpa [hf.1] using f.restrict_self
    rw [hrs] at hf₁ hf₂; exact ⟨hf₁, hf₂⟩
  · rintro ⟨hf₁, hf₂⟩; have hvf : Assign.Valid sig B V f := h₁ f hf₁
    have hrs : f.restrict V = f := by simpa [hvf.1] using f.restrict_self
    refine ⟨hvf, ?_, ?_⟩ <;> rwa [hrs]

/-- Single derivation step predicate for the QCSP judgement proof system
(Definition 3.3 plus sound `(trivial)` base rule). -/
inductive ValidStep (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (prev : List Judgement) : Judgement → Prop where
  | atom (i r : Nat) (args : List Nat)
      (hi : φ.ValidLoc i)
      (hatom : φ.subformulaAt i = .atom r args) :
      ValidStep φ sig B prev
        ⟨i, SortedSet.ofList args, atomConstraint sig B r args⟩
  | trivial (i : LocIdx) (V : VarSet)
      (hi : φ.ValidLoc i)
      (hsub : V.subset (φ.subformulaAt i).freeVars) :
      ValidStep φ sig B prev ⟨i, V, trivialConstraint sig B V⟩
  | proj (j₀ : Judgement) (U : VarSet)
      (hj₀ : j₀ ∈ prev)
      (hsub : U.subset j₀.vars) :
      ValidStep φ sig B prev ⟨j₀.loc, U, projConstraint sig B U j₀.tuples⟩
  | join (j₁ j₂ : Judgement)
      (hj₁ : j₁ ∈ prev) (hj₂ : j₂ ∈ prev)
      (hloc : j₁.loc = j₂.loc) :
      ValidStep φ sig B prev
        ⟨j₁.loc, j₁.vars.union j₂.vars, joinConstraint sig B j₁.vars j₂.vars j₁.tuples j₂.tuples⟩
  | upwardFlow (i : LocIdx) (j₀ : Judgement)
      (hj₀ : j₀ ∈ prev)
      (hpar : φ.isParent i j₀.loc = true)
      (hsub : j₀.vars.subset (φ.subformulaAt i).freeVars) :
      ValidStep φ sig B prev ⟨i, j₀.vars, j₀.tuples⟩
  | univElim (i y : Nat) (body : QCFormula) (j₀ : Judgement)
      (hj₀ : j₀ ∈ prev)
      (hpar : φ.isParent i j₀.loc = true)
      (hall : φ.subformulaAt i = .all y body)
      (hy : y ∈ j₀.vars) :
      ValidStep φ sig B prev
        ⟨i, j₀.vars.erase y, univElimConstraint sig B y j₀.vars j₀.tuples⟩
  | downwardFlow (jloc : LocIdx) (j₀ : Judgement)
      (hj₀ : j₀ ∈ prev)
      (hpar : φ.isParent j₀.loc jloc = true)
      (hsub : j₀.vars.subset (φ.subformulaAt jloc).freeVars) :
      ValidStep φ sig B prev ⟨jloc, j₀.vars, j₀.tuples⟩

/-- Executable Boolean checker for `ValidStep`. -/
def validStepBool (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (prev : List Judgement) (j : Judgement) : Bool :=
  let atomOk :=
    decide (φ.ValidLoc j.loc) &&
    match φ.subformulaAt j.loc with
    | .atom r args =>
      decide (j.vars = SortedSet.ofList args) && decide (j.tuples = atomConstraint sig B r args)
    | _ => false
  let trivialOk :=
    decide (φ.ValidLoc j.loc) &&
    (j.vars.subsetBool (φ.subformulaAt j.loc).freeVars) &&
    decide (j.tuples = trivialConstraint sig B j.vars)
  let projOk :=
    prev.any fun j₀ =>
      decide (j₀.loc = j.loc) && j.vars.subsetBool j₀.vars &&
      decide (j.tuples = projConstraint sig B j.vars j₀.tuples)
  let joinOk :=
    prev.any fun j₁ => prev.any fun j₂ =>
      decide (j₁.loc = j.loc) && decide (j₂.loc = j.loc) &&
      decide (j.vars = j₁.vars.union j₂.vars) &&
      decide (j.tuples = joinConstraint sig B j₁.vars j₂.vars j₁.tuples j₂.tuples)
  let upwardOk :=
    prev.any fun j₀ =>
      φ.isParent j.loc j₀.loc &&
      decide (j.vars = j₀.vars) &&
      j.vars.subsetBool (φ.subformulaAt j.loc).freeVars &&
      decide (j.tuples = j₀.tuples)
  let univOk :=
    match φ.subformulaAt j.loc with
    | .all y _ =>
      prev.any fun j₀ =>
        φ.isParent j.loc j₀.loc &&
        decide (y ∈ j₀.vars) &&
        decide (j.vars = j₀.vars.erase y) &&
        decide (j.tuples = univElimConstraint sig B y j₀.vars j₀.tuples)
    | _ => false
  let downwardOk :=
    prev.any fun j₀ =>
      φ.isParent j₀.loc j.loc &&
      decide (j.vars = j₀.vars) &&
      j.vars.subsetBool (φ.subformulaAt j.loc).freeVars &&
      decide (j.tuples = j₀.tuples)
  atomOk || trivialOk || projOk || joinOk || upwardOk || univOk || downwardOk

/-- `validStepBool` reflects `ValidStep`. -/
theorem validStepBool_eq_true {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {prev : List Judgement} {j : Judgement} :
    validStepBool φ sig B prev j = true ↔ ValidStep φ sig B prev j := by
  simp only [validStepBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    SortedSet.subsetBool_eq_true, List.any_eq_true]
  constructor
  · rintro ((((((ha | ht) | ⟨j₀, hj₀, ⟨⟨hloc, hsub⟩, htp⟩⟩) |
        ⟨j₁, hj₁, j₂, hj₂, ⟨⟨⟨hloc₁, hloc₂⟩, hvs⟩, htp⟩⟩) |
        ⟨j₀, hj₀, ⟨⟨⟨hpar, hvs⟩, hsub⟩, htp⟩⟩) | hu) |
        ⟨j₀, hj₀, ⟨⟨⟨hpar, hvs⟩, hsub⟩, htp⟩⟩)
    · rcases ha with ⟨hi, hm⟩; revert hm
      cases hatom : φ.subformulaAt j.loc with
      | atom r args =>
        intro hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; rcases hm with ⟨hvs, htp⟩
        cases j; dsimp only at hvs htp; subst hvs; subst htp; exact ValidStep.atom _ r args hi hatom
      | conj _ => intro hm; simp at hm | ex _ _ => intro hm; simp at hm | all _ _ => intro hm; simp at hm
    · rcases ht with ⟨⟨hi, hsub⟩, htp⟩; cases j; dsimp only at htp; subst htp; exact ValidStep.trivial _ _ hi hsub
    · cases j; dsimp only at hloc htp; rw [← hloc]; subst htp; exact ValidStep.proj j₀ _ hj₀ hsub
    · cases j; dsimp only at hloc₁ hloc₂ hvs htp; subst hloc₁; subst hvs; subst htp
      exact ValidStep.join j₁ j₂ hj₁ hj₂ hloc₂.symm
    · cases j; dsimp only at hvs htp; subst hvs; subst htp; exact ValidStep.upwardFlow _ j₀ hj₀ hpar hsub
    · revert hu
      cases hall : φ.subformulaAt j.loc with
      | all y body =>
        intro hu; simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
        rcases hu with ⟨j₀, hj₀, ⟨⟨⟨hpar, hy⟩, hvs⟩, htp⟩⟩
        cases j; dsimp only at hvs htp; subst hvs; subst htp; exact ValidStep.univElim _ y body j₀ hj₀ hpar hall hy
      | atom _ _ => intro hu; simp at hu | conj _ => intro hu; simp at hu | ex _ _ => intro hu; simp at hu
    · cases j; dsimp only at hvs htp; subst hvs; subst htp; exact ValidStep.downwardFlow _ j₀ hj₀ hpar hsub
  · intro hstep; cases hstep with
    | atom _ _ _ hi hatom => left; left; left; left; left; left; exact ⟨hi, by simp [hatom]⟩
    | trivial _ _ hi hsub => left; left; left; left; left; right; exact ⟨⟨hi, hsub⟩, rfl⟩
    | proj j₀ _ hj₀ hsub => left; left; left; left; right; exact ⟨j₀, hj₀, ⟨⟨rfl, hsub⟩, rfl⟩⟩
    | join j₁ j₂ hj₁ hj₂ hloc => left; left; left; right; exact ⟨j₁, hj₁, j₂, hj₂, ⟨⟨⟨rfl, hloc.symm⟩, rfl⟩, rfl⟩⟩
    | upwardFlow _ j₀ hj₀ hpar hsub => left; left; right; exact ⟨j₀, hj₀, ⟨⟨⟨hpar, rfl⟩, hsub⟩, rfl⟩⟩
    | univElim _ _ _ j₀ hj₀ hpar hall hy =>
      left; right; rw [hall]; simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨j₀, hj₀, ⟨⟨⟨hpar, hy⟩, rfl⟩, rfl⟩⟩
    | downwardFlow _ j₀ hj₀ hpar hsub => right; exact ⟨j₀, hj₀, ⟨⟨⟨hpar, rfl⟩, hsub⟩, rfl⟩⟩

instance (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (prev : List Judgement) (j : Judgement) : Decidable (ValidStep φ sig B prev j) :=
  decidable_of_iff (validStepBool φ sig B prev j = true) validStepBool_eq_true

/-- Predicate expressing that `P : List Judgement` is a valid judgement proof on `(φ, B)`. -/
def IsJudgementProof (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (P : List Judgement) : Prop :=
  ∀ (idx : Nat) (h : idx < P.length), ValidStep φ sig B (P.take idx) P[idx]

private def isJudgementProofLoop (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (acc : List Judgement) : List Judgement → Bool
  | [] => true
  | j :: rest => validStepBool φ sig B acc j && isJudgementProofLoop φ sig B (acc ++ [j]) rest

/-- Executable Boolean validator for `IsJudgementProof`. -/
def isJudgementProofBool (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (P : List Judgement) : Bool :=
  isJudgementProofLoop φ sig B [] P

private theorem isJudgementProofLoop_eq_true {φ : QCFormula} {sig : QCSignature}
    {B : QCStructure sig} (acc rest : List Judgement) :
    isJudgementProofLoop φ sig B acc rest = true ↔
      ∀ idx (h : idx < rest.length),
        ValidStep φ sig B (acc ++ rest.take idx) rest[idx] := by
  induction rest generalizing acc with
  | nil => simp [isJudgementProofLoop]
  | cons j tl ih =>
    simp only [isJudgementProofLoop, Bool.and_eq_true, validStepBool_eq_true, ih (acc ++ [j])]
    constructor
    · rintro ⟨hj, htl⟩ idx hlt
      cases idx with
      | zero => simpa using hj
      | succ idx' =>
        have hlt' : idx' < tl.length := Nat.lt_of_succ_lt_succ hlt
        have hstep := htl idx' hlt'
        simpa [List.take_succ_cons, List.append_assoc] using hstep
    · intro h
      refine ⟨by simpa using h 0 (Nat.succ_pos _), ?_⟩
      intro idx' hlt'
      have hstep := h (idx' + 1) (Nat.succ_lt_succ hlt')
      simpa [List.take_succ_cons, List.append_assoc] using hstep

/-- `isJudgementProofBool` reflects `IsJudgementProof`. -/
theorem isJudgementProofBool_eq_true {φ : QCFormula} {sig : QCSignature}
    {B : QCStructure sig} {P : List Judgement} :
    isJudgementProofBool φ sig B P = true ↔ IsJudgementProof φ sig B P := by
  simpa [isJudgementProofBool, IsJudgementProof] using isJudgementProofLoop_eq_true (φ := φ)
    (sig := sig) (B := B) [] P

instance (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (P : List Judgement) :
    Decidable (IsJudgementProof φ sig B P) :=
  decidable_of_iff (isJudgementProofBool φ sig B P = true) isJudgementProofBool_eq_true

/-- Width of a constraint judgement proof (`max |V|` across all judgements). -/
def proofWidth (P : List Judgement) : Nat :=
  P.foldl (fun m j => max m j.vars.card) 0

private theorem foldl_max_ge_init (l : List Judgement) (init : Nat) :
    init ≤ l.foldl (fun m j => max m j.vars.card) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

/-- Every judgement in `P` has variable width at most `proofWidth P`. -/
theorem mem_proofWidth_ge {P : List Judgement} {j : Judgement} (hj : j ∈ P) :
    j.vars.card ≤ proofWidth P := by
  have hgen : ∀ (l : List Judgement) (init : Nat),
      j ∈ l → j.vars.card ≤ l.foldl (fun m x => max m x.vars.card) init := by
    intro l; induction l with
    | nil => intro _ h; contradiction
    | cons _ xs ih =>
      intro _ hmem; simp only [List.foldl_cons]
      exact (List.mem_cons.mp hmem).elim (fun r => r ▸ Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init xs _))
        (ih _)
  exact hgen P 0 hj

/-- `proofWidth` of `P ++ Q` equals `max (proofWidth P) (proofWidth Q)`. -/
theorem proofWidth_append (P Q : List Judgement) :
    proofWidth (P ++ Q) = max (proofWidth P) (proofWidth Q) := by
  have hgen : ∀ (l : List Judgement) (a b : Nat),
      l.foldl (fun m j => max m j.vars.card) (max a b) =
        max a (l.foldl (fun m j => max m j.vars.card) b) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons x _ ih => intro a b; simp only [List.foldl_cons, Nat.max_assoc]; exact ih a (max b x.vars.card)
  simp only [proofWidth, List.foldl_append]
  simpa [Nat.max_zero] using hgen Q (P.foldl (fun m j => max m j.vars.card) 0) 0

/-- Monotonicity of `ValidStep` under lengthening the prefix list. -/
theorem ValidStep.mono {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {p₁ p₂ : List Judgement} {j : Judgement} (hsub : ∀ x ∈ p₁, x ∈ p₂)
    (h : ValidStep φ sig B p₁ j) : ValidStep φ sig B p₂ j := by
  cases h with
  | atom i r args hi hatom => exact ValidStep.atom i r args hi hatom
  | trivial i V hi hV => exact ValidStep.trivial i V hi hV
  | proj j₀ U hj₀ hU => exact ValidStep.proj j₀ U (hsub j₀ hj₀) hU
  | join j₁ j₂ hj₁ hj₂ hloc => exact ValidStep.join j₁ j₂ (hsub j₁ hj₁) (hsub j₂ hj₂) hloc
  | upwardFlow i j₀ hj₀ hpar hV => exact ValidStep.upwardFlow i j₀ (hsub j₀ hj₀) hpar hV
  | univElim i y body j₀ hj₀ hpar hall hy => exact ValidStep.univElim i y body j₀ (hsub j₀ hj₀) hpar hall hy
  | downwardFlow jloc j₀ hj₀ hpar hV => exact ValidStep.downwardFlow jloc j₀ (hsub j₀ hj₀) hpar hV

/-- Empty list is a valid judgement proof. -/
theorem isJudgementProof_nil (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) :
    IsJudgementProof φ sig B [] := fun _ h => by simp at h

/-- Appending one `ValidStep` extends `IsJudgementProof`. -/
theorem isJudgementProof_snoc {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {P : List Judgement} {j : Judgement}
    (hP : IsJudgementProof φ sig B P) (hStep : ValidStep φ sig B P j) :
    IsJudgementProof φ sig B (P ++ [j]) := by
  intro idx hlt; simp only [List.length_append, List.length_singleton] at hlt
  by_cases hlast : idx = P.length
  · subst hlast; simpa using hStep
  · have hlt' : idx < P.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hlast
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt'), List.getElem_append_left hlt']; exact hP idx hlt'

/-- Concatenating two valid judgement proofs preserves `IsJudgementProof`. -/
theorem isJudgementProof_append {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {P Q : List Judgement} (hP : IsJudgementProof φ sig B P) (hQ : IsJudgementProof φ sig B Q) :
    IsJudgementProof φ sig B (P ++ Q) := by
  intro idx hlt; simp only [List.length_append] at hlt
  by_cases hleft : idx < P.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hleft), List.getElem_append_left hleft]; exact hP idx hleft
  · have hge : P.length ≤ idx := Nat.not_lt.mp hleft
    rw [List.take_append, List.take_of_length_le hge, List.getElem_append_right hge]
    exact (hQ (idx - P.length) (by omega)).mono (fun _ hx => List.mem_append_right P hx)

/-- Every prefix of a valid judgement proof is a valid judgement proof. -/
theorem isJudgementProof_take {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {P : List Judgement} (hP : IsJudgementProof φ sig B P) (n : Nat) :
    IsJudgementProof φ sig B (P.take n) := by
  intro idx hlt; rw [List.length_take] at hlt; have hlen := Nat.lt_min.mp hlt
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlen.1), List.getElem_take]; exact hP idx hlen.2

/-- Derivability of a judgement `(i, V, F)` in width at most `k`. -/
def DerivableInWidth (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (k : Nat) (j : Judgement) : Prop :=
  ∃ P : List Judgement, IsJudgementProof φ sig B P ∧ proofWidth P ≤ k ∧ j ∈ P

/-- Unbounded-width derivability of a judgement `(i, V, F)`. -/
def Derivable (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (j : Judgement) : Prop :=
  ∃ P : List Judgement, IsJudgementProof φ sig B P ∧ j ∈ P

private theorem validPath_prefix_of_parent {φ : QCFormula} {i j : LocIdx}
    (hpar : φ.isParent i j = true) : φ.ValidLoc i ∧ φ.ValidLoc j := by
  rcases (QCFormula.isParent_eq_true_iff).mp hpar with ⟨pi, pj, _, hpi, hpj, _⟩
  have hi_mem : pi ∈ φ.dfsPaths := by
    by_cases hi0 : i = 0; · simp [QCFormula.locToPath?, hi0] at hpi
    · simp only [QCFormula.locToPath?, hi0, ↓reduceIte] at hpi; exact List.mem_of_getElem? hpi
  have hj_mem : pj ∈ φ.dfsPaths := by
    by_cases hj0 : j = 0; · simp [QCFormula.locToPath?, hj0] at hpj
    · simp only [QCFormula.locToPath?, hj0, ↓reduceIte] at hpj; exact List.mem_of_getElem? hpj
  obtain ⟨i', hi', hpi', _⟩ := QCFormula.pathToLoc?_eq_some_of_valid ((QCFormula.mem_dfsPaths_iff φ pi).mp hi_mem)
  obtain ⟨j', hj', hpj', _⟩ := QCFormula.pathToLoc?_eq_some_of_valid ((QCFormula.mem_dfsPaths_iff φ pj).mp hj_mem)
  have hii' : i' = i := by rw [QCFormula.pathToLoc?_of_locToPath? hpi] at hpi'; exact Option.some.inj hpi'.symm
  have hjj' : j' = j := by rw [QCFormula.pathToLoc?_of_locToPath? hpj] at hpj'; exact Option.some.inj hpj'.symm
  exact ⟨hii' ▸ hi', hjj' ▸ hj'⟩

/-- Appending suffix `r` to a path inside `φ` descends cleanly into `φ.subformulaAtPath p`. -/
theorem QCFormula.subformulaAtPath_append :
    ∀ (φ : QCFormula) (p r : TreePath), φ.validPath (p ++ r) = true →
      (φ.subformulaAtPath p).validPath r = true ∧
      φ.subformulaAtPath (p ++ r) = (φ.subformulaAtPath p).subformulaAtPath r := by
  intro φ p; induction p generalizing φ with
  | nil => intro _ hv; exact ⟨hv, rfl⟩
  | cons m _ ih =>
    intro r hv; cases φ with
    | atom _ _ => simp [QCFormula.validPath] at hv
    | conj cs =>
      simp only [List.cons_append, QCFormula.validPath, QCFormula.subformulaAtPath] at hv ⊢
      cases hget : cs[m]? with
      | none => rw [hget] at hv; simp at hv | some c => simp only [hget] at hv; exact ih c r hv
    | ex _ b => cases m with | zero => exact ih b r hv | succ _ => simp [QCFormula.validPath] at hv
    | all _ b => cases m with | zero => exact ih b r hv | succ _ => simp [QCFormula.validPath] at hv

/-- If `i` is the parent of `j` and `φ(i) = ∀ y body`, then `φ(j) = body`. -/
theorem subformulaAt_all_child {φ : QCFormula} {i j : LocIdx} {y : Nat} {body : QCFormula}
    (hpar : φ.isParent i j = true) (hall : φ.subformulaAt i = .all y body) : φ.subformulaAt j = body := by
  rcases (QCFormula.isParent_eq_true_iff).mp hpar with ⟨pi, pj, k, hpi, hpj, hcat⟩
  have hpjv : φ.validPath pj = true := by
    rcases QCFormula.locToPath?_eq_some_of_valid (validPath_prefix_of_parent hpar).2 with ⟨p', hp', hvp'⟩
    rw [hp'] at hpj; cases hpj; exact hvp'
  rw [hcat] at hpjv
  have hst := QCFormula.subformulaAtPath_append φ pi [k] hpjv
  simp only [QCFormula.subformulaAt, hpi] at hall; rw [hall] at hst
  cases k with
  | zero => simp only [QCFormula.subformulaAt, hpj, hcat]; exact hst.2
  | succ _ => simp [QCFormula.validPath] at hst

/-- Every judgement appearing in a valid `JudgementProof` satisfies `Judgement.Valid`. -/
theorem valid_of_isJudgementProof {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {P : List Judgement} (hP : IsJudgementProof φ sig B P) : ∀ j ∈ P, j.Valid φ sig B := by
  have hlen : ∀ (n : Nat), n ≤ P.length → ∀ j ∈ P.take n, j.Valid φ sig B := by
    intro n; induction n with
    | zero => intro _ j hj; simp at hj
    | succ n ih =>
      intro hn j hj; have hlt : n < P.length := hn
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.mem_append,
        List.mem_singleton] at hj
      rcases hj with hj_prev | hj_eq
      · exact ih (Nat.le_of_lt hlt) j hj_prev
      · have ih_prev : ∀ x ∈ P.take n, x.Valid φ sig B := ih (Nat.le_of_lt hlt)
        have hstep : ValidStep φ sig B (P.take n) j := hj_eq ▸ hP n hlt
        cases hstep with
        | atom i r args hi hatom =>
          refine ⟨hi, ?_, fun f hf => (mem_atomConstraint.mp hf).1⟩
          simp [hatom, QCFormula.freeVars]; exact SortedSet.subset_refl _
        | trivial i V hi hsub => exact ⟨hi, hsub, fun f hf => mem_trivialConstraint.mp hf⟩
        | proj j₀ U hj₀ hsub =>
          obtain ⟨hloc₀, hfree₀, _⟩ := ih_prev j₀ hj₀
          exact ⟨hloc₀, SortedSet.subset_trans hsub hfree₀, fun g hg => (mem_projConstraint.mp hg).1⟩
        | join j₁ j₂ hj₁ hj₂ hloc =>
          obtain ⟨hloc₁, hfree₁, _⟩ := ih_prev j₁ hj₁; obtain ⟨_, hfree₂, _⟩ := ih_prev j₂ hj₂
          refine ⟨hloc₁, ?_, fun f hf => (mem_joinConstraint.mp hf).1⟩
          rw [← hloc] at hfree₂; exact SortedSet.union_subset hfree₁ hfree₂
        | upwardFlow i j₀ hj₀ hpar hsub =>
          obtain ⟨_, _, hvalid₀⟩ := ih_prev j₀ hj₀; exact ⟨(validPath_prefix_of_parent hpar).1, hsub, hvalid₀⟩
        | univElim i y body j₀ hj₀ hpar hall _ =>
          obtain ⟨_, hfree₀, _⟩ := ih_prev j₀ hj₀
          refine ⟨(validPath_prefix_of_parent hpar).1, ?_, fun g hg => (mem_univElimConstraint.mp hg).1⟩
          rw [hall, QCFormula.freeVars, ← subformulaAt_all_child hpar hall]
          exact fun v hv => let ⟨hvy, hv0⟩ := (SortedSet.mem_erase y v j₀.vars).mp hv
            (SortedSet.mem_erase y v (φ.subformulaAt j₀.loc).freeVars).mpr ⟨hvy, hfree₀ v hv0⟩
        | downwardFlow jloc j₀ hj₀ hpar hsub =>
          obtain ⟨_, _, hvalid₀⟩ := ih_prev j₀ hj₀; exact ⟨(validPath_prefix_of_parent hpar).2, hsub, hvalid₀⟩
  exact fun j hj => hlen P.length (Nat.le_refl _) j (by rw [List.take_length]; exact hj)

/-! ## Section 5: Formula Realization (`Lemma 3.5`), Soundness & Completeness (`Theorem 3.6`) -/

/-- Semantic implication on valid environments. -/
def EnvImp (sig : QCSignature) (B : QCStructure sig) (ψ₁ ψ₂ : QCFormula) : Prop :=
  ∀ env, ValidEnv sig B env → QCFormula.evalQC sig B env ψ₁ = true → QCFormula.evalQC sig B env ψ₂ = true

/-- Every valid assignment `f` on `V` is recovered by `Assign.ofEnvOn f.eval V`. -/
theorem Assign.ofEnvOn_eq_self {sig : QCSignature} {B : QCStructure sig} {V : VarSet} {f : Assign}
    (hf : Assign.Valid sig B V f) : Assign.ofEnvOn f.eval V = f :=
  SortedMap.evalNat_ext (by rw [Assign.dom_ofEnvOn, hf.1]) fun v hv => by
    rw [Assign.dom_ofEnvOn] at hv; exact Assign.eval_ofEnvOn_of_mem hv

/-- Restricting `Assign.ofEnvOn env V` to `U ⊆ V` gives `Assign.ofEnvOn env U`. -/
theorem Assign.ofEnvOn_restrict {env : Nat → Nat} {V U : VarSet} (hsub : U.subset V) :
    (Assign.ofEnvOn env V).restrict U = Assign.ofEnvOn env U := by
  refine SortedMap.evalNat_ext ?_ fun v hv => ?_
  · rw [SortedMap.dom_restrict, Assign.dom_ofEnvOn, Assign.dom_ofEnvOn]
    exact SortedSet.ext fun v => ⟨fun h => ((SortedSet.mem_inter _ _ _).mp h).2,
      fun hu => (SortedSet.mem_inter _ _ _).mpr ⟨hsub v hu, hu⟩⟩
  · rw [SortedMap.dom_restrict, Assign.dom_ofEnvOn, SortedSet.mem_inter] at hv
    change SortedMap.evalNat ((Assign.ofEnvOn env V).restrict U) v = SortedMap.evalNat (Assign.ofEnvOn env U) v
    simp only [SortedMap.evalNat, SortedMap.lookup_restrict_of_mem hv.2]
    exact (Assign.eval_ofEnvOn_of_mem (hsub v hv.2)).trans (Assign.eval_ofEnvOn_of_mem hv.2).symm

/-- Updating `env` at `y ∈ V` corresponds to `insert y b` on `Assign.ofEnvOn env (V.erase y)`. -/
theorem Assign.ofEnvOn_update_insert {env : Nat → Nat} {V : VarSet} {y b : Nat} (hy : y ∈ V) :
    Assign.ofEnvOn (fun v => if v == y then b else env v) V = (Assign.ofEnvOn env (V.erase y)).insert y b := by
  refine SortedMap.evalNat_ext ?_ fun v hv => ?_
  · rw [Assign.dom_ofEnvOn, SortedMap.dom_insert, Assign.dom_ofEnvOn]
    exact SortedSet.ext fun v => by
      simp only [SortedSet.mem_insert, SortedSet.mem_erase]
      exact ⟨fun hv => if hvy : v = y then Or.inl hvy else Or.inr ⟨hvy, hv⟩,
        fun h => by rcases h with rfl | ⟨_, hv⟩ <;> assumption⟩
  · rw [Assign.dom_ofEnvOn] at hv
    change SortedMap.evalNat (Assign.ofEnvOn (fun u => if u == y then b else env u) V) v =
      SortedMap.evalNat ((Assign.ofEnvOn env (V.erase y)).insert y b) v
    rw [SortedMap.evalNat_insert]
    change Assign.eval (Assign.ofEnvOn (fun u => if u == y then b else env u) V) v = _
    rw [Assign.eval_ofEnvOn_of_mem hv]
    by_cases hvy : v = y
    · subst hvy; simp
    · simp only [hvy, ↓reduceIte, beq_false_of_ne hvy, Bool.false_eq_true]
      exact (Assign.eval_ofEnvOn_of_mem ((SortedSet.mem_erase y v V).mpr ⟨hvy, hv⟩)).symm

/-- Root-child correspondence on `validPath` and `subformulaAtPath`. -/
theorem QCFormula.validPath_cons_of_child {φ c : QCFormula} {k : Nat}
    (hv : φ.validPath [k] = true) (hsub : φ.subformulaAtPath [k] = c) (p : TreePath) :
    φ.validPath (k :: p) = c.validPath p ∧ φ.subformulaAtPath (k :: p) = c.subformulaAtPath p := by
  cases φ with
  | atom _ _ => simp [QCFormula.validPath] at hv
  | conj cs =>
    cases hget : cs[k]? with
    | none => simp [QCFormula.validPath, hget] at hv
    | some _ => simp only [QCFormula.subformulaAtPath, hget] at hsub; subst hsub
                simp [QCFormula.validPath, QCFormula.subformulaAtPath, hget]
  | ex _ body =>
    cases k with
    | zero => simp only [QCFormula.subformulaAtPath] at hsub; subst hsub
              simp [QCFormula.validPath, QCFormula.subformulaAtPath]
    | succ _ => simp [QCFormula.validPath] at hv
  | all _ body =>
    cases k with
    | zero =>
      simp only [QCFormula.subformulaAtPath] at hsub; subst hsub
      simp [QCFormula.validPath, QCFormula.subformulaAtPath]
    | succ _ => simp [QCFormula.validPath] at hv

/-- Lifts a `LocIdx` from child subformula `c` at branch `k` into parent formula `φ`. -/
def liftLoc (φ : QCFormula) (k : Nat) (c : QCFormula) (i : LocIdx) : LocIdx :=
  match c.locToPath? i with | some p => (φ.pathToLoc? (k :: p)).getD 0 | none => 0

/-- Lifts a `Judgement` from child subformula `c` at branch `k` into parent formula `φ`. -/
def liftJudgement (φ : QCFormula) (k : Nat) (c : QCFormula) (j : Judgement) : Judgement :=
  ⟨liftLoc φ k c j.loc, j.vars, j.tuples⟩

/-- Specifications of `liftLoc` on a valid location of child `c`. -/
theorem liftLoc_spec {φ c : QCFormula} {k : Nat}
    (hv : φ.validPath [k] = true) (hsub : φ.subformulaAtPath [k] = c)
    {i : LocIdx} (hi : c.ValidLoc i) :
    ∃ pi, c.locToPath? i = some pi ∧ φ.ValidLoc (liftLoc φ k c i) ∧
      φ.locToPath? (liftLoc φ k c i) = some (k :: pi) ∧
      φ.subformulaAt (liftLoc φ k c i) = c.subformulaAt i := by
  rcases QCFormula.locToPath?_eq_some_of_valid hi with ⟨pi, hpi, hvpi⟩
  have hvp' : φ.validPath (k :: pi) = true := by rw [(QCFormula.validPath_cons_of_child hv hsub pi).1, hvpi]
  rcases QCFormula.pathToLoc?_eq_some_of_valid hvp' with ⟨li, hli, hpli, hlpi⟩
  have hlift : liftLoc φ k c i = li := by simp [liftLoc, hpi, hpli]
  refine ⟨pi, hpi, hlift ▸ hli, hlift ▸ hlpi, ?_⟩
  simp only [QCFormula.subformulaAt, hlift ▸ hlpi, hpi]; exact (QCFormula.validPath_cons_of_child hv hsub pi).2

/-- Lifting preserves `isParent` between child locations. -/
theorem isParent_liftLoc {φ c : QCFormula} {k : Nat}
    (hv : φ.validPath [k] = true) (hsub : φ.subformulaAtPath [k] = c)
    {i j : LocIdx} (hpar : c.isParent i j = true) :
    φ.isParent (liftLoc φ k c i) (liftLoc φ k c j) = true := by
  rcases (QCFormula.isParent_eq_true_iff).mp hpar with ⟨pi, pj, m, hpi, hpj, hcat⟩
  obtain ⟨pi', hpi', _, hpli', _⟩ := liftLoc_spec hv hsub (validPath_prefix_of_parent hpar).1
  obtain ⟨pj', hpj', _, hplj', _⟩ := liftLoc_spec hv hsub (validPath_prefix_of_parent hpar).2
  rw [hpi'] at hpi; injection hpi with hpeq; subst hpeq
  rw [hpj'] at hpj; injection hpj with hqeq; subst hqeq
  exact (QCFormula.isParent_eq_true_iff).mpr ⟨k :: pi', k :: pj', m, hpli', hplj', by simp [hcat]⟩

/-- Parent root `1` is the parent of `liftLoc φ k c 1`. -/
theorem isParent_one_liftLoc_one {φ c : QCFormula} {k : Nat}
    (hv : φ.validPath [k] = true) (hsub : φ.subformulaAtPath [k] = c) :
    φ.isParent 1 (liftLoc φ k c 1) = true := by
  obtain ⟨p1, hp1, _, hpl1, _⟩ := liftLoc_spec hv hsub ⟨Nat.le_refl 1, c.nodeCount_pos⟩
  rw [QCFormula.locToPath?_one] at hp1; injection hp1 with heq; subst heq
  exact (QCFormula.isParent_eq_true_iff).mpr ⟨[], [k], k, QCFormula.locToPath?_one φ, hpl1, rfl⟩

/-- Mapping a function over judgements that preserves `.vars` preserves `proofWidth`. -/
theorem proofWidth_map_vars (P : List Judgement) (f : Judgement → Judgement)
    (hvars : ∀ j, (f j).vars = j.vars) : proofWidth (P.map f) = proofWidth P := by
  have hgen : ∀ (l : List Judgement) (init : Nat),
      (l.map f).foldl (fun m j => max m j.vars.card) init = l.foldl (fun m j => max m j.vars.card) init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a _ ih => intro init; simp only [List.map_cons, List.foldl_cons, hvars a]; exact ih _
  exact hgen P 0

/-- Lifting a valid `JudgementProof` from child `c` into parent `φ` preserves proof validity and width. -/
theorem isJudgementProof_lift {φ c : QCFormula} {k : Nat} {sig : QCSignature}
    {B : QCStructure sig} {P : List Judgement}
    (hv : φ.validPath [k] = true) (hsub : φ.subformulaAtPath [k] = c)
    (hP : IsJudgementProof c sig B P) :
    IsJudgementProof φ sig B (P.map (liftJudgement φ k c)) ∧
      proofWidth (P.map (liftJudgement φ k c)) ≤ proofWidth P := by
  refine ⟨?_, Nat.le_of_eq (proofWidth_map_vars P (liftJudgement φ k c) (fun _ => rfl))⟩
  intro idx hlt; rw [List.length_map] at hlt; rw [List.getElem_map]
  have hstep : ValidStep c sig B (P.take idx) P[idx] := hP idx hlt
  rw [← List.map_take]; generalize P[idx] = cur at hstep ⊢
  cases hstep with
  | atom i r args hi hatom =>
    obtain ⟨_, _, hvi', _, hsi'⟩ := liftLoc_spec hv hsub hi
    exact ValidStep.atom (liftLoc φ k c i) r args hvi' (hsi'.trans hatom)
  | trivial i V hi hsubV =>
    obtain ⟨_, _, hvi', _, hsi'⟩ := liftLoc_spec hv hsub hi
    exact ValidStep.trivial (liftLoc φ k c i) V hvi' (hsi' ▸ hsubV)
  | proj j₀ U hj₀ hsubU => exact ValidStep.proj (liftJudgement φ k c j₀) U (List.mem_map_of_mem hj₀) hsubU
  | join j₁ j₂ hj₁ hj₂ hloc =>
    exact ValidStep.join (liftJudgement φ k c j₁) (liftJudgement φ k c j₂)
      (List.mem_map_of_mem hj₁) (List.mem_map_of_mem hj₂) (by simp [liftJudgement, hloc])
  | upwardFlow i j₀ hj₀ hpar hsubV =>
    obtain ⟨_, _, _, _, hsi'⟩ := liftLoc_spec hv hsub (validPath_prefix_of_parent hpar).1
    exact ValidStep.upwardFlow (liftLoc φ k c i) (liftJudgement φ k c j₀)
      (List.mem_map_of_mem hj₀) (isParent_liftLoc hv hsub hpar) (hsi' ▸ hsubV)
  | univElim i y body j₀ hj₀ hpar hall hy =>
    obtain ⟨_, _, _, _, hsi'⟩ := liftLoc_spec hv hsub (validPath_prefix_of_parent hpar).1
    exact ValidStep.univElim (liftLoc φ k c i) y body (liftJudgement φ k c j₀)
      (List.mem_map_of_mem hj₀) (isParent_liftLoc hv hsub hpar) (hsi'.trans hall) hy
  | downwardFlow jloc j₀ hj₀ hpar hsubV =>
    obtain ⟨_, _, _, _, hsj'⟩ := liftLoc_spec hv hsub (validPath_prefix_of_parent hpar).2
    exact ValidStep.downwardFlow (liftLoc φ k c jloc) (liftJudgement φ k c j₀)
      (List.mem_map_of_mem hj₀) (isParent_liftLoc hv hsub hpar) (hsj' ▸ hsubV)

/-- Wraps `ψ` in existential quantifiers for all variables in `vs`. -/
def exVars (vs : List Nat) (ψ : QCFormula) : QCFormula := vs.foldr QCFormula.ex ψ

/-- Free variables of `exVars vs ψ` are those of `ψ` not in `vs`. -/
theorem freeVars_exVars (vs : List Nat) (ψ : QCFormula) (v : Nat) :
    v ∈ (exVars vs ψ).freeVars ↔ v ∈ ψ.freeVars ∧ ¬ (v ∈ vs) := by
  induction vs with
  | nil => simp [exVars]
  | cons x xs ih =>
    simp only [exVars, List.foldr_cons, QCFormula.freeVars, SortedSet.mem_erase, List.mem_cons, not_or]
    have ih' := ih; simp only [exVars] at ih'; rw [ih']
    exact ⟨fun ⟨hx, hp, hxs⟩ => ⟨hp, hx, hxs⟩, fun ⟨hp, hx, hxs⟩ => ⟨hx, hp, hxs⟩⟩

/-- Every valid environment satisfies `exVars vs ψ` whenever it satisfies `ψ`. -/
theorem envImp_exVars {sig : QCSignature} {B : QCStructure sig} (vs : List Nat) (ψ : QCFormula) :
    EnvImp sig B ψ (exVars vs ψ) := by
  induction vs with
  | nil => intro _ _ h; exact h
  | cons x xs ih =>
    intro env henv hψ
    simp only [exVars, List.foldr_cons, QCFormula.evalQC, List.any_eq_true, List.mem_range]
    refine ⟨env x, henv x, ?_⟩
    have heq : (fun v => if v == x then env x else env v) = env := by
      funext v; split <;> simp_all [beq_iff_eq]
    rw [heq]; exact ih env henv hψ

/-- Semantic characterization of `evalQC sig B env (exVars vs ψ)`. -/
theorem evalQC_exVars_iff {sig : QCSignature} {B : QCStructure sig} (vs : List Nat) (ψ : QCFormula) :
    ∀ env, ValidEnv sig B env →
      (QCFormula.evalQC sig B env (exVars vs ψ) = true ↔
        ∃ env', ValidEnv sig B env' ∧ (∀ u, ¬ (u ∈ vs) → env' u = env u) ∧
          QCFormula.evalQC sig B env' ψ = true) := by
  induction vs with
  | nil =>
    intro env henv; simp only [exVars, List.foldr_nil]
    exact ⟨fun h => ⟨env, henv, fun _ _ => rfl, h⟩, fun ⟨env', _, hagree, h⟩ => by
      have : env' = env := funext fun u => hagree u (by simp); rwa [this] at h⟩
  | cons x xs ih =>
    intro env henv
    simp only [exVars, List.foldr_cons, QCFormula.evalQC, List.any_eq_true, List.mem_range,
      List.mem_cons, not_or]
    constructor
    · rintro ⟨b, hb, hrec⟩
      obtain ⟨env', henv', hagree, hψ⟩ := (ih _ (validEnv_update henv hb)).mp hrec
      exact ⟨env', henv', fun u ⟨hux, huxs⟩ => by rw [hagree u huxs]; simp [beq_false_of_ne hux], hψ⟩
    · rintro ⟨env', henv', hagree, hψ⟩
      refine ⟨env' x, henv' x, (ih _ (validEnv_update henv (henv' x))).mpr ⟨env', henv', ?_, hψ⟩⟩
      intro u huxs; by_cases hux : u = x
      · subst hux; simp
      · simp [beq_false_of_ne hux, hagree u ⟨hux, huxs⟩]

/-- Equivalence of `substAtPath` and `substAndConjoinAtPath ... (.conj [])`. -/
theorem evalQC_substAndConjoin_top_eq {sig : QCSignature} {B : QCStructure sig} :
    ∀ (p : TreePath) (φ : QCFormula) (θ : TreePath → QCFormula) (env : Nat → Nat),
      QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ p (.conj [])) =
        QCFormula.evalQC sig B env (φ.substAtPath θ) := by
  intro p
  induction p with
  | nil =>
    intro φ θ env
    simp [QCFormula.substAndConjoinAtPath, QCFormula.evalQC, QCFormula.evalQCList]
  | cons k rest ih =>
    refine QCFormula.rec
      (motive_1 := fun ψ => ∀ θ env, QCFormula.evalQC sig B env
        (ψ.substAndConjoinAtPath θ (k :: rest) (.conj [])) = QCFormula.evalQC sig B env (ψ.substAtPath θ))
      (motive_2 := fun cs => ∀ idx θ env, QCFormula.evalQCList sig B env
        (QCFormula.substAndConjoinAtPathList idx cs θ k rest (.conj [])) =
        QCFormula.evalQCList sig B env (QCFormula.substAtPathList idx cs θ))
      (fun _ _ _ _ => rfl)
      (fun cs ihc θ env => by simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath,
        QCFormula.evalQC, QCFormula.evalQCList, ihc 0 θ env])
      (fun x body _ θ env => by
        simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList]
        by_cases hk : k = 0
        · subst hk; simp only [beq_self_eq_true, ↓reduceIte]; congr 2; funext b; exact ih body _ _
        · simp [beq_false_of_ne hk])
      (fun y body _ θ env => by
        simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList]
        by_cases hk : k = 0
        · subst hk; simp only [beq_self_eq_true, ↓reduceIte]; congr 2; funext b; exact ih body _ _
        · simp [beq_false_of_ne hk])
      (fun _ _ _ => rfl)
      (fun hd tl _ ihtl idx θ env => by
        simp only [QCFormula.substAndConjoinAtPathList, QCFormula.substAtPathList,
          QCFormula.evalQCList, ihtl (idx + 1) θ env]
        by_cases hidx : idx = k
        · subst hidx; simp [ih hd (fun q => θ (idx :: q)) env]
        · simp [beq_false_of_ne hidx])

private theorem substAndConjoinAtPathList_gt (cs : List QCFormula) (idx k : Nat)
    (θ : TreePath → QCFormula) (r : TreePath) (ψ : QCFormula) (hlt : k < idx) :
    QCFormula.substAndConjoinAtPathList idx cs θ k r ψ = QCFormula.substAtPathList idx cs θ := by
  induction cs generalizing idx with
  | nil => rfl
  | cons _ _ ih =>
    simp only [QCFormula.substAndConjoinAtPathList, QCFormula.substAtPathList,
      beq_false_of_ne (Nat.ne_of_gt hlt), Bool.false_eq_true, ↓reduceIte, ih (idx + 1) (Nat.lt_succ_of_lt hlt)]

/-- Generic prefix context lifting for `substAndConjoinAtPath`. -/
theorem substAndConjoinAtPath_prefix_lift {sig : QCSignature} {B : QCStructure sig}
    {r₁ r₂ : TreePath} {ψ₁ ψ₂ : QCFormula} :
    ∀ (p : TreePath) (φ : QCFormula) (θ : TreePath → QCFormula),
      φ.validPath p = true →
      EnvImp sig B
        ((φ.subformulaAtPath p).substAndConjoinAtPath (fun q => θ (p ++ q)) r₁ ψ₁)
        ((φ.subformulaAtPath p).substAndConjoinAtPath (fun q => θ (p ++ q)) r₂ ψ₂) →
      EnvImp sig B (φ.substAndConjoinAtPath θ (p ++ r₁) ψ₁)
        (φ.substAndConjoinAtPath θ (p ++ r₂) ψ₂) := by
  intro p; induction p with
  | nil =>
    intro φ θ _ hloc env henv h
    dsimp only [QCFormula.subformulaAtPath, List.nil_append] at hloc ⊢; exact hloc env henv h
  | cons k rest ih =>
    refine QCFormula.rec
      (motive_1 := fun ψ => ∀ θ, ψ.validPath (k :: rest) = true →
        EnvImp sig B
          ((ψ.subformulaAtPath (k :: rest)).substAndConjoinAtPath (fun q => θ ((k :: rest) ++ q)) r₁ ψ₁)
          ((ψ.subformulaAtPath (k :: rest)).substAndConjoinAtPath (fun q => θ ((k :: rest) ++ q)) r₂ ψ₂) →
        EnvImp sig B (ψ.substAndConjoinAtPath θ ((k :: rest) ++ r₁) ψ₁)
          (ψ.substAndConjoinAtPath θ ((k :: rest) ++ r₂) ψ₂))
      (motive_2 := fun cs => ∀ idx θ,
        (∃ c, cs[k - idx]? = some c ∧ idx ≤ k ∧ c.validPath rest = true ∧
          EnvImp sig B
            ((c.subformulaAtPath rest).substAndConjoinAtPath (fun q => θ ((k :: rest) ++ q)) r₁ ψ₁)
            ((c.subformulaAtPath rest).substAndConjoinAtPath (fun q => θ ((k :: rest) ++ q)) r₂ ψ₂)) →
        ∀ env, ValidEnv sig B env →
          QCFormula.evalQCList sig B env (QCFormula.substAndConjoinAtPathList idx cs θ k (rest ++ r₁) ψ₁) = true →
          QCFormula.evalQCList sig B env (QCFormula.substAndConjoinAtPathList idx cs θ k (rest ++ r₂) ψ₂) = true)
      (fun _ _ _ hv => by simp [QCFormula.validPath] at hv)
      (fun cs ihc θ hv hloc env henv h => by
        simp only [QCFormula.validPath, QCFormula.subformulaAtPath] at hv hloc
        cases hget : cs[k]? with
        | none => rw [hget] at hv; simp at hv
        | some c =>
          rw [hget] at hv hloc; simp only [List.cons_append, QCFormula.substAndConjoinAtPath, QCFormula.evalQC,
            QCFormula.evalQCList, Bool.and_eq_true, Bool.and_true] at h ⊢
          exact ⟨ihc 0 θ ⟨c, by simpa using hget, Nat.zero_le k, hv, hloc⟩ env henv h.1, h.2⟩)
      (fun x body _ θ hv hloc env henv h => by
        cases k with | succ _ => simp [QCFormula.validPath] at hv | zero =>
          simp only [QCFormula.validPath, QCFormula.subformulaAtPath] at hv hloc
          simp only [List.cons_append, QCFormula.substAndConjoinAtPath, QCFormula.evalQC, QCFormula.evalQCList,
            beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.and_true, List.any_eq_true, List.mem_range] at h ⊢
          rcases h.1 with ⟨b, hb, hbody⟩
          exact ⟨⟨b, hb, ih body _ hv hloc _ (validEnv_update henv hb) hbody⟩, h.2⟩)
      (fun y body _ θ hv hloc env henv h => by
        cases k with | succ _ => simp [QCFormula.validPath] at hv | zero =>
          simp only [QCFormula.validPath, QCFormula.subformulaAtPath] at hv hloc
          simp only [List.cons_append, QCFormula.substAndConjoinAtPath, QCFormula.evalQC, QCFormula.evalQCList,
            beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.and_true, List.all_eq_true, List.mem_range] at h ⊢
          exact ⟨fun b hb => ih body _ hv hloc _ (validEnv_update henv hb) (h.1 b hb), h.2⟩)
      (fun _ _ ⟨_, hget, _⟩ => by simp at hget)
      (fun hd tl _ ihtl idx θ ⟨c, hget, hle, hvc, hloc⟩ env henv h => by
        simp only [QCFormula.substAndConjoinAtPathList, QCFormula.evalQCList, Bool.and_eq_true] at h ⊢
        by_cases hidx : idx = k
        · subst hidx; simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
          rcases hget with rfl; simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
          refine ⟨ih hd _ hvc hloc env henv h.1, ?_⟩
          simpa only [substAndConjoinAtPathList_gt tl (idx + 1) idx θ _ _ (Nat.lt_succ_self idx)] using h.2
        · have hlt : idx < k := Nat.lt_of_le_of_ne hle hidx
          have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ] at hget
          simp only [beq_false_of_ne hidx, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ⟨h.1, ihtl (idx + 1) θ ⟨c, hget, hlt, hvc, hloc⟩ env henv h.2⟩)

private theorem substAtPathList_override_nil (cs : List QCFormula) (idx : Nat)
    (θ : TreePath → QCFormula) (ψ₁ : QCFormula) :
    QCFormula.substAtPathList idx cs
      (fun q => if q == ([] : TreePath) then .conj [θ q, ψ₁] else θ q) =
    QCFormula.substAtPathList idx cs θ := by
  induction cs generalizing idx with
  | nil => rfl
  | cons _ _ ih => simp only [QCFormula.substAtPathList, ih (idx + 1)]; rfl

/-- Splitting and joining `θ` at path `p` for `(join)`. -/
theorem substAtPath_override_join {sig : QCSignature} {B : QCStructure sig} (ψ₁ ψ₂ : QCFormula) :
    ∀ (p : TreePath) (φ : QCFormula) (θ : TreePath → QCFormula) (env : Nat → Nat),
      let θ' := fun q => if q == p then .conj [θ q, ψ₁] else θ q
      QCFormula.evalQC sig B env (φ.substAtPath θ') =
        QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ p ψ₁) ∧
      QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ' p ψ₂) =
        QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ p (.conj [ψ₁, ψ₂])) := by
  intro p; induction p with
  | nil =>
    intro φ θ env; cases φ with
    | atom _ _ => simp [QCFormula.substAtPath, QCFormula.substAndConjoinAtPath, QCFormula.evalQC,
        QCFormula.evalQCList, Bool.and_assoc]
    | conj cs =>
      dsimp only; simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath, QCFormula.evalQC,
        QCFormula.evalQCList]
      rw [substAtPathList_override_nil]; simp [QCFormula.evalQC, QCFormula.evalQCList, Bool.and_assoc]
    | ex _ _ => simp [QCFormula.substAtPath, QCFormula.substAndConjoinAtPath, QCFormula.evalQC,
        QCFormula.evalQCList, Bool.and_assoc]
    | all _ _ => simp [QCFormula.substAtPath, QCFormula.substAndConjoinAtPath, QCFormula.evalQC,
        QCFormula.evalQCList, Bool.and_assoc]
  | cons k rest ih =>
    have hshift : ∀ (m : Nat) (θ : TreePath → QCFormula),
        (fun q => if (m :: q) == (k :: rest) then .conj [θ (m :: q), ψ₁] else θ (m :: q)) =
        if m == k then (fun q => if q == rest then .conj [θ (m :: q), ψ₁] else θ (m :: q))
        else (fun q => θ (m :: q)) := by
      intro m θ; funext q; by_cases h : m = k
      · subst h; have hb : ((m :: q) == (m :: rest)) = (q == rest) := by simp
        simp [hb]
      · have hb : ((m :: q) == (k :: rest)) = false := by simp [h]
        simp [beq_false_of_ne h, hb]
    refine QCFormula.rec
      (motive_1 := fun φ => ∀ θ env,
        let θ' := fun q => if q == (k :: rest) then .conj [θ q, ψ₁] else θ q
        QCFormula.evalQC sig B env (φ.substAtPath θ') =
          QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ (k :: rest) ψ₁) ∧
        QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ' (k :: rest) ψ₂) =
          QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ (k :: rest) (.conj [ψ₁, ψ₂])))
      (motive_2 := fun cs => ∀ idx θ env,
        let θ' := fun q => if q == (k :: rest) then .conj [θ q, ψ₁] else θ q
        QCFormula.evalQCList sig B env (QCFormula.substAtPathList idx cs θ') =
          QCFormula.evalQCList sig B env (QCFormula.substAndConjoinAtPathList idx cs θ k rest ψ₁) ∧
        QCFormula.evalQCList sig B env (QCFormula.substAndConjoinAtPathList idx cs θ' k rest ψ₂) =
          QCFormula.evalQCList sig B env (QCFormula.substAndConjoinAtPathList idx cs θ k rest (.conj [ψ₁, ψ₂])))
      (fun _ _ _ _ => by simp [QCFormula.substAtPath, QCFormula.substAndConjoinAtPath, QCFormula.evalQC,
        QCFormula.evalQCList])
      (fun _ ihc θ env => by
        have hl := ihc 0 θ env
        simp only [QCFormula.substAtPath, QCFormula.substAndConjoinAtPath, QCFormula.evalQC, QCFormula.evalQCList]
        exact ⟨by rw [hl.1]; rfl, by rw [hl.2]; rfl⟩)
      (fun x body _ θ env => by
        simp only [QCFormula.substAtPath, QCFormula.substAndConjoinAtPath, QCFormula.evalQC,
          QCFormula.evalQCList, hshift 0 θ]
        by_cases hk : k = 0
        · subst hk; simp only [beq_self_eq_true, ↓reduceIte]
          constructor
          · congr 2; funext b; exact (ih body _ _).1
          · congr 2; funext b; exact (ih body _ _).2
        · simp only [beq_false_of_ne (Ne.symm hk), beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, rfl⟩)
      (fun y body _ θ env => by
        simp only [QCFormula.substAtPath, QCFormula.substAndConjoinAtPath, QCFormula.evalQC,
          QCFormula.evalQCList, hshift 0 θ]
        by_cases hk : k = 0
        · subst hk; simp only [beq_self_eq_true, ↓reduceIte]
          exact ⟨by congr 2; funext b; exact (ih body _ _).1, by congr 2; funext b; exact (ih body _ _).2⟩
        · simp only [beq_false_of_ne (Ne.symm hk), beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun hd _ _ ihtl idx θ env => by
        have htail := ihtl (idx + 1) θ env
        simp only [QCFormula.substAtPathList, QCFormula.substAndConjoinAtPathList, QCFormula.evalQCList, hshift idx θ]
        by_cases hidx : idx = k
        · subst hidx; simp only [beq_self_eq_true, ↓reduceIte]
          have hhd := ih hd (fun q => θ (idx :: q)) env; exact ⟨by rw [hhd.1, htail.1], by rw [hhd.2, htail.2]⟩
        · simp only [beq_false_of_ne hidx, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by rw [htail.1], by rw [htail.2]⟩)

/-- Conjoining an everywhere-false formula at any valid path makes the whole formula `false`
(using nonempty sort domains `[Chen14-E1]`). -/
theorem evalQC_substAndConjoin_false {sig : QCSignature} {B : QCStructure sig} {ψ : QCFormula}
    (hfalse : ∀ env, ValidEnv sig B env → QCFormula.evalQC sig B env ψ = false) :
    ∀ (p : TreePath) (φ : QCFormula) (θ : TreePath → QCFormula) (env : Nat → Nat),
      φ.validPath p = true → ValidEnv sig B env →
      QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ p ψ) = false := by
  intro p; induction p with
  | nil =>
    intro φ θ env _ henv
    simp [QCFormula.substAndConjoinAtPath, QCFormula.evalQC, QCFormula.evalQCList, hfalse env henv]
  | cons k rest ih =>
    refine QCFormula.rec
      (motive_1 := fun φ => ∀ θ env, φ.validPath (k :: rest) = true → ValidEnv sig B env →
        QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ (k :: rest) ψ) = false)
      (motive_2 := fun cs => ∀ idx θ env,
        (∃ c, cs[k - idx]? = some c ∧ idx ≤ k ∧ c.validPath rest = true) → ValidEnv sig B env →
        QCFormula.evalQCList sig B env (QCFormula.substAndConjoinAtPathList idx cs θ k rest ψ) = false)
      (fun _ _ _ _ hv => by simp [QCFormula.validPath] at hv)
      (fun cs ihc θ env hv henv => by
        simp only [QCFormula.validPath] at hv
        cases hget : cs[k]? with
        | none => rw [hget] at hv; simp at hv
        | some c =>
          rw [hget] at hv; simp [QCFormula.substAndConjoinAtPath, QCFormula.evalQC, QCFormula.evalQCList,
            ihc 0 θ env ⟨c, by simpa using hget, Nat.zero_le k, hv⟩ henv])
      (fun x body _ θ env hv henv => by
        cases k with | succ _ => simp [QCFormula.validPath] at hv | zero =>
          simp only [QCFormula.validPath] at hv
          simp only [QCFormula.substAndConjoinAtPath, QCFormula.evalQC, QCFormula.evalQCList, beq_self_eq_true]
          simp only [↓reduceIte, Bool.and_eq_false_iff, Bool.and_true]
          left; apply Bool.eq_false_iff.mpr; intro h
          simp only [List.any_eq_true, List.mem_range] at h; rcases h with ⟨b, hb, hbody⟩
          rw [ih body (fun q => θ (0 :: q)) _ hv (validEnv_update henv hb)] at hbody; contradiction)
      (fun y body _ θ env hv henv => by
        cases k with | succ _ => simp [QCFormula.validPath] at hv | zero =>
          simp only [QCFormula.validPath] at hv
          simp only [QCFormula.substAndConjoinAtPath, QCFormula.evalQC, QCFormula.evalQCList, beq_self_eq_true]
          simp only [↓reduceIte, Bool.and_eq_false_iff, Bool.and_true]
          left; apply Bool.eq_false_iff.mpr; intro h
          simp only [List.all_eq_true, List.mem_range] at h; have h0 := h 0 (B.domSize_pos (sig.varSort y))
          rw [ih body (fun q => θ (0 :: q)) _ hv (validEnv_update henv (B.domSize_pos (sig.varSort y)))] at h0
          contradiction)
      (fun _ _ _ ⟨_, hget, _⟩ => by simp at hget)
      (fun hd _ _ ihtl idx θ env ⟨c, hget, hle, hvc⟩ henv => by
        simp only [QCFormula.substAndConjoinAtPathList, QCFormula.evalQCList, Bool.and_eq_false_iff]
        by_cases hidx : idx = k
        · subst hidx; simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
          rcases hget with rfl; left; simp only [beq_self_eq_true, ↓reduceIte]
          exact ih hd (fun q => θ (idx :: q)) env hvc henv
        · have hlt : idx < k := Nat.lt_of_le_of_ne hle hidx
          have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ] at hget
          right; exact ihtl (idx + 1) θ env ⟨c, hget, hlt, hvc⟩ henv)

private theorem evalQCList_substAndConjoin_nil_head {sig : QCSignature} {B : QCStructure sig}
    (cs : List QCFormula) (idx k : Nat) (θ : TreePath → QCFormula) (ψ : QCFormula) (env : Nat → Nat)
    (hk : ∃ c, cs[k - idx]? = some c ∧ idx ≤ k) :
    QCFormula.evalQCList sig B env (QCFormula.substAndConjoinAtPathList idx cs θ k [] ψ) = true →
    QCFormula.evalQCList sig B env (QCFormula.substAtPathList idx cs θ) = true ∧
      QCFormula.evalQC sig B env ψ = true := by
  induction cs generalizing idx with
  | nil => rcases hk with ⟨_, h, _⟩; simp at h
  | cons _ tl ihtl =>
    intro h; simp only [QCFormula.substAndConjoinAtPathList, QCFormula.substAtPathList,
      QCFormula.evalQCList, Bool.and_eq_true] at h ⊢
    by_cases hidx : idx = k
    · subst hidx; simp only [beq_self_eq_true, ↓reduceIte, QCFormula.substAndConjoinAtPath,
        QCFormula.evalQC, QCFormula.evalQCList, Bool.and_eq_true, Bool.and_true] at h
      rw [substAndConjoinAtPathList_gt tl (idx + 1) idx θ [] ψ (Nat.lt_succ_self idx)] at h
      exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    · rcases hk with ⟨c, hget, hle⟩; have hlt : idx < k := Nat.lt_of_le_of_ne hle hidx
      have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ] at hget
      simp only [beq_false_of_ne hidx, Bool.false_eq_true, ↓reduceIte] at h
      have hrec := ihtl (idx + 1) ⟨c, hget, hlt⟩ h.2; exact ⟨⟨h.1, hrec.1⟩, hrec.2⟩

private theorem isParent_loc_path_spec {φ : QCFormula} {i c : LocIdx} (hpar : φ.isParent i c = true) :
    ∃ pi pj k, φ.locToPath? i = some pi ∧ φ.locToPath? c = some pj ∧ pj = pi ++ [k] ∧
      φ.validPath pi = true ∧ φ.validPath (pi ++ [k]) = true ∧
      (φ.subformulaAtPath pi).validPath [k] = true := by
  rcases (QCFormula.isParent_eq_true_iff).mp hpar with ⟨pi, pj, k, hpi, hpj, hcat⟩
  have hv := validPath_prefix_of_parent hpar
  have hvpi : φ.validPath pi = true := by
    rcases QCFormula.locToPath?_eq_some_of_valid hv.1 with ⟨p', hp', hvp'⟩; rw [hp'] at hpi; cases hpi; exact hvp'
  have hvpj : φ.validPath (pi ++ [k]) = true := by
    rcases QCFormula.locToPath?_eq_some_of_valid hv.2 with ⟨p', hp', hvp'⟩
    rw [hp'] at hpj; cases hpj; rwa [hcat] at hvp'
  exact ⟨pi, pj, k, hpi, hpj, hcat, hvpi, hvpj, (QCFormula.subformulaAtPath_append φ pi [k] hvpj).1⟩

private theorem evalQCList_push_conj {sig : QCSignature} {B : QCStructure sig}
    (cs : List QCFormula) (idx k : Nat) (θ : TreePath → QCFormula) (ψ : QCFormula) (env : Nat → Nat) :
    QCFormula.evalQCList sig B env (QCFormula.substAtPathList idx cs θ) = true →
    QCFormula.evalQC sig B env ψ = true →
    QCFormula.evalQCList sig B env (QCFormula.substAndConjoinAtPathList idx cs θ k [] ψ) = true := by
  induction cs generalizing idx with
  | nil => intro _ _; rfl
  | cons _ tl ihtl =>
    intro h hψ; simp only [QCFormula.substAndConjoinAtPathList, QCFormula.substAtPathList,
      QCFormula.evalQCList, Bool.and_eq_true] at h ⊢
    by_cases hidx : idx = k
    · subst hidx; simp only [beq_self_eq_true, ↓reduceIte, QCFormula.substAndConjoinAtPath,
        QCFormula.evalQC, QCFormula.evalQCList, Bool.and_eq_true, Bool.and_true]
      exact ⟨⟨h.1, hψ⟩, (substAndConjoinAtPathList_gt tl (idx + 1) idx θ [] ψ (Nat.lt_succ_self idx)).symm ▸ h.2⟩
    · simp only [beq_false_of_ne hidx, Bool.false_eq_true, ↓reduceIte]; exact ⟨h.1, ihtl (idx + 1) h.2 hψ⟩

private theorem substAndConjoin_upward_local {sig : QCSignature} {B : QCStructure sig}
    {φ ψ : QCFormula} {i c : LocIdx} {pi pj : TreePath} {k : Nat} {θ : TreePath → QCFormula}
    (hpi : φ.locToPath? i = some pi) (hpj : φ.locToPath? c = some pj) (hcat : pj = pi ++ [k])
    (hpar : φ.isParent i c = true) (hfree : ψ.freeVars.subset (φ.subformulaAt i).freeVars) :
    EnvImp sig B (φ.substAndConjoinAtPath θ pj ψ) (φ.substAndConjoinAtPath θ pi ψ) := by
  obtain ⟨pi', pj', k', hpi', hpj', hcat', hvpi, _, hpa⟩ := isParent_loc_path_spec hpar
  have hpi_eq : pi' = pi := Option.some.inj (hpi'.symm.trans hpi)
  have hpj_eq : pj' = pj := Option.some.inj (hpj'.symm.trans hpj)
  rw [hpi_eq] at hvpi hpa hcat'; rw [hpj_eq] at hcat'
  rw [(List.cons.inj (List.append_cancel_left (hcat'.symm.trans hcat))).1] at hpa
  have hs_i : φ.subformulaAt i = φ.subformulaAtPath pi := by simp [QCFormula.subformulaAt, hpi]
  rw [hs_i] at hfree
  have hlift := substAndConjoinAtPath_prefix_lift (sig := sig) (B := B)
    (r₁ := [k]) (r₂ := []) (ψ₁ := ψ) (ψ₂ := ψ) pi φ θ hvpi (by
    intro env henv h; cases hsub : φ.subformulaAtPath pi with
    | atom _ _ => rw [hsub] at hpa; simp [QCFormula.validPath] at hpa
    | conj cs =>
      rw [hsub] at hpa h; simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath,
        QCFormula.evalQC, QCFormula.evalQCList, Bool.and_eq_true, Bool.and_true] at h ⊢
      cases hget : cs[k]? with
      | none => simp [QCFormula.validPath, hget] at hpa
      | some c' =>
        have hl := evalQCList_substAndConjoin_nil_head cs 0 k _ ψ env ⟨c', by simpa using hget, Nat.zero_le k⟩ h.1
        exact ⟨⟨hl.1, h.2⟩, hl.2⟩
    | ex x body =>
      rw [hsub] at hpa hfree h
      cases k with | succ _ => simp [QCFormula.validPath] at hpa | zero =>
        simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList,
          beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.and_true, List.any_eq_true, List.mem_range] at h ⊢
        rcases h.1 with ⟨b, hb, hbody, hψb⟩
        have hψ : QCFormula.evalQC sig B env ψ = true := by
          rw [← QCFormula.evalQC_congr ψ (fun v => if v == x then b else env v) env (fun v hv => by
            simp [beq_false_of_ne (fun he => ((SortedSet.mem_erase x v body.freeVars).mp (hfree v hv)).1 he)])]
          exact hψb
        exact ⟨⟨⟨b, hb, hbody⟩, h.2⟩, hψ⟩
    | all y body =>
      rw [hsub] at hpa hfree h
      cases k with | succ _ => simp [QCFormula.validPath] at hpa | zero =>
        simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList,
          beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.and_true, List.all_eq_true, List.mem_range] at h ⊢
        have h0 := h.1 0 (B.domSize_pos (sig.varSort y))
        have hψ : QCFormula.evalQC sig B env ψ = true := by
          rw [← QCFormula.evalQC_congr ψ (fun v => if v == y then 0 else env v) env (fun v hv => by
            simp [beq_false_of_ne (fun he => ((SortedSet.mem_erase y v body.freeVars).mp (hfree v hv)).1 he)])]
          exact h0.2
        exact ⟨⟨fun b hb => (h.1 b hb).1, h.2⟩, hψ⟩)
  rw [List.append_nil] at hlift; rw [hcat]; exact hlift

private theorem substAndConjoin_downward_local {sig : QCSignature} {B : QCStructure sig}
    {φ ψ : QCFormula} {i c : LocIdx} {pi pj : TreePath} {k : Nat} {θ : TreePath → QCFormula}
    (hpi : φ.locToPath? i = some pi) (hpj : φ.locToPath? c = some pj) (hcat : pj = pi ++ [k])
    (hpar : φ.isParent i c = true) (hfree : ψ.freeVars.subset (φ.subformulaAt i).freeVars) :
    EnvImp sig B (φ.substAndConjoinAtPath θ pi ψ) (φ.substAndConjoinAtPath θ pj ψ) := by
  obtain ⟨pi', pj', k', hpi', hpj', hcat', hvpi, _, hpa⟩ := isParent_loc_path_spec hpar
  have hpi_eq : pi' = pi := Option.some.inj (hpi'.symm.trans hpi)
  have hpj_eq : pj' = pj := Option.some.inj (hpj'.symm.trans hpj)
  rw [hpi_eq] at hvpi hpa hcat'; rw [hpj_eq] at hcat'
  rw [(List.cons.inj (List.append_cancel_left (hcat'.symm.trans hcat))).1] at hpa
  have hs_i : φ.subformulaAt i = φ.subformulaAtPath pi := by simp [QCFormula.subformulaAt, hpi]
  rw [hs_i] at hfree
  have hlift := substAndConjoinAtPath_prefix_lift (sig := sig) (B := B)
    (r₁ := []) (r₂ := [k]) (ψ₁ := ψ) (ψ₂ := ψ) pi φ θ hvpi (by
    intro env henv h; cases hsub : φ.subformulaAtPath pi with
    | atom _ _ => rw [hsub] at hpa; simp [QCFormula.validPath] at hpa
    | conj cs =>
      rw [hsub] at hpa h; simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath,
        QCFormula.evalQC, QCFormula.evalQCList, Bool.and_eq_true, Bool.and_true] at h ⊢
      exact ⟨evalQCList_push_conj cs 0 k _ ψ env h.1.1 h.2, h.1.2⟩
    | ex x body =>
      rw [hsub] at hpa hfree h
      cases k with | succ _ => simp [QCFormula.validPath] at hpa | zero =>
        simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList,
          beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.and_true, List.any_eq_true, List.mem_range] at h ⊢
        rcases h.1.1 with ⟨b, hb, hbody⟩
        have hψb : QCFormula.evalQC sig B (fun v => if v == x then b else env v) ψ = true := by
          rw [QCFormula.evalQC_congr ψ _ env (fun v hv => by
            simp [beq_false_of_ne (fun he => ((SortedSet.mem_erase x v body.freeVars).mp (hfree v hv)).1 he)])]
          exact h.2
        exact ⟨⟨b, hb, hbody, hψb⟩, h.1.2⟩
    | all y body =>
      rw [hsub] at hpa hfree h
      cases k with | succ _ => simp [QCFormula.validPath] at hpa | zero =>
        simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList,
          beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.and_true, List.all_eq_true, List.mem_range] at h ⊢
        refine ⟨fun b hb => ⟨h.1.1 b hb, ?_⟩, h.1.2⟩
        rw [QCFormula.evalQC_congr ψ _ env (fun v hv => by
          simp [beq_false_of_ne (fun he => ((SortedSet.mem_erase y v body.freeVars).mp (hfree v hv)).1 he)])]
        exact h.2)
  rw [List.append_nil] at hlift; rw [hcat]; exact hlift

/-- Formula realization lemma (Lemma 3.5): every derivable judgement corresponds to a `QCFormula` `ψ`
whose models on `j.vars` are `j.tuples` and which preserves `φ^{+θ}`. -/
theorem lemma35_judgement_gives_formula {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {P : List Judgement} (hP : IsJudgementProof φ sig B P) :
    ∀ j ∈ P, ∃ ψ : QCFormula,
      ψ.freeVars.subset j.vars ∧
      (∀ env, ValidEnv sig B env →
        (QCFormula.evalQC sig B env ψ = true ↔ Assign.ofEnvOn env j.vars ∈ j.tuples)) ∧
      (∀ (θ : TreePath → QCFormula) (env : Nat → Nat) (p : TreePath),
        φ.locToPath? j.loc = some p → ValidEnv sig B env →
        QCFormula.evalQC sig B env (φ.substAtPath θ) = true →
        QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ p ψ) = true) := by
  have hval := valid_of_isJudgementProof hP
  have hlen : ∀ n ≤ P.length, ∀ j ∈ P.take n, ∃ ψ : QCFormula,
      ψ.freeVars.subset j.vars ∧
      (∀ env, ValidEnv sig B env →
        (QCFormula.evalQC sig B env ψ = true ↔ Assign.ofEnvOn env j.vars ∈ j.tuples)) ∧
      (∀ (θ : TreePath → QCFormula) (env : Nat → Nat) (p : TreePath),
        φ.locToPath? j.loc = some p → ValidEnv sig B env →
        QCFormula.evalQC sig B env (φ.substAtPath θ) = true →
        QCFormula.evalQC sig B env (φ.substAndConjoinAtPath θ p ψ) = true) := by
    intro n; induction n with
    | zero => intro _ j hj; simp at hj
    | succ n ih =>
      intro hn j hj; have hlt : n < P.length := hn
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.mem_append,
        List.mem_singleton] at hj
      rcases hj with hj_prev | hj_eq
      · exact ih (Nat.le_of_lt hlt) j hj_prev
      · have ih_prev := ih (Nat.le_of_lt hlt)
        have hstep : ValidStep φ sig B (P.take n) j := hj_eq ▸ hP n hlt
        cases hstep with
        | atom i r args hi hatom =>
          refine ⟨.atom r args, SortedSet.subset_refl _, fun env henv => ?_, fun θ env p hp henv h => ?_⟩
          · rw [mem_atomConstraint]; simp only [QCFormula.evalQC, Assign.valid_ofEnvOn henv, true_and]
            rw [List.map_congr_left fun v hv => Assign.eval_ofEnvOn_of_mem ((SortedSet.mem_ofList args v).mpr hv)]
          · have hvp : φ.validPath p = true := by
              rcases QCFormula.locToPath?_eq_some_of_valid hi with ⟨p', hp', hvp'⟩; rw [hp'] at hp; cases hp; exact hvp'
            rw [← evalQC_substAndConjoin_top_eq p φ θ env, ← List.append_nil p] at h
            have hl := substAndConjoinAtPath_prefix_lift
              (r₁ := []) (r₂ := []) (ψ₁ := .conj []) (ψ₂ := .atom r args) p φ θ hvp (fun e _ he => by
              have hsat : φ.subformulaAtPath p = .atom r args := by simpa [QCFormula.subformulaAt, hp] using hatom
              rw [hsat] at he ⊢; simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath,
                QCFormula.evalQC, QCFormula.evalQCList, Bool.and_eq_true, Bool.and_true] at he ⊢
              exact ⟨he, he.1⟩) env henv h
            rw [List.append_nil] at hl; exact hl
        | trivial i V hi hsub =>
          refine ⟨.conj [], fun v hv => False.elim (SortedSet.mem_empty v hv), fun env henv => ?_,
            fun θ env p _ _ h => by simpa [evalQC_substAndConjoin_top_eq] using h⟩
          rw [mem_trivialConstraint]; simp [Assign.valid_ofEnvOn henv, QCFormula.evalQC, QCFormula.evalQCList]
        | proj j₀ U hj₀ hsub =>
          obtain ⟨ψ₀, hfree₀, heval₀, himp₀⟩ := ih_prev j₀ hj₀
          have hj₀_val := hval j₀ (List.mem_of_mem_take hj₀)
          refine ⟨exVars (j₀.vars.diff U).elems ψ₀, fun v hv => ?_, fun env henv => ?_, fun θ env p hp henv h => ?_⟩
          · rw [freeVars_exVars] at hv
            exact Decidable.byContradiction fun hvU => hv.2 ((SortedSet.mem_diff j₀.vars U v).mpr ⟨hfree₀ v hv.1, hvU⟩)
          · rw [evalQC_exVars_iff _ ψ₀ env henv, mem_projConstraint]; simp only [Assign.valid_ofEnvOn henv, true_and]
            constructor
            · rintro ⟨env', henv', hagree, hψ'⟩
              refine ⟨Assign.ofEnvOn env' j₀.vars, (heval₀ env' henv').mp hψ', ?_⟩
              rw [Assign.ofEnvOn_restrict hsub]; apply SortedMap.evalNat_ext (by simp [Assign.dom_ofEnvOn])
              intro u hu; rw [Assign.dom_ofEnvOn] at hu
              have hnot : ¬ (u ∈ (j₀.vars.diff U).elems) := fun hm => ((SortedSet.mem_diff j₀.vars U u).mp hm).2 hu
              change Assign.eval (Assign.ofEnvOn env' U) u = Assign.eval (Assign.ofEnvOn env U) u
              rw [Assign.eval_ofEnvOn_of_mem hu, Assign.eval_ofEnvOn_of_mem hu, hagree u hnot]
            · rintro ⟨f, hf, hres⟩; have hfv := hj₀_val.2.2 f hf
              let env' := fun u => if u ∈ j₀.vars then f.eval u else env u
              have henv' : ValidEnv sig B env' := fun u => by
                dsimp only [env']; split
                · exact Assign.valid_toEnv hfv u
                · exact henv u
              refine ⟨env', henv', fun u hnot => ?_, (heval₀ env' henv').mpr ?_⟩
              · by_cases hu : u ∈ j₀.vars
                · have huU : u ∈ U := Decidable.byContradiction fun hnu =>
                    hnot ((SortedSet.mem_diff j₀.vars U u).mpr ⟨hu, hnu⟩)
                  have hu' : env' u = f.eval u := by dsimp only [env']; split <;> (first | rfl | contradiction)
                  have hfeq : f.eval u = SortedMap.evalNat (f.restrict U) u := by
                    change SortedMap.evalNat f u = SortedMap.evalNat (f.restrict U) u
                    simp [SortedMap.evalNat, SortedMap.lookup_restrict_of_mem huU]
                  rw [hu', hfeq, hres]; exact Assign.eval_ofEnvOn_of_mem huU
                · dsimp only [env']; split <;> (first | rfl | contradiction)
              · have heq : Assign.ofEnvOn env' j₀.vars = f := by
                  rw [← Assign.ofEnvOn_eq_self hfv]; apply SortedMap.evalNat_ext (by simp [Assign.dom_ofEnvOn])
                  intro u hu; rw [Assign.dom_ofEnvOn] at hu
                  change Assign.eval (Assign.ofEnvOn env' j₀.vars) u = Assign.eval (Assign.ofEnvOn f.eval j₀.vars) u
                  rw [Assign.eval_ofEnvOn_of_mem hu, Assign.eval_ofEnvOn_of_mem hu]
                  dsimp only [env']; split <;> (first | rfl | contradiction)
                rwa [heq]
          · have hvp : φ.validPath p = true := by
              rcases QCFormula.locToPath?_eq_some_of_valid hj₀_val.1 with ⟨p', hp', hvp'⟩
              rw [hp'] at hp; cases hp; exact hvp'
            have hp₀ := himp₀ θ env p hp henv h; rw [← List.append_nil p] at hp₀
            have hl := substAndConjoinAtPath_prefix_lift
              (r₁ := []) (r₂ := []) (ψ₁ := ψ₀) (ψ₂ := exVars (j₀.vars.diff U).elems ψ₀)
              p φ θ hvp (fun e hev he => by
              simp only [QCFormula.substAndConjoinAtPath, QCFormula.evalQC, QCFormula.evalQCList,
                Bool.and_eq_true, Bool.and_true] at he ⊢
              exact ⟨he.1, envImp_exVars _ ψ₀ e hev he.2⟩) env henv hp₀
            rw [List.append_nil] at hl; exact hl
        | join j₁ j₂ hj₁ hj₂ hloc =>
          obtain ⟨ψ₁, hfree₁, heval₁, himp₁⟩ := ih_prev j₁ hj₁
          obtain ⟨ψ₂, hfree₂, heval₂, himp₂⟩ := ih_prev j₂ hj₂
          refine ⟨.conj [ψ₁, ψ₂], fun v hv => ?_, fun env henv => ?_, fun θ env p hp henv h => ?_⟩
          · simp only [QCFormula.freeVars, QCFormula.freeVarsList, SortedSet.mem_union,
              SortedSet.mem_empty, or_false] at hv ⊢
            exact hv.elim (fun h1 => Or.inl (hfree₁ v h1)) (fun h2 => Or.inr (hfree₂ v h2))
          · simp only [QCFormula.evalQC, QCFormula.evalQCList, Bool.and_eq_true, Bool.and_true,
              mem_joinConstraint, Assign.valid_ofEnvOn henv, true_and]
            rw [Assign.ofEnvOn_restrict (SortedSet.subset_union_left j₁.vars j₂.vars),
              Assign.ofEnvOn_restrict (SortedSet.subset_union_right j₁.vars j₂.vars), heval₁ env henv, heval₂ env henv]
          · have hj₁_p := himp₁ θ env p hp henv h
            let θ' := fun q => if q == p then .conj [θ q, ψ₁] else θ q
            have ho := substAtPath_override_join (sig := sig) (B := B) ψ₁ ψ₂ p φ θ env
            have hθ' : QCFormula.evalQC sig B env (φ.substAtPath θ') = true := by rw [ho.1]; exact hj₁_p
            have hj₂_p := himp₂ θ' env p (hloc ▸ hp) henv hθ'; rw [← ho.2]; exact hj₂_p
        | upwardFlow i j₀ hj₀ hpar hsub =>
          obtain ⟨ψ₀, hfree₀, heval₀, himp₀⟩ := ih_prev j₀ hj₀
          refine ⟨ψ₀, hfree₀, heval₀, fun θ env p hp henv h => ?_⟩
          rcases (QCFormula.isParent_eq_true_iff).mp hpar with ⟨pi, pj, k, hpi, hpj, hcat⟩
          rw [hpi] at hp; injection hp with hpeq; subst hpeq
          exact substAndConjoin_upward_local hpi hpj hcat hpar
            (SortedSet.subset_trans hfree₀ hsub) env henv (himp₀ θ env pj hpj henv h)
        | univElim i y body j₀ hj₀ hpar hall hy =>
          obtain ⟨ψ₀, hfree₀, heval₀, himp₀⟩ := ih_prev j₀ hj₀
          refine ⟨.all y ψ₀, fun v hv => ?_, fun env henv => ?_, fun θ env p hp henv h => ?_⟩
          · rcases (SortedSet.mem_erase y v ψ₀.freeVars).mp hv with ⟨hvy, hv₀⟩
            exact (SortedSet.mem_erase y v j₀.vars).mpr ⟨hvy, hfree₀ v hv₀⟩
          · simp only [QCFormula.evalQC, List.all_eq_true, List.mem_range, mem_univElimConstraint,
              Assign.valid_ofEnvOn henv, true_and]
            constructor
            · intro hb b hb_lt; rw [← Assign.ofEnvOn_update_insert hy]
              exact (heval₀ _ (validEnv_update henv hb_lt)).mp (hb b hb_lt)
            · intro hb b hb_lt; have hmem := hb b hb_lt; rw [← Assign.ofEnvOn_update_insert hy] at hmem
              exact (heval₀ _ (validEnv_update henv hb_lt)).mpr hmem
          · obtain ⟨pi, pj, k, hpi, hpj, hcat, hvpi, _, hpa⟩ := isParent_loc_path_spec hpar
            rw [hpi] at hp; injection hp with hpeq; subst hpeq
            have hs_all : φ.subformulaAtPath pi = .all y body := by simpa [QCFormula.subformulaAt, hpi] using hall
            rw [hs_all] at hpa
            cases k with | succ _ => simp [QCFormula.validPath] at hpa | zero =>
              have hj₀_p := himp₀ θ env pj hpj henv h; rw [hcat] at hj₀_p
              have hlift := substAndConjoinAtPath_prefix_lift
                (r₁ := [0]) (r₂ := []) (ψ₁ := ψ₀) (ψ₂ := .all y ψ₀) pi φ θ hvpi (fun e _ he => by
                rw [hs_all] at he ⊢; simp only [QCFormula.substAndConjoinAtPath, QCFormula.substAtPath,
                  QCFormula.evalQC, QCFormula.evalQCList, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
                  Bool.and_true, List.all_eq_true, List.mem_range] at he ⊢
                exact ⟨⟨fun b hb => (he.1 b hb).1, he.2⟩, fun b hb => (he.1 b hb).2⟩) env henv hj₀_p
              rw [List.append_nil] at hlift; exact hlift
        | downwardFlow jloc j₀ hj₀ hpar hsub =>
          obtain ⟨ψ₀, hfree₀, heval₀, himp₀⟩ := ih_prev j₀ hj₀
          have hj₀_val := hval j₀ (List.mem_of_mem_take hj₀)
          refine ⟨ψ₀, hfree₀, heval₀, fun θ env p hp henv h => ?_⟩
          rcases (QCFormula.isParent_eq_true_iff).mp hpar with ⟨pi, pj, k, hpi, hpj, hcat⟩
          rw [hpj] at hp; injection hp with hpeq; subst hpeq
          exact substAndConjoin_downward_local hpi hpj hcat hpar
            (SortedSet.subset_trans hfree₀ hj₀_val.2.1) env henv (himp₀ θ env pi hpi henv h)
  exact fun j hj => hlen P.length (Nat.le_refl _) j (by rw [List.take_length]; exact hj)

private theorem evalQC_substAtPath_const_top {sig : QCSignature} {B : QCStructure sig} :
    ∀ (φ : QCFormula) (env : Nat → Nat),
      QCFormula.evalQC sig B env (φ.substAtPath (fun _ => .conj [])) = QCFormula.evalQC sig B env φ := by
  refine QCFormula.rec (motive_1 := fun φ => ∀ env, QCFormula.evalQC sig B env
      (φ.substAtPath (fun _ => .conj [])) = QCFormula.evalQC sig B env φ)
    (motive_2 := fun cs => ∀ idx env, QCFormula.evalQCList sig B env
      (QCFormula.substAtPathList idx cs (fun _ => .conj [])) = QCFormula.evalQCList sig B env cs)
    (fun _ _ _ => by simp [QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList])
    (fun _ ihc env => by simp [QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList, ihc 0 env])
    (fun _ _ ih env => by simp only [QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList,
        Bool.and_true, ih])
    (fun _ _ ih env => by simp only [QCFormula.substAtPath, QCFormula.evalQC, QCFormula.evalQCList,
        Bool.and_true, ih])
    (fun _ _ => rfl)
    (fun _ _ ihhd ihtl idx env => by
      simp [QCFormula.substAtPathList, QCFormula.evalQCList, ihhd env, ihtl (idx + 1) env])

/-- Soundness direction of Theorem 3.6: deriving any empty-tuple judgement implies `B ⊭ φ`. -/
theorem theorem36_soundness {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {P : List Judgement} (hP : IsJudgementProof φ sig B P) {j : Judgement}
    (hj : j ∈ P) (hempty : j.tuples = SortedSet.empty) :
    ∀ env, ValidEnv sig B env → QCFormula.evalQC sig B env φ = false := by
  obtain ⟨ψ, _, heval, himp⟩ := lemma35_judgement_gives_formula hP j hj
  have hfalse : ∀ env, ValidEnv sig B env → QCFormula.evalQC sig B env ψ = false := fun env henv =>
    Bool.eq_false_iff.mpr fun h => SortedSet.mem_empty _ (hempty ▸ (heval env henv).mp h)
  rcases QCFormula.locToPath?_eq_some_of_valid ((valid_of_isJudgementProof hP) j hj).1 with ⟨p, hp, hvp⟩
  intro env henv; apply Bool.eq_false_iff.mpr; intro hφ
  have hbad := himp (fun _ => .conj []) env p hp henv ((evalQC_substAtPath_const_top φ env).symm ▸ hφ)
  rw [evalQC_substAndConjoin_false hfalse p φ (fun _ => .conj []) env hvp henv] at hbad; contradiction

/-- Canonical satisfying assignment set `sat(φ, B)` on `φ.freeVars`. -/
def satAssigns (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) : AssignSet :=
  (allAssigns sig B φ.freeVars).filter fun f => QCFormula.evalQC sig B f.eval φ

/-- Membership in `satAssigns φ sig B`. -/
@[simp] theorem mem_satAssigns {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig} {f : Assign} :
    f ∈ satAssigns φ sig B ↔
      Assign.Valid sig B φ.freeVars f ∧ QCFormula.evalQC sig B f.eval φ = true := by
  rw [satAssigns, SortedSet.mem_filter, mem_allAssigns]

private theorem mem_freeVarsList_iff {cs : List QCFormula} {v : Nat} :
    v ∈ QCFormula.freeVarsList cs ↔ ∃ c ∈ cs, v ∈ c.freeVars := by
  induction cs with
  | nil =>
    rw [QCFormula.freeVarsList]
    exact ⟨fun h => False.elim (SortedSet.mem_empty v h), fun ⟨_, h, _⟩ => by simp at h⟩
  | cons hd _ ih =>
    simp only [QCFormula.freeVarsList, SortedSet.mem_union, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun hv => ⟨hd, Or.inl rfl, hv⟩) (fun ⟨c, hc, hv⟩ => ⟨c, Or.inr hc, hv⟩),
      fun ⟨c, hc, hv⟩ => hc.elim (fun he => Or.inl (he ▸ hv)) (fun htl => Or.inr ⟨c, htl, hv⟩)⟩

private theorem freeVars_mem_conj {c : QCFormula} {cs : List QCFormula} (hc : c ∈ cs) :
    c.freeVars.subset (QCFormula.freeVarsList cs) := fun _ hv => mem_freeVarsList_iff.mpr ⟨c, hc, hv⟩

private theorem width_le_widthList {c : QCFormula} {cs : List QCFormula} (hc : c ∈ cs) :
    c.width ≤ QCFormula.widthList cs := by
  induction cs with
  | nil => simp at hc
  | cons _ _ ih =>
    rcases List.mem_cons.mp hc with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private theorem evalQC_restrict_eq {sig : QCSignature} {B : QCStructure sig}
    (c : QCFormula) (f : Assign) {U : VarSet} (hsub : c.freeVars.subset U) :
    QCFormula.evalQC sig B (Assign.eval (f.restrict U)) c = QCFormula.evalQC sig B f.eval c :=
  QCFormula.evalQC_congr c _ _ fun v hv => by
    change SortedMap.evalNat (f.restrict U) v = SortedMap.evalNat f v
    simp [SortedMap.evalNat, SortedMap.lookup_restrict_of_mem (hsub v hv)]

private theorem foldJoin_conj {sig : QCSignature} {B : QCStructure sig} {φ : QCFormula} :
    ∀ (rest : List QCFormula) (P : List Judgement) (acc_cs : List QCFormula) (accV : VarSet)
      (accF : AssignSet), IsJudgementProof φ sig B P → proofWidth P ≤ φ.width →
      accV.subset φ.freeVars → (∀ x ∈ acc_cs, x.freeVars.subset accV) → ⟨1, accV, accF⟩ ∈ P →
      (∀ f, f ∈ accF ↔ Assign.Valid sig B accV f ∧
        ∀ c ∈ acc_cs, QCFormula.evalQC sig B f.eval c = true) →
      (∀ c ∈ rest, ⟨1, c.freeVars, satAssigns c sig B⟩ ∈ P ∧ c.freeVars.subset φ.freeVars) →
      ∃ (P' : List Judgement) (finV : VarSet) (finF : AssignSet),
        IsJudgementProof φ sig B P' ∧ proofWidth P' ≤ φ.width ∧ ⟨1, finV, finF⟩ ∈ P' ∧
        (∀ v, v ∈ finV ↔ v ∈ accV ∨ ∃ c ∈ rest, v ∈ c.freeVars) ∧
        (∀ f, f ∈ finF ↔ Assign.Valid sig B finV f ∧
          (∀ c ∈ acc_cs, QCFormula.evalQC sig B f.eval c = true) ∧
          (∀ c ∈ rest, QCFormula.evalQC sig B f.eval c = true)) := by
  intro rest; induction rest with
  | nil =>
    intro P acc_cs accV accF hP hw _ _ hj hacc _
    refine ⟨P, accV, accF, hP, hw, hj, fun v => by simp, fun f => ?_⟩
    rw [hacc f]; exact ⟨fun ⟨hf, ha⟩ => ⟨hf, ha, by simp⟩, fun ⟨hf, ha, _⟩ => ⟨hf, ha⟩⟩
  | cons c cs ih =>
    intro P acc_cs accV accF hP hw hsubV hacc_sub hj hacc hc_mem
    have hc_ok := hc_mem c List.mem_cons_self
    let jNext : Judgement := ⟨1, accV.union c.freeVars, joinConstraint sig B accV c.freeVars accF (satAssigns c sig B)⟩
    have hP1 := isJudgementProof_snoc hP
      (ValidStep.join ⟨1, accV, accF⟩ ⟨1, c.freeVars, satAssigns c sig B⟩ hj hc_ok.1 rfl)
    have hsub1 : jNext.vars.subset φ.freeVars := SortedSet.union_subset hsubV hc_ok.2
    have hw1 : proofWidth (P ++ [jNext]) ≤ φ.width := by
      rw [proofWidth_append]; exact Nat.max_le.mpr ⟨hw, by
        simpa [proofWidth] using Nat.le_trans (SortedSet.card_le_of_subset hsub1) φ.freeVars_card_le_width⟩
    have hacc1_sub : ∀ x ∈ (c :: acc_cs), x.freeVars.subset jNext.vars := fun x hx =>
      (List.mem_cons.mp hx).elim (· ▸ SortedSet.subset_union_right _ _)
        (fun hx' => SortedSet.subset_trans (hacc_sub x hx') (SortedSet.subset_union_left _ _))
    have hinv : ∀ f, f ∈ jNext.tuples ↔ Assign.Valid sig B jNext.vars f ∧
        ∀ x ∈ (c :: acc_cs), QCFormula.evalQC sig B f.eval x = true := fun f => by
      simp only [jNext, mem_joinConstraint, List.mem_cons]; constructor
      · rintro ⟨hf, hf1, hf2⟩; have h1' := (hacc (f.restrict accV)).mp hf1; have h2' := mem_satAssigns.mp hf2
        refine ⟨hf, fun x hx => hx.elim
          (fun hr => by rw [hr, ← evalQC_restrict_eq c f (SortedSet.subset_refl _)]; exact h2'.2)
          (fun hx' => by rw [← evalQC_restrict_eq x f (hacc_sub x hx')]; exact h1'.2 x hx')⟩
      · rintro ⟨hf, hall⟩
        refine ⟨hf, (hacc _).mpr ⟨Assign.valid_restrict hf (SortedSet.subset_union_left _ _),
          fun x hx => by rw [evalQC_restrict_eq x f (hacc_sub x hx)]; exact hall x (Or.inr hx)⟩,
          mem_satAssigns.mpr ⟨Assign.valid_restrict hf (SortedSet.subset_union_right _ _),
          by rw [evalQC_restrict_eq c f (SortedSet.subset_refl _)]; exact hall c (Or.inl rfl)⟩⟩
    obtain ⟨P', finV, finF, hP', hw', hj', hvars, hfin⟩ := ih (P ++ [jNext]) (c :: acc_cs)
      jNext.vars jNext.tuples hP1 hw1 hsub1 hacc1_sub (List.mem_append_right _ (List.mem_singleton_self _))
      hinv (fun x hx => ⟨List.mem_append_left _ (hc_mem x (List.mem_cons_of_mem c hx)).1,
        (hc_mem x (List.mem_cons_of_mem c hx)).2⟩)
    refine ⟨P', finV, finF, hP', hw', hj', fun v => ?_, fun f => ?_⟩
    · rw [hvars v]; simp only [jNext, SortedSet.mem_union, List.mem_cons]
      exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun hv => Or.inr ⟨c, Or.inl rfl, hv⟩))
          (fun ⟨x, hx, hv⟩ => Or.inr ⟨x, Or.inr hx, hv⟩),
        fun h => h.elim (fun hv => Or.inl (Or.inl hv))
          (fun ⟨x, hx, hv⟩ => hx.elim (fun he => Or.inl (Or.inr (he ▸ hv))) (fun hxs => Or.inr ⟨x, hxs, hv⟩))⟩
    · rw [hfin f]; simp only [List.mem_cons]
      exact ⟨fun ⟨hf, hc1, hcs⟩ => ⟨hf, fun x hx => hc1 x (Or.inr hx),
        fun x hx => hx.elim (fun he => he ▸ hc1 c (Or.inl rfl)) (hcs x)⟩,
        fun ⟨hf, ha, hr⟩ => ⟨hf, fun x hx => hx.elim (fun he => he ▸ hr c (Or.inl rfl)) (ha x),
        fun x hx => hr x (Or.inr hx)⟩⟩

/-- Subtree completeness (strong form of Theorem 3.6): `⟨1, φ.freeVars, satAssigns φ sig B⟩`
is always derivable with `proofWidth ≤ φ.width`. -/
theorem theorem36_subtree_completeness (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) :
    ∃ P : List Judgement, IsJudgementProof φ sig B P ∧ proofWidth P ≤ φ.width ∧
      ⟨1, φ.freeVars, satAssigns φ sig B⟩ ∈ P := by
  refine QCFormula.rec
    (motive_1 := fun φ => ∃ P, IsJudgementProof φ sig B P ∧ proofWidth P ≤ φ.width ∧
      ⟨1, φ.freeVars, satAssigns φ sig B⟩ ∈ P)
    (motive_2 := fun cs => ∀ (k_off : Nat) (parent : QCFormula),
      (∀ k c, cs[k]? = some c → parent.validPath [k_off + k] = true ∧
        parent.subformulaAtPath [k_off + k] = c ∧ c.freeVars.subset parent.freeVars ∧ c.width ≤ parent.width) →
      ∃ P, IsJudgementProof parent sig B P ∧ proofWidth P ≤ parent.width ∧
        ∀ c ∈ cs, ⟨1, c.freeVars, satAssigns c sig B⟩ ∈ P)
    ?_ ?_ ?_ ?_ ?_ ?_ φ
  · intro r args
    have hsat : satAssigns (.atom r args) sig B = atomConstraint sig B r args := SortedSet.ext fun f => by
      rw [mem_satAssigns, mem_atomConstraint]; simp only [QCFormula.freeVars, QCFormula.evalQC]
    refine ⟨[⟨1, SortedSet.ofList args, atomConstraint sig B r args⟩], fun idx h => ?_, ?_,
      by rw [hsat]; exact List.mem_singleton_self _⟩
    · cases idx with | zero => exact ValidStep.atom 1 r args ⟨Nat.le_refl 1, Nat.le_refl 1⟩ rfl | succ _ => simp at h
    · simp [proofWidth, QCFormula.width, QCFormula.freeVars]
  · intro cs ihc; cases cs with
    | nil =>
      have hsat : satAssigns (.conj []) sig B = trivialConstraint sig B SortedSet.empty := SortedSet.ext fun f => by
        rw [mem_satAssigns, mem_trivialConstraint]
        simp only [QCFormula.freeVars, QCFormula.freeVarsList, QCFormula.evalQC, QCFormula.evalQCList, and_true]
      refine ⟨[⟨1, SortedSet.empty, trivialConstraint sig B SortedSet.empty⟩], fun idx h => ?_, ?_,
        by rw [hsat]; exact List.mem_singleton_self _⟩
      · cases idx with
        | zero => exact ValidStep.trivial 1 SortedSet.empty ⟨Nat.le_refl 1, Nat.le_refl 1⟩ (fun _ h => h)
        | succ _ => simp at h
      · simp [proofWidth, QCFormula.width]
    | cons c₀ rest =>
      let top := QCFormula.conj (c₀ :: rest)
      obtain ⟨P₀, hP₀, hw₀, hmem₀⟩ := ihc 0 top (fun k c hget =>
        ⟨by simp [top, QCFormula.validPath, hget], by simp [top, QCFormula.subformulaAtPath, hget],
         freeVars_mem_conj (List.mem_of_getElem? hget),
         Nat.le_trans (width_le_widthList (List.mem_of_getElem? hget)) (Nat.le_max_right _ _)⟩)
      obtain ⟨P', finV, finF, hP', hw', hj', hvars, hfin⟩ := foldJoin_conj
        rest P₀ [c₀] c₀.freeVars (satAssigns c₀ sig B) hP₀ hw₀
        (freeVars_mem_conj List.mem_cons_self) (fun x hx => (List.mem_singleton.mp hx) ▸ SortedSet.subset_refl _)
        (hmem₀ c₀ List.mem_cons_self) (fun f => by rw [mem_satAssigns]; simp only [List.mem_singleton, forall_eq])
        (fun c hc => ⟨hmem₀ c (List.mem_cons_of_mem c₀ hc), freeVars_mem_conj (List.mem_cons_of_mem c₀ hc)⟩)
      have heqV : finV = top.freeVars := SortedSet.ext fun v => by
        rw [hvars v]; simp only [top, QCFormula.freeVars, QCFormula.freeVarsList, SortedSet.mem_union,
          mem_freeVarsList_iff]
      have heqF : finF = satAssigns top sig B := SortedSet.ext fun f => by
        rw [hfin f, heqV, mem_satAssigns]; simp only [top, QCFormula.evalQC, QCFormula.evalQCList_eq_true]
        exact ⟨fun ⟨hf, h1, h2⟩ => ⟨hf, fun x hx => (List.mem_cons.mp hx).elim
            (fun he => he ▸ h1 c₀ List.mem_cons_self) (h2 x)⟩,
          fun ⟨hf, hall⟩ => ⟨hf, fun x hx => hall x ((List.mem_singleton.mp hx) ▸ List.mem_cons_self),
            fun x hx => hall x (List.mem_cons_of_mem c₀ hx)⟩⟩
      rw [heqV, heqF] at hj'; exact ⟨P', hP', hw', hj'⟩
  · intro x body ihb; obtain ⟨Pb, hPb, hwb, hmemb⟩ := ihb
    let top := QCFormula.ex x body
    have hvp : top.validPath [0] = true := rfl; have hsp : top.subformulaAtPath [0] = body := rfl
    obtain ⟨hPl, hwl⟩ := isJudgementProof_lift hvp hsp hPb
    let jLift := liftJudgement top 0 body ⟨1, body.freeVars, satAssigns body sig B⟩
    let U := top.freeVars
    let jProj : Judgement := ⟨jLift.loc, U, projConstraint sig B U jLift.tuples⟩
    let jRoot : Judgement := ⟨1, U, jProj.tuples⟩
    have hsat_eq : jProj.tuples = satAssigns top sig B := SortedSet.ext fun g => by
      rw [show jProj.tuples = projConstraint sig B U jLift.tuples from rfl, mem_projConstraint, mem_satAssigns]
      constructor
      · rintro ⟨hg, f, hfm, hfg⟩; obtain ⟨hf, hbody⟩ := mem_satAssigns.mp hfm
        have hgf : ∀ v ∈ U, g.eval v = f.eval v := fun v hv => by
          rw [← hfg]; change SortedMap.evalNat (f.restrict U) v = SortedMap.evalNat f v
          simp [SortedMap.evalNat, SortedMap.lookup_restrict_of_mem hv]
        refine ⟨hg, ?_⟩
        by_cases hx : x ∈ body.freeVars
        · simp only [top, QCFormula.evalQC, List.any_eq_true, List.mem_range]
          refine ⟨f.eval x, Assign.valid_toEnv hf x, ?_⟩
          rw [QCFormula.evalQC_congr body _ f.eval (fun v hv => by
            by_cases hvx : v = x; · subst hvx; simp
            · simp only [beq_false_of_ne hvx, Bool.false_eq_true, ↓reduceIte]
              exact hgf v ((SortedSet.mem_erase x v body.freeVars).mpr ⟨hvx, hv⟩))]
          exact hbody
        · rw [QCFormula.evalQC_ex_of_not_mem hx]
          rw [QCFormula.evalQC_congr body g.eval f.eval (fun v hv =>
            hgf v ((SortedSet.mem_erase x v body.freeVars).mpr ⟨fun he => hx (he ▸ hv), hv⟩))]
          exact hbody
      · rintro ⟨hg, hex⟩; refine ⟨hg, ?_⟩
        simp only [top, QCFormula.evalQC, List.any_eq_true, List.mem_range] at hex; rcases hex with ⟨b, hb, hbody⟩
        let f := Assign.ofEnvOn (fun v => if v == x then b else g.eval v) body.freeVars
        have hfv : Assign.Valid sig B body.freeVars f :=
          Assign.valid_ofEnvOn (validEnv_update (Assign.valid_toEnv hg) hb) body.freeVars
        refine ⟨f, mem_satAssigns.mpr ⟨hfv, by
          rw [QCFormula.evalQC_congr body f.eval _ (fun v hv => Assign.eval_ofEnvOn_of_mem hv)]; exact hbody⟩, ?_⟩
        have hdom_eq : (f.restrict U).dom = g.dom := by
          rw [SortedMap.dom_restrict, hfv.1, hg.1]
          exact SortedSet.ext fun v => ⟨fun h => ((SortedSet.mem_inter _ _ _).mp h).2,
            fun hu => (SortedSet.mem_inter _ _ _).mpr ⟨SortedSet.erase_subset x _ v hu, hu⟩⟩
        apply SortedMap.evalNat_ext hdom_eq
        intro v hv; rw [SortedMap.dom_restrict, hfv.1, SortedSet.mem_inter] at hv
        change SortedMap.evalNat (f.restrict U) v = SortedMap.evalNat g v
        simp only [SortedMap.evalNat, SortedMap.lookup_restrict_of_mem hv.2]
        change Assign.eval f v = Assign.eval g v; rw [Assign.eval_ofEnvOn_of_mem hv.1]
        have hvx : v ≠ x := ((SortedSet.mem_erase x v body.freeVars).mp hv.2).1
        have hne : (v == x) = false := beq_false_of_ne hvx; rw [hne]; rfl
    have hP1 := isJudgementProof_snoc hPl (ValidStep.proj jLift U
      (List.mem_map.mpr ⟨_, hmemb, rfl⟩) (SortedSet.erase_subset _ _))
    have hP2 := isJudgementProof_snoc hP1 (ValidStep.upwardFlow 1 jProj
      (List.mem_append_right _ (List.mem_singleton_self _)) (isParent_one_liftLoc_one hvp hsp)
      (SortedSet.subset_refl _))
    refine ⟨(Pb.map (liftJudgement top 0 body) ++ [jProj]) ++ [jRoot], hP2, ?_,
      by rw [← hsat_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
    rw [proofWidth_append, proofWidth_append]; exact Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans hwl (Nat.le_trans hwb (Nat.le_max_right _ _)),
        by simp only [proofWidth, jProj, U]; exact top.freeVars_card_le_width⟩,
      by simp only [proofWidth, jRoot, U]; exact top.freeVars_card_le_width⟩
  · intro y body ihb; obtain ⟨Pb, hPb, hwb, hmemb⟩ := ihb
    let top := QCFormula.all y body
    have hvp : top.validPath [0] = true := rfl; have hsp : top.subformulaAtPath [0] = body := rfl
    obtain ⟨hPl, hwl⟩ := isJudgementProof_lift hvp hsp hPb
    let jLift := liftJudgement top 0 body ⟨1, body.freeVars, satAssigns body sig B⟩
    by_cases hy : y ∈ body.freeVars
    · let jRoot : Judgement := ⟨1, top.freeVars, univElimConstraint sig B y body.freeVars jLift.tuples⟩
      have hsat_eq : jRoot.tuples = satAssigns top sig B := SortedSet.ext fun g => by
        rw [show jRoot.tuples = univElimConstraint sig B y body.freeVars jLift.tuples from rfl,
          mem_univElimConstraint, mem_satAssigns]
        simp only [top, QCFormula.evalQC, List.all_eq_true, List.mem_range]; constructor
        · rintro ⟨hg, hb⟩; refine ⟨hg, fun b hbl => ?_⟩
          rw [← QCFormula.evalQC_congr body (Assign.eval (g.insert y b))
            (fun v => if v == y then b else g.eval v) (fun v _ => by
            by_cases hvy : v = y
            · rw [hvy]; change SortedMap.evalNat (g.insert y b) y = _; simp
            · simp only [beq_false_of_ne hvy, Bool.false_eq_true, ↓reduceIte]
              change SortedMap.evalNat (g.insert y b) v = SortedMap.evalNat g v; simp [hvy])]
          exact (mem_satAssigns.mp (hb b hbl)).2
        · rintro ⟨hg, hall⟩; refine ⟨hg, fun b hbl => mem_satAssigns.mpr ⟨?_, ?_⟩⟩
          · have hvi := Assign.valid_insert hg hbl; dsimp only [top, QCFormula.freeVars] at hvi
            have hins : (body.freeVars.erase y).insert y = body.freeVars := SortedSet.ext fun v =>
              ⟨fun h => ((SortedSet.mem_insert y v _).mp h).elim (· ▸ hy)
                (fun hm => ((SortedSet.mem_erase y v _).mp hm).2),
               fun hv => if hvy : v = y then (SortedSet.mem_insert y v _).mpr (Or.inl hvy)
                 else (SortedSet.mem_insert y v _).mpr (Or.inr ((SortedSet.mem_erase y v _).mpr ⟨hvy, hv⟩))⟩
            rwa [hins] at hvi
          · rw [QCFormula.evalQC_congr body (Assign.eval (g.insert y b))
              (fun v => if v == y then b else g.eval v) (fun v _ => by
              by_cases hvy : v = y
              · rw [hvy]; change SortedMap.evalNat (g.insert y b) y = _; simp
              · simp only [beq_false_of_ne hvy, Bool.false_eq_true, ↓reduceIte]
                change SortedMap.evalNat (g.insert y b) v = SortedMap.evalNat g v; simp [hvy])]
            exact hall b hbl
      have hP_full := isJudgementProof_snoc hPl (ValidStep.univElim 1 y body jLift
        (List.mem_map.mpr ⟨_, hmemb, rfl⟩) (isParent_one_liftLoc_one hvp hsp) rfl hy)
      refine ⟨Pb.map (liftJudgement top 0 body) ++ [jRoot], hP_full, ?_,
        by rw [← hsat_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
      rw [proofWidth_append]; exact Nat.max_le.mpr
        ⟨Nat.le_trans hwl (Nat.le_trans hwb (Nat.le_max_right _ _)),
         by simp only [proofWidth, jRoot]; exact top.freeVars_card_le_width⟩
    · let jRoot : Judgement := ⟨1, body.freeVars, jLift.tuples⟩
      have hfree_eq : body.freeVars = top.freeVars := SortedSet.ext fun v =>
        ⟨fun hv => (SortedSet.mem_erase y v _).mpr ⟨fun he => hy (he ▸ hv), hv⟩,
         fun hv => ((SortedSet.mem_erase y v _).mp hv).2⟩
      have hsat_eq : jRoot.tuples = satAssigns top sig B := SortedSet.ext fun f => by
        rw [show jRoot.tuples = satAssigns body sig B from rfl, mem_satAssigns, mem_satAssigns,
          hfree_eq, QCFormula.evalQC_all_of_not_mem hy]
      have hP_full := isJudgementProof_snoc hPl (ValidStep.upwardFlow 1 jLift
        (List.mem_map.mpr ⟨_, hmemb, rfl⟩) (isParent_one_liftLoc_one hvp hsp) (fun _ hv => hfree_eq ▸ hv))
      refine ⟨Pb.map (liftJudgement top 0 body) ++ [jRoot], hP_full, ?_,
        by rw [← hfree_eq, ← hsat_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
      rw [proofWidth_append]; exact Nat.max_le.mpr
        ⟨Nat.le_trans hwl (Nat.le_trans hwb (Nat.le_max_right _ _)),
         by simp only [proofWidth, jRoot]; rw [hfree_eq]; exact top.freeVars_card_le_width⟩
  · intro _ _ _; exact ⟨[], fun _ h => by simp at h, by simp [proofWidth], by simp⟩
  · intro c cs ihc ihcs k_off parent hpar
    obtain ⟨Pc, hPc, hwc, hmc⟩ := ihc; have h0 := hpar 0 c rfl
    obtain ⟨hPl, hwl⟩ := isJudgementProof_lift h0.1 h0.2.1 hPc
    let jLift := liftJudgement parent k_off c ⟨1, c.freeVars, satAssigns c sig B⟩
    let jUp : Judgement := ⟨1, c.freeVars, jLift.tuples⟩
    have hP_left := isJudgementProof_snoc hPl (ValidStep.upwardFlow 1 jLift
      (List.mem_map.mpr ⟨_, hmc, rfl⟩) (isParent_one_liftLoc_one h0.1 h0.2.1)
      (by simp only [QCFormula.subformulaAt, QCFormula.locToPath?_one]; exact h0.2.2.1))
    obtain ⟨Pr, hPr, hwr, hmr⟩ := ihcs (k_off + 1) parent (fun k x hx => by
      have hk := hpar (k + 1) x hx
      have heq : k_off + 1 + k = k_off + (k + 1) := by omega
      rwa [heq])
    refine ⟨(Pc.map (liftJudgement parent k_off c) ++ [jUp]) ++ Pr,
      isJudgementProof_append hP_left hPr, ?_, fun x hx => ?_⟩
    · rw [proofWidth_append, proofWidth_append]; exact Nat.max_le.mpr ⟨Nat.max_le.mpr
        ⟨Nat.le_trans hwl (Nat.le_trans hwc h0.2.2.2), by
          simp only [proofWidth, jUp]
          exact Nat.le_trans (SortedSet.card_le_of_subset h0.2.2.1) parent.freeVars_card_le_width⟩, hwr⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      · exact List.mem_append_right _ (hmr x hx')

/-- Completeness direction of Theorem 3.6: if `B ⊭ φ`, then `(1, ∅, ∅)` is derivable
in width at most `φ.width`. -/
theorem theorem36_completeness (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (hunsat : ∀ env, ValidEnv sig B env → QCFormula.evalQC sig B env φ = false) :
    ∃ P : List Judgement, IsJudgementProof φ sig B P ∧ proofWidth P ≤ φ.width ∧
      ⟨1, SortedSet.empty, SortedSet.empty⟩ ∈ P := by
  obtain ⟨P, hP, hw, hmem⟩ := theorem36_subtree_completeness φ sig B
  have hsat_empty : satAssigns φ sig B = SortedSet.empty := SortedSet.ext fun f =>
    ⟨fun hm => by
      have hm' := mem_satAssigns.mp hm
      rw [hunsat f.eval (Assign.valid_toEnv hm'.1)] at hm'; exact False.elim (Bool.false_ne_true hm'.2),
     fun hm => False.elim (SortedSet.mem_empty f hm)⟩
  let jEmpty : Judgement := ⟨1, SortedSet.empty, projConstraint sig B SortedSet.empty (satAssigns φ sig B)⟩
  have hj_eq : jEmpty = ⟨1, SortedSet.empty, SortedSet.empty⟩ := by
    dsimp only [jEmpty]; congr 1; apply SortedSet.ext; intro g; rw [mem_projConstraint]
    exact ⟨fun ⟨_, f, hf, _⟩ => by rw [hsat_empty] at hf; exact False.elim (SortedSet.mem_empty f hf),
      fun hg => False.elim (SortedSet.mem_empty g hg)⟩
  have hP' : IsJudgementProof φ sig B (P ++ [jEmpty]) := isJudgementProof_snoc hP
    (ValidStep.proj ⟨1, φ.freeVars, satAssigns φ sig B⟩ SortedSet.empty hmem
      (fun _ h => False.elim (SortedSet.mem_empty _ h)))
  rw [hj_eq] at hP'
  refine ⟨P ++ [⟨1, SortedSet.empty, SortedSet.empty⟩], hP', ?_,
    List.mem_append_right _ (List.mem_singleton_self _)⟩
  rw [proofWidth_append]; exact Nat.max_le.mpr ⟨hw, by simp [proofWidth]⟩

/-- Theorem 3.6: empty judgement `(1, ∅, ∅)` is derivable on `(φ, B)` iff `B ⊭ φ`. -/
theorem theorem36_empty_judgement_iff_false (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) :
    (∃ P : List Judgement, IsJudgementProof φ sig B P ∧
      ⟨1, SortedSet.empty, SortedSet.empty⟩ ∈ P) ↔
    (∀ env, ValidEnv sig B env → QCFormula.evalQC sig B env φ = false) :=
  ⟨fun ⟨_, hP, hmem⟩ => theorem36_soundness hP hmem rfl,
   fun h => let ⟨P, hP, _, hmem⟩ := theorem36_completeness φ sig B h; ⟨P, hP, hmem⟩⟩

end PNP.Chen14QCSPJudgementProofCore

