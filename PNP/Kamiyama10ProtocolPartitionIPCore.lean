/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FMP82FullBasisFormulaCore

/-!
# Karchmer–Wigderson Protocol Partition Number & Exact Integer Program `PN(T)`

This module formalizes the foundational combinatorial definitions and exact integer linear
programming characterization of the Karchmer–Wigderson protocol partition number from
Naoyuki Kamiyama, *A Relation between the Protocol Partition Number and the Quasi-Additive
Bound* (`arXiv:1012.5130`, 2010):

1. **Finite Total Communication Relations, Rectangles, and Canonical Bipartitions (`Sections 1–2`):**
   - `CommRel nx ny nz`: nonempty (`0 < nx`, `0 < ny`), total (`∀ x y, ∃ z, rel x y z = true`)
     finite communication relations over `Fin nx × Fin ny × Fin nz`.
   - `Rect nx ny`: nonempty combinatorial subrectangles `X' × Y'`, monochromaticity `IsMono`,
     and canonical unordered bipartitions `RectPart R` (`{V, W}` ordered by `minTrueIndex`)
     preventing double-counting across unordered row/column splits.
2. **Protocol Partition Trees & De Morgan Formula Equivalence (`Sections 3–4`):**
   - Recursive monochromatic partition trees `ProtocolTree`, exact computable protocol partition
     number `protoPartNumRect` / `protoPartNum` (`C^P(T)`), and subadditivity on splits.
   - Constructive De Morgan formulas `DMFormula n` over `{lit, ∧, ∨}` (`U_2`), length-preserving
     embedding `DMFormula.toB2Form` into `PNP.FMP82FullBasisFormulaCore.B2Form n` (paired with
     the `IsDeMorgan` characterization separating `U_2` from full dyadic `B_2` where `PARITY_2`
     has `L_{B_2} = 2 < 4 = L_{U_2}`), and an inline proof of Karchmer–Wigderson (1990)
     **Theorem 1** (`protoPartNum_kw_eq_formulaSize`: `C^P(T_f) = L_{U_2}(f)`).
3. **Exact Integer Program `PN(T)` (`Section 5`):**
   - Integer feasibility `PNFeasible` (`(1)` cell partitioning and `(2)` flow conservation across
     `R*(T)`), **Lemma 4** (`protocolTree_to_pnFeasible`), repaired **Claim 6** (using the true
     parent-existence deduction `(V, P) ∈ Γ(T)` with `R ∈ P` and `0 < y V P`), repaired
     **Claim 7** (explicitly separating `R' = C_T` from `R' ∈ R*(T)`), **Lemma 5**
     (`pnFeasible_to_protocolTree`), and **Theorem 3** (`pn_opt_eq_protoPartNum`).
-/

set_option autoImplicit false

namespace PNP.Kamiyama10ProtocolPartitionIPCore

open PNP.FMP82FullBasisFormulaCore (B2Form listSum listSum_nil listSum_cons listSum_append
  listSum_congr listSum_le_listSum listSum_add listSum_zero listSum_indicator_of_mem)

/-! ## Section 1: Finite Function Equality, List Summation Helpers, & Canonical Masks -/

/-- Constructive decidable equality on finite functions `Fin n → α`. -/
def decEqFinFun {α : Type} [DecidableEq α] :
    ∀ {n : Nat} (f g : Fin n → α), Decidable (f = g)
  | 0, _, _ => isTrue (funext fun i => Fin.elim0 i)
  | _ + 1, f, g =>
      if h0 : f 0 = g 0 then
        match decEqFinFun (fun i => f i.succ) (fun i => g i.succ) with
        | isTrue ht => isTrue (funext (Fin.cases h0 (fun i => congrFun ht i)))
        | isFalse ht => isFalse (fun h => ht (funext fun i => congrFun h i.succ))
      else isFalse (fun h => h0 (congrFun h 0))

instance instDecidableEqFinBool (n : Nat) : DecidableEq (Fin n → Bool) :=
  fun f g => decEqFinFun f g

/-- `listSum` vanishes when every summand on the list is `0`. -/
theorem listSum_eq_zero_of_forall {α : Type} {l : List α} {f : α → Nat}
    (h : ∀ a ∈ l, f a = 0) : listSum l f = 0 := by
  rw [listSum_congr h, listSum_zero]

/-- On a duplicate-free list containing `a`, if `f` vanishes away from `a`,
`listSum l f = f a`. -/
theorem listSum_eq_single {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Nat} (hf : ∀ b ∈ l, b ≠ a → f b = 0) :
    listSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      rw [listSum_cons]
      by_cases hxa : x = a
      · subst hxa
        have hzero : listSum l f = 0 := listSum_eq_zero_of_forall fun b hb =>
          hf b (List.mem_cons_of_mem x hb) (fun hbx => hnd.1 (hbx ▸ hb))
        omega
      · have hal : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hfx : f x = 0 := hf x List.mem_cons_self hxa
        rw [hfx, Nat.zero_add]
        exact ih hnd.2 hal (fun b hb hba => hf b (List.mem_cons_of_mem x hb) hba)

/-- Each element `a ∈ l` contributes at most `listSum l f`. -/
theorem le_listSum_of_mem {α : Type} {l : List α} {f : α → Nat} {a : α} (ha : a ∈ l) :
    f a ≤ listSum l f := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [listSum_cons]
      rcases List.mem_cons.mp ha with rfl | hal
      · omega
      · exact Nat.le_trans (ih hal) (Nat.le_add_left _ _)

/-- If `0 < listSum l f`, then some element `a ∈ l` has `0 < f a`. -/
theorem exists_pos_of_listSum_pos {α : Type} {l : List α} {f : α → Nat}
    (h : 0 < listSum l f) : ∃ a ∈ l, 0 < f a := by
  induction l with
  | nil => simp [listSum_nil] at h
  | cons x l ih =>
      rw [listSum_cons] at h
      cases Nat.eq_zero_or_pos (f x) with
      | inr hpos => exact ⟨x, List.mem_cons_self, hpos⟩
      | inl _ =>
          rcases ih (by omega) with ⟨a, ha, hfa⟩
          exact ⟨a, List.mem_cons_of_mem x ha, hfa⟩

/-- Order of nested `listSum`s commutes. -/
theorem listSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    listSum l₁ (fun a => listSum l₂ (fun b => f a b)) =
      listSum l₂ (fun b => listSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [listSum_nil]
  | cons a l₁ ih => simp only [listSum_cons, ih, ← listSum_add]

/-- `listSum` over a mapped list equals `listSum` of the composition. -/
theorem listSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    listSum (l.map g) f = listSum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listSum_cons, ih]

/-- Decrementing a single positive entry `a ∈ l` in a `Nodup` list reduces `listSum` by `1`. -/
theorem listSum_update_sub_one {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (f : α → Nat) {a : α} (ha : a ∈ l) (hpos : 0 < f a) :
    listSum l (fun x => if x = a then f x - 1 else f x) + 1 = listSum l f := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      simp only [listSum_cons]
      by_cases hxa : x = a
      · subst hxa
        have htail : listSum l (fun y => if y = x then f y - 1 else f y) = listSum l f :=
          listSum_congr fun y hy => by have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy); simp [hyx]
        simp only [↓reduceIte, htail]; omega
      · have hal : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        simp only [hxa, ↓reduceIte]
        have := ih hnd.2 hal; omega

/-- Split a `listSum` over a `Nodup` list by isolating one member `a ∈ l`. -/
theorem listSum_split_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (f : α → Nat) {a : α} (ha : a ∈ l) :
    listSum l f = f a + listSum l (fun x => if x = a then 0 else f x) := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      simp only [listSum_cons]
      by_cases hxa : x = a
      · subst hxa
        have htail : listSum l (fun y => if y = x then 0 else f y) = listSum l f :=
          listSum_congr fun y hy => by have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy); simp [hyx]
        simp [htail]
      · have hal : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        simp only [hxa, ↓reduceIte, ih hnd.2 hal]; omega

private theorem nodup_map_inj {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : Function.Injective f) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨fun ⟨b, hb, heq⟩ => hnd.1 (hinj heq ▸ hb), ih hnd.2⟩

private theorem nodup_filterMap_inj {α β : Type} {l : List α} {f : α → Option β}
    (hnd : l.Nodup) (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hnd
      cases hfa : f a with
      | none => simp only [List.filterMap_cons, hfa]; exact ih hnd.2
      | some b =>
          simp only [List.filterMap_cons, hfa, List.nodup_cons, List.mem_filterMap]
          refine ⟨fun ⟨a', ha', hfa'⟩ => hnd.1 (hinj a' a b hfa' hfa ▸ ha'), ih hnd.2⟩

/-- Constructive search for an index where two finite functions differ. -/
theorem exists_ne_of_fun_ne {n : Nat} {f g : Fin n → Bool} (h : f ≠ g) :
    ∃ k : Fin n, f k ≠ g k := by
  suffices ∀ (l : List (Fin n)), (∀ k ∈ l, f k = g k) ∨ ∃ k ∈ l, f k ≠ g k by
    rcases this (List.finRange n) with hall | ⟨k, _, hk⟩
    · exact False.elim (h (funext fun k => hall k (List.mem_finRange k)))
    · exact ⟨k, hk⟩
  intro l
  induction l with
  | nil => exact Or.inl fun _ hk => by cases hk
  | cons k l ih =>
      by_cases hk : f k = g k
      · rcases ih with hall | ⟨k', hk', hne⟩
        · exact Or.inl fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ hk) (hall j)
        · exact Or.inr ⟨k', List.mem_cons_of_mem k hk', hne⟩
      · exact Or.inr ⟨k, List.mem_cons_self, hk⟩

private def consMask {n : Nat} (b : Bool) (m : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases b m

private theorem consMask_injective {n : Nat} (b : Bool) :
    Function.Injective (consMask (n := n) b) := by
  intro m₁ m₂ h; funext i; exact congrFun h i.succ

private theorem consMask_false_ne_true {n : Nat} (m₁ m₂ : Fin n → Bool) :
    consMask false m₁ ≠ consMask true m₂ := by
  intro h; have := congrFun h 0; simp [consMask] at this

/-- Duplicate-free enumeration of all Boolean functions `Fin n → Bool`. -/
def allMasks : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (allMasks n).map (consMask false) ++ (allMasks n).map (consMask true)

/-- `allMasks n` contains no duplicates. -/
theorem allMasks_nodup (n : Nat) : (allMasks n).Nodup := by
  induction n with
  | zero => simp [allMasks]
  | succ n ih =>
      simp only [allMasks, List.nodup_append]
      refine ⟨nodup_map_inj ih (consMask_injective false),
        nodup_map_inj ih (consMask_injective true), ?_⟩
      intro f hf1 g hg2 heq
      rcases List.mem_map.mp hf1 with ⟨m₁, _, rfl⟩
      rcases List.mem_map.mp hg2 with ⟨m₂, _, rfl⟩
      exact absurd heq (consMask_false_ne_true m₁ m₂)

/-- Every Boolean function `Fin n → Bool` appears in `allMasks n`. -/
theorem mem_allMasks {n : Nat} (m : Fin n → Bool) : m ∈ allMasks n := by
  induction n with
  | zero => simp only [allMasks, List.mem_singleton]; funext i; exact Fin.elim0 i
  | succ n ih =>
      have hm : m = consMask (m 0) (fun i => m i.succ) := by
        funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
      rw [hm]
      simp only [allMasks, List.mem_append, List.mem_map]
      cases m 0
      · exact Or.inl ⟨fun i => m i.succ, ih _, rfl⟩
      · exact Or.inr ⟨fun i => m i.succ, ih _, rfl⟩

/-- Duplicate-free enumeration of all nonempty Boolean masks `Fin n → Bool`. -/
def allNonemptyMasks (n : Nat) : List (Fin n → Bool) :=
  (allMasks n).filter (fun m => (List.finRange n).any m)

/-- `allNonemptyMasks n` contains no duplicates. -/
theorem allNonemptyMasks_nodup (n : Nat) : (allNonemptyMasks n).Nodup :=
  (allMasks_nodup n).filter _

/-- A mask `m : Fin n → Bool` belongs to `allNonemptyMasks n` iff `∃ i, m i = true`. -/
theorem mem_allNonemptyMasks {n : Nat} (m : Fin n → Bool) :
    m ∈ allNonemptyMasks n ↔ ∃ i : Fin n, m i = true := by
  simp only [allNonemptyMasks, List.mem_filter, List.any_eq_true]
  exact ⟨fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨mem_allMasks m, i, List.mem_finRange i, hi⟩⟩

private def minTrueLoop {n : Nat} (m : Fin n → Bool) : Nat → Nat → Nat
  | 0, _ => n
  | d + 1, k =>
      if hk : k < n then
        if m ⟨k, hk⟩ then k else minTrueLoop m d (k + 1)
      else n

/-- Smallest coordinate index `i : Fin n` with `m i = true` (or `n` if `m` is all `false`). -/
def minTrueIndex {n : Nat} (m : Fin n → Bool) : Nat :=
  minTrueLoop m n 0

private theorem minTrueLoop_spec {n : Nat} (m : Fin n → Bool) :
    ∀ d k, d = n - k →
      (∃ i : Fin n, k ≤ i.val ∧ m i = true) →
      ∃ hlt : minTrueLoop m d k < n,
        m ⟨minTrueLoop m d k, hlt⟩ = true ∧
        ∀ j : Fin n, k ≤ j.val → m j = true → minTrueLoop m d k ≤ j.val := by
  intro d
  induction d with
  | zero => intro k hd ⟨i, hki, _⟩; omega
  | succ d ih =>
      intro k hd ⟨i, hki, hi⟩
      have hk : k < n := by omega
      rw [minTrueLoop]; simp only [hk, ↓reduceDIte]
      by_cases hmk : m ⟨k, hk⟩ = true
      · simp only [hmk, ↓reduceIte]
        exact ⟨hk, True.intro, fun j hkj _ => hkj⟩
      · have hmkf : m ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hmk
        simp only [hmkf, Bool.false_eq_true, ↓reduceIte]
        have hne : k ≠ i.val := fun h => by
          have : (⟨k, hk⟩ : Fin n) = i := Fin.ext h
          rw [this, hi] at hmkf; cases hmkf
        obtain ⟨hlt, htrue, hmin⟩ := ih (k + 1) (by omega) ⟨i, by omega, hi⟩
        refine ⟨hlt, htrue, fun j hkj hj => ?_⟩
        have hne' : k ≠ j.val := fun h => by
          have : (⟨k, hk⟩ : Fin n) = j := Fin.ext h
          rw [this, hj] at hmkf; cases hmkf
        exact hmin j (by omega) hj

/-- For a nonempty mask `m`, `minTrueIndex m` is a valid index where `m` is `true` and
is minimal among all indices where `m` is `true`. -/
theorem minTrueIndex_spec {n : Nat} (m : Fin n → Bool) (hne : ∃ i : Fin n, m i = true) :
    ∃ hlt : minTrueIndex m < n,
      m ⟨minTrueIndex m, hlt⟩ = true ∧
      ∀ j : Fin n, m j = true → minTrueIndex m ≤ j.val := by
  rcases hne with ⟨i, hi⟩
  unfold minTrueIndex
  obtain ⟨hlt, hm, hmin⟩ := minTrueLoop_spec m n 0 (Nat.sub_zero n).symm ⟨i, Nat.zero_le i.val, hi⟩
  exact ⟨hlt, hm, fun j hj => hmin j (Nat.zero_le j.val) hj⟩

/-- Disjoint nonempty masks have distinct `minTrueIndex`. -/
theorem minTrueIndex_ne_of_disjoint {n : Nat} {m₁ m₂ : Fin n → Bool}
    (h1 : ∃ i, m₁ i = true) (h2 : ∃ i, m₂ i = true)
    (hdisj : ∀ i, !(m₁ i && m₂ i) = true) :
    minTrueIndex m₁ ≠ minTrueIndex m₂ := by
  obtain ⟨hlt1, hm1, _⟩ := minTrueIndex_spec m₁ h1
  obtain ⟨hlt2, hm2, _⟩ := minTrueIndex_spec m₂ h2
  intro heq
  have hd := hdisj ⟨minTrueIndex m₁, hlt1⟩
  have hm2' : m₂ ⟨minTrueIndex m₁, hlt1⟩ = true := by
    have hidx : (⟨minTrueIndex m₁, hlt1⟩ : Fin n) = ⟨minTrueIndex m₂, hlt2⟩ := Fin.ext heq
    rw [hidx]; exact hm2
  simp [hm1, hm2'] at hd

private theorem list_countP_le_of_imp {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = true → q a = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
      simp only [List.countP_cons]
      have iht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      · simp [h a List.mem_cons_self hp]; exact iht

private theorem list_countP_lt_of_strict_sub {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = true → q a = true)
    (hstrict : ∃ a ∈ l, q a = true ∧ p a = false) :
    l.countP p < l.countP q := by
  induction l with
  | nil => rcases hstrict with ⟨_, ha, _⟩; cases ha
  | cons x l ih =>
      simp only [List.countP_cons]
      have htail : ∀ a ∈ l, p a = true → q a = true := fun a ha => h a (List.mem_cons_of_mem x ha)
      rcases hstrict with ⟨a, ha, hqa, hpa⟩
      rcases List.mem_cons.mp ha with rfl | hal
      · have := list_countP_le_of_imp l htail; simp [hpa, hqa]; omega
      · have hlt := ih htail ⟨a, hal, hqa, hpa⟩
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        · simp [h x List.mem_cons_self hpx]; exact hlt

private theorem list_countP_pos_of_mem {α : Type} {l : List α} {p : α → Bool}
    {a : α} (ha : a ∈ l) (hpa : p a = true) : 0 < l.countP p := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      simp only [List.countP_cons]
      rcases List.mem_cons.mp ha with rfl | hal
      · simp [hpa]
      · have := ih hal; omega

private theorem nodup_flatMap_pair {α β γ : Type} {l₁ : List α} {l₂ : List β} {g : α → β → γ}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hinj : ∀ a₁ a₂ b₁ b₂, g a₁ b₁ = g a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (l₁.flatMap (fun a => l₂.map (fun b => g a b))).Nodup := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
      rw [List.nodup_cons] at h1
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_inj h2 (fun _ _ h => (hinj a a _ _ h).2), ih h1.2, ?_⟩
      intro x hx y hy heq; subst heq
      rw [List.mem_map] at hx; rw [List.mem_flatMap] at hy
      rcases hx with ⟨b₁, _, rfl⟩; rcases hy with ⟨a', ha', hy'⟩
      rw [List.mem_map] at hy'; rcases hy' with ⟨b₂, _, heq2⟩
      exact h1.1 ((hinj a' a b₂ b₁ heq2).1 ▸ ha')

/-! ## Section 2: Total Communication Relations, Rectangles, & Canonical Bipartitions -/

/-- A nonempty, total finite communication relation `T ⊆ Fin nx × Fin ny × Fin nz`. -/
structure CommRel (nx ny nz : Nat) : Type where
  -- Boolean relation predicate `T x y z`.
  rel : Fin nx → Fin ny → Fin nz → Bool
  -- Nonemptiness of row domain `X`.
  nx_pos : 0 < nx
  -- Nonemptiness of column domain `Y`.
  ny_pos : 0 < ny
  -- Totality: every cell `(x, y)` admits at least one valid output `z`.
  total : ∀ x y, ∃ z, rel x y z = true

/-- Duplicate-free list of all cells `(x, y) : Fin nx × Fin ny`. -/
def allCells (nx ny : Nat) : List (Fin nx × Fin ny) :=
  (List.finRange nx).flatMap (fun x => (List.finRange ny).map (fun y => (x, y)))

/-- `allCells nx ny` contains no duplicates. -/
theorem allCells_nodup (nx ny : Nat) : (allCells nx ny).Nodup :=
  nodup_flatMap_pair (List.nodup_finRange nx) (List.nodup_finRange ny)
    (fun _ _ _ _ h => Prod.mk.inj h)

/-- Every cell `(x, y) : Fin nx × Fin ny` belongs to `allCells nx ny`. -/
theorem mem_allCells {nx ny : Nat} (c : Fin nx × Fin ny) : c ∈ allCells nx ny := by
  simp only [allCells, List.mem_flatMap, List.mem_map]
  exact ⟨c.1, List.mem_finRange c.1, c.2, List.mem_finRange c.2, rfl⟩

/-- Nonempty combinatorial rectangle `X' × Y' ⊆ Fin nx × Fin ny`. -/
structure Rect (nx ny : Nat) : Type where
  -- Row indicator mask `X'`.
  rows : Fin nx → Bool
  -- Column indicator mask `Y'`.
  cols : Fin ny → Bool
  -- Nonemptiness of `X'`.
  rows_ne : ∃ i, rows i = true
  -- Nonemptiness of `Y'`.
  cols_ne : ∃ j, cols j = true

namespace Rect

/-- Two rectangles are equal iff their row and column masks coincide pointwise. -/
@[ext] theorem ext {nx ny : Nat} {R₁ R₂ : Rect nx ny}
    (hr : R₁.rows = R₂.rows) (hc : R₁.cols = R₂.cols) : R₁ = R₂ := by
  cases R₁; cases R₂; simp only at hr hc; subst hr; subst hc; rfl

instance instDecidableEq (nx ny : Nat) : DecidableEq (Rect nx ny) := fun R₁ R₂ =>
  if hr : R₁.rows = R₂.rows then
    if hc : R₁.cols = R₂.cols then isTrue (Rect.ext hr hc)
    else isFalse (fun h => hc (congrArg Rect.cols h))
  else isFalse (fun h => hr (congrArg Rect.rows h))

/-- Boolean membership test of cell `c = (x, y)` in rectangle `R`. -/
def memCell {nx ny : Nat} (R : Rect nx ny) (c : Fin nx × Fin ny) : Bool :=
  R.rows c.1 && R.cols c.2

/-- Exact cell cardinality `|R| = |rows| * |cols| ≥ 1`. -/
def card {nx ny : Nat} (R : Rect nx ny) : Nat :=
  (List.finRange nx).countP R.rows * (List.finRange ny).countP R.cols

/-- Every nonempty rectangle has strictly positive cardinality `1 ≤ R.card`. -/
theorem card_pos {nx ny : Nat} (R : Rect nx ny) : 0 < R.card := by
  rcases R.rows_ne with ⟨i, hi⟩; rcases R.cols_ne with ⟨j, hj⟩
  exact Nat.mul_pos
    (list_countP_pos_of_mem (List.mem_finRange i) hi)
    (list_countP_pos_of_mem (List.mem_finRange j) hj)

/-- Every nonempty rectangle contains at least one cell. -/
theorem exists_memCell {nx ny : Nat} (R : Rect nx ny) : ∃ c, R.memCell c = true := by
  rcases R.rows_ne with ⟨i, hi⟩; rcases R.cols_ne with ⟨j, hj⟩
  exact ⟨(i, j), by simp [memCell, hi, hj]⟩

/-- The full communication matrix rectangle `C_T = X × Y`. -/
def top (nx ny : Nat) (hx : 0 < nx) (hy : 0 < ny) : Rect nx ny where
  rows := fun _ => true
  cols := fun _ => true
  rows_ne := ⟨⟨0, hx⟩, rfl⟩
  cols_ne := ⟨⟨0, hy⟩, rfl⟩

/-- Every cell belongs to `Rect.top`. -/
@[simp] theorem memCell_top {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny) (c : Fin nx × Fin ny) :
    (top nx ny hx hy).memCell c = true := rfl

/-- If every cell belongs to `R`, then `R = Rect.top`. -/
theorem eq_top_of_forall_memCell {nx ny : Nat} (hx : 0 < nx) (hy : 0 < ny) {R : Rect nx ny}
    (h : ∀ c, R.memCell c = true) : R = top nx ny hx hy := by
  rcases R.rows_ne with ⟨i₀, hi₀⟩; rcases R.cols_ne with ⟨j₀, hj₀⟩
  ext i
  · have := h (i, j₀); simp [memCell, Bool.and_eq_true] at this; exact this.1
  · have := h (i₀, i); simp [memCell, Bool.and_eq_true] at this; exact this.2

end Rect

private def allNonemptyMaskSubs (n : Nat) : List { m : Fin n → Bool // ∃ i, m i = true } :=
  (allMasks n).filterMap fun m =>
    if h : (List.finRange n).any m = true then
      some ⟨m, by rcases List.any_eq_true.mp h with ⟨i, _, hi⟩; exact ⟨i, hi⟩⟩
    else none

private theorem allNonemptyMaskSubs_nodup (n : Nat) : (allNonemptyMaskSubs n).Nodup := by
  rw [allNonemptyMaskSubs]
  refine nodup_filterMap_inj (allMasks_nodup n) fun a₁ a₂ b h1 h2 => ?_
  by_cases ha1 : (List.finRange n).any a₁ = true <;>
    by_cases ha2 : (List.finRange n).any a₂ = true <;>
    simp [ha1, ha2] at h1 h2
  exact congrArg Subtype.val (h1.trans h2.symm)

private theorem mem_allNonemptyMaskSubs {n : Nat} (m : { m : Fin n → Bool // ∃ i, m i = true }) :
    m ∈ allNonemptyMaskSubs n := by
  rw [allNonemptyMaskSubs, List.mem_filterMap]
  refine ⟨m.1, mem_allMasks m.1, ?_⟩
  have hany : (List.finRange n).any m.1 = true := by
    rw [List.any_eq_true]; rcases m.2 with ⟨i, hi⟩; exact ⟨i, List.mem_finRange i, hi⟩
  simp [hany]

/-- Duplicate-free enumeration of all nonempty rectangles `R(T)`. -/
def allRects (nx ny : Nat) : List (Rect nx ny) :=
  (allNonemptyMaskSubs nx).flatMap fun r =>
    (allNonemptyMaskSubs ny).map fun c => ⟨r.1, c.1, r.2, c.2⟩

/-- `allRects nx ny` contains no duplicates. -/
theorem allRects_nodup (nx ny : Nat) : (allRects nx ny).Nodup :=
  nodup_flatMap_pair (allNonemptyMaskSubs_nodup nx) (allNonemptyMaskSubs_nodup ny) fun _ _ _ _ h =>
    ⟨Subtype.ext (congrArg Rect.rows h), Subtype.ext (congrArg Rect.cols h)⟩

/-- Every `R : Rect nx ny` belongs to `allRects nx ny`. -/
theorem mem_allRects {nx ny : Nat} (R : Rect nx ny) : R ∈ allRects nx ny := by
  simp only [allRects, List.mem_flatMap, List.mem_map]
  exact ⟨⟨R.rows, R.rows_ne⟩, mem_allNonemptyMaskSubs _,
    ⟨R.cols, R.cols_ne⟩, mem_allNonemptyMaskSubs _, rfl⟩

/-- Monochromaticity of rectangle `R` under communication relation `T`. -/
def CommRel.IsMono {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) : Prop :=
  ∃ z : Fin nz, ∀ x y, R.memCell (x, y) = true → T.rel x y z = true

/-- Computable Boolean monochromaticity test for rectangle `R` under `T`. -/
def CommRel.isMonoBool {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) : Bool :=
  (List.finRange nz).any fun z =>
    (List.finRange nx).all fun x =>
      (List.finRange ny).all fun y => !R.memCell (x, y) || T.rel x y z

/-- `T.isMonoBool R = true` iff `T.IsMono R`. -/
theorem CommRel.isMonoBool_eq_true_iff {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) :
    T.isMonoBool R = true ↔ T.IsMono R := by
  simp only [CommRel.isMonoBool, CommRel.IsMono, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨z, _, hz⟩
    refine ⟨z, fun x y hxy => ?_⟩
    rcases hz x (List.mem_finRange x) y (List.mem_finRange y) with hfalse | hrel
    · rw [hxy] at hfalse; cases hfalse
    · exact hrel
  · rintro ⟨z, hz⟩
    refine ⟨z, List.mem_finRange z, fun x _ y _ => ?_⟩
    cases hxy : R.memCell (x, y)
    · exact Or.inl rfl
    · exact Or.inr (hz x y hxy)

/-- Duplicate-free list of all monochromatic rectangles `M(T)`. -/
def allMonoRects {nx ny nz : Nat} (T : CommRel nx ny nz) : List (Rect nx ny) :=
  (allRects nx ny).filter (T.isMonoBool)

/-- `allMonoRects T` contains no duplicates. -/
theorem allMonoRects_nodup {nx ny nz : Nat} (T : CommRel nx ny nz) :
    (allMonoRects T).Nodup :=
  (allRects_nodup nx ny).filter _

/-- A rectangle belongs to `allMonoRects T` iff it is monochromatic under `T`. -/
theorem mem_allMonoRects {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) :
    R ∈ allMonoRects T ↔ T.IsMono R := by
  simp [allMonoRects, List.mem_filter, mem_allRects, T.isMonoBool_eq_true_iff]

/-- Predicate characterizing a canonical row bipartition `{V, W}` of `R`. -/
def IsRowSplit {nx ny : Nat} (R V W : Rect nx ny) : Prop :=
  V.cols = R.cols ∧ W.cols = R.cols ∧
  (∀ i, R.rows i = (V.rows i || W.rows i)) ∧
  (∀ i, !(V.rows i && W.rows i) = true) ∧
  minTrueIndex V.rows < minTrueIndex W.rows

/-- Predicate characterizing a canonical column bipartition `{V, W}` of `R`. -/
def IsColSplit {nx ny : Nat} (R V W : Rect nx ny) : Prop :=
  V.rows = R.rows ∧ W.rows = R.rows ∧
  (∀ j, R.cols j = (V.cols j || W.cols j)) ∧
  (∀ j, !(V.cols j && W.cols j) = true) ∧
  minTrueIndex V.cols < minTrueIndex W.cols

/-- Canonical unordered bipartition `P ∈ P(R)` of rectangle `R`. -/
structure RectPart {nx ny : Nat} (R : Rect nx ny) : Type where
  -- Canonical first subrectangle of the bipartition.
  fst : Rect nx ny
  -- Canonical second subrectangle of the bipartition.
  snd : Rect nx ny
  -- Witness that `(fst, snd)` is either a canonical row split or a canonical column split.
  isSplit : IsRowSplit R fst snd ∨ IsColSplit R fst snd

namespace RectPart

/-- Two partitions of `R` are equal iff their canonical components coincide. -/
@[ext] theorem ext {nx ny : Nat} {R : Rect nx ny} {P₁ P₂ : RectPart R}
    (h1 : P₁.fst = P₂.fst) (h2 : P₁.snd = P₂.snd) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only at h1 h2; subst h1; subst h2; rfl

instance instDecidableEq {nx ny : Nat} (R : Rect nx ny) : DecidableEq (RectPart R) :=
  fun P₁ P₂ =>
    if h1 : P₁.fst = P₂.fst then
      if h2 : P₁.snd = P₂.snd then isTrue (RectPart.ext h1 h2)
      else isFalse (fun h => h2 (congrArg RectPart.snd h))
    else isFalse (fun h => h1 (congrArg RectPart.fst h))

/-- Boolean membership test `U ∈ P` (i.e. `U = P.fst ∨ U = P.snd`). -/
def mem {nx ny : Nat} {R : Rect nx ny} (P : RectPart R) (U : Rect nx ny) : Bool :=
  decide (U = P.fst ∨ U = P.snd)

/-- The two rectangles in a partition `P` are always distinct (`P.fst ≠ P.snd`). -/
theorem fst_ne_snd {nx ny : Nat} {R : Rect nx ny} (P : RectPart R) : P.fst ≠ P.snd := by
  intro heq
  rcases P.isSplit with hr | hc
  · have hlt := hr.2.2.2.2; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  · have hlt := hc.2.2.2.2; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt

/-- Every partition `P : RectPart R` partitions the cells of `R`. -/
theorem memCell_iff {nx ny : Nat} {R : Rect nx ny} (P : RectPart R) (c : Fin nx × Fin ny) :
    R.memCell c = true ↔ (P.fst.memCell c = true ∨ P.snd.memCell c = true) := by
  rcases P.isSplit with ⟨hc1, hc2, hcov, _, _⟩ | ⟨hr1, hr2, hcov, _, _⟩
  · simp only [Rect.memCell, hc1, hc2, hcov c.1, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fun ⟨h12, hc⟩ => h12.elim (fun h1 => Or.inl ⟨h1, hc⟩) (fun h2 => Or.inr ⟨h2, hc⟩),
      fun h => h.elim (fun ⟨h1, hc⟩ => ⟨Or.inl h1, hc⟩) (fun ⟨h2, hc⟩ => ⟨Or.inr h2, hc⟩)⟩
  · simp only [Rect.memCell, hr1, hr2, hcov c.2, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fun ⟨hr, h12⟩ => h12.elim (fun h1 => Or.inl ⟨hr, h1⟩) (fun h2 => Or.inr ⟨hr, h2⟩),
      fun h => h.elim (fun ⟨hr, h1⟩ => ⟨hr, Or.inl h1⟩) (fun ⟨hr, h2⟩ => ⟨hr, Or.inr h2⟩)⟩

/-- The two parts `P.fst` and `P.snd` are cell-disjoint. -/
theorem disjoint_memCell {nx ny : Nat} {R : Rect nx ny} (P : RectPart R) (c : Fin nx × Fin ny) :
    ¬ (P.fst.memCell c = true ∧ P.snd.memCell c = true) := by
  rintro ⟨h1, h2⟩
  rcases P.isSplit with ⟨_, _, _, hdisj, _⟩ | ⟨_, _, _, hdisj, _⟩
  · have hd := hdisj c.1; simp only [Rect.memCell, Bool.and_eq_true] at h1 h2; simp [h1.1, h2.1] at hd
  · have hd := hdisj c.2; simp only [Rect.memCell, Bool.and_eq_true] at h1 h2; simp [h1.2, h2.2] at hd

private theorem card_lt_aux {n m : Nat} (m₁ m₂ base : Fin n → Bool)
    (h1ne : ∃ i, m₁ i = true) (h2ne : ∃ i, m₂ i = true)
    (hcov : ∀ i, base i = (m₁ i || m₂ i)) (hdisj : ∀ i, !(m₁ i && m₂ i) = true) (hm : 0 < m) :
    (List.finRange n).countP m₁ * m < (List.finRange n).countP base * m ∧
    (List.finRange n).countP m₂ * m < (List.finRange n).countP base * m := by
  have hsub1 : ∀ i ∈ List.finRange n, m₁ i = true → base i = true := fun i _ hi => by
    rw [hcov i, hi]; rfl
  have hsub2 : ∀ i ∈ List.finRange n, m₂ i = true → base i = true := fun i _ hi => by
    rw [hcov i, hi, Bool.or_true]
  obtain ⟨i2, hi2⟩ := h2ne
  have hs1 : ∃ i ∈ List.finRange n, base i = true ∧ m₁ i = false := by
    refine ⟨i2, List.mem_finRange i2, hsub2 i2 (List.mem_finRange i2) hi2, ?_⟩
    have hd := hdisj i2; cases h1 : m₁ i2 <;> simp_all
  obtain ⟨i1, hi1⟩ := h1ne
  have hs2 : ∃ i ∈ List.finRange n, base i = true ∧ m₂ i = false := by
    refine ⟨i1, List.mem_finRange i1, hsub1 i1 (List.mem_finRange i1) hi1, ?_⟩
    have hd := hdisj i1; cases h2 : m₂ i1 <;> simp_all
  exact ⟨Nat.mul_lt_mul_of_pos_right (list_countP_lt_of_strict_sub (List.finRange n) hsub1 hs1) hm,
    Nat.mul_lt_mul_of_pos_right (list_countP_lt_of_strict_sub (List.finRange n) hsub2 hs2) hm⟩

/-- Both parts of `P : RectPart R` have strictly smaller cell cardinality than `R`. -/
theorem card_lt {nx ny : Nat} {R : Rect nx ny} (P : RectPart R) :
    P.fst.card < R.card ∧ P.snd.card < R.card := by
  rcases P.isSplit with ⟨hc1, hc2, hcov, hdisj, _⟩ | ⟨hr1, hr2, hcov, hdisj, _⟩
  · obtain ⟨j₀, hj₀⟩ := R.cols_ne
    have hpos := list_countP_pos_of_mem (List.mem_finRange j₀) hj₀
    simpa only [Rect.card, hc1, hc2] using
      card_lt_aux P.fst.rows P.snd.rows R.rows P.fst.rows_ne P.snd.rows_ne hcov hdisj hpos
  · obtain ⟨i₀, hi₀⟩ := R.rows_ne
    have hpos := list_countP_pos_of_mem (List.mem_finRange i₀) hi₀
    simpa only [Rect.card, hr1, hr2, Nat.mul_comm] using
      card_lt_aux P.fst.cols P.snd.cols R.cols P.fst.cols_ne P.snd.cols_ne hcov hdisj hpos

/-- Neither component of `P : RectPart R` can equal `R`. -/
theorem fst_ne_parent {nx ny : Nat} {R : Rect nx ny} (P : RectPart R) : P.fst ≠ R := by
  intro h; have := P.card_lt.1; rw [h] at this; exact Nat.lt_irrefl _ this

/-- Neither component of `P : RectPart R` can equal `R` (`snd` version). -/
theorem snd_ne_parent {nx ny : Nat} {R : Rect nx ny} (P : RectPart R) : P.snd ≠ R := by
  intro h; have := P.card_lt.2; rw [h] at this; exact Nat.lt_irrefl _ this

/-- `P.mem R = false` since both parts have strictly smaller cardinality than `R`. -/
theorem not_mem_self {nx ny : Nat} {R : Rect nx ny} (P : RectPart R) : P.mem R = false := by
  simp only [mem, decide_eq_false_iff_not, not_or]
  exact ⟨P.fst_ne_parent.symm, P.snd_ne_parent.symm⟩

/-- Canonical row-split constructor from any disjoint covering `(V, W)` of `R`. -/
def mkRow {nx ny : Nat} (R V W : Rect nx ny)
    (hc1 : V.cols = R.cols) (hc2 : W.cols = R.cols)
    (hcov : ∀ i, R.rows i = (V.rows i || W.rows i))
    (hdisj : ∀ i, !(V.rows i && W.rows i) = true) : RectPart R :=
  if hord : minTrueIndex V.rows < minTrueIndex W.rows then
    ⟨V, W, Or.inl ⟨hc1, hc2, hcov, hdisj, hord⟩⟩
  else
    have hne : minTrueIndex V.rows ≠ minTrueIndex W.rows :=
      minTrueIndex_ne_of_disjoint V.rows_ne W.rows_ne hdisj
    ⟨W, V, Or.inl ⟨hc2, hc1, fun i => by rw [hcov i, Bool.or_comm],
      fun i => by rw [Bool.and_comm]; exact hdisj i, by omega⟩⟩

/-- Canonical column-split constructor from any disjoint covering `(V, W)` of `R`. -/
def mkCol {nx ny : Nat} (R V W : Rect nx ny)
    (hr1 : V.rows = R.rows) (hr2 : W.rows = R.rows)
    (hcov : ∀ j, R.cols j = (V.cols j || W.cols j))
    (hdisj : ∀ j, !(V.cols j && W.cols j) = true) : RectPart R :=
  if hord : minTrueIndex V.cols < minTrueIndex W.cols then
    ⟨V, W, Or.inr ⟨hr1, hr2, hcov, hdisj, hord⟩⟩
  else
    have hne : minTrueIndex V.cols ≠ minTrueIndex W.cols :=
      minTrueIndex_ne_of_disjoint V.cols_ne W.cols_ne hdisj
    ⟨W, V, Or.inr ⟨hr2, hr1, fun j => by rw [hcov j, Bool.or_comm],
      fun j => by rw [Bool.and_comm]; exact hdisj j, by omega⟩⟩

/-- Order extraction for canonical `mkRow`/`mkCol`: `{P.fst, P.snd} = {V, W}`. -/
theorem pair_eq_of_mem {nx ny : Nat} {R V W : Rect nx ny} (P : RectPart R)
    (h1 : P.mem V = true) (h2 : P.mem W = true) (hne : V ≠ W) :
    (P.fst = V ∧ P.snd = W) ∨ (P.fst = W ∧ P.snd = V) := by
  simp only [mem, decide_eq_true_eq] at h1 h2
  rcases h1 with h1f | h1s <;> rcases h2 with h2f | h2s
  · exfalso; exact hne (h1f.trans h2f.symm)
  · exact Or.inl ⟨h1f.symm, h2s.symm⟩
  · exact Or.inr ⟨h2f.symm, h1s.symm⟩
  · exfalso; exact hne (h1s.trans h2s.symm)

/-- Both input rectangles belong to `mkRow`. -/
theorem mem_mkRow {nx ny : Nat} (R V W : Rect nx ny)
    (hc1 : V.cols = R.cols) (hc2 : W.cols = R.cols)
    (hcov : ∀ i, R.rows i = (V.rows i || W.rows i))
    (hdisj : ∀ i, !(V.rows i && W.rows i) = true) (U : Rect nx ny) :
    (mkRow R V W hc1 hc2 hcov hdisj).mem U = true ↔ U = V ∨ U = W := by
  unfold mkRow; split <;> simp [mem, or_comm]

/-- Both input rectangles belong to `mkCol`. -/
theorem mem_mkCol {nx ny : Nat} (R V W : Rect nx ny)
    (hr1 : V.rows = R.rows) (hr2 : W.rows = R.rows)
    (hcov : ∀ j, R.cols j = (V.cols j || W.cols j))
    (hdisj : ∀ j, !(V.cols j && W.cols j) = true) (U : Rect nx ny) :
    (mkCol R V W hr1 hr2 hcov hdisj).mem U = true ↔ U = V ∨ U = W := by
  unfold mkCol; split <;> simp [mem, or_comm]

end RectPart

private structure MaskSplit (n : Nat) (base : Fin n → Bool) : Type where
  fst : Fin n → Bool
  snd : Fin n → Bool
  fst_ne : ∃ i, fst i = true
  snd_ne : ∃ i, snd i = true
  cov : ∀ i, base i = (fst i || snd i)
  disj : ∀ i, !(fst i && snd i) = true
  ord : minTrueIndex fst < minTrueIndex snd

private def checkMaskSplit? {n : Nat} (base m₁ : Fin n → Bool) : Option (MaskSplit n base) :=
  if hsub : (List.finRange n).all (fun i => !m₁ i || base i) = true then
    if hne1 : (List.finRange n).any m₁ = true then
      if hne2 : (List.finRange n).any (fun i => base i && !m₁ i) = true then
        if hord : minTrueIndex m₁ < minTrueIndex (fun i => base i && !m₁ i) then
          some {
            fst := m₁
            snd := fun i => base i && !m₁ i
            fst_ne := by rcases List.any_eq_true.mp hne1 with ⟨i, _, hi⟩; exact ⟨i, hi⟩
            snd_ne := by rcases List.any_eq_true.mp hne2 with ⟨i, _, hi⟩; exact ⟨i, hi⟩
            cov := fun i => by
              have hall : (!m₁ i || base i) = true := List.all_eq_true.mp hsub i (List.mem_finRange i)
              cases hbi : base i <;> cases hm1 : m₁ i <;> simp [hbi, hm1] at hall ⊢
            disj := fun i => by cases base i <;> cases m₁ i <;> rfl
            ord := hord
          }
        else none
      else none
    else none
  else none

private def allMaskSplits {n : Nat} (base : Fin n → Bool) : List (MaskSplit n base) :=
  (allNonemptyMasks n).filterMap (checkMaskSplit? base)

private theorem checkMaskSplit?_fst {n : Nat} (base m₁ : Fin n → Bool) (s : MaskSplit n base)
    (h : checkMaskSplit? base m₁ = some s) : s.fst = m₁ := by
  unfold checkMaskSplit? at h
  by_cases hsub : (List.finRange n).all (fun i => !m₁ i || base i) = true
  · simp only [hsub, ↓reduceDIte] at h
    by_cases hne1 : (List.finRange n).any m₁ = true
    · simp only [hne1, ↓reduceDIte] at h
      by_cases hne2 : (List.finRange n).any (fun i => base i && !m₁ i) = true
      · simp only [hne2, ↓reduceDIte] at h
        by_cases hord : minTrueIndex m₁ < minTrueIndex (fun i => base i && !m₁ i)
        · simp only [hord, ↓reduceDIte] at h; cases h; rfl
        · simp [hord] at h
      · simp [hne2] at h
    · simp [hne1] at h
  · simp [hsub] at h

private theorem allMaskSplits_nodup {n : Nat} (base : Fin n → Bool) :
    (allMaskSplits base).Nodup :=
  nodup_filterMap_inj (allNonemptyMasks_nodup n) fun m₁ m₂ s h1 h2 => by
    rw [← checkMaskSplit?_fst base m₁ s h1, ← checkMaskSplit?_fst base m₂ s h2]

private def rowPartOfSplit {nx ny : Nat} (R : Rect nx ny) (s : MaskSplit nx R.rows) : RectPart R :=
  ⟨⟨s.fst, R.cols, s.fst_ne, R.cols_ne⟩, ⟨s.snd, R.cols, s.snd_ne, R.cols_ne⟩,
    Or.inl ⟨rfl, rfl, s.cov, s.disj, s.ord⟩⟩

private def colPartOfSplit {nx ny : Nat} (R : Rect nx ny) (s : MaskSplit ny R.cols) : RectPart R :=
  ⟨⟨R.rows, s.fst, R.rows_ne, s.fst_ne⟩, ⟨R.rows, s.snd, R.rows_ne, s.snd_ne⟩,
    Or.inr ⟨rfl, rfl, s.cov, s.disj, s.ord⟩⟩

/-- Duplicate-free enumeration of all canonical unordered bipartitions `P(R)`. -/
def allParts {nx ny : Nat} (R : Rect nx ny) : List (RectPart R) :=
  (allMaskSplits R.rows).map (rowPartOfSplit R) ++
  (allMaskSplits R.cols).map (colPartOfSplit R)

/-- `allParts R` contains no duplicates. -/
theorem allParts_nodup {nx ny : Nat} (R : Rect nx ny) : (allParts R).Nodup := by
  rw [allParts, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine nodup_map_inj (allMaskSplits_nodup R.rows) fun s₁ s₂ heq => ?_
    have h1 : s₁.fst = s₂.fst := congrArg (fun P => P.fst.rows) heq
    have h2 : s₁.snd = s₂.snd := congrArg (fun P => P.snd.rows) heq
    cases s₁; cases s₂; simp only at h1 h2; subst h1; subst h2; rfl
  · refine nodup_map_inj (allMaskSplits_nodup R.cols) fun s₁ s₂ heq => ?_
    have h1 : s₁.fst = s₂.fst := congrArg (fun P => P.fst.cols) heq
    have h2 : s₁.snd = s₂.snd := congrArg (fun P => P.snd.cols) heq
    cases s₁; cases s₂; simp only at h1 h2; subst h1; subst h2; rfl
  · intro P1 hP1 P2 hP2 heq; subst heq
    rw [List.mem_map] at hP1 hP2
    rcases hP1 with ⟨s₁, _, rfl⟩; rcases hP2 with ⟨s₂, _, heq2⟩
    exact (rowPartOfSplit R s₁).fst_ne_parent
      (Rect.ext (congrArg (fun P => P.fst.rows) heq2.symm) rfl)

/-- Every canonical partition `P : RectPart R` appears in `allParts R`. -/
theorem mem_allParts {nx ny : Nat} {R : Rect nx ny} (P : RectPart R) : P ∈ allParts R := by
  have hmem_split : ∀ {n : Nat} {base f₁ f₂ : Fin n → Bool}
      (hf1 : ∃ i, f₁ i = true) (hf2 : ∃ i, f₂ i = true)
      (hcov : ∀ i, base i = (f₁ i || f₂ i)) (hdisj : ∀ i, !(f₁ i && f₂ i) = true)
      (hord : minTrueIndex f₁ < minTrueIndex f₂),
      (⟨f₁, f₂, hf1, hf2, hcov, hdisj, hord⟩ : MaskSplit n base) ∈ allMaskSplits base := by
    intro n base f₁ f₂ hf1 hf2 hcov hdisj hord
    have hf2eq : f₂ = fun i => base i && !f₁ i := by
      funext i; have hc := hcov i; have hd := hdisj i
      cases hbi : base i <;> cases h1 : f₁ i <;> cases h2 : f₂ i <;> simp [hbi, h1, h2] at hc hd ⊢
    have hsub : (List.finRange n).all (fun i => !f₁ i || base i) = true := by
      rw [List.all_eq_true]; intro i _; have hc := hcov i; cases h1 : f₁ i <;> simp [hc, h1]
    have hne1 : (List.finRange n).any f₁ = true := by
      rw [List.any_eq_true]; rcases hf1 with ⟨i, hi⟩; exact ⟨i, List.mem_finRange i, hi⟩
    have hne2 : (List.finRange n).any (fun i => base i && !f₁ i) = true := by
      rw [List.any_eq_true]; rcases hf2 with ⟨i, hi⟩
      refine ⟨i, List.mem_finRange i, ?_⟩
      change (fun i => base i && !f₁ i) i = true; rw [← hf2eq]; exact hi
    have hord' : minTrueIndex f₁ < minTrueIndex (fun i => base i && !f₁ i) := by
      rw [← hf2eq]; exact hord
    rw [allMaskSplits, List.mem_filterMap]
    refine ⟨f₁, (mem_allNonemptyMasks f₁).mpr hf1, ?_⟩
    unfold checkMaskSplit?
    simp only [hsub, ↓reduceDIte, hne1, hne2, hord', Option.some.injEq]
    subst hf2eq; rfl
  rw [allParts, List.mem_append, List.mem_map, List.mem_map]
  rcases P.isSplit with ⟨hc1, hc2, hcov, hdisj, hord⟩ | ⟨hr1, hr2, hcov, hdisj, hord⟩
  · exact Or.inl ⟨_, hmem_split P.fst.rows_ne P.snd.rows_ne hcov hdisj hord,
      RectPart.ext (Rect.ext rfl hc1.symm) (Rect.ext rfl hc2.symm)⟩
  · exact Or.inr ⟨_, hmem_split P.fst.cols_ne P.snd.cols_ne hcov hdisj hord,
      RectPart.ext (Rect.ext hr1.symm rfl) (Rect.ext hr2.symm rfl)⟩

/-- Every non-monochromatic rectangle under a total relation `T` admits at least one partition. -/
theorem exists_rectPart_of_not_isMono {nx ny nz : Nat} (T : CommRel nx ny nz)
    {R : Rect nx ny} (hnm : ¬ T.IsMono R) : Nonempty (RectPart R) := by
  by_cases hrows : ∃ i₁ i₂ : Fin nx, i₁ ≠ i₂ ∧ R.rows i₁ = true ∧ R.rows i₂ = true
  · rcases hrows with ⟨i₁, i₂, hne, hi1, hi2⟩
    let m₁ : Fin nx → Bool := fun i => decide (i = i₁)
    let m₂ : Fin nx → Bool := fun i => R.rows i && !m₁ i
    have hm1 : ∃ i, m₁ i = true := ⟨i₁, by simp [m₁]⟩
    have hm2 : ∃ i, m₂ i = true := ⟨i₂, by simp [m₂, m₁, hne.symm, hi2]⟩
    have hcov : ∀ i, R.rows i = (m₁ i || m₂ i) := fun i => by
      by_cases hi : i = i₁ <;> simp [m₁, m₂, hi, hi1]
    have hdisj : ∀ i, !(m₁ i && m₂ i) = true := fun i => by
      by_cases hi : i = i₁ <;> simp [m₁, m₂, hi]
    exact ⟨RectPart.mkRow R ⟨m₁, R.cols, hm1, R.cols_ne⟩
      ⟨m₂, R.cols, hm2, R.cols_ne⟩ rfl rfl hcov hdisj⟩
  · by_cases hcols : ∃ j₁ j₂ : Fin ny, j₁ ≠ j₂ ∧ R.cols j₁ = true ∧ R.cols j₂ = true
    · rcases hcols with ⟨j₁, j₂, hne, hj1, hj2⟩
      let m₁ : Fin ny → Bool := fun j => decide (j = j₁)
      let m₂ : Fin ny → Bool := fun j => R.cols j && !m₁ j
      have hm1 : ∃ j, m₁ j = true := ⟨j₁, by simp [m₁]⟩
      have hm2 : ∃ j, m₂ j = true := ⟨j₂, by simp [m₂, m₁, hne.symm, hj2]⟩
      have hcov : ∀ j, R.cols j = (m₁ j || m₂ j) := fun j => by
        by_cases hj : j = j₁ <;> simp [m₁, m₂, hj, hj1]
      have hdisj : ∀ j, !(m₁ j && m₂ j) = true := fun j => by
        by_cases hj : j = j₁ <;> simp [m₁, m₂, hj]
      exact ⟨RectPart.mkCol R ⟨R.rows, m₁, R.rows_ne, hm1⟩
        ⟨R.rows, m₂, R.rows_ne, hm2⟩ rfl rfl hcov hdisj⟩
    · exfalso; apply hnm
      rcases R.rows_ne with ⟨i₀, hi₀⟩; rcases R.cols_ne with ⟨j₀, hj₀⟩
      rcases T.total i₀ j₀ with ⟨z₀, hz₀⟩
      refine ⟨z₀, fun x y hxy => ?_⟩
      simp only [Rect.memCell, Bool.and_eq_true] at hxy
      have hx : x = i₀ := Decidable.byContradiction fun hne => hrows ⟨x, i₀, hne, hxy.1, hi₀⟩
      have hy : y = j₀ := Decidable.byContradiction fun hne => hcols ⟨y, j₀, hne, hxy.2, hj₀⟩
      subst hx; subst hy; exact hz₀

/-! ## Section 3: Recursive Monochromatic Partition Trees & `C^P(T)` -/

/-- Rooted binary tree recursively partitioning rectangles via canonical `RectPart` splits. -/
inductive ProtocolTree (nx ny : Nat) : Type
  | leaf (r : Rect nx ny) : ProtocolTree nx ny
  | split (r : Rect nx ny) (part : RectPart r) (left right : ProtocolTree nx ny) :
      ProtocolTree nx ny
  deriving DecidableEq

namespace ProtocolTree

/-- Root rectangle associated with a `ProtocolTree`. -/
def root {nx ny : Nat} : ProtocolTree nx ny → Rect nx ny
  | .leaf r => r
  | .split r _ _ _ => r

/-- Number of leaves in a `ProtocolTree` (`≥ 1`). -/
def leafCount {nx ny : Nat} : ProtocolTree nx ny → Nat
  | .leaf _ => 1
  | .split _ _ tl tr => tl.leafCount + tr.leafCount

/-- Every `ProtocolTree` has at least `1` leaf. -/
theorem leafCount_pos {nx ny : Nat} (t : ProtocolTree nx ny) : 1 ≤ t.leafCount := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | split _ _ _ _ _ _ => simp only [leafCount]; omega

/-- Validity of `t` as a recursive monochromatic partition of `R` under `T`. -/
def IsValidFor {nx ny nz : Nat} (T : CommRel nx ny nz) :
    Rect nx ny → ProtocolTree nx ny → Prop
  | R, .leaf r => r = R ∧ T.IsMono r
  | R, .split r part tl tr => r = R ∧ IsValidFor T part.fst tl ∧ IsValidFor T part.snd tr

/-- Computable Boolean validity checker for `ProtocolTree`. -/
def isValidForBool {nx ny nz : Nat} (T : CommRel nx ny nz) :
    Rect nx ny → ProtocolTree nx ny → Bool
  | R, .leaf r => decide (r = R) && T.isMonoBool r
  | R, .split r part tl tr =>
      decide (r = R) && isValidForBool T part.fst tl && isValidForBool T part.snd tr

/-- `isValidForBool` accurately reflects `IsValidFor`. -/
theorem isValidForBool_eq_true_iff {nx ny nz : Nat} (T : CommRel nx ny nz)
    (R : Rect nx ny) (t : ProtocolTree nx ny) :
    t.isValidForBool T R = true ↔ t.IsValidFor T R := by
  induction t generalizing R with
  | leaf r => simp [isValidForBool, IsValidFor, T.isMonoBool_eq_true_iff]
  | split r part tl tr ihl ihr => simp [isValidForBool, IsValidFor, ihl, ihr, and_assoc]

instance instDecidableIsValidFor {nx ny nz : Nat} (T : CommRel nx ny nz)
    (R : Rect nx ny) (t : ProtocolTree nx ny) : Decidable (t.IsValidFor T R) :=
  decidable_of_iff (t.isValidForBool T R = true) (isValidForBool_eq_true_iff T R t)

/-- Boolean predicate testing whether `U` appears as a leaf in `t`. -/
def hasLeaf {nx ny : Nat} (U : Rect nx ny) : ProtocolTree nx ny → Bool
  | .leaf r => decide (r = U)
  | .split _ _ tl tr => tl.hasLeaf U || tr.hasLeaf U

/-- Every leaf `U` of a valid tree `t` has `U.memCell c` contained in `R.memCell c`. -/
theorem memCell_of_hasLeaf {nx ny nz : Nat} {T : CommRel nx ny nz} {R U : Rect nx ny}
    {t : ProtocolTree nx ny} (ht : t.IsValidFor T R) (hle : t.hasLeaf U = true)
    {c : Fin nx × Fin ny} (hc : U.memCell c = true) : R.memCell c = true := by
  induction t generalizing R with
  | leaf r =>
      simp only [hasLeaf, decide_eq_true_eq] at hle; rw [ht.1] at hle; subst hle; exact hc
  | split r part tl tr ihl ihr =>
      simp only [hasLeaf, Bool.or_eq_true] at hle; rcases ht with ⟨rfl, htl, htr⟩
      rw [part.memCell_iff]
      exact hle.elim (fun hl => Or.inl (ihl htl hl)) (fun hr => Or.inr (ihr htr hr))

/-- Every cell `c` in `R` belongs to some leaf of any valid `ProtocolTree` for `R`. -/
theorem exists_hasLeaf_memCell {nx ny nz : Nat} {T : CommRel nx ny nz} {R : Rect nx ny}
    {t : ProtocolTree nx ny} (ht : t.IsValidFor T R) {c : Fin nx × Fin ny}
    (hc : R.memCell c = true) :
    ∃ U, t.hasLeaf U = true ∧ U.memCell c = true := by
  induction t generalizing R with
  | leaf r => rcases ht with ⟨rfl, _⟩; exact ⟨r, by simp [hasLeaf], hc⟩
  | split r part tl tr ihl ihr =>
      rcases ht with ⟨rfl, htl, htr⟩; rw [part.memCell_iff] at hc
      rcases hc with h1 | h2
      · rcases ihl htl h1 with ⟨U, hlu, hcu⟩; exact ⟨U, by simp [hasLeaf, hlu], hcu⟩
      · rcases ihr htr h2 with ⟨U, hru, hcu⟩; exact ⟨U, by simp [hasLeaf, hru], hcu⟩

/-- Replace the unique leaf matching `target` in `t` with subtree `sub`. -/
def replaceLeaf {nx ny : Nat} :
    ProtocolTree nx ny → Rect nx ny → ProtocolTree nx ny → ProtocolTree nx ny
  | .leaf r, target, sub => if r = target then sub else .leaf r
  | .split r part tl tr, target, sub =>
      .split r part (tl.replaceLeaf target sub) (tr.replaceLeaf target sub)

private theorem replaceLeaf_eq_self_of_hasLeaf_false {nx ny : Nat}
    {target : Rect nx ny} {sub t : ProtocolTree nx ny} (h : t.hasLeaf target = false) :
    t.replaceLeaf target sub = t := by
  induction t with
  | leaf r => simp only [hasLeaf, decide_eq_false_iff_not] at h; simp only [replaceLeaf, h, ↓reduceIte]
  | split r part tl tr ihl ihr =>
      simp only [hasLeaf, Bool.or_eq_false_iff] at h; simp only [replaceLeaf, ihl h.1, ihr h.2]

/-- Replacing a leaf `target` (occurring in `t`) increases `leafCount` by `sub.leafCount - 1`. -/
theorem leafCount_replaceLeaf {nx ny nz : Nat} {T : CommRel nx ny nz} {R target : Rect nx ny}
    {t sub : ProtocolTree nx ny} (ht : t.IsValidFor T R) (hmem : t.hasLeaf target = true) :
    (t.replaceLeaf target sub).leafCount + 1 = t.leafCount + sub.leafCount := by
  induction t generalizing R with
  | leaf r =>
      rcases ht with ⟨rfl, _⟩; simp only [hasLeaf, decide_eq_true_eq] at hmem; subst hmem
      simp only [replaceLeaf, ↓reduceIte, leafCount]; exact Nat.add_comm _ 1
  | split r part tl tr ihl ihr =>
      rcases ht with ⟨rfl, htl, htr⟩
      simp only [hasLeaf, Bool.or_eq_true] at hmem; simp only [replaceLeaf, leafCount]
      by_cases hl : tl.hasLeaf target = true
      · have hr_not : tr.hasLeaf target = false := by
          by_cases hr_mem : tr.hasLeaf target = true
          · exfalso; obtain ⟨c, hc⟩ := target.exists_memCell
            exact part.disjoint_memCell c ⟨memCell_of_hasLeaf htl hl hc, memCell_of_hasLeaf htr hr_mem hc⟩
          · exact Bool.eq_false_iff.mpr hr_mem
        rw [replaceLeaf_eq_self_of_hasLeaf_false hr_not]; have := ihl htl hl; omega
      · have hlf : tl.hasLeaf target = false := Bool.eq_false_iff.mpr hl
        have hr : tr.hasLeaf target = true := hmem.resolve_left (by simp [hlf])
        rw [replaceLeaf_eq_self_of_hasLeaf_false hlf]; have := ihr htr hr; omega

/-- Replacing leaf `target` in a `T'`-valid tree by a `T`-valid subtree `sub` yields a `T`-valid
tree provided every non-`target` leaf of `t` is already monochromatic under `T`. -/
theorem isValidFor_replaceLeaf {nx ny nz : Nat} {T T' : CommRel nx ny nz}
    {R target : Rect nx ny} {t sub : ProtocolTree nx ny}
    (ht : t.IsValidFor T' R) (hsub : sub.IsValidFor T target)
    (hmono : ∀ U, t.hasLeaf U = true → U ≠ target → T.IsMono U) :
    (t.replaceLeaf target sub).IsValidFor T R := by
  induction t generalizing R with
  | leaf r =>
      rcases ht with ⟨rfl, _⟩; simp only [replaceLeaf]
      by_cases hrt : r = target
      · subst hrt; simp [hsub]
      · simp only [hrt, ↓reduceIte, IsValidFor]; exact ⟨True.intro, hmono r (by simp [hasLeaf]) hrt⟩
  | split r part tl tr ihl ihr =>
      rcases ht with ⟨rfl, htl, htr⟩; simp only [replaceLeaf, IsValidFor]
      exact ⟨True.intro, ihl htl (fun U hU hne => hmono U (by simp [hasLeaf, hU]) hne),
        ihr htr (fun U hU hne => hmono U (by simp [hasLeaf, hU]) hne)⟩

/-- Membership of a leaf in `replaceLeaf target sub t` comes from either `sub` or non-`target`
leaves of `t`. -/
theorem hasLeaf_replaceLeaf_imp {nx ny : Nat} {target U : Rect nx ny}
    {t sub : ProtocolTree nx ny} (h : (t.replaceLeaf target sub).hasLeaf U = true) :
    sub.hasLeaf U = true ∨ (t.hasLeaf U = true ∧ U ≠ target) := by
  induction t with
  | leaf r =>
      simp only [replaceLeaf] at h
      by_cases hrt : r = target
      · simp [hrt] at h; exact Or.inl h
      · simp only [hrt, ↓reduceIte, hasLeaf, decide_eq_true_eq] at h; subst h; exact Or.inr ⟨by simp [hasLeaf], hrt⟩
  | split r part tl tr ihl ihr =>
      simp only [replaceLeaf, hasLeaf, Bool.or_eq_true] at h
      exact h.elim (fun hl => (ihl hl).elim Or.inl (fun ⟨hl', hne⟩ => Or.inr ⟨by simp [hasLeaf, hl'], hne⟩))
        (fun hr => (ihr hr).elim Or.inl (fun ⟨hr', hne⟩ => Or.inr ⟨by simp [hasLeaf, hr'], hne⟩))

end ProtocolTree

/-- Proposition asserting `R` admits a recursive monochromatic partition of at most `k` leaves. -/
def HasProtoPartLe {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) (k : Nat) : Prop :=
  ∃ t : ProtocolTree nx ny, t.IsValidFor T R ∧ t.leafCount ≤ k

/-- Specification of the exact minimum protocol partition number `C^P(R) = k`. -/
def IsMinProtoPart {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) (k : Nat) : Prop :=
  HasProtoPartLe T R k ∧ ∀ t : ProtocolTree nx ny, t.IsValidFor T R → k ≤ t.leafCount

private def pickBestTree {nx ny : Nat} :
    List (ProtocolTree nx ny) → ProtocolTree nx ny → ProtocolTree nx ny
  | [], best => best
  | t :: rest, best =>
      if t.leafCount < best.leafCount then pickBestTree rest t else pickBestTree rest best

private theorem pickBestTree_mem {nx ny : Nat} (l : List (ProtocolTree nx ny))
    (best : ProtocolTree nx ny) :
    pickBestTree l best = best ∨ pickBestTree l best ∈ l := by
  induction l generalizing best with
  | nil => exact Or.inl rfl
  | cons t rest ih =>
      simp only [pickBestTree]
      split
      · rcases ih t with h | h
        · rw [h]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem t h)
      · rcases ih best with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem t h)

private theorem pickBestTree_le {nx ny : Nat} (l : List (ProtocolTree nx ny))
    (best : ProtocolTree nx ny) :
    (pickBestTree l best).leafCount ≤ best.leafCount ∧
    ∀ t ∈ l, (pickBestTree l best).leafCount ≤ t.leafCount := by
  induction l generalizing best with
  | nil => exact ⟨Nat.le_refl _, fun _ ht => by cases ht⟩
  | cons t rest ih =>
      simp only [pickBestTree]
      split
      · rename_i hlt
        obtain ⟨hle, hall⟩ := ih t
        refine ⟨Nat.le_trans hle (Nat.le_of_lt hlt), fun u hu => ?_⟩
        exact (List.mem_cons.mp hu).elim (fun h => h ▸ hle) (hall u)
      · rename_i hnlt
        obtain ⟨hle, hall⟩ := ih best
        refine ⟨hle, fun u hu => ?_⟩
        exact (List.mem_cons.mp hu).elim (fun h => h ▸ by omega) (hall u)

private def optProtocolTreeFuel {nx ny nz : Nat} (T : CommRel nx ny nz) :
    Nat → Rect nx ny → ProtocolTree nx ny
  | 0, R => .leaf R
  | d + 1, R =>
      if T.isMonoBool R = true then
        .leaf R
      else
        let cands : List (ProtocolTree nx ny) :=
          (allParts R).map fun P =>
            .split R P (optProtocolTreeFuel T d P.fst) (optProtocolTreeFuel T d P.snd)
        match cands with
        | [] => .leaf R
        | t₀ :: rest => pickBestTree rest t₀

/-- Constructive optimal `ProtocolTree` for any nonempty subrectangle `R`, built by
structural recursion on fuel `R.card`. -/
def optProtocolTree {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) :
    ProtocolTree nx ny :=
  optProtocolTreeFuel T R.card R

/-- Computable exact protocol partition number `C^P(R)` of rectangle `R` under `T`. -/
def protoPartNumRect {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) : Nat :=
  (optProtocolTree T R).leafCount

/-- Exact protocol partition number `C^P(T)` of the full relation `T`. -/
def protoPartNum {nx ny nz : Nat} (T : CommRel nx ny nz) : Nat :=
  protoPartNumRect T (Rect.top nx ny T.nx_pos T.ny_pos)

private theorem optProtocolTreeFuel_spec {nx ny nz : Nat} (T : CommRel nx ny nz) :
    ∀ (d : Nat) (R : Rect nx ny), R.card ≤ d →
      (optProtocolTreeFuel T d R).IsValidFor T R ∧
      ∀ t : ProtocolTree nx ny, t.IsValidFor T R → (optProtocolTreeFuel T d R).leafCount ≤ t.leafCount := by
  intro d
  induction d with
  | zero => intro R hle; exfalso; have := R.card_pos; omega
  | succ d ih =>
      intro R hle
      by_cases hmono : T.isMonoBool R = true
      · simp only [optProtocolTreeFuel, hmono, ↓reduceIte]
        exact ⟨⟨rfl, (T.isMonoBool_eq_true_iff R).mp hmono⟩, fun t _ => t.leafCount_pos⟩
      · have hnm : ¬ T.IsMono R := fun h => hmono ((T.isMonoBool_eq_true_iff R).mpr h)
        obtain ⟨P₀⟩ := exists_rectPart_of_not_isMono T hnm
        let cands : List (ProtocolTree nx ny) :=
          (allParts R).map fun P =>
            ProtocolTree.split R P (optProtocolTreeFuel T d P.fst) (optProtocolTreeFuel T d P.snd)
        have hcand_valid : ∀ c ∈ cands, c.IsValidFor T R := by
          intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨P, _, rfl⟩
          exact ⟨rfl,
            (ih P.fst (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le P.card_lt.1 hle))).1,
            (ih P.snd (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le P.card_lt.2 hle))).1⟩
        have hc0 : ProtocolTree.split R P₀ (optProtocolTreeFuel T d P₀.fst)
            (optProtocolTreeFuel T d P₀.snd) ∈ cands := by
          rw [List.mem_map]; exact ⟨P₀, mem_allParts P₀, rfl⟩
        have hne : cands ≠ [] := fun hem => by rw [hem] at hc0; cases hc0
        obtain ⟨t₀, rest, hmatch⟩ : ∃ t₀ rest, cands = t₀ :: rest := by
          cases h : cands with | nil => exact absurd h hne | cons a l => exact ⟨a, l, rfl⟩
        have hbest : optProtocolTreeFuel T (d + 1) R = pickBestTree rest t₀ := by
          simp only [optProtocolTreeFuel, Bool.eq_false_iff.mpr hmono, Bool.false_eq_true, ↓reduceIte]
          change (match cands with | [] => ProtocolTree.leaf R | a :: l => pickBestTree l a) = _
          rw [hmatch]
        have hmem : optProtocolTreeFuel T (d + 1) R ∈ cands := by
          rw [hbest, hmatch]
          rcases pickBestTree_mem rest t₀ with hp | hp
          · rw [hp]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem t₀ hp
        refine ⟨hcand_valid _ hmem, fun t ht => ?_⟩
        cases t with
        | leaf r => exfalso; rcases ht with ⟨rfl, hm⟩; exact hnm hm
        | split r P tl tr =>
            rcases ht with ⟨rfl, htl, htr⟩
            have hPmem : ProtocolTree.split r P (optProtocolTreeFuel T d P.fst)
                (optProtocolTreeFuel T d P.snd) ∈ cands := by
              rw [List.mem_map]; exact ⟨P, mem_allParts P, rfl⟩
            have hle_best : (optProtocolTreeFuel T (d + 1) r).leafCount ≤
                (ProtocolTree.split r P (optProtocolTreeFuel T d P.fst)
                  (optProtocolTreeFuel T d P.snd)).leafCount := by
              rw [hbest]; rw [hmatch, List.mem_cons] at hPmem
              exact hPmem.elim (fun heq => heq ▸ (pickBestTree_le rest t₀).1)
                (fun hrest => (pickBestTree_le rest t₀).2 _ hrest)
            have ih1 := (ih P.fst (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le P.card_lt.1 hle))).2 tl htl
            have ih2 := (ih P.snd (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le P.card_lt.2 hle))).2 tr htr
            simp only [ProtocolTree.leafCount] at hle_best ⊢; omega

/-- `optProtocolTree T R` is always valid for `R` under `T`, and achieves minimum leaf count
among all valid `ProtocolTree`s for `R`. -/
theorem optProtocolTree_spec {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) :
    (optProtocolTree T R).IsValidFor T R ∧
    ∀ t : ProtocolTree nx ny, t.IsValidFor T R → (optProtocolTree T R).leafCount ≤ t.leafCount :=
  optProtocolTreeFuel_spec T R.card R (Nat.le_refl _)

/-- `protoPartNumRect T R` satisfies `IsMinProtoPart T R`. -/
theorem protoPartNumRect_spec {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) :
    IsMinProtoPart T R (protoPartNumRect T R) := by
  obtain ⟨hv, hmin⟩ := optProtocolTree_spec T R
  exact ⟨⟨optProtocolTree T R, hv, Nat.le_refl _⟩, hmin⟩

/-- `protoPartNum T` satisfies `IsMinProtoPart T (Rect.top ...)`. -/
theorem protoPartNum_spec {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsMinProtoPart T (Rect.top nx ny T.nx_pos T.ny_pos) (protoPartNum T) :=
  protoPartNumRect_spec T _

/-- If `T.IsMono R`, then `protoPartNumRect T R = 1`. -/
theorem protoPartNumRect_of_isMono {nx ny nz : Nat} (T : CommRel nx ny nz) {R : Rect nx ny}
    (hm : T.IsMono R) : protoPartNumRect T R = 1 := by
  have h1 : 1 ≤ protoPartNumRect T R := (optProtocolTree T R).leafCount_pos
  have h2 : protoPartNumRect T R ≤ 1 := (protoPartNumRect_spec T R).2 (.leaf R) ⟨rfl, hm⟩
  omega

/-- Subadditivity of `C^P(R)`: for any partition `P ∈ P(R)`, `C^P(R) ≤ C^P(P.fst) + C^P(P.snd)`. -/
theorem protoPartNumRect_subadditive {nx ny nz : Nat} (T : CommRel nx ny nz)
    {R : Rect nx ny} (P : RectPart R) :
    protoPartNumRect T R ≤ protoPartNumRect T P.fst + protoPartNumRect T P.snd :=
  (protoPartNumRect_spec T R).2
    (.split R P (optProtocolTree T P.fst) (optProtocolTree T P.snd))
    ⟨rfl, (optProtocolTree_spec T P.fst).1, (optProtocolTree_spec T P.snd).1⟩

/-- Every nonempty rectangle satisfies `1 ≤ protoPartNumRect T R`. -/
theorem protoPartNumRect_pos {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) :
    1 ≤ protoPartNumRect T R :=
  (optProtocolTree T R).leafCount_pos

/-! ## Section 4: De Morgan Formulas `U_2`, `B2Form` Bridge, & Inline `KW90` (`Theorem 1`) -/

/-- De Morgan Boolean formulas over basis `U_2 = {x_i, ¬x_i, ∧, ∨}`. -/
inductive DMFormula (n : Nat) : Type
  | lit (i : Fin n) (neg : Bool) : DMFormula n
  | and (l r : DMFormula n) : DMFormula n
  | or (l r : DMFormula n) : DMFormula n
  deriving DecidableEq, Repr

namespace DMFormula

/-- Evaluate a `DMFormula n` on assignment `x : Fin n → Bool`. -/
def eval {n : Nat} : DMFormula n → (Fin n → Bool) → Bool
  | .lit i neg, x => if neg then !x i else x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Formula size `L_{U_2}(φ)`: exact count of literal leaves (`≥ 1`). -/
def size {n : Nat} : DMFormula n → Nat
  | .lit _ _ => 1
  | .and l r => l.size + r.size
  | .or l r => l.size + r.size

/-- Every `DMFormula n` has `1 ≤ size`. -/
theorem size_pos {n : Nat} (φ : DMFormula n) : 1 ≤ φ.size := by
  induction φ with
  | lit _ _ => exact Nat.le_refl 1
  | and _ _ _ _ => simp only [size]; omega
  | or _ _ _ _ => simp only [size]; omega

/-- Canonical embedding of a `DMFormula n` into `FMP82FullBasisFormulaCore.B2Form n`. -/
def toB2Form {n : Nat} : DMFormula n → B2Form n
  | .lit i false => .var i
  | .lit i true => .gate (fun a _ => !a) (.var i) (.const false)
  | .and l r => .gate Bool.and l.toB2Form r.toB2Form
  | .or l r => .gate Bool.or l.toB2Form r.toB2Form

/-- `toB2Form` preserves Boolean evaluation identically. -/
theorem toB2Form_eval {n : Nat} (φ : DMFormula n) (x : Fin n → Bool) :
    φ.toB2Form.eval x = φ.eval x := by
  induction φ with
  | lit i neg => cases neg <;> rfl
  | and l r ihl ihr => simp [toB2Form, B2Form.eval, eval, ihl, ihr]
  | or l r ihl ihr => simp [toB2Form, B2Form.eval, eval, ihl, ihr]

/-- `toB2Form` preserves exact variable-leaf size (`B2Form.leafSize = DMFormula.size`). -/
theorem toB2Form_leafSize {n : Nat} (φ : DMFormula n) :
    φ.toB2Form.leafSize = φ.size := by
  induction φ with
  | lit i neg => cases neg <;> rfl
  | and l r ihl ihr => simp [toB2Form, B2Form.leafSize, size, ihl, ihr]
  | or l r ihl ihr => simp [toB2Form, B2Form.leafSize, size, ihl, ihr]

end DMFormula

/-- Exact syntactic predicate carving out the De Morgan `U_2` subbasis inside `B2Form n`. -/
inductive IsDeMorgan {n : Nat} : B2Form n → Prop
  | var (i : Fin n) : IsDeMorgan (.var i)
  | negVar (i : Fin n) : IsDeMorgan (.gate (fun a _ => !a) (.var i) (.const false))
  | and {l r : B2Form n} : IsDeMorgan l → IsDeMorgan r → IsDeMorgan (.gate Bool.and l r)
  | or {l r : B2Form n} : IsDeMorgan l → IsDeMorgan r → IsDeMorgan (.gate Bool.or l r)

/-- Every `DMFormula.toB2Form` satisfies `IsDeMorgan`. -/
theorem isDeMorgan_toB2Form {n : Nat} (φ : DMFormula n) : IsDeMorgan φ.toB2Form := by
  induction φ with
  | lit i neg => cases neg; exact IsDeMorgan.var i; exact IsDeMorgan.negVar i
  | and _ _ ihl ihr => exact IsDeMorgan.and ihl ihr
  | or _ _ ihl ihr => exact IsDeMorgan.or ihl ihr

/-- Conversely, every `B2Form` satisfying `IsDeMorgan` comes from a `DMFormula` of identical
semantics and size. -/
theorem exists_dmFormula_of_isDeMorgan {n : Nat} {ψ : B2Form n} (h : IsDeMorgan ψ) :
    ∃ φ : DMFormula n, φ.toB2Form = ψ ∧ φ.eval = ψ.eval ∧ φ.size = ψ.leafSize := by
  induction h with
  | var i => exact ⟨.lit i false, rfl, rfl, rfl⟩
  | negVar i => exact ⟨.lit i true, rfl, rfl, rfl⟩
  | and _ _ ihl ihr =>
      rcases ihl with ⟨φ₁, h1, he1, hs1⟩; rcases ihr with ⟨φ₂, h2, he2, hs2⟩
      refine ⟨.and φ₁ φ₂, by simp [DMFormula.toB2Form, h1, h2], ?_, ?_⟩
      · funext x; simp [DMFormula.eval, B2Form.eval, congrFun he1 x, congrFun he2 x]
      · simp [DMFormula.size, B2Form.leafSize, hs1, hs2]
  | or _ _ ihl ihr =>
      rcases ihl with ⟨φ₁, h1, he1, hs1⟩; rcases ihr with ⟨φ₂, h2, he2, hs2⟩
      refine ⟨.or φ₁ φ₂, by simp [DMFormula.toB2Form, h1, h2], ?_, ?_⟩
      · funext x; simp [DMFormula.eval, B2Form.eval, congrFun he1 x, congrFun he2 x]
      · simp [DMFormula.size, B2Form.leafSize, hs1, hs2]

/-- Predicate asserting `f` admits a De Morgan formula of size at most `s`. -/
def HasDMFormulaSizeLe {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∃ φ : DMFormula n, φ.eval = f ∧ φ.size ≤ s

/-- Exact minimum De Morgan (`U_2`) formula size `L(f) = s`. -/
def IsMinDMFormulaSize {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  HasDMFormulaSizeLe f s ∧ ∀ φ : DMFormula n, φ.eval = f → s ≤ φ.size

/-- Duplicate-free list of all `1`-inputs of `f : (Fin n → Bool) → Bool`. -/
def onesList {n : Nat} (f : (Fin n → Bool) → Bool) : List (Fin n → Bool) :=
  (allMasks n).filter f

/-- Duplicate-free list of all `0`-inputs of `f : (Fin n → Bool) → Bool`. -/
def zerosList {n : Nat} (f : (Fin n → Bool) → Bool) : List (Fin n → Bool) :=
  (allMasks n).filter (fun y => !f y)

/-- If `∃ x, f x = true`, then `0 < (onesList f).length`. -/
theorem onesList_length_pos {n : Nat} (f : (Fin n → Bool) → Bool) (h1 : ∃ x, f x = true) :
    0 < (onesList f).length := by
  rcases h1 with ⟨x, hx⟩
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem_allMasks x, hx⟩)

/-- If `∃ y, f y = false`, then `0 < (zerosList f).length`. -/
theorem zerosList_length_pos {n : Nat} (f : (Fin n → Bool) → Bool) (h0 : ∃ y, f y = false) :
    0 < (zerosList f).length := by
  rcases h0 with ⟨y, hy⟩
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem_allMasks y, by simp [hy]⟩)

/-- Karchmer–Wigderson search relation `T_f` associated with a non-constant Boolean function `f`. -/
def kwRel {n : Nat} (f : (Fin n → Bool) → Bool)
    (h1 : ∃ x, f x = true) (h0 : ∃ y, f y = false) :
    CommRel (onesList f).length (zerosList f).length n where
  rel := fun i j k => (onesList f)[i] k != (zerosList f)[j] k
  nx_pos := onesList_length_pos f h1
  ny_pos := zerosList_length_pos f h0
  total := fun i j => by
    have hxi : f ((onesList f)[i]) = true := (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    have hyj : f ((zerosList f)[j]) = false := by
      have hm := (List.mem_filter.mp (List.getElem_mem j.isLt)).2
      simp only [Bool.not_eq_true'] at hm; exact hm
    have hne : (onesList f)[i] ≠ (zerosList f)[j] := fun heq => by rw [heq, hyj] at hxi; cases hxi
    rcases exists_ne_of_fun_ne hne with ⟨k, hk⟩
    exact ⟨k, by simp only [bne_iff_ne]; exact hk⟩

private theorem kw_combine_split {nx ny nz : Nat} {T : CommRel nx ny nz} {R V W : Rect nx ny}
    (P : RectPart R) (hmV : P.mem V = true) (hmW : P.mem W = true) (hne : V ≠ W)
    {sl sr : Nat}
    (hV : ∃ t : ProtocolTree nx ny, t.IsValidFor T V ∧ t.leafCount ≤ sl)
    (hW : ∃ t : ProtocolTree nx ny, t.IsValidFor T W ∧ t.leafCount ≤ sr) :
    ∃ t : ProtocolTree nx ny, t.IsValidFor T R ∧ t.leafCount ≤ sl + sr := by
  obtain ⟨tl, htl, hcl⟩ := hV
  obtain ⟨tr, htr, hcr⟩ := hW
  rcases P.pair_eq_of_mem hmV hmW hne with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · refine ⟨.split R P tl tr, ⟨rfl, hf ▸ htl, hs ▸ htr⟩, ?_⟩
    simp only [ProtocolTree.leafCount]; omega
  · refine ⟨.split R P tr tl, ⟨rfl, hf ▸ htr, hs ▸ htl⟩, ?_⟩
    simp only [ProtocolTree.leafCount]; omega

private theorem kw_formula_to_tree {n nx ny : Nat}
    (rowVal : Fin nx → (Fin n → Bool)) (colVal : Fin ny → (Fin n → Bool))
    (T : CommRel nx ny n)
    (hrel : ∀ i j k, T.rel i j k = true ↔ rowVal i k ≠ colVal j k)
    (φ : DMFormula n) (R : Rect nx ny)
    (hpos : ∀ i, R.rows i = true → φ.eval (rowVal i) = true)
    (hneg : ∀ j, R.cols j = true → φ.eval (colVal j) = false) :
    ∃ t : ProtocolTree nx ny, t.IsValidFor T R ∧ t.leafCount ≤ φ.size := by
  induction φ generalizing R with
  | lit k b =>
      refine ⟨.leaf R, ⟨rfl, k, fun x y hxy => ?_⟩, Nat.le_refl 1⟩
      simp only [Rect.memCell, Bool.and_eq_true] at hxy
      have hx := hpos x hxy.1; have hy := hneg y hxy.2
      rw [hrel]; cases b <;> simp [DMFormula.eval] at hx hy <;> rw [hx, hy] <;> decide
  | and l r ihl ihr =>
      have hl_pos : ∀ i, R.rows i = true → l.eval (rowVal i) = true := fun i hi => by
        have h := hpos i hi; simp only [DMFormula.eval, Bool.and_eq_true] at h; exact h.1
      have hr_pos : ∀ i, R.rows i = true → r.eval (rowVal i) = true := fun i hi => by
        have h := hpos i hi; simp only [DMFormula.eval, Bool.and_eq_true] at h; exact h.2
      let m₁ : Fin ny → Bool := fun j => R.cols j && !l.eval (colVal j)
      let m₂ : Fin ny → Bool := fun j => R.cols j && !m₁ j
      by_cases h1 : ∃ j, m₁ j = true
      · by_cases h2 : ∃ j, m₂ j = true
        · let V : Rect nx ny := ⟨R.rows, m₁, R.rows_ne, h1⟩
          let W : Rect nx ny := ⟨R.rows, m₂, R.rows_ne, h2⟩
          have hcov : ∀ j, R.cols j = (m₁ j || m₂ j) := fun j => by
            cases hcj : R.cols j <;> cases hlj : l.eval (colVal j) <;> simp [m₁, m₂, hcj, hlj]
          have hdisj : ∀ j, !(m₁ j && m₂ j) = true := fun j => by
            cases hcj : R.cols j <;> cases hlj : l.eval (colVal j) <;> simp [m₁, m₂, hcj, hlj]
          let P := RectPart.mkCol R V W rfl rfl hcov hdisj
          have hnegV : ∀ j, V.cols j = true → l.eval (colVal j) = false := fun j hj => by
            change (R.cols j && !l.eval (colVal j)) = true at hj
            cases hcj : R.cols j <;> cases hlj : l.eval (colVal j) <;> simp_all
          have hnegW : ∀ j, W.cols j = true → r.eval (colVal j) = false := fun j hj => by
            change (R.cols j && !(R.cols j && !l.eval (colVal j))) = true at hj
            have hconj : R.cols j = true ∧ l.eval (colVal j) = true := by
              cases hcj : R.cols j <;> cases hlj : l.eval (colVal j) <;> simp [hcj, hlj] at hj ⊢
            have hn := hneg j hconj.1
            simp only [DMFormula.eval, hconj.2, Bool.true_and] at hn; exact hn
          have hVneW : V ≠ W := fun heq => by
            rcases h1 with ⟨j, hj⟩
            have hjw : W.cols j = true := heq ▸ hj
            change m₂ j = true at hjw
            have hd := hdisj j; simp [hj, hjw] at hd
          exact kw_combine_split P
            ((RectPart.mem_mkCol R V W rfl rfl hcov hdisj V).mpr (Or.inl rfl))
            ((RectPart.mem_mkCol R V W rfl rfl hcov hdisj W).mpr (Or.inr rfl))
            hVneW (ihl V hl_pos hnegV) (ihr W hr_pos hnegW)
        · have hnegL : ∀ j, R.cols j = true → l.eval (colVal j) = false := fun j hj =>
            Decidable.byContradiction fun hnl =>
              h2 ⟨j, by simp [m₂, m₁, hj, (by cases h : l.eval (colVal j) <;> simp_all : l.eval (colVal j) = true)]⟩
          obtain ⟨t, ht, hc⟩ := ihl R hl_pos hnegL
          exact ⟨t, ht, Nat.le_trans hc (Nat.le_add_right _ _)⟩
      · have hnegR : ∀ j, R.cols j = true → r.eval (colVal j) = false := fun j hj => by
          have hl : l.eval (colVal j) = true := Decidable.byContradiction fun hnl =>
            h1 ⟨j, by simp [m₁, hj, Bool.eq_false_iff.mpr hnl]⟩
          have hconj := hneg j hj; simp [DMFormula.eval, hl] at hconj; exact hconj
        obtain ⟨t, ht, hc⟩ := ihr R hr_pos hnegR
        exact ⟨t, ht, Nat.le_trans hc (Nat.le_add_left _ _)⟩
  | or l r ihl ihr =>
      have hl_neg : ∀ j, R.cols j = true → l.eval (colVal j) = false := fun j hj => by
        have h := hneg j hj; simp only [DMFormula.eval, Bool.or_eq_false_iff] at h; exact h.1
      have hr_neg : ∀ j, R.cols j = true → r.eval (colVal j) = false := fun j hj => by
        have h := hneg j hj; simp only [DMFormula.eval, Bool.or_eq_false_iff] at h; exact h.2
      let m₁ : Fin nx → Bool := fun i => R.rows i && l.eval (rowVal i)
      let m₂ : Fin nx → Bool := fun i => R.rows i && !m₁ i
      by_cases h1 : ∃ i, m₁ i = true
      · by_cases h2 : ∃ i, m₂ i = true
        · let V : Rect nx ny := ⟨m₁, R.cols, h1, R.cols_ne⟩
          let W : Rect nx ny := ⟨m₂, R.cols, h2, R.cols_ne⟩
          have hcov : ∀ i, R.rows i = (m₁ i || m₂ i) := fun i => by
            cases hri : R.rows i <;> cases hli : l.eval (rowVal i) <;> simp [m₁, m₂, hri, hli]
          have hdisj : ∀ i, !(m₁ i && m₂ i) = true := fun i => by
            cases hri : R.rows i <;> cases hli : l.eval (rowVal i) <;> simp [m₁, m₂, hri, hli]
          let P := RectPart.mkRow R V W rfl rfl hcov hdisj
          have hposV : ∀ i, V.rows i = true → l.eval (rowVal i) = true := fun i hi => by
            change (R.rows i && l.eval (rowVal i)) = true at hi
            cases hri : R.rows i <;> cases hli : l.eval (rowVal i) <;> simp_all
          have hposW : ∀ i, W.rows i = true → r.eval (rowVal i) = true := fun i hi => by
            change (R.rows i && !(R.rows i && l.eval (rowVal i))) = true at hi
            have hdis : R.rows i = true ∧ l.eval (rowVal i) = false := by
              cases hri : R.rows i <;> cases hli : l.eval (rowVal i) <;> simp [hri, hli] at hi ⊢
            have hp := hpos i hdis.1
            simp only [DMFormula.eval, hdis.2, Bool.false_or] at hp; exact hp
          have hVneW : V ≠ W := fun heq => by
            rcases h1 with ⟨i, hi⟩
            have hiw : W.rows i = true := heq ▸ hi
            change m₂ i = true at hiw
            have hd := hdisj i; simp [hi, hiw] at hd
          exact kw_combine_split P
            ((RectPart.mem_mkRow R V W rfl rfl hcov hdisj V).mpr (Or.inl rfl))
            ((RectPart.mem_mkRow R V W rfl rfl hcov hdisj W).mpr (Or.inr rfl))
            hVneW (ihl V hposV hl_neg) (ihr W hposW hr_neg)
        · have hposL : ∀ i, R.rows i = true → l.eval (rowVal i) = true := fun i hi =>
            Decidable.byContradiction fun hnl =>
              h2 ⟨i, by simp [m₂, m₁, hi, Bool.eq_false_iff.mpr hnl]⟩
          obtain ⟨t, ht, hc⟩ := ihl R hposL hl_neg
          exact ⟨t, ht, Nat.le_trans hc (Nat.le_add_right _ _)⟩
      · have hposR : ∀ i, R.rows i = true → r.eval (rowVal i) = true := fun i hi => by
          have hl : l.eval (rowVal i) = false := Decidable.byContradiction fun hnl =>
            h1 ⟨i, by simp [m₁, hi, (by cases h : l.eval (rowVal i) <;> simp_all : l.eval (rowVal i) = true)]⟩
          have hdis := hpos i hi; simp [DMFormula.eval, hl] at hdis; exact hdis
        obtain ⟨t, ht, hc⟩ := ihr R hposR hr_neg
        exact ⟨t, ht, Nat.le_trans hc (Nat.le_add_left _ _)⟩

private theorem kw_tree_to_formula {n nx ny : Nat}
    (rowVal : Fin nx → (Fin n → Bool)) (colVal : Fin ny → (Fin n → Bool))
    (T : CommRel nx ny n)
    (hrel : ∀ i j k, T.rel i j k = true ↔ rowVal i k ≠ colVal j k)
    (t : ProtocolTree nx ny) (R : Rect nx ny) (ht : t.IsValidFor T R) :
    ∃ φ : DMFormula n,
      (∀ i, R.rows i = true → φ.eval (rowVal i) = true) ∧
      (∀ j, R.cols j = true → φ.eval (colVal j) = false) ∧
      φ.size ≤ t.leafCount := by
  induction t generalizing R with
  | leaf r =>
      rcases ht with ⟨rfl, z, hz⟩
      rcases r.rows_ne with ⟨i₀, hi₀⟩; rcases r.cols_ne with ⟨j₀, hj₀⟩
      have hz0 := (hrel i₀ j₀ z).mp (hz i₀ j₀ (by simp [Rect.memCell, hi₀, hj₀]))
      cases hval : rowVal i₀ z
      · have hcol0 : colVal j₀ z = true := by
          cases hc : colVal j₀ z; rw [hval, hc] at hz0; exact absurd rfl hz0; rfl
        refine ⟨.lit z true, fun i hi => ?_, fun j hj => ?_, Nat.le_refl 1⟩
        · have hne := (hrel i j₀ z).mp (hz i j₀ (by simp [Rect.memCell, hi, hj₀]))
          rw [hcol0] at hne; cases hri : rowVal i z <;> simp [DMFormula.eval, hri] at hne ⊢
        · have hne := (hrel i₀ j z).mp (hz i₀ j (by simp [Rect.memCell, hi₀, hj]))
          rw [hval] at hne; cases hcj : colVal j z <;> simp [DMFormula.eval, hcj] at hne ⊢
      · have hcol0 : colVal j₀ z = false := by
          cases hc : colVal j₀ z; rfl; rw [hval, hc] at hz0; exact absurd rfl hz0
        refine ⟨.lit z false, fun i hi => ?_, fun j hj => ?_, Nat.le_refl 1⟩
        · have hne := (hrel i j₀ z).mp (hz i j₀ (by simp [Rect.memCell, hi, hj₀]))
          rw [hcol0] at hne; cases hri : rowVal i z <;> simp [DMFormula.eval, hri] at hne ⊢
        · have hne := (hrel i₀ j z).mp (hz i₀ j (by simp [Rect.memCell, hi₀, hj]))
          rw [hval] at hne; cases hcj : colVal j z <;> simp [DMFormula.eval, hcj] at hne ⊢
  | split r part tl tr ihl ihr =>
      rcases ht with ⟨rfl, htl, htr⟩
      obtain ⟨φ₁, hp1, hn1, hs1⟩ := ihl part.fst htl
      obtain ⟨φ₂, hp2, hn2, hs2⟩ := ihr part.snd htr
      rcases part.isSplit with ⟨hc1, hc2, hcov, _, _⟩ | ⟨hr1, hr2, hcov, _, _⟩
      · refine ⟨.or φ₁ φ₂, fun i hi => ?_, fun j hj => ?_, ?_⟩
        · rw [hcov i, Bool.or_eq_true] at hi; simp only [DMFormula.eval, Bool.or_eq_true]
          exact hi.elim (fun h1 => Or.inl (hp1 i h1)) (fun h2 => Or.inr (hp2 i h2))
        · simp only [DMFormula.eval, Bool.or_eq_false_iff]
          exact ⟨hn1 j (hc1 ▸ hj), hn2 j (hc2 ▸ hj)⟩
        · simp only [DMFormula.size, ProtocolTree.leafCount]; omega
      · refine ⟨.and φ₁ φ₂, fun i hi => ?_, fun j hj => ?_, ?_⟩
        · simp only [DMFormula.eval, Bool.and_eq_true]
          exact ⟨hp1 i (hr1 ▸ hi), hp2 i (hr2 ▸ hi)⟩
        · rw [hcov j, Bool.or_eq_true] at hj; simp only [DMFormula.eval, Bool.and_eq_false_iff]
          exact hj.elim (fun h1 => Or.inl (hn1 j h1)) (fun h2 => Or.inr (hn2 j h2))
        · simp only [DMFormula.size, ProtocolTree.leafCount]; omega

/-- **Theorem 1 (Karchmer–Wigderson 1990):** For every non-constant Boolean function
`f : (Fin n → Bool) → Bool`, the protocol partition number `C^P(T_f)` equals the minimum
De Morgan (`U_2`) formula size `L(f)`. -/
theorem protoPartNum_kw_eq_formulaSize {n : Nat} (f : (Fin n → Bool) → Bool)
    (h1 : ∃ x, f x = true) (h0 : ∃ y, f y = false) :
    IsMinDMFormulaSize f (protoPartNum (kwRel f h1 h0)) ∧
    ∀ s : Nat, IsMinDMFormulaSize f s → protoPartNum (kwRel f h1 h0) = s := by
  let T := kwRel f h1 h0
  let rowVal : Fin (onesList f).length → (Fin n → Bool) := fun i => (onesList f)[i]
  let colVal : Fin (zerosList f).length → (Fin n → Bool) := fun j => (zerosList f)[j]
  have hrel : ∀ i j k, T.rel i j k = true ↔ rowVal i k ≠ colVal j k := fun i j k => by
    simp [T, kwRel, rowVal, colVal, bne_iff_ne]
  have htop_tree := (optProtocolTree_spec T (Rect.top _ _ T.nx_pos T.ny_pos)).1
  obtain ⟨φopt, hopt_pos, hopt_neg, hopt_sz⟩ :=
    kw_tree_to_formula rowVal colVal T hrel (optProtocolTree T _) _ htop_tree
  have hopt_eval : φopt.eval = f := by
    funext x
    cases hfx : f x
    · have hmem : x ∈ zerosList f := List.mem_filter.mpr ⟨mem_allMasks x, by simp [hfx]⟩
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, rfl⟩
      exact hopt_neg ⟨j, hj⟩ rfl
    · have hmem : x ∈ onesList f := List.mem_filter.mpr ⟨mem_allMasks x, hfx⟩
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
      exact hopt_pos ⟨i, hi⟩ rfl
  have hmin : IsMinDMFormulaSize f (protoPartNum (kwRel f h1 h0)) := by
    refine ⟨⟨φopt, hopt_eval, hopt_sz⟩, fun φ hφ => ?_⟩
    have hpos : ∀ i, (Rect.top _ _ T.nx_pos T.ny_pos).rows i = true → φ.eval (rowVal i) = true :=
      fun i _ => by rw [hφ]; exact (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    have hneg : ∀ j, (Rect.top _ _ T.nx_pos T.ny_pos).cols j = true → φ.eval (colVal j) = false :=
      fun j _ => by
        rw [hφ]
        have hm := (List.mem_filter.mp (List.getElem_mem j.isLt)).2
        simp only [Bool.not_eq_true'] at hm; exact hm
    obtain ⟨t, ht, htsz⟩ := kw_formula_to_tree rowVal colVal T hrel φ _ hpos hneg
    have hcp_le : protoPartNum (kwRel f h1 h0) ≤ t.leafCount := (protoPartNum_spec _).2 t ht
    omega
  refine ⟨hmin, fun s ⟨⟨φs, hφs, hss⟩, hsmin⟩ => ?_⟩
  have hle1 : protoPartNum (kwRel f h1 h0) ≤ s := Nat.le_trans (hmin.2 φs hφs) hss
  have hle2 : s ≤ protoPartNum (kwRel f h1 h0) := by
    have hs := hsmin φopt hopt_eval
    change φopt.size ≤ protoPartNum (kwRel f h1 h0) at hopt_sz
    omega
  omega

/-! ## Section 5: Integer Program `PN(T)`, `Lemma 4`, Repaired `Claims 6–7`, `Lemma 5`, & `Theorem 3` -/

/-- Integer linear program `PN(T)` feasibility: `(1)` cell partition and `(2)` flow balance
across proper subrectangles `R ∈ R*(T)`. -/
structure PNFeasible {nx ny nz : Nat} (T : CommRel nx ny nz)
    (x : Rect nx ny → Nat) (y : (R : Rect nx ny) → RectPart R → Nat) : Prop where
  -- Constraint `(1)`: every cell `(x₀, y₀) ∈ C_T` is covered with unit integer weight.
  c1 : ∀ c : Fin nx × Fin ny,
    listSum (allMonoRects T) (fun R => if R.memCell c then x R else 0) = 1
  -- Constraint `(2)`: for every proper rectangle `R ∈ R*(T)`, incoming split weight equals
  -- outgoing split weight plus `[R ∈ M(T)] x_R`.
  c2 : ∀ R : Rect nx ny, R ≠ Rect.top nx ny T.nx_pos T.ny_pos →
    listSum (allRects nx ny) (fun V => listSum (allParts V) (fun P => if P.mem R then y V P else 0)) =
      listSum (allParts R) (fun P => y R P) + (if T.isMonoBool R then x R else 0)

/-- Objective value `∑_{R ∈ M(T)} x_R` of integer program `PN(T)`. -/
def pnObj {nx ny nz : Nat} (T : CommRel nx ny nz) (x : Rect nx ny → Nat) : Nat :=
  listSum (allMonoRects T) x

/-- Specification of the exact optimal integer objective value `PN(T) = k`. -/
def IsMinPNObj {nx ny nz : Nat} (T : CommRel nx ny nz) (k : Nat) : Prop :=
  (∃ x y, PNFeasible T x y ∧ pnObj T x ≤ k) ∧
  ∀ x y, PNFeasible T x y → k ≤ pnObj T x

/-- Constructive extraction of `(x, y)` from a `ProtocolTree`. -/
def treeToPN {nx ny : Nat} : ProtocolTree nx ny →
    (Rect nx ny → Nat) × ((R : Rect nx ny) → RectPart R → Nat)
  | .leaf r => (fun U => if U = r then 1 else 0, fun _ _ => 0)
  | .split r part tl tr =>
      let (xl, yl) := treeToPN tl
      let (xr, yr) := treeToPN tr
      (fun U => xl U + xr U,
       fun V Q => yl V Q + yr V Q +
         (if hV : V = r then if Q = hV ▸ part then 1 else 0 else 0))

private theorem listSum_allMonoRects_eq {nx ny nz : Nat} (T : CommRel nx ny nz)
    (f : Rect nx ny → Nat) :
    listSum (allMonoRects T) f =
      listSum (allRects nx ny) (fun R => if T.isMonoBool R then f R else 0) := by
  rw [allMonoRects]
  induction (allRects nx ny) with
  | nil => rfl
  | cons R l ih => cases hb : T.isMonoBool R <;> simp [hb, listSum_cons, ih]

private theorem listSum_allRects_part_mem {nx ny : Nat} (r : Rect nx ny) (part : RectPart r)
    (R : Rect nx ny) :
    listSum (allRects nx ny) (fun V => listSum (allParts V) (fun Q =>
      if Q.mem R then (if hV : V = r then if Q = hV ▸ part then 1 else 0 else 0) else 0)) =
      if part.mem R then 1 else 0 := by
  rw [listSum_eq_single (allRects_nodup nx ny) (mem_allRects r)]
  · simp only [↓reduceDIte]
    rw [listSum_eq_single (allParts_nodup r) (mem_allParts part)
      (fun Q _ hne => by cases Q.mem R <;> simp [hne])]
    simp
  · intro V _ hne
    exact listSum_eq_zero_of_forall fun Q _ => by simp [hne]

private theorem treeToPN_inv {nx ny nz : Nat} (T : CommRel nx ny nz) (R₀ : Rect nx ny)
    (t : ProtocolTree nx ny) (ht : t.IsValidFor T R₀) :
    let (x, y) := treeToPN t
    (∀ c, listSum (allMonoRects T) (fun U => if U.memCell c then x U else 0) =
      if R₀.memCell c then 1 else 0) ∧
    (∀ R, listSum (allRects nx ny) (fun V => listSum (allParts V) (fun Q => if Q.mem R then y V Q else 0)) +
      (if R = R₀ then 1 else 0) =
      listSum (allParts R) (fun Q => y R Q) + (if T.isMonoBool R then x R else 0)) ∧
    listSum (allMonoRects T) x = t.leafCount := by
  induction t generalizing R₀ with
  | leaf r =>
      rcases ht with ⟨rfl, hmono⟩
      dsimp [treeToPN]
      have hrm : T.isMonoBool r = true := (T.isMonoBool_eq_true_iff r).mpr hmono
      have hrmem : r ∈ allMonoRects T := (mem_allMonoRects T r).mpr hmono
      refine ⟨?_, ?_, ?_⟩
      · intro c
        rw [listSum_eq_single (allMonoRects_nodup T) hrmem
          (fun U _ hne => by cases U.memCell c <;> simp [hne])]
        cases hcr : r.memCell c <;> simp
      · intro R
        have hlhs : listSum (allRects nx ny)
            (fun V => listSum (allParts V) (fun Q => if Q.mem R then (0 : Nat) else 0)) = 0 :=
          listSum_eq_zero_of_forall fun _ _ => listSum_eq_zero_of_forall fun Q _ => by simp
        rw [hlhs, listSum_zero, Nat.zero_add, Nat.zero_add]
        by_cases hRr : R = r
        · subst hRr; simp [hrm]
        · cases hm : T.isMonoBool R <;> simp [hRr]
      · rw [listSum_eq_single (allMonoRects_nodup T) hrmem (fun U _ hne => by simp [hne])]
        simp [ProtocolTree.leafCount]
  | split r part tl tr ihl ihr =>
      rcases ht with ⟨rfl, htl, htr⟩
      obtain ⟨hc1l, hc2l, hobjl⟩ := ihl part.fst htl
      obtain ⟨hc1r, hc2r, hobjr⟩ := ihr part.snd htr
      dsimp [treeToPN]
      refine ⟨?_, ?_, ?_⟩
      · intro c
        have hadd : listSum (allMonoRects T) (fun U =>
            if U.memCell c then (treeToPN tl).1 U + (treeToPN tr).1 U else 0) =
            listSum (allMonoRects T) (fun U => if U.memCell c then (treeToPN tl).1 U else 0) +
            listSum (allMonoRects T) (fun U => if U.memCell c then (treeToPN tr).1 U else 0) := by
          rw [← listSum_add]; exact listSum_congr fun U _ => by cases U.memCell c <;> simp
        rw [hadd, hc1l c, hc1r c]; have hdisj := part.disjoint_memCell c
        by_cases hrc : r.memCell c = true
        · simp only [hrc, ↓reduceIte]; rw [part.memCell_iff] at hrc
          cases h1 : part.fst.memCell c <;> cases h2 : part.snd.memCell c <;> simp_all
        · have hrcf : r.memCell c = false := Bool.eq_false_iff.mpr hrc
          simp only [hrcf, Bool.false_eq_true, ↓reduceIte]; have hiff := part.memCell_iff c
          cases h1 : part.fst.memCell c <;> cases h2 : part.snd.memCell c <;> simp_all
      · intro R
        have hs1 : ∀ V, listSum (allParts V) (fun Q =>
            if Q.mem R then (treeToPN tl).2 V Q + (treeToPN tr).2 V Q +
              (if hV : V = r then if Q = hV ▸ part then 1 else 0 else 0) else 0) =
            listSum (allParts V) (fun Q => if Q.mem R then (treeToPN tl).2 V Q else 0) +
            listSum (allParts V) (fun Q => if Q.mem R then (treeToPN tr).2 V Q else 0) +
            listSum (allParts V) (fun Q =>
              if Q.mem R then (if hV : V = r then if Q = hV ▸ part then 1 else 0 else 0) else 0) := by
          intro V
          rw [listSum_congr (fun Q _ => show (if Q.mem R then (treeToPN tl).2 V Q + (treeToPN tr).2 V Q +
              (if hV : V = r then if Q = hV ▸ part then 1 else 0 else 0) else 0) =
              (if Q.mem R then (treeToPN tl).2 V Q else 0) +
              (if Q.mem R then (treeToPN tr).2 V Q else 0) +
              (if Q.mem R then (if hV : V = r then if Q = hV ▸ part then 1 else 0 else 0) else 0)
              by cases Q.mem R <;> rfl),
            listSum_add, listSum_add]
        have hlhs_add : listSum (allRects nx ny) (fun V => listSum (allParts V) (fun Q =>
            if Q.mem R then (treeToPN tl).2 V Q + (treeToPN tr).2 V Q +
              (if hV : V = r then if Q = hV ▸ part then 1 else 0 else 0) else 0)) =
            listSum (allRects nx ny) (fun V => listSum (allParts V)
              (fun Q => if Q.mem R then (treeToPN tl).2 V Q else 0)) +
            listSum (allRects nx ny) (fun V => listSum (allParts V)
              (fun Q => if Q.mem R then (treeToPN tr).2 V Q else 0)) +
            (if part.mem R then 1 else 0) := by
          rw [listSum_congr (fun V _ => hs1 V), listSum_add, listSum_add,
            listSum_allRects_part_mem r part R]
        have hrhs_add : listSum (allParts R) (fun Q => (treeToPN tl).2 R Q + (treeToPN tr).2 R Q +
            (if hR : R = r then if Q = hR ▸ part then 1 else 0 else 0)) =
            listSum (allParts R) (fun Q => (treeToPN tl).2 R Q) +
            listSum (allParts R) (fun Q => (treeToPN tr).2 R Q) + (if R = r then 1 else 0) := by
          rw [listSum_add, listSum_add]; congr 1
          by_cases hRr : R = r
          · subst hRr; simp only [↓reduceDIte, ↓reduceIte]
            rw [listSum_eq_single (allParts_nodup R) (mem_allParts part) fun Q _ hne => by simp [hne]]; simp
          · simp only [hRr, ↓reduceDIte, ↓reduceIte]; exact listSum_zero _
        have hpart_mem : (if part.mem R then 1 else 0) =
            (if R = part.fst then 1 else 0) + (if R = part.snd then 1 else 0) := by
          simp only [RectPart.mem, decide_eq_true_eq]
          by_cases h1 : R = part.fst <;> by_cases h2 : R = part.snd
          · exfalso; exact part.fst_ne_snd (h1.symm.trans h2)
          · subst h1; simp [h2]
          · subst h2; simp [h1]
          · simp [h1, h2]
        have hmono_split : (if T.isMonoBool R then (treeToPN tl).1 R + (treeToPN tr).1 R else 0) =
            (if T.isMonoBool R then (treeToPN tl).1 R else 0) +
            (if T.isMonoBool R then (treeToPN tr).1 R else 0) := by cases T.isMonoBool R <;> simp
        have hc2lR := hc2l R; have hc2rR := hc2r R
        rw [hlhs_add, hrhs_add, hpart_mem, hmono_split]; omega
      · rw [listSum_add, hobjl, hobjr]; rfl

/-- **Lemma 4 (Kamiyama 2010):** Every valid `ProtocolTree` for `T` yields an integer feasible
solution `(x, y)` to `PN(T)` with objective `pnObj T x = t.leafCount`. -/
theorem protocolTree_to_pnFeasible {nx ny nz : Nat} (T : CommRel nx ny nz)
    (t : ProtocolTree nx ny) (ht : t.IsValidFor T (Rect.top nx ny T.nx_pos T.ny_pos)) :
    let (x, y) := treeToPN t
    PNFeasible T x y ∧ pnObj T x = t.leafCount := by
  obtain ⟨hc1, hc2, hobj⟩ := treeToPN_inv T _ t ht
  dsimp only
  refine ⟨⟨hc1, fun R hne => ?_⟩, hobj⟩
  have hR := hc2 R; simp [hne] at hR; exact hR

/-- Every integer feasible `x` for `PN(T)` takes values exclusively in `{0, 1}`. -/
theorem pnFeasible_x_le_one {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Nat} {y : (R : Rect nx ny) → RectPart R → Nat}
    (hf : PNFeasible T x y) {R : Rect nx ny} (hR : T.IsMono R) : x R ≤ 1 := by
  obtain ⟨c, hc⟩ := R.exists_memCell
  have h1 := hf.c1 c
  have hle := le_listSum_of_mem (f := fun U => if U.memCell c then x U else 0)
    ((mem_allMonoRects T R).mpr hR)
  simp only [hc, ↓reduceIte] at hle; omega

/-- Every integer feasible `PN(T)` solution has positive objective `1 ≤ pnObj T x`. -/
theorem pnFeasible_obj_pos {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Nat} {y : (R : Rect nx ny) → RectPart R → Nat}
    (hf : PNFeasible T x y) : 1 ≤ pnObj T x := by
  have hc1 := hf.c1 (⟨0, T.nx_pos⟩, ⟨0, T.ny_pos⟩)
  have hle : listSum (allMonoRects T)
      (fun R => if R.memCell (⟨0, T.nx_pos⟩, ⟨0, T.ny_pos⟩) then x R else 0) ≤ pnObj T x :=
    listSum_le_listSum fun R _ => by cases R.memCell (⟨0, T.nx_pos⟩, ⟨0, T.ny_pos⟩) <;> simp
  omega

private theorem foldl_min_card_spec {nx ny : Nat}
    (l : List (Σ V : Rect nx ny, RectPart V)) (best : Σ V : Rect nx ny, RectPart V) :
    let res := l.foldl (fun acc cur => if cur.1.card < acc.1.card then cur else acc) best
    (res = best ∨ res ∈ l) ∧ res.1.card ≤ best.1.card ∧ ∀ p ∈ l, res.1.card ≤ p.1.card := by
  induction l generalizing best with
  | nil => exact ⟨Or.inl rfl, Nat.le_refl _, fun _ hp => by cases hp⟩
  | cons p l ih =>
      simp only [List.foldl_cons]
      split
      · rename_i hlt; obtain ⟨hmem, hle1, hle2⟩ := ih p
        refine ⟨hmem.elim (fun h => Or.inr (by rw [h]; exact List.mem_cons_self))
            (fun h => Or.inr (List.mem_cons_of_mem p h)),
          Nat.le_trans hle1 (Nat.le_of_lt hlt), fun q hq =>
            (List.mem_cons.mp hq).elim (fun h => h ▸ hle1) (hle2 q)⟩
      · rename_i hnlt; obtain ⟨hmem, hle1, hle2⟩ := ih best
        refine ⟨hmem.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem p h)), hle1,
          fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ by omega) (hle2 q)⟩

/-- **Repaired Claim 6 (`[Kamiyama10-E2]`):** When `2 ≤ pnObj T x`, equation `(2)` on a proper
rectangle `R ∈ M(T)` with `x R = 1` witnesses `∃ V P, P.mem R = true ∧ 0 < y V P` (avoiding the
published `y_{R, P} > 0` typo that fails on `2×1` singletons), and minimizing `|R'|` over all
`(R', P')` with `0 < y R' P'` yields a monochromatic, `x`-unit split pair. -/
theorem claim6_minimal_split {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Nat} {y : (R : Rect nx ny) → RectPart R → Nat}
    (hf : PNFeasible T x y) (hge2 : 2 ≤ pnObj T x) :
    ∃ (R' : Rect nx ny) (P' : RectPart R'),
      0 < y R' P' ∧ T.IsMono P'.fst ∧ T.IsMono P'.snd ∧
      x P'.fst = 1 ∧ x P'.snd = 1 ∧ (T.IsMono R' → x R' = 0) := by
  let top := Rect.top nx ny T.nx_pos T.ny_pos
  have hnon_top : ∃ R ∈ allMonoRects T, x R = 1 ∧ R ≠ top := by
    have hsum_pos : 0 < listSum (allMonoRects T) (fun R => if R = top then 0 else x R) := by
      by_cases htop_mem : top ∈ allMonoRects T
      · have hsplit := listSum_split_mem (allMonoRects_nodup T) x htop_mem
        have hle := pnFeasible_x_le_one hf ((mem_allMonoRects T top).mp htop_mem)
        change pnObj T x = x top + listSum (allMonoRects T) (fun R => if R = top then 0 else x R) at hsplit
        omega
      · have heq : listSum (allMonoRects T) (fun R => if R = top then 0 else x R) = pnObj T x :=
          listSum_congr fun R hR => by have hne : R ≠ top := fun h => htop_mem (h ▸ hR); simp [hne]
        rw [heq]; omega
    obtain ⟨R, hR, hpos⟩ := exists_pos_of_listSum_pos hsum_pos
    by_cases hRt : R = top
    · simp [hRt] at hpos
    · simp only [hRt, ↓reduceIte] at hpos
      have hle := pnFeasible_x_le_one hf ((mem_allMonoRects T R).mp hR)
      exact ⟨R, hR, by omega, hRt⟩
  rcases hnon_top with ⟨R₀, hR0m, hxR0, hR0_nt⟩
  have hc2 := hf.c2 R₀ hR0_nt
  have hR0_bool : T.isMonoBool R₀ = true :=
    (T.isMonoBool_eq_true_iff R₀).mpr ((mem_allMonoRects T R₀).mp hR0m)
  simp only [hR0_bool, ↓reduceIte, hxR0] at hc2
  have hlhs_pos : 0 < listSum (allRects nx ny) (fun V => listSum (allParts V)
      (fun P => if P.mem R₀ then y V P else 0)) := by omega
  obtain ⟨V₀, _, hV0⟩ := exists_pos_of_listSum_pos hlhs_pos
  obtain ⟨P₀, _, hP0⟩ := exists_pos_of_listSum_pos hV0
  have hy_pos0 : 0 < y V₀ P₀ := by cases hm : P₀.mem R₀ <;> simp [hm] at hP0; exact hP0
  let posPairs : List (Σ V : Rect nx ny, RectPart V) :=
    (allRects nx ny).flatMap fun V =>
      (allParts V).filterMap fun P => if 0 < y V P then some ⟨V, P⟩ else none
  have hpp_ne : posPairs ≠ [] := fun hem => by
    have hmem : ⟨V₀, P₀⟩ ∈ posPairs := by
      simp only [posPairs, List.mem_flatMap, List.mem_filterMap]
      exact ⟨V₀, mem_allRects V₀, P₀, mem_allParts P₀, by simp [hy_pos0]⟩
    rw [hem] at hmem; cases hmem
  cases hpp : posPairs with
  | nil => exact absurd hpp hpp_ne
  | cons p₀ rest =>
      let res := rest.foldl (fun acc cur => if cur.1.card < acc.1.card then cur else acc) p₀
      have hspec := foldl_min_card_spec rest p₀
      have hres_mem : res ∈ posPairs := by
        rw [hpp]; exact hspec.1.elim (fun h => h ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem p₀ h)
      have hres_pos : 0 < y res.1 res.2 := by
        simp only [posPairs, List.mem_flatMap, List.mem_filterMap] at hres_mem
        rcases hres_mem with ⟨V, _, P, _, hcond⟩
        by_cases hy : 0 < y V P
        · simp only [hy, ↓reduceIte, Option.some.injEq] at hcond; rw [← hcond]; exact hy
        · simp [hy] at hcond
      have hres_min : ∀ (V : Rect nx ny) (P : RectPart V), 0 < y V P → res.1.card ≤ V.card := by
        intro V P hy
        have hmem : (⟨V, P⟩ : Σ V : Rect nx ny, RectPart V) ∈ posPairs := by
          simp only [posPairs, List.mem_flatMap, List.mem_filterMap]
          exact ⟨V, mem_allRects V, P, mem_allParts P, by simp [hy]⟩
        rw [hpp, List.mem_cons] at hmem
        exact hmem.elim (fun heq => by
          have hc := congrArg (fun p => p.1.card) heq
          simp only at hc; rw [hc]; exact hspec.2.1) (fun hrest => hspec.2.2 ⟨V, P⟩ hrest)
      have hpart_prop : ∀ U : Rect nx ny, res.2.mem U = true → T.IsMono U ∧ x U = 1 := by
        intro U hU
        have hUcard : U.card < res.1.card := by
          simp only [RectPart.mem, decide_eq_true_eq] at hU
          exact hU.elim (fun h => h ▸ res.2.card_lt.1) (fun h => h ▸ res.2.card_lt.2)
        have hU_nt : U ≠ top := fun h => by
          have hle_top : res.1.card ≤ top.card := Nat.mul_le_mul
            (list_countP_le_of_imp (List.finRange nx) fun _ _ _ => rfl)
            (list_countP_le_of_imp (List.finRange ny) fun _ _ _ => rfl)
          rw [h] at hUcard; omega
        have hc2U := hf.c2 U hU_nt
        have hlhs_ge : 1 ≤ listSum (allRects nx ny) (fun V => listSum (allParts V)
            (fun P => if P.mem U then y V P else 0)) := by
          have h1 := le_listSum_of_mem
            (f := fun V => listSum (allParts V) (fun P => if P.mem U then y V P else 0))
            (mem_allRects res.1)
          have h2 := le_listSum_of_mem
            (f := fun P => if P.mem U then y res.1 P else 0) (mem_allParts res.2)
          simp only [hU, ↓reduceIte] at h2; omega
        have hzero_out : listSum (allParts U) (fun P => y U P) = 0 :=
          listSum_eq_zero_of_forall fun P _ => Decidable.byContradiction fun hnz => by
            have := hres_min U P (Nat.pos_of_ne_zero hnz); omega
        rw [hc2U, hzero_out, Nat.zero_add] at hlhs_ge
        cases hmb : T.isMonoBool U
        · simp [hmb] at hlhs_ge
        · have hmU := (T.isMonoBool_eq_true_iff U).mp hmb
          rw [hmb] at hlhs_ge; simp only [↓reduceIte] at hlhs_ge
          have hle1 := pnFeasible_x_le_one hf hmU
          exact ⟨hmU, by omega⟩
      obtain ⟨hm1, hx1⟩ := hpart_prop res.2.fst (by simp [RectPart.mem])
      obtain ⟨hm2, hx2⟩ := hpart_prop res.2.snd (by simp [RectPart.mem])
      refine ⟨res.1, res.2, hres_pos, hm1, hm2, hx1, hx2, fun hmr => Decidable.byContradiction fun hxne => ?_⟩
      have hle1 := pnFeasible_x_le_one hf hmr
      have hxeq : x res.1 = 1 := by omega
      obtain ⟨c, hc⟩ := res.2.fst.exists_memCell
      have hcR : res.1.memCell c = true := (res.2.memCell_iff c).mpr (Or.inl hc)
      have hc1 := hf.c1 c
      have hsplit1 := listSum_split_mem (allMonoRects_nodup T)
        (fun R => if R.memCell c then x R else 0) ((mem_allMonoRects T res.1).mpr hmr)
      have hle_fst := le_listSum_of_mem
        (f := fun R => if R = res.1 then 0 else if R.memCell c then x R else 0)
        ((mem_allMonoRects T res.2.fst).mpr hm1)
      simp only [res.2.fst_ne_parent, ↓reduceIte, hc, hx1, hcR, hxeq] at hsplit1 hle_fst
      omega

private def pickMonoColor {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny)
    (hm : T.IsMono R) : { z : Fin nz // ∀ x y, R.memCell (x, y) = true → T.rel x y z = true } :=
  let pred : Fin nz → Bool := fun z =>
    (List.finRange nx).all fun x => (List.finRange ny).all fun y => !R.memCell (x, y) || T.rel x y z
  let rec go : (l : List (Fin nz)) → (∃ z ∈ l, pred z = true) → { z : Fin nz // pred z = true }
    | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; cases hm)
    | z :: rest, h =>
        if hz : pred z = true then ⟨z, hz⟩
        else go rest (by
          rcases h with ⟨w, hw, hpw⟩
          exact (List.mem_cons.mp hw).elim (fun heq => absurd (heq ▸ hpw) hz) (fun hwr => ⟨w, hwr, hpw⟩))
  have hex : ∃ z ∈ List.finRange nz, pred z = true := by
    have hb := (T.isMonoBool_eq_true_iff R).mpr hm
    rw [CommRel.isMonoBool, List.any_eq_true] at hb; exact hb
  let ⟨z, hz⟩ := go (List.finRange nz) hex
  ⟨z, fun x y hxy => by
    simp only [pred, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hz
    rcases hz x (List.mem_finRange x) y (List.mem_finRange y) with hf | hr
    · rw [hxy] at hf; cases hf
    · exact hr⟩

private def extendRel {nx ny nz : Nat} (T : CommRel nx ny nz)
    (W : Rect nx ny) (z₀ : Fin nz) : CommRel nx ny nz where
  rel := fun x y z => T.rel x y z || (W.memCell (x, y) && decide (z = z₀))
  nx_pos := T.nx_pos
  ny_pos := T.ny_pos
  total := fun x y => by rcases T.total x y with ⟨z, hz⟩; exact ⟨z, by simp [hz]⟩

private theorem extendRel_mono_of_mono {nx ny nz : Nat} {T : CommRel nx ny nz}
    {W : Rect nx ny} {z₀ : Fin nz} {R : Rect nx ny} (h : T.IsMono R) :
    (extendRel T W z₀).IsMono R := by
  rcases h with ⟨z, hz⟩; exact ⟨z, fun x y hxy => by simp [extendRel, hz x y hxy]⟩

private theorem extendRel_mono_parent {nx ny nz : Nat} {T : CommRel nx ny nz}
    {R' : Rect nx ny} (P' : RectPart R') {z₀ : Fin nz}
    (hz : ∀ x y, P'.fst.memCell (x, y) = true → T.rel x y z₀ = true) :
    (extendRel T P'.snd z₀).IsMono R' := by
  refine ⟨z₀, fun x y hxy => ?_⟩
  rw [P'.memCell_iff] at hxy
  exact hxy.elim (fun h1 => by simp [extendRel, hz x y h1]) (fun h2 => by simp [extendRel, h2])

private theorem listSum_x'_step {nx ny nz : Nat} (T : CommRel nx ny nz)
    {R' : Rect nx ny} (P' : RectPart R') (x : Rect nx ny → Nat) (f : Rect nx ny → Nat → Nat)
    (hf0 : ∀ R, f R 0 = 0) (hm1 : T.IsMono P'.fst) (hm2 : T.IsMono P'.snd)
    (hx1 : x P'.fst = 1) (hx2 : x P'.snd = 1) (hxR' : T.IsMono R' → x R' = 0) :
    listSum (allRects nx ny) (fun R => f R
      (if R = R' then 1 else if R = P'.fst ∨ R = P'.snd then 0
       else if T.isMonoBool R then x R else 0)) + f P'.fst 1 + f P'.snd 1 =
    listSum (allRects nx ny) (fun R => if T.isMonoBool R then f R (x R) else 0) + f R' 1 := by
  have hne_R1 : R' ≠ P'.fst := P'.fst_ne_parent.symm
  have hne_R2 : R' ≠ P'.snd := P'.snd_ne_parent.symm
  have hne_12 : P'.fst ≠ P'.snd := P'.fst_ne_snd
  have hsp := listSum_split_mem (allRects_nodup nx ny) (fun R => f R
    (if R = R' then 1 else if R = P'.fst ∨ R = P'.snd then 0
     else if T.isMonoBool R then x R else 0)) (mem_allRects R')
  have hsp1 := listSum_split_mem (allRects_nodup nx ny)
    (fun R => if T.isMonoBool R then f R (x R) else 0) (mem_allRects P'.fst)
  have hsp2 := listSum_split_mem (allRects_nodup nx ny)
    (fun R => if R = P'.fst then 0 else if T.isMonoBool R then f R (x R) else 0) (mem_allRects P'.snd)
  have htail_eq : listSum (allRects nx ny) (fun R => if R = R' then 0 else f R
      (if R = R' then 1 else if R = P'.fst ∨ R = P'.snd then 0
       else if T.isMonoBool R then x R else 0)) =
      listSum (allRects nx ny) (fun R => if R = P'.snd then 0 else if R = P'.fst then 0 else
        if T.isMonoBool R then f R (x R) else 0) :=
    listSum_congr fun R _ => by
      by_cases hRR : R = R'
      · subst hRR; cases hb : T.isMonoBool R
        · simp [hne_R1, hne_R2]
        · simp [hne_R1, hne_R2, hxR' ((T.isMonoBool_eq_true_iff R).mp hb), hf0]
      · by_cases h1 : R = P'.fst
        · subst h1; simp [hRR, hne_12, hf0]
        · by_cases h2 : R = P'.snd
          · subst h2; simp [hRR, h1, hf0]
          · simp only [hRR, h1, h2, ↓reduceIte, or_self]; cases T.isMonoBool R <;> simp [hf0]
  simp only [↓reduceIte, hne_12.symm, (T.isMonoBool_eq_true_iff _).mpr hm1,
    (T.isMonoBool_eq_true_iff _).mpr hm2, hx1, hx2] at hsp hsp1 hsp2
  rw [hsp, hsp1, hsp2, htail_eq]; omega

private theorem claim7_step_feasible {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Nat} {y : (R : Rect nx ny) → RectPart R → Nat}
    (hf : PNFeasible T x y) {R' : Rect nx ny} {P' : RectPart R'}
    (hy_pos : 0 < y R' P') (hm1 : T.IsMono P'.fst) (hm2 : T.IsMono P'.snd)
    (hx1 : x P'.fst = 1) (hx2 : x P'.snd = 1) (hxR' : T.IsMono R' → x R' = 0) :
    let z₀ := (pickMonoColor T P'.fst hm1).1
    let T' := extendRel T P'.snd z₀
    let x' : Rect nx ny → Nat := fun R =>
      if R = R' then 1 else if R = P'.fst ∨ R = P'.snd then 0
      else if T.isMonoBool R then x R else 0
    let y' : (R : Rect nx ny) → RectPart R → Nat := fun R P =>
      if hR : R = R' then if P = hR ▸ P' then y R P - 1 else y R P else y R P
    PNFeasible T' x' y' ∧ pnObj T' x' + 1 = pnObj T x := by
  intro z₀ T' x' y'
  have hmR' : T'.IsMono R' := extendRel_mono_parent P' (pickMonoColor T P'.fst hm1).2
  have hmbR' : T'.isMonoBool R' = true := (T'.isMonoBool_eq_true_iff R').mpr hmR'
  have hne_R1 : R' ≠ P'.fst := P'.fst_ne_parent.symm
  have hne_R2 : R' ≠ P'.snd := P'.snd_ne_parent.symm
  have hne_12 : P'.fst ≠ P'.snd := P'.fst_ne_snd
  have hx'1 : x' P'.fst = 0 := by simp [x', hne_R1.symm]
  have hx'2 : x' P'.snd = 0 := by simp [x', hne_R2.symm]
  have hx'R' : x' R' = 1 := by simp [x']
  have hmono_sub : ∀ R, T.IsMono R → T'.IsMono R := fun _ h => extendRel_mono_of_mono h
  have hpt_all : ∀ R, (if T'.isMonoBool R then x' R else 0) =
      (if R = R' then 1 else if R = P'.fst ∨ R = P'.snd then 0
       else if T.isMonoBool R then x R else 0) := by
    intro R
    by_cases hRR : R = R'
    · rw [hRR]; simp [hmbR', hx'R']
    · by_cases h1 : R = P'.fst
      · rw [h1]; have hmb1' : T'.isMonoBool P'.fst = true := (T'.isMonoBool_eq_true_iff P'.fst).mpr (hmono_sub _ hm1)
        simp [hmb1', hx'1, hne_R1.symm]
      · by_cases h2 : R = P'.snd
        · rw [h2]; have hmb2' : T'.isMonoBool P'.snd = true := (T'.isMonoBool_eq_true_iff P'.snd).mpr (hmono_sub _ hm2)
          simp [hmb2', hx'2, hne_R2.symm]
        · cases hbT : T.isMonoBool R
          · have hx0 : x' R = 0 := by simp [x', hRR, h1, h2, hbT]
            rw [hx0]; cases T'.isMonoBool R <;> simp [hRR, h1, h2]
          · have hbT' : T'.isMonoBool R = true :=
              (T'.isMonoBool_eq_true_iff R).mpr (hmono_sub R ((T.isMonoBool_eq_true_iff R).mp hbT))
            simp [hbT', x', hRR, h1, h2, hbT]
  have hc1' : ∀ c : Fin nx × Fin ny,
      listSum (allMonoRects T') (fun R => if R.memCell c then x' R else 0) = 1 := by
    intro c
    rw [listSum_allMonoRects_eq]
    have hsw : listSum (allRects nx ny) (fun R => if T'.isMonoBool R then (if R.memCell c then x' R else 0) else 0) =
        listSum (allRects nx ny) (fun R => if R.memCell c then (if T'.isMonoBool R then x' R else 0) else 0) :=
      listSum_congr fun R _ => by cases T'.isMonoBool R <;> cases R.memCell c <;> rfl
    rw [hsw, listSum_congr (fun R _ => by rw [hpt_all R])]
    have hstep := listSum_x'_step T P' x (fun R v => if R.memCell c then v else 0)
      (fun R => by cases R.memCell c <;> rfl) hm1 hm2 hx1 hx2 hxR'
    have hc1 := hf.c1 c; rw [listSum_allMonoRects_eq] at hc1
    rw [hc1] at hstep
    have hdisj := P'.disjoint_memCell c
    by_cases hrc : R'.memCell c = true
    · simp only [hrc, ↓reduceIte] at hstep; rw [P'.memCell_iff] at hrc
      cases h1 : P'.fst.memCell c <;> cases h2 : P'.snd.memCell c <;> simp [h1, h2] at hdisj hrc hstep <;> omega
    · have hrcf : R'.memCell c = false := Bool.eq_false_iff.mpr hrc
      have hiff := P'.memCell_iff c
      cases h1 : P'.fst.memCell c <;> cases h2 : P'.snd.memCell c <;> simp [hrcf, h1, h2] at hiff hstep <;> omega
  have hc2' : ∀ R : Rect nx ny, R ≠ Rect.top nx ny T'.nx_pos T'.ny_pos →
      listSum (allRects nx ny) (fun V => listSum (allParts V) (fun P => if P.mem R then y' V P else 0)) =
        listSum (allParts R) (fun P => y' R P) + (if T'.isMonoBool R then x' R else 0) := by
    intro R hR_nt
    have hc2_old := hf.c2 R hR_nt
    have hlhs_rel : listSum (allRects nx ny) (fun V => listSum (allParts V)
        (fun P => if P.mem R then y' V P else 0)) + (if P'.mem R then 1 else 0) =
        listSum (allRects nx ny) (fun V => listSum (allParts V)
        (fun P => if P.mem R then y V P else 0)) := by
      have hupd : listSum (allRects nx ny) (fun V => listSum (allParts V)
          (fun P => if P.mem R then y' V P else 0)) =
          listSum (allRects nx ny) (fun V =>
            if V = R' then listSum (allParts R') (fun P =>
              if P = P' then (if P.mem R then y R' P - 1 else 0)
              else (if P.mem R then y R' P else 0))
            else listSum (allParts V) (fun P => if P.mem R then y V P else 0)) := by
        apply listSum_congr; intro V _
        by_cases hVR : V = R'
        · subst hVR; simp only [↓reduceIte]; apply listSum_congr; intro P _
          simp only [y', ↓reduceDIte]
          by_cases hPP : P = P' <;> cases P.mem R <;> simp [hPP]
        · simp only [hVR, ↓reduceIte]; exact listSum_congr fun P _ => by simp [y', hVR]
      rw [hupd]
      by_cases hPR : P'.mem R = true
      · simp only [hPR, ↓reduceIte]
        have hinner : listSum (allParts R') (fun P =>
            if P = P' then (if P.mem R then y R' P - 1 else 0) else (if P.mem R then y R' P else 0)) + 1 =
            listSum (allParts R') (fun P => if P.mem R then y R' P else 0) := by
          have := listSum_update_sub_one (allParts_nodup R')
            (fun P => if P.mem R then y R' P else 0) (mem_allParts P') (by simp [hPR, hy_pos])
          rw [← this]; congr 1; exact listSum_congr fun P _ => by
            by_cases hPP : P = P' <;> cases P.mem R <;> simp [hPP]
        have h1 := listSum_split_mem (allRects_nodup nx ny)
          (fun V => if V = R' then listSum (allParts R') (fun P =>
            if P = P' then (if P.mem R then y R' P - 1 else 0)
            else (if P.mem R then y R' P else 0))
            else listSum (allParts V) (fun P => if P.mem R then y V P else 0)) (mem_allRects R')
        have h2 := listSum_split_mem (allRects_nodup nx ny)
          (fun V => listSum (allParts V) (fun P => if P.mem R then y V P else 0)) (mem_allRects R')
        have htail : listSum (allRects nx ny) (fun V => if V = R' then 0 else
            if V = R' then listSum (allParts R') (fun P =>
              if P = P' then (if P.mem R then y R' P - 1 else 0)
              else (if P.mem R then y R' P else 0))
            else listSum (allParts V) (fun P => if P.mem R then y V P else 0)) =
            listSum (allRects nx ny) (fun V => if V = R' then 0 else
              listSum (allParts V) (fun P => if P.mem R then y V P else 0)) :=
          listSum_congr fun V _ => by by_cases hVR : V = R' <;> simp [hVR]
        simp only [↓reduceIte] at h1; rw [h1, htail, h2]; omega
      · have hPRf : P'.mem R = false := Bool.eq_false_iff.mpr hPR
        simp only [hPRf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        apply listSum_congr; intro V _
        by_cases hVR : V = R'
        · subst hVR; simp only [↓reduceIte]; exact listSum_congr fun P _ => by
            by_cases hPP : P = P' <;> simp [hPP, hPRf]
        · simp [hVR]
    have hrhs_y_rel : listSum (allParts R) (fun P => y' R P) + (if R = R' then 1 else 0) =
        listSum (allParts R) (fun P => y R P) := by
      by_cases hRR : R = R'
      · subst hRR; simp only [↓reduceIte]
        have := listSum_update_sub_one (allParts_nodup R) (fun P => y R P) (mem_allParts P') hy_pos
        rw [← this]; congr 1; exact listSum_congr fun P _ => by simp [y']
      · simp only [hRR, ↓reduceIte, Nat.add_zero]; exact listSum_congr fun P _ => by simp [y', hRR]
    have hx_diff : (if T'.isMonoBool R then x' R else 0) +
        (if R = P'.fst ∨ R = P'.snd then 1 else 0) =
        (if T.isMonoBool R then x R else 0) + (if R = R' then 1 else 0) := by
      rw [hpt_all R]
      by_cases hRR : R = R'
      · subst hRR; simp only [↓reduceIte, hne_R1, hne_R2, or_self]
        cases hmb : T.isMonoBool R <;> simp
        exact hxR' ((T.isMonoBool_eq_true_iff R).mp hmb)
      · by_cases h1 : R = P'.fst
        · rw [h1]; simp [(T.isMonoBool_eq_true_iff P'.fst).mpr hm1, hx1, hne_R1.symm]
        · by_cases h2 : R = P'.snd
          · rw [h2]; simp [(T.isMonoBool_eq_true_iff P'.snd).mpr hm2, hx2, hne_R2.symm]
          · simp [hRR, h1, h2]
    have hmem_iff : (if P'.mem R then 1 else 0) = (if R = P'.fst ∨ R = P'.snd then 1 else 0) := by
      simp [RectPart.mem]
    omega
  have hobj' : pnObj T' x' + 1 = pnObj T x := by
    simp only [pnObj, listSum_allMonoRects_eq, listSum_congr (fun R _ => hpt_all R)]
    have hstep := listSum_x'_step T P' x (fun _ v => v) (fun _ => rfl) hm1 hm2 hx1 hx2 hxR'
    omega
  exact ⟨⟨hc1', hc2'⟩, hobj'⟩

/-- **Lemma 5 (Kamiyama 2010):** Every integer feasible `(x, y)` for `PN(T)` induces a valid
`ProtocolTree` whose leaf count equals `pnObj T x`. -/
theorem pnFeasible_to_protocolTree {nx ny nz : Nat} (T : CommRel nx ny nz)
    (x : Rect nx ny → Nat) (y : (R : Rect nx ny) → RectPart R → Nat)
    (hf : PNFeasible T x y) :
    ∃ t : ProtocolTree nx ny,
      t.IsValidFor T (Rect.top nx ny T.nx_pos T.ny_pos) ∧
      t.leafCount = pnObj T x ∧
      (∀ U, t.hasLeaf U = true → T.IsMono U ∧ x U = 1) := by
  suffices h : ∀ (k : Nat) (T : CommRel nx ny nz) (x : Rect nx ny → Nat)
      (y : (R : Rect nx ny) → RectPart R → Nat),
      PNFeasible T x y → pnObj T x = k →
      ∃ t : ProtocolTree nx ny,
        t.IsValidFor T (Rect.top nx ny T.nx_pos T.ny_pos) ∧
        t.leafCount = pnObj T x ∧
        (∀ U, t.hasLeaf U = true → T.IsMono U ∧ x U = 1) from
    h (pnObj T x) T x y hf rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro T x y hf hk
      have hpos : 1 ≤ pnObj T x := pnFeasible_obj_pos hf
      cases k with
      | zero => omega
      | succ m =>
          cases m with
          | zero =>
              have hpos0 : 0 < pnObj T x := by omega
              obtain ⟨R₀, hR0m, hxR0_pos⟩ := exists_pos_of_listSum_pos hpos0
              have hm0 : T.IsMono R₀ := (mem_allMonoRects T R₀).mp hR0m
              have hle1 := pnFeasible_x_le_one hf hm0
              have hxR0 : x R₀ = 1 := by omega
              have hother : ∀ R ∈ allMonoRects T, R ≠ R₀ → x R = 0 := fun R hRm hne => by
                have hsp := listSum_split_mem (allMonoRects_nodup T) x hR0m
                change pnObj T x = x R₀ + listSum (allMonoRects T) (fun U => if U = R₀ then 0 else x U) at hsp
                have hle := le_listSum_of_mem (f := fun U => if U = R₀ then 0 else x U) hRm
                simp only [hne, ↓reduceIte] at hle; omega
              have htop_eq : R₀ = Rect.top nx ny T.nx_pos T.ny_pos := by
                apply Rect.eq_top_of_forall_memCell T.nx_pos T.ny_pos
                intro c
                exact Decidable.byContradiction fun hc_false => by
                  have hcf : R₀.memCell c = false := Bool.eq_false_iff.mpr hc_false
                  have hc1 := hf.c1 c
                  have hzero : listSum (allMonoRects T) (fun R => if R.memCell c then x R else 0) = 0 :=
                    listSum_eq_zero_of_forall fun R hRm => by
                      by_cases hRR0 : R = R₀
                      · subst hRR0; simp [hcf]
                      · have hx0 := hother R hRm hRR0; cases R.memCell c <;> simp [hx0]
                  rw [hzero] at hc1; exact absurd hc1 (by decide)
              subst htop_eq
              refine ⟨.leaf _, ⟨rfl, hm0⟩, by rw [hk]; rfl, fun U hU => ?_⟩
              simp only [ProtocolTree.hasLeaf, decide_eq_true_eq] at hU; subst hU; exact ⟨hm0, hxR0⟩
          | succ m' =>
              have hge2 : 2 ≤ pnObj T x := by omega
              obtain ⟨R', P', hy_pos, hm1, hm2, hx1, hx2, hxR'⟩ := claim6_minimal_split hf hge2
              have hstep := claim7_step_feasible hf hy_pos hm1 hm2 hx1 hx2 hxR'
              let z₀ := (pickMonoColor T P'.fst hm1).1
              let T' := extendRel T P'.snd z₀
              let x' : Rect nx ny → Nat := fun R =>
                if R = R' then 1 else if R = P'.fst ∨ R = P'.snd then 0
                else if T.isMonoBool R then x R else 0
              let y' : (R : Rect nx ny) → RectPart R → Nat := fun R P =>
                if hR : R = R' then if P = hR ▸ P' then y R P - 1 else y R P else y R P
              change PNFeasible T' x' y' ∧ pnObj T' x' + 1 = pnObj T x at hstep
              obtain ⟨hf', hobj'⟩ := hstep
              obtain ⟨t', ht', ht'_cnt, hleaf'⟩ := ih (m' + 1) (by omega) T' x' y' hf' (by omega)
              have hR'_leaf : t'.hasLeaf R' = true := by
                obtain ⟨c, hc⟩ := R'.exists_memCell
                obtain ⟨U, hU_leaf, hUc⟩ := ProtocolTree.exists_hasLeaf_memCell ht'
                  (Rect.memCell_top T'.nx_pos T'.ny_pos c)
                obtain ⟨hmU', hxU'⟩ := hleaf' U hU_leaf
                have hU_eq : U = R' := Decidable.byContradiction fun hne => by
                  have hc1' := hf'.c1 c
                  have hsp := listSum_split_mem (allMonoRects_nodup T')
                    (fun R => if R.memCell c then x' R else 0)
                    ((mem_allMonoRects T' R').mpr (extendRel_mono_parent P' (pickMonoColor T P'.fst hm1).2))
                  have hle := le_listSum_of_mem
                    (f := fun R => if R = R' then 0 else if R.memCell c then x' R else 0)
                    ((mem_allMonoRects T' U).mpr hmU')
                  have hx'R' : x' R' = 1 := by simp [x']
                  rw [hsp] at hc1'
                  simp only [hne, ↓reduceIte, hc, hUc, hx'R', hxU'] at hc1' hle; omega
                rwa [← hU_eq]
              let sub : ProtocolTree nx ny := .split R' P' (.leaf P'.fst) (.leaf P'.snd)
              have hsub_valid : sub.IsValidFor T R' := ⟨rfl, ⟨rfl, hm1⟩, ⟨rfl, hm2⟩⟩
              have hleaf_old : ∀ U, t'.hasLeaf U = true → U ≠ R' → T.IsMono U ∧ x U = 1 := fun U hU hne => by
                have hxU' := (hleaf' U hU).2
                simp only [x', hne, ↓reduceIte] at hxU'
                split at hxU'
                · cases hxU'
                · split at hxU'
                  · rename_i hmb; exact ⟨(T.isMonoBool_eq_true_iff U).mp hmb, hxU'⟩
                  · cases hxU'
              let t := t'.replaceLeaf R' sub
              have ht_valid : t.IsValidFor T (Rect.top nx ny T.nx_pos T.ny_pos) :=
                ProtocolTree.isValidFor_replaceLeaf ht' hsub_valid (fun U hU hne => (hleaf_old U hU hne).1)
              have ht_cnt : t.leafCount = pnObj T x := by
                have hc := ProtocolTree.leafCount_replaceLeaf ht' hR'_leaf (sub := sub)
                have hsub_cnt : sub.leafCount = 2 := rfl
                change t.leafCount + 1 = t'.leafCount + sub.leafCount at hc
                omega
              refine ⟨t, ht_valid, ht_cnt, fun U hU => ?_⟩
              rcases ProtocolTree.hasLeaf_replaceLeaf_imp hU with hs | ⟨hl', hne⟩
              · simp only [sub, ProtocolTree.hasLeaf, decide_eq_true_eq, Bool.or_eq_true] at hs
                exact hs.elim (fun h => h ▸ ⟨hm1, hx1⟩) (fun h => h ▸ ⟨hm2, hx2⟩)
              · exact hleaf_old U hl' hne

/-- **Theorem 3 (Kamiyama 2010):** The integer program `PN(T)` computes the exact protocol
partition number `C^P(T)` for every total communication relation `T`. -/
theorem pn_opt_eq_protoPartNum {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsMinPNObj T (protoPartNum T) := by
  constructor
  · obtain ⟨hv, _⟩ := optProtocolTree_spec T (Rect.top nx ny T.nx_pos T.ny_pos)
    obtain ⟨hf, hobj⟩ := protocolTree_to_pnFeasible T _ hv
    exact ⟨_, _, hf, Nat.le_of_eq hobj⟩
  · intro x y hf
    obtain ⟨t, ht, _, _⟩ := pnFeasible_to_protocolTree T x y hf
    have hmin := (protoPartNum_spec T).2 t ht
    omega

end PNP.Kamiyama10ProtocolPartitionIPCore
