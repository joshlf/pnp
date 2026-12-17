/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Unique Key Horn Functions Core (`Bérczi et al. 2022`)

Foundational zero-Mathlib (`Init`-only) finite subset algebra, pure Horn CNFs, general CNF
bridge, forward chaining, minimal keys, and key-Horn formulas for Kristóf Bérczi, Endre Boros,
Ondřej Čepek, Petr Kučera, and Kazuhisa Makino, *"Unique key Horn functions"*
(*Theoretical Computer Science* **922**:170–178, 2022, `doi:10.1016/j.tcs.2022.04.022`;
`arXiv:2002.06964v1`).

## Main Components

1. **Finite Subset Masks & Enumerable Set Algebra (`Section 1`):**
   - `Mask n := Fin n → Bool`, computable Boolean operations, decidable equality and finite
     quantification via `allMasks n`, cardinality `maskCard`, monotone/modular cardinality
     identities, image cardinality bound, and minimal/maximal subset selection.
2. **Pure Horn CNFs, General `CNF` Bridge, Forward Chaining, & Key-Horn Formulas (`Section 2`):**
   - `Family n`, `FamNonempty`, `IsSperner`, `PureHornClause`, `PureHornCNF`, semantic bridge to
     general disjunctive `CNF`, syntactic forward chaining `fcClosure` proved identical to
     semantic implicate closure `closureFn`, minimal keys `minKeys`, key-Horn CNF `keyHornCNF`
     (`Φ_ℬ`), the nonempty-family theorem `K(Φ_ℬ) = ℬ`, and the explicit empty-family refutation
     `K(Φ_∅) = {V} ≠ ∅`.
-/

set_option autoImplicit false

namespace PNP.Berczi22UniqueKeyHornCore

/-! ## Section 1: Finite Subset Masks & Enumerable Set Algebra -/

/-- A subset of `Fin n` represented as its Boolean characteristic function. -/
abbrev Mask (n : Nat) := Fin n → Bool

/-- The empty subset of `Fin n`. -/
def maskEmpty {n : Nat} : Mask n := fun _ => false

/-- The full ground set `Fin n`. -/
def maskFull {n : Nat} : Mask n := fun _ => true

/-- The singleton subset `{v}`. -/
def maskSingle {n : Nat} (v : Fin n) : Mask n := fun u => decide (u = v)

/-- Set union `A ∪ B`. -/
def maskUnion {n : Nat} (A B : Mask n) : Mask n := fun u => A u || B u

/-- Set intersection `A ∩ B`. -/
def maskInter {n : Nat} (A B : Mask n) : Mask n := fun u => A u && B u

/-- Set difference `A \ B`. -/
def maskDiff {n : Nat} (A B : Mask n) : Mask n := fun u => A u && !B u

/-- Set complement `V \ A`. -/
def maskCompl {n : Nat} (A : Mask n) : Mask n := fun u => !A u

/-- Insert element `v` into `A`. -/
def maskInsert {n : Nat} (v : Fin n) (A : Mask n) : Mask n := fun u => A u || decide (u = v)

/-- Erase element `v` from `A`. -/
def maskErase {n : Nat} (A : Mask n) (v : Fin n) : Mask n := fun u => A u && !decide (u = v)

/-- Subset inclusion `A ⊆ B`. -/
def maskSub {n : Nat} (A B : Mask n) : Prop := ∀ u : Fin n, A u = true → B u = true

/-- Proper subset inclusion `A ⊂ B`. -/
def maskSSub {n : Nat} (A B : Mask n) : Prop := maskSub A B ∧ A ≠ B

/-- Disjointness `A ∩ B = ∅`. -/
def maskDisj {n : Nat} (A B : Mask n) : Prop := ∀ u : Fin n, A u = true → B u = false

/-- Nonemptiness `A ≠ ∅`. -/
def maskNonempty {n : Nat} (A : Mask n) : Prop := ∃ u : Fin n, A u = true

/-- Computable Boolean test for `maskSub A B`. -/
def maskSubB {n : Nat} (A B : Mask n) : Bool :=
  (List.finRange n).all fun u => !A u || B u

/-- Computable Boolean equality test on `Mask n`. -/
def maskEqB {n : Nat} (A B : Mask n) : Bool :=
  (List.finRange n).all fun u => A u == B u

/-- Computable Boolean test for `maskDisj A B`. -/
def maskDisjB {n : Nat} (A B : Mask n) : Bool :=
  (List.finRange n).all fun u => !A u || !B u

/-- Cardinality `|A|` of a subset `A : Mask n`. -/
def maskCard {n : Nat} (A : Mask n) : Nat :=
  (List.finRange n).countP A

/-- Correctness of `maskSubB`. -/
theorem maskSubB_eq_true_iff {n : Nat} (A B : Mask n) :
    maskSubB A B = true ↔ maskSub A B := by
  simp only [maskSubB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', maskSub]
  constructor
  · intro h u hu
    cases h u with
    | inl hf => rw [hu] at hf; cases hf
    | inr ht => exact ht
  · intro h u
    cases hA : A u with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h u hA)

/-- Decidability of `maskSub`. -/
instance instDecidableMaskSub {n : Nat} (A B : Mask n) : Decidable (maskSub A B) :=
  if h : maskSubB A B = true then isTrue ((maskSubB_eq_true_iff A B).mp h)
  else isFalse (fun hsub => h ((maskSubB_eq_true_iff A B).mpr hsub))

/-- Correctness of `maskEqB`. -/
theorem maskEqB_eq_true_iff {n : Nat} (A B : Mask n) :
    maskEqB A B = true ↔ A = B := by
  simp only [maskEqB, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact ⟨fun h => funext h, fun h u => congrFun h u⟩

/-- Decidable equality on `Mask n`. -/
instance instDecidableEqMask {n : Nat} : DecidableEq (Mask n) := fun A B =>
  if h : maskEqB A B = true then isTrue ((maskEqB_eq_true_iff A B).mp h)
  else isFalse (fun heq => h ((maskEqB_eq_true_iff A B).mpr heq))

/-- Correctness of `maskDisjB`. -/
theorem maskDisjB_eq_true_iff {n : Nat} (A B : Mask n) :
    maskDisjB A B = true ↔ maskDisj A B := by
  simp only [maskDisjB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', maskDisj]
  constructor
  · intro h u hu
    cases h u with
    | inl hf => rw [hu] at hf; cases hf
    | inr hf => exact hf
  · intro h u
    cases hA : A u with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h u hA)

/-- Decidability of `maskDisj`. -/
instance instDecidableMaskDisj {n : Nat} (A B : Mask n) : Decidable (maskDisj A B) :=
  if h : maskDisjB A B = true then isTrue ((maskDisjB_eq_true_iff A B).mp h)
  else isFalse (fun hd => h ((maskDisjB_eq_true_iff A B).mpr hd))

/-- Decidability of `maskSSub`. -/
instance instDecidableMaskSSub {n : Nat} (A B : Mask n) : Decidable (maskSSub A B) := by
  unfold maskSSub; infer_instance

/-- Decidability of `maskNonempty`. -/
instance instDecidableMaskNonempty {n : Nat} (A : Mask n) : Decidable (maskNonempty A) :=
  if h : (List.finRange n).any A = true then
    isTrue (by
      rw [List.any_eq_true] at h
      rcases h with ⟨u, _, hu⟩
      exact ⟨u, hu⟩)
  else
    isFalse (fun ⟨u, hu⟩ => h (by rw [List.any_eq_true]; exact ⟨u, List.mem_finRange u, hu⟩))

/-- Witness an element in `A \ B` whenever `¬ maskSub A B`. -/
theorem exists_mem_not_mem_of_not_maskSub {n : Nat} {A B : Mask n} (h : ¬ maskSub A B) :
    ∃ u : Fin n, A u = true ∧ B u = false := by
  have hex : (List.finRange n).any (fun u => A u && !B u) = true := by
    apply Decidable.byContradiction
    intro hno
    apply h
    intro u hAu
    cases hBu : B u with
    | true => rfl
    | false =>
        exfalso
        apply hno
        rw [List.any_eq_true]
        exact ⟨u, List.mem_finRange u, by simp [hAu, hBu]⟩
  rw [List.any_eq_true] at hex
  rcases hex with ⟨u, _, hu⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
  exact ⟨u, hu⟩

/-- Prepend a Boolean bit at coordinate `0` of a mask. -/
def maskCons {n : Nat} (b : Bool) (m : Mask n) : Mask (n + 1) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, hk⟩ => m ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Drop coordinate `0` of a mask on `Fin (n + 1)`. -/
def maskTail {n : Nat} (m : Mask (n + 1)) : Mask n :=
  fun i => m ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Reconstructing a mask on `Fin (n + 1)` from its head bit and tail. -/
theorem maskCons_head_tail {n : Nat} (m : Mask (n + 1)) :
    maskCons (m ⟨0, Nat.zero_lt_succ n⟩) (maskTail m) = m := by
  funext ⟨k, hk⟩
  cases k <;> rfl

/-- Tail of `maskCons`. -/
@[simp] theorem maskTail_maskCons {n : Nat} (b : Bool) (m : Mask n) :
    maskTail (maskCons b m) = m := by
  funext ⟨k, hk⟩; rfl

/-- Injectivity of `maskCons b`. -/
theorem maskCons_injective {n : Nat} (b : Bool) {m₁ m₂ : Mask n}
    (h : maskCons b m₁ = maskCons b m₂) : m₁ = m₂ := by
  have ht := congrArg maskTail h
  simpa using ht

/-- Exhaustive duplicate-free list of all `2^n` masks on `Fin n`. -/
def allMasks : (n : Nat) → List (Mask n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allMasks n).map (maskCons false) ++ (allMasks n).map (maskCons true)

/-- Every mask belongs to `allMasks n`. -/
theorem mem_allMasks : {n : Nat} → (m : Mask n) → m ∈ allMasks n
  | 0, m => by
      simp only [allMasks, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | n + 1, m => by
      simp only [allMasks, List.mem_append, List.mem_map]
      have htail : maskTail m ∈ allMasks n := mem_allMasks (maskTail m)
      cases h0 : m ⟨0, Nat.zero_lt_succ n⟩ with
      | false => left; exact ⟨maskTail m, htail, h0 ▸ maskCons_head_tail m⟩
      | true => right; exact ⟨maskTail m, htail, h0 ▸ maskCons_head_tail m⟩

/-- Length of `allMasks n` is `2 ^ n`. -/
theorem length_allMasks : (n : Nat) → (allMasks n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allMasks, List.length_append, List.length_map, length_allMasks n]
      omega

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a b, f a = f b → a = b) (hn : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hn
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hn.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hfb⟩
      exact hn.1 ((hinj b a hfb) ▸ hb)

/-- `allMasks n` has no duplicate masks. -/
theorem nodup_allMasks : (n : Nat) → (allMasks n).Nodup
  | 0 => by simp [allMasks]
  | n + 1 => by
      simp only [allMasks]
      have hn := nodup_allMasks n
      rw [List.nodup_append]
      refine ⟨nodup_map_of_inj (fun _ _ h => maskCons_injective false h) hn,
        nodup_map_of_inj (fun _ _ h => maskCons_injective true h) hn, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, _, rfl⟩
      rcases hy with ⟨b, _, rfl⟩
      have h0 : maskCons false a ⟨0, Nat.zero_lt_succ n⟩ =
          maskCons true b ⟨0, Nat.zero_lt_succ n⟩ := congrFun hxy ⟨0, Nat.zero_lt_succ n⟩
      simp only [maskCons] at h0
      cases h0

/-- Computable universal quantifier over `Mask n`. -/
def maskForallB {n : Nat} (p : Mask n → Bool) : Bool := (allMasks n).all p

/-- Computable existential quantifier over `Mask n`. -/
def maskExistsB {n : Nat} (p : Mask n → Bool) : Bool := (allMasks n).any p

/-- Correctness of `maskForallB`. -/
theorem maskForallB_eq_true_iff {n : Nat} (p : Mask n → Bool) :
    maskForallB p = true ↔ ∀ m : Mask n, p m = true := by
  simp only [maskForallB, List.all_eq_true]
  exact ⟨fun h m => h m (mem_allMasks m), fun h m _ => h m⟩

/-- Correctness of `maskExistsB`. -/
theorem maskExistsB_eq_true_iff {n : Nat} (p : Mask n → Bool) :
    maskExistsB p = true ↔ ∃ m : Mask n, p m = true := by
  simp only [maskExistsB, List.any_eq_true]
  exact ⟨fun ⟨m, _, hm⟩ => ⟨m, hm⟩, fun ⟨m, hm⟩ => ⟨m, mem_allMasks m, hm⟩⟩

/-- Decidability of universal quantification over `Mask n`. -/
instance instDecidableForallMask {n : Nat} (P : Mask n → Prop) [DecidablePred P] :
    Decidable (∀ m : Mask n, P m) :=
  if h : maskForallB (fun m => decide (P m)) = true then
    isTrue (fun m => of_decide_eq_true ((maskForallB_eq_true_iff _).mp h m))
  else
    isFalse (fun hall => h ((maskForallB_eq_true_iff _).mpr (fun m => decide_eq_true (hall m))))

/-- Decidability of existential quantification over `Mask n`. -/
instance instDecidableExistsMask {n : Nat} (P : Mask n → Prop) [DecidablePred P] :
    Decidable (∃ m : Mask n, P m) :=
  if h : maskExistsB (fun m => decide (P m)) = true then
    isTrue (by rcases (maskExistsB_eq_true_iff _).mp h with ⟨m, hm⟩; exact ⟨m, of_decide_eq_true hm⟩)
  else
    isFalse (fun ⟨m, hm⟩ => h ((maskExistsB_eq_true_iff _).mpr ⟨m, decide_eq_true hm⟩))

/-! ### Mask Algebra & Cardinality Lemmas -/

/-- Reflexivity of `maskSub`. -/
theorem maskSub_refl {n : Nat} (A : Mask n) : maskSub A A := fun _ h => h

/-- Transitivity of `maskSub`. -/
theorem maskSub_trans {n : Nat} {A B C : Mask n} (h1 : maskSub A B) (h2 : maskSub B C) :
    maskSub A C := fun u hu => h2 u (h1 u hu)

/-- Antisymmetry of `maskSub`. -/
theorem maskSub_antisymm {n : Nat} {A B : Mask n} (h1 : maskSub A B) (h2 : maskSub B A) :
    A = B := by
  funext u
  cases hA : A u with
  | true => exact (h1 u hA).symm
  | false =>
      cases hB : B u with
      | false => rfl
      | true => have := h2 u hB; rw [hA] at this; cases this

/-- Empty mask is a subset of every mask. -/
theorem maskEmpty_sub {n : Nat} (A : Mask n) : maskSub maskEmpty A := by
  intro u hu; simp [maskEmpty] at hu

/-- Every mask is a subset of `maskFull`. -/
theorem maskSub_full {n : Nat} (A : Mask n) : maskSub A maskFull := fun _ _ => rfl

/-- Double complement is the identity. -/
@[simp] theorem maskCompl_compl {n : Nat} (A : Mask n) : maskCompl (maskCompl A) = A := by
  funext u; simp [maskCompl]

/-- Complement reverses inclusion. -/
theorem maskSub_compl_iff {n : Nat} (A B : Mask n) :
    maskSub (maskCompl A) (maskCompl B) ↔ maskSub B A := by
  constructor
  · intro h u hu
    cases hA : A u with
    | true => rfl
    | false =>
        have hc := h u (by simp [maskCompl, hA])
        simp [maskCompl, hu] at hc
  · intro h u hu
    simp only [maskCompl, Bool.not_eq_true'] at hu ⊢
    cases hB : B u with
    | false => rfl
    | true => have := h u hB; rw [hu] at this; cases this

/-- Disjointness is equivalent to inclusion in the complement. -/
theorem maskDisj_iff_sub_compl {n : Nat} (A B : Mask n) :
    maskDisj A B ↔ maskSub A (maskCompl B) := by
  simp only [maskDisj, maskSub, maskCompl, Bool.not_eq_true']

/-- Symmetry of `maskDisj`. -/
theorem maskDisj_symm {n : Nat} {A B : Mask n} (h : maskDisj A B) : maskDisj B A := by
  intro u hu
  cases hA : A u with
  | false => rfl
  | true => have := h u hA; rw [hu] at this; cases this

/-- Complement of `maskInsert v A` equals `maskErase (maskCompl A) v`. -/
theorem maskCompl_insert {n : Nat} (v : Fin n) (A : Mask n) :
    maskCompl (maskInsert v A) = maskErase (maskCompl A) v := by
  funext u; simp [maskCompl, maskInsert, maskErase]

/-- Complement of `maskErase A v` equals `maskInsert v (maskCompl A)`. -/
theorem maskCompl_erase {n : Nat} (A : Mask n) (v : Fin n) :
    maskCompl (maskErase A v) = maskInsert v (maskCompl A) := by
  funext u; by_cases h : u = v <;> simp [maskCompl, maskErase, maskInsert, h]

/-- `maskErase A v ⊆ A`. -/
theorem maskErase_sub {n : Nat} (A : Mask n) (v : Fin n) : maskSub (maskErase A v) A := by
  intro u hu; simp [maskErase] at hu; exact hu.1

/-- `A ⊆ maskInsert v A`. -/
theorem maskSub_insert {n : Nat} (v : Fin n) (A : Mask n) : maskSub A (maskInsert v A) := by
  intro u hu; simp [maskInsert, hu]

/-- `maskUnion` left inclusion. -/
theorem maskSub_union_left {n : Nat} (A B : Mask n) : maskSub A (maskUnion A B) := by
  intro u hu; simp [maskUnion, hu]

/-- `maskUnion` right inclusion. -/
theorem maskSub_union_right {n : Nat} (A B : Mask n) : maskSub B (maskUnion A B) := by
  intro u hu; simp [maskUnion, hu]

/-- `maskInter` left inclusion. -/
theorem maskInter_sub_left {n : Nat} (A B : Mask n) : maskSub (maskInter A B) A := by
  intro u hu; simp [maskInter] at hu; exact hu.1

/-- `maskInter` right inclusion. -/
theorem maskInter_sub_right {n : Nat} (A B : Mask n) : maskSub (maskInter A B) B := by
  intro u hu; simp [maskInter] at hu; exact hu.2

private theorem countP_le_countP {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.countP_cons]
      have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      cases hp : p a with
      | false => cases hq : q a <;> simp <;> omega
      | true => have hq := h a (List.mem_cons_self ..) hp; simp [hq]; omega

private theorem countP_lt_countP {α : Type} (l : List α) (p q : α → Bool)
    (hle : ∀ x ∈ l, p x = true → q x = true)
    (hstrict : ∃ x ∈ l, p x = false ∧ q x = true) : l.countP p < l.countP q := by
  induction l with
  | nil => rcases hstrict with ⟨_, hm, _⟩; cases hm
  | cons a t ih =>
      simp only [List.countP_cons]
      have hlet : ∀ x ∈ t, p x = true → q x = true := fun x hx => hle x (List.mem_cons_of_mem a hx)
      rcases hstrict with ⟨x, hx, hpx, hqx⟩
      rw [List.mem_cons] at hx
      cases hx with
      | inl hxa =>
          subst hxa
          have htail := countP_le_countP t p q hlet
          simp [hpx, hqx]; omega
      | inr hxt =>
          have hlt := ih hlet ⟨x, hxt, hpx, hqx⟩
          cases hp : p a with
          | false => cases hq : q a <;> simp <;> omega
          | true => have hq := hle a (List.mem_cons_self ..) hp; simp [hq]; omega

private theorem countP_single_of_nodup {α : Type} [DecidableEq α] (l : List α) (v : α)
    (hn : l.Nodup) (hmem : v ∈ l) : l.countP (fun u => decide (u = v)) = 1 := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
      rw [List.nodup_cons] at hn
      simp only [List.countP_cons]
      by_cases hav : a = v
      · subst hav
        have hzero : t.countP (fun u => decide (u = a)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx hxa
          exact hn.1 ((of_decide_eq_true hxa) ▸ hx)
        simp [hzero]
      · have hvt : v ∈ t := by
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | ht
          · exact absurd rfl hav
          · exact ht
        simp [hav, ih hn.2 hvt]

private theorem countP_add_compl {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.countP_cons, List.length_cons]
      cases p a <;> simp <;> omega

private theorem countP_union_add_inter {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) =
      l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.countP_cons]
      cases p a <;> cases q a <;> simp <;> omega

/-- Cardinality is bounded above by `n`. -/
theorem maskCard_le_n {n : Nat} (A : Mask n) : maskCard A ≤ n := by
  simpa [maskCard, List.length_finRange] using List.countP_le_length (l := List.finRange n) (p := A)

/-- Cardinality of `maskEmpty` is `0`. -/
@[simp] theorem maskCard_empty {n : Nat} : maskCard (maskEmpty (n := n)) = 0 := by
  change (List.finRange n).countP (fun _ => false) = 0
  simp

/-- Cardinality of `maskFull` is `n`. -/
@[simp] theorem maskCard_full {n : Nat} : maskCard (maskFull (n := n)) = n := by
  change (List.finRange n).countP (fun _ => true) = n
  simp

/-- Cardinality of a singleton is `1`. -/
@[simp] theorem maskCard_single {n : Nat} (v : Fin n) : maskCard (maskSingle v) = 1 :=
  countP_single_of_nodup (List.finRange n) v (List.nodup_finRange n) (List.mem_finRange v)

/-- Monotonicity of `maskCard` under `maskSub`. -/
theorem maskCard_le_of_sub {n : Nat} {A B : Mask n} (h : maskSub A B) :
    maskCard A ≤ maskCard B :=
  countP_le_countP (List.finRange n) A B (fun u _ hu => h u hu)

/-- Strict monotonicity of `maskCard` under `maskSSub`. -/
theorem maskCard_lt_of_ssub {n : Nat} {A B : Mask n} (h : maskSSub A B) :
    maskCard A < maskCard B := by
  have hnot : ¬ maskSub B A := fun hba => h.2 (maskSub_antisymm h.1 hba)
  rcases exists_mem_not_mem_of_not_maskSub hnot with ⟨u, hBu, hAu⟩
  exact countP_lt_countP (List.finRange n) A B (fun x _ hx => h.1 x hx)
    ⟨u, List.mem_finRange u, hAu, hBu⟩

/-- Cardinality increases by `1` when inserting an absent element. -/
theorem maskCard_insert_of_false {n : Nat} {A : Mask n} {v : Fin n} (hv : A v = false) :
    maskCard (maskInsert v A) = maskCard A + 1 := by
  have h := countP_union_add_inter (List.finRange n) A (maskSingle v)
  have hinter : (List.finRange n).countP (fun u => A u && maskSingle v u) = 0 := by
    rw [List.countP_eq_zero]
    intro u _ hu
    simp only [Bool.and_eq_true, maskSingle, decide_eq_true_eq] at hu
    rw [hu.2, hv] at hu
    cases hu.1
  have hsing : (List.finRange n).countP (maskSingle v) = 1 := maskCard_single v
  have hins : (List.finRange n).countP (fun u => A u || maskSingle v u) =
      maskCard (maskInsert v A) := rfl
  change maskCard (maskInsert v A) = (List.finRange n).countP A + 1
  omega

/-- Cardinality decreases by `1` when erasing a present element. -/
theorem maskCard_erase_of_true {n : Nat} {A : Mask n} {v : Fin n} (hv : A v = true) :
    maskCard (maskErase A v) + 1 = maskCard A := by
  have heq : maskInsert v (maskErase A v) = A := by
    funext u
    by_cases huv : u = v
    · subst huv; simp [maskInsert, maskErase, hv]
    · simp [maskInsert, maskErase, huv]
  have hfalse : maskErase A v v = false := by simp [maskErase]
  have h := maskCard_insert_of_false hfalse
  rw [heq] at h
  omega

/-- Cardinality of complement satisfies `|A| + |V \ A| = n`. -/
theorem maskCard_add_compl {n : Nat} (A : Mask n) :
    maskCard A + maskCard (maskCompl A) = n := by
  have h := countP_add_compl (List.finRange n) A
  rw [List.length_finRange] at h
  exact h

/-- Modularity of `maskCard`: `|A ∪ B| + |A ∩ B| = |A| + |B|`. -/
theorem maskCard_union_add_inter {n : Nat} (A B : Mask n) :
    maskCard (maskUnion A B) + maskCard (maskInter A B) = maskCard A + maskCard B :=
  countP_union_add_inter (List.finRange n) A B

/-- `maskCard A = 0 ↔ A = maskEmpty`. -/
theorem maskCard_eq_zero_iff {n : Nat} (A : Mask n) : maskCard A = 0 ↔ A = maskEmpty := by
  simp only [maskCard, List.countP_eq_zero, List.mem_finRange, true_implies]
  constructor
  · intro h; funext u
    cases hA : A u with
    | false => rfl
    | true => exact absurd hA (h u)
  · intro h u hu; rw [h] at hu; cases hu

/-- `0 < maskCard A ↔ maskNonempty A`. -/
theorem maskCard_pos_iff {n : Nat} (A : Mask n) : 0 < maskCard A ↔ maskNonempty A := by
  simp only [maskCard, List.countP_pos_iff, List.mem_finRange, true_and, maskNonempty]

/-- Cardinality equals `n` iff `A = maskFull`. -/
theorem maskCard_eq_n_iff {n : Nat} (A : Mask n) : maskCard A = n ↔ A = maskFull := by
  have hc := maskCard_add_compl A
  constructor
  · intro h
    have h0 : maskCard (maskCompl A) = 0 := by omega
    have he := (maskCard_eq_zero_iff _).mp h0
    funext u
    have hu := congrFun he u
    simp [maskCompl, maskEmpty] at hu
    simp [maskFull, hu]
  · intro h; rw [h]; exact maskCard_full

/-- Every subset `S` satisfying `P` contains an inclusion-minimal subset satisfying `P`. -/
theorem exists_minimal_sub {n : Nat} (P : Mask n → Prop) {S : Mask n} (hS : P S) :
    ∃ M : Mask n, P M ∧ maskSub M S ∧ ∀ M' : Mask n, P M' → maskSub M' M → M' = M := by
  suffices h : ∀ k : Nat, ∀ A : Mask n, maskCard A ≤ k → P A →
      ∃ M : Mask n, P M ∧ maskSub M A ∧ ∀ M' : Mask n, P M' → maskSub M' M → M' = M by
    exact h (maskCard S) S (Nat.le_refl _) hS
  intro k
  induction k with
  | zero =>
      intro A hle hPA
      have hA : A = maskEmpty := (maskCard_eq_zero_iff A).mp (Nat.le_zero.mp hle)
      refine ⟨A, hPA, maskSub_refl A, fun M' _ hsub => ?_⟩
      exact maskSub_antisymm hsub (hA ▸ maskEmpty_sub M')
  | succ k ih =>
      intro A hle hPA
      by_cases hmin : ∀ M' : Mask n, P M' → maskSub M' A → M' = A
      · exact ⟨A, hPA, maskSub_refl A, hmin⟩
      · have hex : ∃ M' : Mask n, P M' ∧ maskSSub M' A := by
          apply Classical.byContradiction
          intro hno
          apply hmin
          intro M' hPM' hsub
          by_cases heq : M' = A
          · exact heq
          · exact absurd ⟨M', hPM', hsub, heq⟩ hno
        rcases hex with ⟨B, hPB, hss⟩
        have hlt := maskCard_lt_of_ssub hss
        rcases ih B (by omega) hPB with ⟨M, hPM, hMB, hMmin⟩
        exact ⟨M, hPM, maskSub_trans hMB hss.1, hMmin⟩

/-- Every subset `S` satisfying `P` extends to an inclusion-maximal subset satisfying `P`. -/
theorem exists_maximal_sup {n : Nat} (P : Mask n → Prop) {S : Mask n} (hS : P S) :
    ∃ M : Mask n, P M ∧ maskSub S M ∧ ∀ M' : Mask n, P M' → maskSub M M' → M' = M := by
  have hQ : P (maskCompl (maskCompl S)) := by simpa using hS
  rcases exists_minimal_sub (fun X => P (maskCompl X)) hQ with ⟨C, hPC, hsubC, hminC⟩
  refine ⟨maskCompl C, hPC, ?_, ?_⟩
  · have h := (maskSub_compl_iff (maskCompl S) C).mpr hsubC
    simpa using h
  · intro M' hPM' hsub
    have hsub' : maskSub (maskCompl M') C := by
      have h1 : maskSub (maskCompl C) (maskCompl (maskCompl M')) := by simpa using hsub
      exact (maskSub_compl_iff C (maskCompl M')).mp h1
    have heq := hminC (maskCompl M') (by simpa using hPM') hsub'
    simpa using congrArg maskCompl heq

/-! ## Section 2: Pure Horn CNFs, General `CNF` Bridge, Forward Chaining, & Key-Horn CNFs -/

/-- A hypergraph (set family) `ℬ ⊆ 2^V` over `Fin n`. -/
abbrev Family (n : Nat) := Mask n → Bool

/-- Nonemptiness of a hypergraph `ℬ ≠ ∅`. -/
def FamNonempty {n : Nat} (B : Family n) : Prop := ∃ E : Mask n, B E = true

/-- A hypergraph is Sperner (an antichain) if no edge properly contains another. -/
def IsSperner {n : Nat} (B : Family n) : Prop :=
  ∀ A C : Mask n, B A = true → B C = true → maskSub A C → A = C

/-- A Boolean function `h : {0, 1}^n → {0, 1}`. -/
abbrev BoolFn (n : Nat) := Mask n → Bool

/-- Pointwise order `h₁ ≤ h₂` (`T(h₁) ⊆ T(h₂)`). -/
def fnLe {n : Nat} (h₁ h₂ : BoolFn n) : Prop :=
  ∀ x : Mask n, h₁ x = true → h₂ x = true

/-- A pure Horn clause `body → head` (equivalently `head ∨ ⋁_{a ∈ body} ¬a`). -/
structure PureHornClause (n : Nat) where
  -- Negative literal body `A ⊆ V`.
  body : Mask n
  -- Unique positive head variable `v ∈ V`.
  head : Fin n
  deriving DecidableEq

/-- A pure Horn CNF represented as a list of pure Horn clauses. -/
abbrev PureHornCNF (n : Nat) := List (PureHornClause n)

/-- Evaluates a pure Horn clause `body → head` on truth assignment `x`. -/
def evalPureHornClause {n : Nat} (c : PureHornClause n) (x : Mask n) : Bool :=
  !maskSubB c.body x || x c.head

/-- Evaluates a pure Horn CNF as the conjunction of its clauses. -/
def evalPureHornCNF {n : Nat} (Φ : PureHornCNF n) (x : Mask n) : Bool :=
  Φ.all fun c => evalPureHornClause c x

/-- Evaluation semantics of `evalPureHornClause`. -/
theorem evalPureHornClause_eq_true_iff {n : Nat} (c : PureHornClause n) (x : Mask n) :
    evalPureHornClause c x = true ↔ (maskSub c.body x → x c.head = true) := by
  simp only [evalPureHornClause, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h hsub
    cases h with
    | inl hf => have ht := (maskSubB_eq_true_iff c.body x).mpr hsub; rw [ht] at hf; cases hf
    | inr ht => exact ht
  · intro h
    cases hb : maskSubB c.body x with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h ((maskSubB_eq_true_iff c.body x).mp hb))

/-- Evaluation semantics of `evalPureHornCNF`. -/
theorem evalPureHornCNF_eq_true_iff {n : Nat} (Φ : PureHornCNF n) (x : Mask n) :
    evalPureHornCNF Φ x = true ↔ ∀ c ∈ Φ, maskSub c.body x → x c.head = true := by
  simp only [evalPureHornCNF, List.all_eq_true, evalPureHornClause_eq_true_iff]

/-- Appending two pure Horn CNFs corresponds to logical conjunction. -/
theorem evalPureHornCNF_append {n : Nat} (Φ Ψ : PureHornCNF n) (x : Mask n) :
    evalPureHornCNF (Φ ++ Ψ) x = (evalPureHornCNF Φ x && evalPureHornCNF Ψ x) := by
  simp [evalPureHornCNF, List.all_append]

/-- A signed propositional literal `(var, pos)` matching the Knowledge Compilation Map format. -/
abbrev Lit (n : Nat) := Fin n × Bool

/-- A disjunctive clause of signed literals. -/
abbrev Clause (n : Nat) := List (Lit n)

/-- A general CNF formula as a list of clauses. -/
abbrev CNF (n : Nat) := List (Clause n)

/-- Evaluates a signed literal under truth assignment `x`. -/
def evalLit {n : Nat} (l : Lit n) (x : Mask n) : Bool :=
  if l.2 then x l.1 else !x l.1

/-- Evaluates a disjunctive clause under truth assignment `x`. -/
def evalClause {n : Nat} (c : Clause n) (x : Mask n) : Bool :=
  c.any fun l => evalLit l x

/-- Evaluates a general CNF under truth assignment `x`. -/
def evalCNF {n : Nat} (Φ : CNF n) (x : Mask n) : Bool :=
  Φ.all fun c => evalClause c x

/-- Embeds a pure Horn clause `body → head` as a disjunctive `Clause n`. -/
def pureHornClauseToClause {n : Nat} (c : PureHornClause n) : Clause n :=
  (c.head, true) :: ((List.finRange n).filter c.body).map fun a => (a, false)

/-- Embeds a pure Horn CNF as a general `CNF n`. -/
def pureHornCNFToCNF {n : Nat} (Φ : PureHornCNF n) : CNF n :=
  Φ.map pureHornClauseToClause

/-- Semantic equivalence of the pure-Horn-to-general-CNF embedding. -/
theorem evalCNF_pureHornCNFToCNF {n : Nat} (Φ : PureHornCNF n) (x : Mask n) :
    evalCNF (pureHornCNFToCNF Φ) x = evalPureHornCNF Φ x := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCNF, pureHornCNFToCNF, List.all_map, List.all_eq_true, Function.comp_apply,
    evalPureHornCNF, evalPureHornClause_eq_true_iff]
  constructor
  · intro h c hc hsub
    have hcl := h c hc
    simp only [evalClause, pureHornClauseToClause, List.any_cons, evalLit, ite_true,
      Bool.or_eq_true, List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange,
      true_and, Function.comp_apply] at hcl
    cases hcl with
    | inl hhead => exact hhead
    | inr hex =>
        rcases hex with ⟨a, ha, hxf⟩
        simp only [Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hxf
        have hxt := hsub a ha; rw [hxt] at hxf; cases hxf
  · intro h c hc
    simp only [evalClause, pureHornClauseToClause, List.any_cons, evalLit, ite_true,
      Bool.or_eq_true, List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange,
      true_and, Function.comp_apply]
    by_cases hsub : maskSub c.body x
    · exact Or.inl (h c hc hsub)
    · right
      rcases exists_mem_not_mem_of_not_maskSub hsub with ⟨a, ha, hxa⟩
      exact ⟨a, ha, by simp [hxa]⟩

/-- A Boolean function is pure Horn if it is defined by some `PureHornCNF`. -/
def IsPureHorn {n : Nat} (h : BoolFn n) : Prop :=
  ∃ Φ : PureHornCNF n, ∀ x : Mask n, evalPureHornCNF Φ x = h x

/-- `A → v` is an implicate of `h` if every true vector of `h` satisfying `A` also satisfies `v`. -/
def IsImplicate {n : Nat} (h : BoolFn n) (A : Mask n) (v : Fin n) : Prop :=
  ∀ x : Mask n, h x = true → maskSub A x → x v = true

/-- Decidability of `IsImplicate`. -/
instance instDecidableIsImplicate {n : Nat} (h : BoolFn n) (A : Mask n) (v : Fin n) :
    Decidable (IsImplicate h A v) := by
  unfold IsImplicate; infer_instance

/-- Semantic forward-chaining closure `F_h(S) = {u ∈ V | S → u is an implicate of h}`. -/
def closureFn {n : Nat} (h : BoolFn n) (S : Mask n) : Mask n :=
  fun u => decide (IsImplicate h S u)

/-- `K` is a key of `h` if `K → v` is an implicate of `h` for every variable `v ∈ V`. -/
def IsKey {n : Nat} (h : BoolFn n) (K : Mask n) : Prop :=
  ∀ v : Fin n, IsImplicate h K v

/-- Decidability of `IsKey`. -/
instance instDecidableIsKey {n : Nat} (h : BoolFn n) (K : Mask n) : Decidable (IsKey h K) := by
  unfold IsKey; infer_instance

/-- `K` is an inclusion-minimal key of `h`. -/
def IsMinKey {n : Nat} (h : BoolFn n) (K : Mask n) : Prop :=
  IsKey h K ∧ ∀ K' : Mask n, IsKey h K' → maskSub K' K → K' = K

/-- Decidability of `IsMinKey`. -/
instance instDecidableIsMinKey {n : Nat} (h : BoolFn n) (K : Mask n) :
    Decidable (IsMinKey h K) := by
  unfold IsMinKey; infer_instance

/-- The Sperner hypergraph `K(h)` of all inclusion-minimal keys of `h`. -/
def minKeys {n : Nat} (h : BoolFn n) : Family n :=
  fun K => decide (IsMinKey h K)

/-- Membership characterization of `minKeys`. -/
theorem mem_minKeys_iff {n : Nat} (h : BoolFn n) (K : Mask n) :
    minKeys h K = true ↔ IsMinKey h K := by
  simp [minKeys]

/-- `K(h)` is always a Sperner hypergraph. -/
theorem isSperner_minKeys {n : Nat} (h : BoolFn n) : IsSperner (minKeys h) := by
  intro A C hA hC hsub
  rw [mem_minKeys_iff] at hA hC
  exact hC.2 A hA.1 hsub

/-- Keys are upward-closed. -/
theorem isKey_of_sub {n : Nat} {h : BoolFn n} {K K' : Mask n}
    (hK : IsKey h K) (hsub : maskSub K K') : IsKey h K' :=
  fun v x hx hK'x => hK v x hx (maskSub_trans hsub hK'x)

/-- Monotonicity of keys under `h₁ ≤ h₂`. -/
theorem isKey_of_fnLe {n : Nat} {h₁ h₂ : BoolFn n} (hle : fnLe h₁ h₂) {K : Mask n}
    (hK : IsKey h₂ K) : IsKey h₁ K :=
  fun v x hx hKx => hK v x (hle x hx) hKx

/-- `maskFull` is always a key of any Boolean function. -/
theorem isKey_maskFull {n : Nat} (h : BoolFn n) : IsKey h maskFull :=
  fun v _ _ hsub => hsub v rfl

/-- One synchronous forward-chaining step for a pure Horn CNF `Φ`. -/
def fcStep {n : Nat} (Φ : PureHornCNF n) (S : Mask n) : Mask n :=
  fun v => S v || Φ.any fun c => maskSubB c.body S && decide (c.head = v)

/-- `k`-step iterated forward chaining. -/
def fcIter {n : Nat} (Φ : PureHornCNF n) : Nat → Mask n → Mask n
  | 0, S => S
  | k + 1, S => fcStep Φ (fcIter Φ k S)

/-- Complete syntactic forward-chaining closure `fcIter Φ n S`. -/
def fcClosure {n : Nat} (Φ : PureHornCNF n) (S : Mask n) : Mask n :=
  fcIter Φ n S

/-- `S ⊆ fcStep Φ S`. -/
theorem maskSub_fcStep {n : Nat} (Φ : PureHornCNF n) (S : Mask n) :
    maskSub S (fcStep Φ S) := by
  intro v hv; simp [fcStep, hv]

/-- Monotonicity of `fcStep`. -/
theorem fcStep_mono {n : Nat} (Φ : PureHornCNF n) {S T : Mask n} (hsub : maskSub S T) :
    maskSub (fcStep Φ S) (fcStep Φ T) := by
  intro v hv
  simp only [fcStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    maskSubB_eq_true_iff, decide_eq_true_eq] at hv ⊢
  cases hv with
  | inl hSv => exact Or.inl (hsub v hSv)
  | inr hex =>
      rcases hex with ⟨c, hc, hcsub, hhead⟩
      exact Or.inr ⟨c, hc, maskSub_trans hcsub hsub, hhead⟩

/-- `S ⊆ fcIter Φ k S`. -/
theorem maskSub_fcIter {n : Nat} (Φ : PureHornCNF n) (k : Nat) (S : Mask n) :
    maskSub S (fcIter Φ k S) := by
  induction k with
  | zero => exact maskSub_refl S
  | succ k ih => exact maskSub_trans ih (maskSub_fcStep Φ _)

/-- Monotonicity of `fcIter` in the initial set. -/
theorem fcIter_mono {n : Nat} (Φ : PureHornCNF n) (k : Nat) {S T : Mask n} (hsub : maskSub S T) :
    maskSub (fcIter Φ k S) (fcIter Φ k T) := by
  induction k with
  | zero => exact hsub
  | succ k ih => exact fcStep_mono Φ ih

/-- Monotonicity of `fcIter` in step count. -/
theorem fcIter_mono_steps {n : Nat} (Φ : PureHornCNF n) {j k : Nat} (hjk : j ≤ k) (S : Mask n) :
    maskSub (fcIter Φ j S) (fcIter Φ k S) := by
  induction k with
  | zero =>
      have hj : j = 0 := Nat.le_zero.mp hjk
      subst hj; exact maskSub_refl S
  | succ k ih =>
      by_cases h : j ≤ k
      · exact maskSub_trans (ih h) (maskSub_fcStep Φ _)
      · have hj : j = k + 1 := by omega
        subst hj; exact maskSub_refl _

/-- Once `fcStep` stabilizes at step `k`, it remains constant for all `k + d`. -/
theorem fcIter_stable {n : Nat} (Φ : PureHornCNF n) (S : Mask n) {k : Nat}
    (hfix : fcStep Φ (fcIter Φ k S) = fcIter Φ k S) :
    ∀ d : Nat, fcIter Φ (k + d) S = fcIter Φ k S := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
      show fcStep Φ (fcIter Φ (k + d) S) = fcIter Φ k S
      rw [ih, hfix]

/-- `fcClosure Φ S` is a fixed point of `fcStep Φ`. -/
theorem fcStep_fcClosure_eq {n : Nat} (Φ : PureHornCNF n) (S : Mask n) :
    fcStep Φ (fcClosure Φ S) = fcClosure Φ S := by
  apply Decidable.byContradiction
  intro hne
  have hstrict : ∀ k : Nat, k ≤ n →
      maskCard (fcIter Φ k S) + 1 ≤ maskCard (fcIter Φ (k + 1) S) := by
    intro k hk
    by_cases hfix : fcStep Φ (fcIter Φ k S) = fcIter Φ k S
    · have hst := fcIter_stable Φ S hfix (n - k)
      have hkn : k + (n - k) = n := by omega
      rw [hkn] at hst
      have hbad : fcStep Φ (fcClosure Φ S) = fcClosure Φ S := by
        unfold fcClosure; rw [hst, hfix]
      exact absurd hbad hne
    · have hss : maskSSub (fcIter Φ k S) (fcIter Φ (k + 1) S) :=
        ⟨maskSub_fcStep Φ _, fun heq => hfix heq.symm⟩
      exact maskCard_lt_of_ssub hss
  have hgrow : ∀ k : Nat, k ≤ n → maskCard S + k ≤ maskCard (fcIter Φ k S) := by
    intro k
    induction k with
    | zero => intro _; simp [fcIter]
    | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstrict k (by omega)
        omega
  have hlast := hgrow n (Nat.le_refl n)
  have h1 := hstrict n (Nat.le_refl n)
  have hle := maskCard_le_n (fcIter Φ (n + 1) S)
  omega

/-- `fcClosure Φ S` is a model of `Φ`. -/
theorem evalPureHornCNF_fcClosure {n : Nat} (Φ : PureHornCNF n) (S : Mask n) :
    evalPureHornCNF Φ (fcClosure Φ S) = true := by
  rw [evalPureHornCNF_eq_true_iff]
  intro c hc hsub
  have hfix := congrFun (fcStep_fcClosure_eq Φ S) c.head
  rw [← hfix]
  simp only [fcStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    maskSubB_eq_true_iff, decide_eq_true_eq]
  exact Or.inr ⟨c, hc, hsub, rfl⟩

/-- Every model `x` of `Φ` containing `S` contains `fcIter Φ k S`. -/
theorem fcIter_sub_of_model {n : Nat} (Φ : PureHornCNF n) {S x : Mask n}
    (hx : evalPureHornCNF Φ x = true) (hSx : maskSub S x) (k : Nat) :
    maskSub (fcIter Φ k S) x := by
  rw [evalPureHornCNF_eq_true_iff] at hx
  induction k with
  | zero => exact hSx
  | succ k ih =>
      intro v hv
      simp only [fcIter, fcStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        maskSubB_eq_true_iff, decide_eq_true_eq] at hv
      cases hv with
      | inl h1 => exact ih v h1
      | inr hex =>
          rcases hex with ⟨c, hc, hcsub, rfl⟩
          exact hx c hc (maskSub_trans hcsub ih)

/-- **Fundamental Forward-Chaining Equivalence:** syntactic `fcClosure Φ S` equals semantic
`closureFn (evalPureHornCNF Φ) S`. -/
theorem fcClosure_eq_closureFn {n : Nat} (Φ : PureHornCNF n) (S : Mask n) :
    fcClosure Φ S = closureFn (evalPureHornCNF Φ) S := by
  funext u
  apply Bool.eq_iff_iff.mpr
  rw [closureFn, decide_eq_true_eq]
  constructor
  · intro hu x hx hSx
    exact fcIter_sub_of_model Φ hx hSx n u hu
  · intro himp
    exact himp (fcClosure Φ S) (evalPureHornCNF_fcClosure Φ S) (maskSub_fcIter Φ n S)

/-- Forward-chaining closure is idempotent: `fcClosure Φ (fcClosure Φ S) = fcClosure Φ S`. -/
theorem fcClosure_idem {n : Nat} (Φ : PureHornCNF n) (S : Mask n) :
    fcClosure Φ (fcClosure Φ S) = fcClosure Φ S := by
  apply maskSub_antisymm
  · exact fcIter_sub_of_model Φ (evalPureHornCNF_fcClosure Φ S) (maskSub_refl _) n
  · exact maskSub_fcIter Φ n _

/-- Syntactic key predicate `fcClosure Φ K = maskFull`. -/
def isKeyCNF {n : Nat} (Φ : PureHornCNF n) (K : Mask n) : Prop :=
  fcClosure Φ K = maskFull

/-- Decidability of `isKeyCNF`. -/
instance instDecidableIsKeyCNF {n : Nat} (Φ : PureHornCNF n) (K : Mask n) :
    Decidable (isKeyCNF Φ K) := by
  unfold isKeyCNF; infer_instance

/-- Syntactic and semantic key predicates coincide. -/
theorem isKeyCNF_iff_isKey {n : Nat} (Φ : PureHornCNF n) (K : Mask n) :
    isKeyCNF Φ K ↔ IsKey (evalPureHornCNF Φ) K := by
  simp only [isKeyCNF, IsKey]
  rw [fcClosure_eq_closureFn Φ K]
  constructor
  · intro h v
    have hv := congrFun h v
    simpa [closureFn, maskFull] using hv
  · intro h
    funext v
    simp [closureFn, maskFull, h v]

/-- Syntactic minimal-key predicate for a pure Horn CNF `Φ`. -/
def isMinKeyCNF {n : Nat} (Φ : PureHornCNF n) (K : Mask n) : Prop :=
  isKeyCNF Φ K ∧ ∀ K' : Mask n, isKeyCNF Φ K' → maskSub K' K → K' = K

/-- Decidability of `isMinKeyCNF`. -/
instance instDecidableIsMinKeyCNF {n : Nat} (Φ : PureHornCNF n) (K : Mask n) :
    Decidable (isMinKeyCNF Φ K) := by
  unfold isMinKeyCNF; infer_instance

/-- Syntactic and semantic minimal-key predicates coincide. -/
theorem isMinKeyCNF_iff_minKeys {n : Nat} (Φ : PureHornCNF n) (K : Mask n) :
    isMinKeyCNF Φ K ↔ minKeys (evalPureHornCNF Φ) K = true := by
  simp only [isMinKeyCNF, mem_minKeys_iff, IsMinKey, isKeyCNF_iff_isKey]

/-- A key `K` is minimal iff no single variable can be erased while remaining a key. -/
theorem isMinKeyCNF_iff_erase {n : Nat} (Φ : PureHornCNF n) (K : Mask n) :
    isMinKeyCNF Φ K ↔ isKeyCNF Φ K ∧ ∀ v : Fin n, K v = true → ¬ isKeyCNF Φ (maskErase K v) := by
  constructor
  · rintro ⟨hK, hmin⟩
    refine ⟨hK, fun v hv hKe => ?_⟩
    have heq := hmin (maskErase K v) hKe (maskErase_sub K v)
    have hvv := congrFun heq v
    simp [maskErase, hv] at hvv
  · rintro ⟨hK, herase⟩
    refine ⟨hK, fun K' hK' hsub => ?_⟩
    apply maskSub_antisymm hsub
    intro v hv
    cases hK'v : K' v with
    | true => rfl
    | false =>
        have hsubE : maskSub K' (maskErase K v) := by
          intro u hu
          have hne : u ≠ v := by intro heq; subst heq; rw [hu] at hK'v; cases hK'v
          simp [maskErase, hsub u hu, hne]
        have hKe : isKeyCNF Φ (maskErase K v) :=
          (isKeyCNF_iff_isKey Φ _).mpr
            (isKey_of_sub ((isKeyCNF_iff_isKey Φ _).mp hK') hsubE)
        exact absurd hKe (herase v hv)

/-- Key-Horn CNF `Φ_ℬ = ⋀_{E ∈ ℬ} ⋀_{v ∈ V \ E} (E → v)` associated with hypergraph `ℬ`. -/
def keyHornCNF {n : Nat} (B : Family n) : PureHornCNF n :=
  ((allMasks n).filter B).flatMap fun E =>
    ((List.finRange n).filter fun v => !E v).map fun v => ⟨E, v⟩

/-- Evaluation semantics of `Φ_ℬ`: `x` satisfies `Φ_ℬ` iff every `E ∈ ℬ` with `E ⊆ x` forces
`x = maskFull`. -/
theorem evalPureHornCNF_keyHornCNF_iff {n : Nat} (B : Family n) (x : Mask n) :
    evalPureHornCNF (keyHornCNF B) x = true ↔
      ∀ E : Mask n, B E = true → maskSub E x → x = maskFull := by
  rw [evalPureHornCNF_eq_true_iff]
  simp only [keyHornCNF, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange,
    true_and, Bool.not_eq_true']
  constructor
  · intro h E hE hEx
    funext v
    cases hEv : E v with
    | true => exact hEx v hEv
    | false => exact h ⟨E, v⟩ ⟨E, ⟨mem_allMasks E, hE⟩, v, hEv, rfl⟩ hEx
  · rintro h c ⟨E, ⟨_, hE⟩, v, _, rfl⟩ hEx
    rw [h E hE hEx]; rfl

/-- If every `E ∈ ℬ` is a key of `h`, then `h ≤ Φ_ℬ`. -/
theorem fnLe_keyHornCNF_of_keys {n : Nat} {B : Family n} {h : BoolFn n}
    (hkeys : ∀ E : Mask n, B E = true → IsKey h E) :
    fnLe h (evalPureHornCNF (keyHornCNF B)) := by
  intro x hx
  rw [evalPureHornCNF_keyHornCNF_iff]
  intro E hE hEx
  funext v
  exact hkeys E hE v x hx hEx

/-- For a nonempty hypergraph `ℬ`, `K` is a key of `Φ_ℬ` iff `K` contains some `E ∈ ℬ`. -/
theorem isKey_keyHornCNF_iff {n : Nat} {B : Family n} (hBne : FamNonempty B) (K : Mask n) :
    IsKey (evalPureHornCNF (keyHornCNF B)) K ↔ ∃ E : Mask n, B E = true ∧ maskSub E K := by
  constructor
  · intro hK
    apply Decidable.byContradiction
    intro hno
    have hsat : evalPureHornCNF (keyHornCNF B) K = true := by
      rw [evalPureHornCNF_keyHornCNF_iff]
      intro E hE hEK
      exact absurd ⟨E, hE, hEK⟩ hno
    have hfull : K = maskFull := by
      funext v; exact hK v K hsat (maskSub_refl K)
    rcases hBne with ⟨E₀, hE₀⟩
    exact hno ⟨E₀, hE₀, hfull ▸ maskSub_full E₀⟩
  · rintro ⟨E, hE, hEK⟩ v x hx hKx
    rw [evalPureHornCNF_keyHornCNF_iff] at hx
    rw [hx E hE (maskSub_trans hEK hKx)]
    rfl

/-- **Key-Horn Minimal Key Identity (with `ℬ ≠ ∅` guard):**
For every nonempty Sperner hypergraph `ℬ`, `K(Φ_ℬ) = ℬ`. -/
theorem minKeys_keyHornCNF {n : Nat} {B : Family n} (hB : IsSperner B) (hBne : FamNonempty B) :
    minKeys (evalPureHornCNF (keyHornCNF B)) = B := by
  funext K
  apply Bool.eq_iff_iff.mpr
  rw [mem_minKeys_iff]
  constructor
  · rintro ⟨hK, hmin⟩
    rcases (isKey_keyHornCNF_iff hBne K).mp hK with ⟨E, hE, hEK⟩
    have hEkey : IsKey (evalPureHornCNF (keyHornCNF B)) E :=
      (isKey_keyHornCNF_iff hBne E).mpr ⟨E, hE, maskSub_refl E⟩
    exact (hmin E hEkey hEK) ▸ hE
  · intro hBK
    refine ⟨(isKey_keyHornCNF_iff hBne K).mpr ⟨K, hBK, maskSub_refl K⟩, ?_⟩
    intro K' hK' hsub
    rcases (isKey_keyHornCNF_iff hBne K').mp hK' with ⟨E, hE, hEK'⟩
    have hEK : E = K := hB E K hE hBK (maskSub_trans hEK' hsub)
    exact maskSub_antisymm hsub (hEK ▸ hEK')

/-- **Empty-Family Guard Refutation (`ℬ = ∅`):**
When `ℬ = ∅`, `Φ_∅` is vacuously true, so `K(Φ_∅) = {V} ≠ ∅`, proving that the `ℬ ≠ ∅`
precondition on `K(Φ_ℬ) = ℬ` is necessary. -/
theorem minKeys_keyHornCNF_empty_refutation (n : Nat) :
    minKeys (evalPureHornCNF (keyHornCNF (fun _ : Mask n => false))) maskFull = true ∧
      minKeys (evalPureHornCNF (keyHornCNF (fun _ : Mask n => false))) ≠
        (fun _ : Mask n => false) := by
  have htrue : ∀ x : Mask n, evalPureHornCNF (keyHornCNF (fun _ : Mask n => false)) x = true := by
    intro x
    rw [evalPureHornCNF_keyHornCNF_iff]
    intro E hE; cases hE
  have hmin : minKeys (evalPureHornCNF (keyHornCNF (fun _ : Mask n => false))) maskFull = true := by
    rw [mem_minKeys_iff]
    refine ⟨isKey_maskFull _, ?_⟩
    intro K' hK' _
    funext v
    exact hK' v K' (htrue K') (maskSub_refl K')
  refine ⟨hmin, ?_⟩
  intro heq
  have := congrFun heq maskFull
  rw [hmin] at this; cases this

end PNP.Berczi22UniqueKeyHornCore
