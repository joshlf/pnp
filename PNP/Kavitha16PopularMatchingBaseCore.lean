/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore

/-!
# Popular Half-Integral Matchings: LP Polytope, Integer Residual Dual, & `Figure 1`

This module formalizes the foundational matching, popularity, and dual-witness theory of
Telikepalli Kavitha (*"Popular Half-Integral Matchings"*, ICALP 2016, LIPIcs 55:22) in pure
Lean 4 without Mathlib (`0`-Mathlib):

1. **Marriage Instances & Strict Preferences (`Section 1`):** `MarriageInstance`, strict
   rank ordering `listRank`, bilateral votes `voteA`/`voteB`, `Matching`, and net election
   margin `matchingDelta` (`Δ(M, M')`).
2. **Fractional Matchings, `Q_full(G)`, & Popularity Polytope `P` (`Section 2`):**
   `FracMatching`, `FullHalfIntMatching`, `valueP`, `IsPopWitness`, algebraic weak duality
   (`popWitness_implies_popular`), and exact integer edge values `intValueP`.
3. **Zero-Black-Box `Int` Bellman–Ford Residual Digraph (`Section 3`):**
   The residual digraph `D(M_1, value_p)` (`bfArcCost`), cycle-cost nonnegativity from
   popularity (`simpleCycle_cost_nonneg`), cycle-stripping shortest-path convergence,
   **Claim 4** (`claim4_tight_on_support`), and **Lemma 3** (`lemma3_witness_ternary`
   producing `α* ∈ {-1, 0, 1}`).
4. **No-Even-Path Lemma & `Figure 1` Separation (`Section 4`):**
   Proof that no popular half-integral matching contains an even-length alternating path
   (`no_even_halfInt_path`), and the explicit `5 × 5` **Figure 1** witness (`fig1P ∈ P`
   outside the convex hull of popular integral matchings).
-/

set_option autoImplicit false

namespace PNP.Kavitha16

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

/-! ## Section 1: `Int` / `Rat` Summation Helpers, Strict Preferences, & `MarriageInstance` -/

/-- Sum of an `Int`-valued function over a list. -/
def intListSum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + intListSum l f

/-- `intListSum` on the empty list is `0`. -/
@[simp] theorem intListSum_nil {α : Type} (f : α → Int) : intListSum [] f = 0 := rfl

/-- `intListSum` on a cons cell splits off the head value. -/
@[simp] theorem intListSum_cons {α : Type} (a : α) (l : List α) (f : α → Int) :
    intListSum (a :: l) f = f a + intListSum l f := rfl

/-- `intListSum` distributes over list append. -/
theorem intListSum_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    intListSum (l₁ ++ l₂) f = intListSum l₁ f + intListSum l₂ f := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => simp [ih, Int.add_assoc]

/-- Pointwise agreement on list elements implies equal `intListSum`. -/
theorem intListSum_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : intListSum l f = intListSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [intListSum_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- `intListSum` is additive in the summand function. -/
theorem intListSum_add {α : Type} (l : List α) (f g : α → Int) :
    intListSum l (fun x => f x + g x) = intListSum l f + intListSum l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [intListSum_cons, ih, Int.add_assoc]
      congr 1
      rw [← Int.add_assoc, Int.add_comm (g a) (intListSum l f), Int.add_assoc]

/-- `intListSum` negates when the summand is negated. -/
theorem intListSum_neg {α : Type} (l : List α) (f : α → Int) :
    intListSum l (fun x => -f x) = -intListSum l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [intListSum_cons, ih, Int.neg_add]

/-- `intListSum` of the constant zero function is `0`. -/
theorem intListSum_zero {α : Type} (l : List α) : intListSum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp [ih]

/-- `intListSum` vanishes when every member maps to `0`. -/
theorem intListSum_eq_zero_of_forall {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, f x = 0) : intListSum l f = 0 := by
  rw [intListSum_congr h, intListSum_zero]

/-- A constant integer factor pulls out on the left of `intListSum`. -/
theorem intListSum_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    c * intListSum l f = intListSum l (fun x => c * f x) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [intListSum_cons, Int.mul_add, ih]

/-- Nonnegativity on every member of `l` implies `0 ≤ intListSum l f`. -/
theorem intListSum_nonneg {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ intListSum l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
      simp only [intListSum_cons]
      have ha := h a List.mem_cons_self
      have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      exact Int.add_nonneg ha hl

/-- Pointwise `≤` on list members implies `intListSum l f ≤ intListSum l g`. -/
theorem intListSum_le_intListSum {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : intListSum l f ≤ intListSum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
      simp only [intListSum_cons]
      exact Int.add_le_add (h a List.mem_cons_self)
        (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Order of nested `intListSum`s commutes. -/
theorem intListSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    intListSum l₁ (fun a => intListSum l₂ (fun b => f a b)) =
      intListSum l₂ (fun b => intListSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [intListSum_zero]
  | cons a l₁ ih => simp only [intListSum_cons, ih, ← intListSum_add]

/-- On a `Nodup` list `l`, if `f` vanishes away from `a ∈ l`, then `intListSum l f = f a`. -/
theorem intListSum_eq_single {α : Type} {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l)
    {f : α → Int} (hf : ∀ b ∈ l, b ≠ a → f b = 0) : intListSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      rw [intListSum_cons]
      by_cases hxa : x = a
      · subst hxa
        have hzero : intListSum l f = 0 := intListSum_eq_zero_of_forall fun b hb =>
          hf b (List.mem_cons_of_mem x hb) (fun hbx => hnd.1 (hbx ▸ hb))
        rw [hzero, Int.add_zero]
      · have hal : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hfx : f x = 0 := hf x List.mem_cons_self hxa
        rw [hfx, Int.zero_add]
        exact ih hnd.2 hal (fun b hb hba => hf b (List.mem_cons_of_mem x hb) hba)

/-- Split an `intListSum` over a `Nodup` list at `a ∈ l`. -/
theorem intListSum_split_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (f : α → Int) {a : α} (ha : a ∈ l) :
    intListSum l f = f a + intListSum l (fun x => if x = a then 0 else f x) := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      simp only [intListSum_cons]
      by_cases hxa : x = a
      · subst hxa
        have htail : intListSum l (fun y => if y = x then 0 else f y) = intListSum l f :=
          intListSum_congr fun y hy => by have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy); simp [hyx]
        simp only [↓reduceIte, Int.zero_add, htail]
      · have hal : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        simp only [hxa, ↓reduceIte, ih hnd.2 hal]
        rw [← Int.add_assoc, Int.add_comm (f x) (f a), Int.add_assoc]

/-- Casting an `intListSum` to `Rat` equals `ratListSum` of cast summands. -/
theorem ratListSum_intCast {α : Type} (l : List α) (f : α → Int) :
    ((intListSum l f : Int) : Rat) = ratListSum l (fun x => ((f x : Int) : Rat)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [intListSum_cons, ratListSum_cons, Rat.intCast_add, ih]

/-- Casting an integer `k` to `Rat` preserves nonnegativity (`0 ≤ (k : Rat) ↔ 0 ≤ k`). -/
theorem rat_intCast_nonneg_iff (k : Int) : (0 : Rat) ≤ (k : Rat) ↔ 0 ≤ k := by
  cases k with
  | ofNat n =>
      change (0 : Rat) ≤ ((n : Nat) : Rat) ↔ 0 ≤ (n : Int)
      exact ⟨fun _ => Int.natCast_nonneg n, fun _ => Rat.natCast_nonneg⟩
  | negSucc n =>
      have hneg : ((Int.negSucc n : Int) : Rat) = -(((n + 1 : Nat) : Rat)) := by
        rw [Int.negSucc_eq, Rat.intCast_neg]; rfl
      have hpos : (0 : Rat) < ((n + 1 : Nat) : Rat) := by
        have h1 : (1 : Nat) ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have h2 : ((1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr h1
        exact Rat.lt_of_le_of_ne (Rat.le_trans (by decide) h2) (fun h => by
          have hz : ((n + 1 : Nat) : Rat) = 0 := h.symm
          rw [hz] at h2; exact absurd h2 (by decide))
      constructor
      · intro h0
        rw [hneg] at h0
        have hle := Rat.neg_le_neg h0
        rw [Rat.neg_neg, Rat.neg_zero] at hle
        exact absurd hle (Rat.not_le.mpr hpos)
      · intro hk
        exact absurd hk (Int.not_le.mpr (Int.negSucc_lt_zero n))

/-- Casting integers to `Rat` preserves order (`(a : Rat) ≤ (b : Rat) ↔ a ≤ b`). -/
theorem rat_intCast_le_iff (a b : Int) : (a : Rat) ≤ (b : Rat) ↔ a ≤ b := by
  rw [Rat.le_iff_sub_nonneg, ← Rat.intCast_sub, rat_intCast_nonneg_iff, Int.sub_nonneg]

/-- Zero-based position of `x` in list `l` (smaller index means strictly higher rank). -/
def listRank {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else listRank x ys + 1

/-- Any member of `l` has `listRank` strictly less than `l.length`. -/
theorem listRank_lt_length {α : Type} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    listRank x l < l.length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
      unfold listRank
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte, List.length_cons]
        have hxs : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
        exact Nat.succ_lt_succ (ih hxs)

/-- On a `Nodup` list, equal `listRank` for two members implies they are equal. -/
theorem eq_of_listRank_eq {α : Type} [DecidableEq α] {x y : α} {l : List α}
    (hx : x ∈ l) (hy : y ∈ l) (h : listRank x l = listRank y l) : x = y := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
      unfold listRank at h
      by_cases hxz : x = z <;> by_cases hyz : y = z
      · exact hxz.trans hyz.symm
      · simp only [hxz, hyz, ↓reduceIte] at h
        exact absurd h (Nat.zero_ne_add_one _)
      · simp only [hxz, hyz, ↓reduceIte] at h
        exact absurd h (Nat.add_one_ne_zero _)
      · simp only [hxz, hyz, ↓reduceIte] at h
        have hxs : x ∈ zs := (List.mem_cons.mp hx).resolve_left hxz
        have hys : y ∈ zs := (List.mem_cons.mp hy).resolve_left hyz
        exact ih hxs hys (Nat.succ_inj.mp h)

/-- An instance `G = (A ∪ B, E)` of the stable marriage problem with strict, possibly
incomplete preference lists over finite enumerations `allA` and `allB`. -/
structure MarriageInstance (α β : Type) [DecidableEq α] [DecidableEq β] where
  -- Complete duplicate-free list of left-side vertices (men).
  allA : List α
  -- Duplicate-free invariant on `allA`.
  nodupA : allA.Nodup
  -- Exhaustiveness of `allA`.
  memA : ∀ a : α, a ∈ allA
  -- Complete duplicate-free list of right-side vertices (women).
  allB : List β
  -- Duplicate-free invariant on `allB`.
  nodupB : allB.Nodup
  -- Exhaustiveness of `allB`.
  memB : ∀ b : β, b ∈ allB
  -- Strict preference list of each man `a` (most preferred neighbor first).
  prefA : α → List β
  -- Each man's preference list has no duplicates.
  prefA_nodup : ∀ a, (prefA a).Nodup
  -- Strict preference list of each woman `b` (most preferred neighbor first).
  prefB : β → List α
  -- Each woman's preference list has no duplicates.
  prefB_nodup : ∀ b, (prefB b).Nodup
  -- Undirected edge symmetry between `prefA` and `prefB`.
  edge_symm : ∀ a b, b ∈ prefA a ↔ a ∈ prefB b

namespace MarriageInstance

variable {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)

/-- Boolean adjacency predicate for `(a, b) ∈ E(G)`. -/
def hasEdge (a : α) (b : β) : Bool := decide (b ∈ G.prefA a)

/-- Characterization of `hasEdge a b = true`. -/
theorem hasEdge_iff (a : α) (b : β) : G.hasEdge a b = true ↔ b ∈ G.prefA a :=
  decide_eq_true_iff

/-- Symmetric adjacency characterization via `prefB`. -/
theorem hasEdge_iff_B (a : α) (b : β) : G.hasEdge a b = true ↔ a ∈ G.prefB b :=
  (G.hasEdge_iff a b).trans (G.edge_symm a b)

/-- Reverse the bipartition `A ↔ B` of a `MarriageInstance`. -/
def op : MarriageInstance β α where
  allA := G.allB
  nodupA := G.nodupB
  memA := G.memB
  allB := G.allA
  nodupB := G.nodupA
  memB := G.memA
  prefA := G.prefB
  prefA_nodup := G.prefB_nodup
  prefB := G.prefA
  prefB_nodup := G.prefA_nodup
  edge_symm := fun b a => (G.edge_symm a b).symm

/-- Preference vote `vote_a(y₁, y₂) ∈ {-1, 0, 1}` of man `a` over extended partners
`Option β` (`none` denotes the last-resort neighbor `l(a)`). -/
def voteA (a : α) (y₁ y₂ : Option β) : Int :=
  match y₁, y₂ with
  | none, none => 0
  | none, some _ => -1
  | some _, none => 1
  | some b₁, some b₂ =>
      let r₁ := listRank b₁ (G.prefA a)
      let r₂ := listRank b₂ (G.prefA a)
      if r₁ < r₂ then 1 else if r₂ < r₁ then -1 else 0

/-- Preference vote `vote_b(x₁, x₂) ∈ {-1, 0, 1}` of woman `b` over extended partners
`Option α` (`none` denotes the last-resort neighbor `l(b)`). -/
def voteB (b : β) (x₁ x₂ : Option α) : Int :=
  match x₁, x₂ with
  | none, none => 0
  | none, some _ => -1
  | some _, none => 1
  | some a₁, some a₂ =>
      let r₁ := listRank a₁ (G.prefB b)
      let r₂ := listRank a₂ (G.prefB b)
      if r₁ < r₂ then 1 else if r₂ < r₁ then -1 else 0

/-- Self-vote of a man is `0`. -/
@[simp] theorem voteA_self (a : α) (y : Option β) : G.voteA a y y = 0 := by
  cases y with
  | none => rfl
  | some b => simp [voteA]

/-- Self-vote of a woman is `0`. -/
@[simp] theorem voteB_self (b : β) (x : Option α) : G.voteB b x x = 0 := by
  cases x with
  | none => rfl
  | some a => simp [voteB]

/-- Antisymmetry of `voteA`. -/
theorem voteA_antisymm (a : α) (y₁ y₂ : Option β) :
    G.voteA a y₁ y₂ = -G.voteA a y₂ y₁ := by
  cases y₁ with
  | none =>
      cases y₂ with
      | none => rfl
      | some b₂ => rfl
  | some b₁ =>
      cases y₂ with
      | none => rfl
      | some b₂ =>
          simp only [voteA]
          by_cases h1 : listRank b₁ (G.prefA a) < listRank b₂ (G.prefA a)
          · have h2 : ¬ listRank b₂ (G.prefA a) < listRank b₁ (G.prefA a) := Nat.lt_asymm h1
            simp [h1, h2]
          · by_cases h2 : listRank b₂ (G.prefA a) < listRank b₁ (G.prefA a)
            · simp [h1, h2]
            · simp [h1, h2]

/-- Antisymmetry of `voteB`. -/
theorem voteB_antisymm (b : β) (x₁ x₂ : Option α) :
    G.voteB b x₁ x₂ = -G.voteB b x₂ x₁ :=
  G.op.voteA_antisymm b x₁ x₂

/-- Distinct neighbors in `prefA a` have nonzero (`±1`) vote. -/
theorem voteA_ne_zero_of_ne (a : α) {b₁ b₂ : β} (hb₁ : b₁ ∈ G.prefA a)
    (hb₂ : b₂ ∈ G.prefA a) (hne : b₁ ≠ b₂) :
    G.voteA a (some b₁) (some b₂) = 1 ∨ G.voteA a (some b₁) (some b₂) = -1 := by
  have hneq : listRank b₁ (G.prefA a) ≠ listRank b₂ (G.prefA a) :=
    fun heq => hne (eq_of_listRank_eq hb₁ hb₂ heq)
  simp only [voteA]
  rcases Nat.lt_trichotomy (listRank b₁ (G.prefA a)) (listRank b₂ (G.prefA a)) with hlt | heq | hgt
  · left; simp [hlt]
  · exact absurd heq hneq
  · right; have hn : ¬ listRank b₁ (G.prefA a) < listRank b₂ (G.prefA a) := Nat.lt_asymm hgt
    simp [hn, hgt]

/-- Distinct neighbors in `prefB b` have nonzero (`±1`) vote. -/
theorem voteB_ne_zero_of_ne (b : β) {a₁ a₂ : α} (ha₁ : a₁ ∈ G.prefB b)
    (ha₂ : a₂ ∈ G.prefB b) (hne : a₁ ≠ a₂) :
    G.voteB b (some a₁) (some a₂) = 1 ∨ G.voteB b (some a₁) (some a₂) = -1 :=
  G.op.voteA_ne_zero_of_ne b ha₁ ha₂ hne

/-- `voteA` always lies in `[-1, 1]`. -/
theorem voteA_bounds (a : α) (y₁ y₂ : Option β) :
    -1 ≤ G.voteA a y₁ y₂ ∧ G.voteA a y₁ y₂ ≤ 1 := by
  cases y₁ with
  | none => cases y₂ <;> (simp only [voteA]; exact ⟨by decide, by decide⟩)
  | some b₁ =>
      cases y₂ with
      | none => simp only [voteA]; exact ⟨by decide, by decide⟩
      | some b₂ =>
          simp only [voteA]
          by_cases h1 : listRank b₁ (G.prefA a) < listRank b₂ (G.prefA a)
          · simp [h1]
          · by_cases h2 : listRank b₂ (G.prefA a) < listRank b₁ (G.prefA a)
            · simp [h1, h2]
            · simp [h1, h2]

/-- `voteB` always lies in `[-1, 1]`. -/
theorem voteB_bounds (b : β) (x₁ x₂ : Option α) :
    -1 ≤ G.voteB b x₁ x₂ ∧ G.voteB b x₁ x₂ ≤ 1 :=
  G.op.voteA_bounds b x₁ x₂

/-- `voteA` equals `1` on two valid neighbors iff `listRank b₁ < listRank b₂`. -/
theorem voteA_some_eq_one_iff (a : α) (b₁ b₂ : β) :
    G.voteA a (some b₁) (some b₂) = 1 ↔ listRank b₁ (G.prefA a) < listRank b₂ (G.prefA a) := by
  simp only [voteA]
  by_cases h1 : listRank b₁ (G.prefA a) < listRank b₂ (G.prefA a)
  · simp [h1]
  · by_cases h2 : listRank b₂ (G.prefA a) < listRank b₁ (G.prefA a) <;> simp [h1, h2]

/-- `voteB` equals `1` on two valid neighbors iff `listRank a₁ < listRank a₂`. -/
theorem voteB_some_eq_one_iff (b : β) (a₁ a₂ : α) :
    G.voteB b (some a₁) (some a₂) = 1 ↔ listRank a₁ (G.prefB b) < listRank a₂ (G.prefB b) :=
  G.op.voteA_some_eq_one_iff b a₁ a₂

end MarriageInstance

/-- An integral matching `M` in `G = (A ∪ B, E)`. -/
structure Matching {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) where
  -- Partner of man `a` (`none` if unmatched).
  partnerA : α → Option β
  -- Partner of woman `b` (`none` if unmatched).
  partnerB : β → Option α
  -- Every matched pair is an edge of `G`.
  adj : ∀ a b, partnerA a = some b → G.hasEdge a b = true
  -- Symmetry between `partnerA` and `partnerB`.
  symm : ∀ a b, partnerA a = some b ↔ partnerB b = some a

namespace Matching

variable {α β : Type} [DecidableEq α] [DecidableEq β] {G : MarriageInstance α β}

/-- Reverse a matching from `G` to `G.op`. -/
def op (M : Matching G) : Matching G.op where
  partnerA := M.partnerB
  partnerB := M.partnerA
  adj := fun b a h => (G.op.hasEdge_iff b a).mpr ((G.hasEdge_iff_B a b).mp (M.adj a b ((M.symm a b).mpr h)))
  symm := fun b a => (M.symm a b).symm

/-- Every `partnerB b = some a` also satisfies `G.hasEdge a b = true`. -/
theorem adjB (M : Matching G) {a : α} {b : β} (h : M.partnerB b = some a) :
    G.hasEdge a b = true :=
  M.adj a b ((M.symm a b).mpr h)

/-- Two matchings are equal iff their `partnerA` maps are equal. -/
theorem ext_partnerA {M₁ M₂ : Matching G} (h : ∀ a, M₁.partnerA a = M₂.partnerA a) :
    M₁ = M₂ := by
  cases M₁ with | mk pA1 pB1 a1 s1 =>
  cases M₂ with | mk pA2 pB2 a2 s2 =>
  dsimp only at h
  have hpA : pA1 = pA2 := funext h
  have hpB : pB1 = pB2 := funext fun b => by
    cases hb1 : pB1 b <;> cases hb2 : pB2 b
    · rfl
    · rename_i a; have ha := (s2 a b).mpr hb2; rw [← h a] at ha
      have hb := (s1 a b).mp ha; rw [hb1] at hb; cases hb
    · rename_i a; have ha := (s1 a b).mpr hb1; rw [h a] at ha
      have hb := (s2 a b).mp ha; rw [hb2] at hb; cases hb
    · rename_i a₁' a₂'; have ha1 := (s1 a₁' b).mpr hb1; have ha2 := (s2 a₂' b).mpr hb2
      rw [h a₁'] at ha1; have hb1' := (s2 a₁' b).mp ha1; rw [hb2] at hb1'; cases hb1'; rfl
  subst hpA; subst hpB; rfl

end Matching

/-- Net election margin `Δ(M₁, M₂) = φ(M₁, M₂) - φ(M₂, M₁)` between two matchings. -/
def matchingDelta {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ : Matching G) : Int :=
  intListSum G.allA (fun a => G.voteA a (M₁.partnerA a) (M₂.partnerA a)) +
    intListSum G.allB (fun b => G.voteB b (M₁.partnerB b) (M₂.partnerB b))

/-- `matchingDelta` is antisymmetric: `Δ(M₁, M₂) = -Δ(M₂, M₁)`. -/
theorem matchingDelta_antisymm {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) :
    matchingDelta G M₁ M₂ = -matchingDelta G M₂ M₁ := by
  unfold matchingDelta
  have hA : intListSum G.allA (fun a => G.voteA a (M₁.partnerA a) (M₂.partnerA a)) =
      -intListSum G.allA (fun a => G.voteA a (M₂.partnerA a) (M₁.partnerA a)) := by
    rw [← intListSum_neg]; exact intListSum_congr fun a _ => G.voteA_antisymm a _ _
  have hB : intListSum G.allB (fun b => G.voteB b (M₁.partnerB b) (M₂.partnerB b)) =
      -intListSum G.allB (fun b => G.voteB b (M₂.partnerB b) (M₁.partnerB b)) := by
    rw [← intListSum_neg]; exact intListSum_congr fun b _ => G.voteB_antisymm b _ _
  rw [hA, hB, Int.neg_add]

/-- A matching `M` is popular iff `Δ(M, M') ≥ 0` for every matching `M'` of `G`. -/
def IsPopularMatching {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M : Matching G) : Prop :=
  ∀ M' : Matching G, 0 ≤ matchingDelta G M M'

/-! ## Section 2: Fractional Matchings, `Q_full(G)`, Popularity Polytope `P`, & `value_p` -/

/-- A fractional matching `x` in `G = (A ∪ B, E)`, extended implicitly to last-resort
edges `(u, l(u))` with weight `1 - ∑ x_e`. -/
structure FracMatching {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) where
  -- Fractional weight on each pair `(a, b)`.
  x : α → β → Rat
  -- Nonnegativity of all edge weights.
  nonneg : ∀ a b, 0 ≤ x a b
  -- Support is contained in `E(G)`.
  support : ∀ a b, G.hasEdge a b = false → x a b = 0
  -- Degree constraint at each man `a ∈ A`.
  degA_le : ∀ a, ratListSum G.allB (fun b => x a b) ≤ 1
  -- Degree constraint at each woman `b ∈ B`.
  degB_le : ∀ b, ratListSum G.allA (fun a => x a b) ≤ 1

namespace FracMatching

variable {α β : Type} [DecidableEq α] [DecidableEq β] {G : MarriageInstance α β}

/-- Residual last-resort weight `x_{(a, l(a))} = 1 - ∑_{b ∈ B} x_{(a, b)}` at man `a`. -/
def lastA (p : FracMatching G) (a : α) : Rat :=
  1 - ratListSum G.allB (fun b => p.x a b)

/-- Residual last-resort weight `x_{(b, l(b))} = 1 - ∑_{a ∈ A} x_{(a, b)}` at woman `b`. -/
def lastB (p : FracMatching G) (b : β) : Rat :=
  1 - ratListSum G.allA (fun a => p.x a b)

/-- Nonnegativity of `lastA`. -/
theorem lastA_nonneg (p : FracMatching G) (a : α) : 0 ≤ p.lastA a :=
  (Rat.le_iff_sub_nonneg _ _).mp (p.degA_le a)

/-- Nonnegativity of `lastB`. -/
theorem lastB_nonneg (p : FracMatching G) (b : β) : 0 ≤ p.lastB b :=
  (Rat.le_iff_sub_nonneg _ _).mp (p.degB_le b)

/-- Total extended weight incident on man `a` equals `1`. -/
theorem sumA_ext (p : FracMatching G) (a : α) :
    ratListSum G.allB (fun b => p.x a b) + p.lastA a = 1 := by
  unfold lastA; rw [Rat.add_comm, Rat.sub_add_cancel]

/-- Total extended weight incident on woman `b` equals `1`. -/
theorem sumB_ext (p : FracMatching G) (b : β) :
    ratListSum G.allA (fun a => p.x a b) + p.lastB b = 1 := by
  unfold lastB; rw [Rat.add_comm, Rat.sub_add_cancel]

/-- Two fractional matchings with equal edge weights are equal. -/
theorem ext {p q : FracMatching G} (h : ∀ a b, p.x a b = q.x a b) : p = q := by
  cases p with | mk x1 nn1 s1 dA1 dB1 =>
  cases q with | mk x2 nn2 s2 dA2 dB2 =>
  have hx : x1 = x2 := funext fun a => funext fun b => h a b
  subst hx; rfl

/-- Incidence vector `I(M)` as a `FracMatching G`. -/
def ofMatching (M : Matching G) : FracMatching G where
  x := fun a b => if M.partnerA a = some b then 1 else 0
  nonneg := fun a b => by
    by_cases h : M.partnerA a = some b
    · simp only [h, ↓reduceIte]; exact Rat.natCast_nonneg
    · simp only [h, ↓reduceIte]; exact Rat.natCast_nonneg
  support := fun a b hno => by
    by_cases h : M.partnerA a = some b
    · have hadj := M.adj a b h; rw [hno] at hadj; cases hadj
    · simp [h]
  degA_le := fun a => by
    cases ha : M.partnerA a with
    | none =>
        rw [ratListSum_eq_zero_of_forall (fun b _ => by simp)]
        exact Rat.natCast_nonneg
    | some b₀ =>
        rw [ratListSum_eq_single G.nodupB (G.memB b₀)]
        · simp
        · intro b _ hne; simp [Ne.symm hne]
  degB_le := fun b => by
    cases hb : M.partnerB b with
    | none =>
        rw [ratListSum_eq_zero_of_forall (fun a _ => by
          by_cases h : M.partnerA a = some b
          · have hs := (M.symm a b).mp h; rw [hb] at hs; cases hs
          · simp [h])]
        exact Rat.natCast_nonneg
    | some a₀ =>
        rw [ratListSum_eq_single G.nodupA (G.memA a₀)]
        · have ha₀ := (M.symm a₀ b).mpr hb; simp [ha₀]
        · intro a _ hne
          by_cases h : M.partnerA a = some b
          · have hs := (M.symm a b).mp h; rw [hb] at hs; cases hs; exact absurd rfl hne
          · simp [h]

private theorem rat_zero_lt_two : (0 : Rat) < 2 :=
  (Rat.lt_iff 0 2).mpr (by simp [Rat.num_ofNat, Rat.den_ofNat])

private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 :=
  fun h => by have hn := congrArg Rat.num h; simp [Rat.num_ofNat] at hn

private theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by
  rw [← Rat.intCast_one, ← Rat.intCast_add]; rfl

private theorem rat_one_sub_zero : (1 : Rat) - 0 = 1 := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 := (Rat.add_le_add_right (c := b)).mpr ha
  rw [Rat.zero_add] at h1
  exact Rat.le_trans hb h1

private theorem rat_half_pos : (0 : Rat) < (2 : Rat)⁻¹ :=
  Rat.inv_pos.mpr rat_zero_lt_two

private theorem rat_half_nonneg : (0 : Rat) ≤ (2 : Rat)⁻¹ :=
  Rat.le_of_lt rat_half_pos

private theorem rat_two_mul_half : (2 : Rat) * (2 : Rat)⁻¹ = 1 :=
  Rat.mul_inv_cancel 2 rat_two_ne_zero

private theorem rat_half_add_half : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
  rw [← Rat.one_mul (2⁻¹ : Rat), ← Rat.add_mul, rat_one_add_one, rat_two_mul_half]

private theorem rat_sub_nonpos_of_le {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := (Rat.le_iff_sub_nonneg a b).mp h
  have h2 := Rat.neg_le_neg h1
  rw [Rat.neg_zero, Rat.neg_sub] at h2
  exact h2

private theorem rat_le_of_sub_nonpos {a b : Rat} (h : a - b ≤ 0) : a ≤ b := by
  have h1 := Rat.neg_le_neg h
  rw [Rat.neg_zero, Rat.neg_sub] at h1
  exact (Rat.le_iff_sub_nonneg a b).mpr h1

/-- Reverse a fractional matching from `G` to `G.op`. -/
def op (p : FracMatching G) : FracMatching G.op where
  x := fun b a => p.x a b
  nonneg := fun b a => p.nonneg a b
  support := fun b a hno => p.support a b (by
    by_cases h : G.hasEdge a b = true
    · have h2 := (G.op.hasEdge_iff b a).mpr ((G.hasEdge_iff_B a b).mp h)
      rw [hno] at h2; cases h2
    · exact Bool.eq_false_iff.mpr h)
  degA_le := fun b => p.degB_le b
  degB_le := fun a => p.degA_le a

/-- Half-integral combination `(I(M₁) + I(M₂)) / 2` of two matchings. -/
def halfInt (M₁ M₂ : Matching G) : FracMatching G where
  x := fun a b => ((ofMatching M₁).x a b + (ofMatching M₂).x a b) / 2
  nonneg := fun a b => by
    rw [Rat.div_def]
    exact Rat.mul_nonneg
      (rat_add_nonneg ((ofMatching M₁).nonneg a b) ((ofMatching M₂).nonneg a b))
      rat_half_nonneg
  support := fun a b hno => by
    rw [(ofMatching M₁).support a b hno, (ofMatching M₂).support a b hno,
      Rat.add_zero, Rat.div_def, Rat.zero_mul]
  degA_le := fun a => by
    have hsum : ratListSum G.allB (fun b =>
        ((ofMatching M₁).x a b + (ofMatching M₂).x a b) / 2) =
        (ratListSum G.allB (fun b => (ofMatching M₁).x a b) +
          ratListSum G.allB (fun b => (ofMatching M₂).x a b)) / 2 := by
      simp only [Rat.div_def, ← ratListSum_mul_right, ← ratListSum_add]
    rw [hsum, Rat.div_def]
    have hadd := Rat.le_trans
      (Rat.add_le_add_right.mpr ((ofMatching M₁).degA_le a))
      (Rat.add_le_add_left.mpr ((ofMatching M₂).degA_le a))
    have hmul := Rat.mul_le_mul_of_nonneg_right hadd rat_half_nonneg
    rw [rat_one_add_one, rat_two_mul_half] at hmul
    exact hmul
  degB_le := fun b => by
    have hsum : ratListSum G.allA (fun a =>
        ((ofMatching M₁).x a b + (ofMatching M₂).x a b) / 2) =
        (ratListSum G.allA (fun a => (ofMatching M₁).x a b) +
          ratListSum G.allA (fun a => (ofMatching M₂).x a b)) / 2 := by
      simp only [Rat.div_def, ← ratListSum_mul_right, ← ratListSum_add]
    rw [hsum, Rat.div_def]
    have hadd := Rat.le_trans
      (Rat.add_le_add_right.mpr ((ofMatching M₁).degB_le b))
      (Rat.add_le_add_left.mpr ((ofMatching M₂).degB_le b))
    have hmul := Rat.mul_le_mul_of_nonneg_right hadd rat_half_nonneg
    rw [rat_one_add_one, rat_two_mul_half] at hmul
    exact hmul

end FracMatching

/-- Weighted expectation `∑_{b' ∈ B} p(a, b') * f(some b') + p.lastA(a) * f(none)` at man `a`. -/
def manEval {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (p : FracMatching G) (a : α) (f : Option β → Rat) : Rat :=
  ratListSum G.allB (fun b' => p.x a b' * f (some b')) + p.lastA a * f none

/-- Evaluating `manEval` on an integral matching `ofMatching M` yields `f (M.partnerA a)`. -/
theorem manEval_ofMatching {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M : Matching G) (a : α) (f : Option β → Rat) :
    manEval G (FracMatching.ofMatching M) a f = f (M.partnerA a) := by
  unfold manEval
  cases ha : M.partnerA a with
  | none =>
      have hx0 : ratListSum G.allB (fun b' => (FracMatching.ofMatching M).x a b') = 0 :=
        ratListSum_eq_zero_of_forall fun b' _ => by simp [FracMatching.ofMatching, ha]
      have hl : (FracMatching.ofMatching M).lastA a = 1 := by
        unfold FracMatching.lastA; rw [hx0]; exact FracMatching.rat_one_sub_zero
      have hs0 : ratListSum G.allB (fun b' =>
          (FracMatching.ofMatching M).x a b' * f (some b')) = 0 :=
        ratListSum_eq_zero_of_forall fun b' _ => by simp [FracMatching.ofMatching, ha, Rat.zero_mul]
      rw [hs0, hl, Rat.zero_add, Rat.one_mul]
  | some b₀ =>
      have hx1 : ratListSum G.allB (fun b' => (FracMatching.ofMatching M).x a b') = 1 := by
        rw [ratListSum_eq_single G.nodupB (G.memB b₀)]
        · simp [FracMatching.ofMatching, ha]
        · intro b' _ hne; simp [FracMatching.ofMatching, ha, Ne.symm hne]
      have hl : (FracMatching.ofMatching M).lastA a = 0 := by
        unfold FracMatching.lastA; rw [hx1, Rat.sub_self]
      have hs1 : ratListSum G.allB (fun b' =>
          (FracMatching.ofMatching M).x a b' * f (some b')) = f (some b₀) := by
        rw [ratListSum_eq_single G.nodupB (G.memB b₀)]
        · simp [FracMatching.ofMatching, ha, Rat.one_mul]
        · intro b' _ hne; simp [FracMatching.ofMatching, ha, Ne.symm hne, Rat.zero_mul]
      rw [hs1, hl, Rat.zero_mul, Rat.add_zero]

private theorem rat_sub_half (s₁ s₂ : Rat) :
    1 - (s₁ + s₂) * 2⁻¹ = ((1 - s₁) + (1 - s₂)) * 2⁻¹ := by
  have h1 : ((1 - s₁) + (1 - s₂)) * (2 : Rat)⁻¹ =
      (2⁻¹ + 2⁻¹) + (-(s₁ * 2⁻¹) + -(s₂ * 2⁻¹)) := by
    rw [Rat.add_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.neg_mul, Rat.neg_mul,
      Rat.add_assoc, ← Rat.add_assoc (-(s₁ * 2⁻¹)), Rat.add_comm (-(s₁ * 2⁻¹)) 2⁻¹,
      Rat.add_assoc 2⁻¹ (-(s₁ * 2⁻¹)), ← Rat.add_assoc]
  rw [h1, FracMatching.rat_half_add_half, ← Rat.neg_add, ← Rat.add_mul, ← Rat.sub_eq_add_neg]

/-- `manEval` on `halfInt M₁ M₂` averages `f (M₁.partnerA a)` and `f (M₂.partnerA a)`. -/
theorem manEval_halfInt {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) (a : α) (f : Option β → Rat) :
    manEval G (FracMatching.halfInt M₁ M₂) a f =
      (f (M₁.partnerA a) + f (M₂.partnerA a)) / 2 := by
  have hla : (FracMatching.halfInt M₁ M₂).lastA a =
      ((FracMatching.ofMatching M₁).lastA a + (FracMatching.ofMatching M₂).lastA a) * 2⁻¹ := by
    unfold FracMatching.lastA FracMatching.halfInt
    simp only [Rat.div_def, ← ratListSum_mul_right]; rw [ratListSum_add]; exact rat_sub_half _ _
  have hlin : manEval G (FracMatching.halfInt M₁ M₂) a f =
      (manEval G (FracMatching.ofMatching M₁) a f +
        manEval G (FracMatching.ofMatching M₂) a f) / 2 := by
    unfold manEval
    rw [hla, Rat.div_def]
    simp only [FracMatching.halfInt, Rat.div_def]
    have hterm : ∀ b' : β,
        ((FracMatching.ofMatching M₁).x a b' + (FracMatching.ofMatching M₂).x a b') * 2⁻¹ * f (some b') =
        ((FracMatching.ofMatching M₁).x a b' * f (some b') +
          (FracMatching.ofMatching M₂).x a b' * f (some b')) * 2⁻¹ := fun b' => by
      rw [Rat.add_mul, Rat.add_mul, Rat.add_mul]
      congr 1 <;> rw [Rat.mul_assoc, Rat.mul_comm (2⁻¹ : Rat) (f (some b')), ← Rat.mul_assoc]
    rw [ratListSum_congr (fun b' _ => hterm b'), ← ratListSum_mul_right, ratListSum_add,
      Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul]
    rw [Rat.mul_assoc _ (2⁻¹ : Rat) (f none), Rat.mul_comm (2⁻¹ : Rat) (f none), ← Rat.mul_assoc,
      Rat.mul_assoc _ (2⁻¹ : Rat) (f none), Rat.mul_comm (2⁻¹ : Rat) (f none), ← Rat.mul_assoc]
    rw [Rat.add_assoc, ← Rat.add_assoc (ratListSum G.allB (fun b' =>
      (FracMatching.ofMatching M₂).x a b' * f (some b')) * 2⁻¹),
      Rat.add_comm (ratListSum G.allB (fun b' =>
        (FracMatching.ofMatching M₂).x a b' * f (some b')) * 2⁻¹),
      Rat.add_assoc, ← Rat.add_assoc]
  rw [hlin, manEval_ofMatching, manEval_ofMatching]

/-- Man-side election margin sum `∑_{a ∈ A} ∑_{b' ∈ Ẽ(a)} p(a, b') * vote_a(b', M(a))`. -/
def manFracDelta {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (p : FracMatching G) (M : Matching G) : Rat :=
  ratListSum G.allA (fun a =>
    manEval G p a (fun y => ((G.voteA a y (M.partnerA a) : Int) : Rat)))

/-- Popularity margin `Δ(x, M)` of fractional matching `x` against integral matching `M`. -/
def fracDelta {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (p : FracMatching G) (M : Matching G) : Rat :=
  manFracDelta G p M + manFracDelta G.op p.op M.op

/-- A fractional matching `x` is popular iff `0 ≤ Δ(x, M)` for every integral matching `M`. -/
def IsPopularFrac {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (p : FracMatching G) : Prop :=
  ∀ M : Matching G, 0 ≤ fracDelta G p M

private theorem fracMatching_ofMatching_op {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M : Matching G) :
    (FracMatching.ofMatching M).op = FracMatching.ofMatching M.op :=
  FracMatching.ext fun b a => by
    simp only [FracMatching.op, FracMatching.ofMatching, Matching.op]
    have h := M.symm a b
    by_cases p1 : M.partnerA a = some b
    · simp [p1, h.mp p1]
    · have np1 : ¬ M.partnerB b = some a := fun hp => p1 (h.mpr hp)
      simp [p1, np1]

private theorem fracMatching_halfInt_op {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M₁ M₂ : Matching G) :
    (FracMatching.halfInt M₁ M₂).op = FracMatching.halfInt M₁.op M₂.op :=
  FracMatching.ext fun b a => by
    have he1 := congrArg (fun q => q.x b a) (fracMatching_ofMatching_op M₁)
    have he2 := congrArg (fun q => q.x b a) (fracMatching_ofMatching_op M₂)
    simp only [FracMatching.op, FracMatching.halfInt] at he1 he2 ⊢
    rw [he1, he2]

/-- On `ofMatching M`, `fracDelta` equals `matchingDelta`. -/
theorem fracDelta_ofMatching {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M M' : Matching G) :
    fracDelta G (FracMatching.ofMatching M) M' = ((matchingDelta G M M' : Int) : Rat) := by
  have hm : ∀ {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
      (H : MarriageInstance γ δ) (A B : Matching H),
      manFracDelta H (FracMatching.ofMatching A) B =
        ((intListSum H.allA (fun a => H.voteA a (A.partnerA a) (B.partnerA a)) : Int) : Rat) := by
    intro γ δ _ _ H A B; unfold manFracDelta; rw [ratListSum_intCast]
    exact ratListSum_congr fun a _ => manEval_ofMatching H A a _
  unfold fracDelta matchingDelta
  rw [fracMatching_ofMatching_op, hm G M M', hm G.op M.op M'.op, Rat.intCast_add]
  rfl

/-- Reverse a `MarriageInstance` preserves `voteA = voteB`. -/
theorem voteA_op_eq_voteB {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : G.op.voteA = G.voteB := by
  funext b x₁ x₂; cases x₁ <;> cases x₂ <;> rfl

/-- On `halfInt M₁ M₂`, `fracDelta` equals `(Δ(M₁, M) + Δ(M₂, M)) / 2`. -/
theorem fracDelta_halfInt {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ M : Matching G) :
    fracDelta G (FracMatching.halfInt M₁ M₂) M =
      (((matchingDelta G M₁ M + matchingDelta G M₂ M : Int) : Rat)) / 2 := by
  have hm : ∀ {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
      (H : MarriageInstance γ δ) (A₁ A₂ B : Matching H),
      manFracDelta H (FracMatching.halfInt A₁ A₂) B =
        (((intListSum H.allA (fun a => H.voteA a (A₁.partnerA a) (B.partnerA a)) +
           intListSum H.allA (fun a => H.voteA a (A₂.partnerA a) (B.partnerA a)) : Int) : Rat)) / 2 := by
    intro γ δ _ _ H A₁ A₂ B; unfold manFracDelta
    rw [ratListSum_congr (fun a _ => manEval_halfInt H A₁ A₂ a _)]
    simp only [Rat.div_def, ← ratListSum_mul_right, ratListSum_add]
    rw [← ratListSum_intCast, ← ratListSum_intCast, ← Rat.intCast_add]
  unfold fracDelta matchingDelta
  rw [fracMatching_halfInt_op, hm G M₁ M₂ M, hm G.op M₁.op M₂.op M.op, Rat.div_def, Rat.div_def,
    ← Rat.add_mul, ← Rat.intCast_add, ← Rat.div_def]
  congr 1; congr 1
  rw [voteA_op_eq_voteB]
  simp only [MarriageInstance.op, Matching.op]
  have had4 : ∀ x₁ x₂ x₃ x₄ : Int, (x₁ + x₂) + (x₃ + x₄) = (x₁ + x₃) + (x₂ + x₄) :=
    fun x₁ x₂ x₃ x₄ => by
      rw [Int.add_assoc, ← Int.add_assoc x₂ x₃ x₄, Int.add_comm x₂ x₃,
        Int.add_assoc x₃ x₂ x₄, ← Int.add_assoc]
  exact had4 _ _ _ _

/-- A full half-integral popular matching `(I(M₁) + I(M₂)) / 2` where every vertex is either
fully matched in both `M₁, M₂` or fully unmatched in both `M₁, M₂`. -/
structure FullHalfIntMatching {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) where
  -- First component matching `M₁`.
  M₁ : Matching G
  -- Second component matching `M₂`.
  M₂ : Matching G
  -- Every man is matched in `M₁` iff he is matched in `M₂`.
  fullA : ∀ a, (M₁.partnerA a).isSome = (M₂.partnerA a).isSome
  -- Every woman is matched in `M₁` iff she is matched in `M₂`.
  fullB : ∀ b, (M₁.partnerB b).isSome = (M₂.partnerB b).isSome
  -- Popularity: `Δ(M₁, M) + Δ(M₂, M) ≥ 0` for all matchings `M`.
  popular : ∀ M : Matching G, 0 ≤ matchingDelta G M₁ M + matchingDelta G M₂ M

/-- The underlying `FracMatching G` of a `FullHalfIntMatching`. -/
def FullHalfIntMatching.toFrac {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) : FracMatching G :=
  FracMatching.halfInt p.M₁ p.M₂

/-- A `FullHalfIntMatching` is a popular fractional matching (`IsPopularFrac`). -/
theorem FullHalfIntMatching.isPopularFrac {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) : IsPopularFrac G p.toFrac := by
  intro M
  unfold FullHalfIntMatching.toFrac
  rw [fracDelta_halfInt, Rat.div_def]
  exact Rat.mul_nonneg ((rat_intCast_nonneg_iff _).mpr (p.popular M)) FracMatching.rat_half_nonneg

/-- Edge weight `value_p(a, b)` in the dual LP formulation of `P` (Section 2 of Kavitha 2016). -/
def valueP {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (p : FracMatching G) (a : α) (b : β) : Rat :=
  manEval G p a (fun y => ((G.voteA a (some b) y : Int) : Rat)) +
    manEval G.op p.op b (fun x => ((G.voteB b (some a) x : Int) : Rat))

/-- Last-resort edge weight `value_p(a, l(a)) = - ∑_{b' ∈ E(a)} p(a, b')`. -/
def valuePALast {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (p : FracMatching G) (a : α) : Rat :=
  manEval G p a (fun y => ((G.voteA a none y : Int) : Rat))

/-- Last-resort edge weight `value_p(b, l(b)) = - ∑_{a' ∈ E(b)} p(a', b)`. -/
def valuePBLast {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (p : FracMatching G) (b : β) : Rat :=
  manEval G.op p.op b (fun x => ((G.voteB b none x : Int) : Rat))

/-- Dual LP witness `(α_A, α_B)` certifying `x ∈ P` (Kavitha 2016, Section 2). -/
structure IsPopWitness {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (p : FracMatching G) (αA : α → Rat) (αB : β → Rat) : Prop where
  -- Total witness sum vanishes: `∑_{u ∈ A ∪ B} α_u = 0`.
  sum_zero : ratListSum G.allA αA + ratListSum G.allB αB = 0
  -- Edge constraint `α_a + α_b ≥ value_p(a, b)` for all `(a, b) ∈ E(G)`.
  edge_ineq : ∀ a b, G.hasEdge a b = true → valueP G p a b ≤ αA a + αB b
  -- Last-resort constraint `α_a ≥ value_p(a, l(a))`.
  lastA_ineq : ∀ a, valuePALast G p a ≤ αA a
  -- Last-resort constraint `α_b ≥ value_p(b, l(b))`.
  lastB_ineq : ∀ b, valuePBLast G p b ≤ αB b

private theorem ratListSum_neg_eq {γ : Type} (l : List γ) (f : γ → Rat) :
    -ratListSum l f = ratListSum l (fun x => -f x) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [ratListSum_cons, Rat.neg_add, ih]

/-- Weak LP duality for the popularity polytope `P`: every `x` possessing a witness `(α_A, α_B)`
satisfies `0 ≤ Δ(x, M)` for all matchings `M`. -/
theorem popWitness_implies_popular {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {p : FracMatching G} {αA : α → Rat} {αB : β → Rat}
    (hw : IsPopWitness G p αA αB) : IsPopularFrac G p := by
  intro M
  let lhsA : α → Rat := fun a =>
    ratListSum G.allB (fun b' => p.x a b' * ((G.voteA a (M.partnerA a) (some b') : Int) : Rat)) +
    p.lastA a * ((G.voteA a (M.partnerA a) none : Int) : Rat)
  let lhsB : β → Rat := fun b =>
    ratListSum G.allA (fun a' => p.x a' b * ((G.voteB b (M.partnerB b) (some a') : Int) : Rat)) +
    p.lastB b * ((G.voteB b (M.partnerB b) none : Int) : Rat)
  have hneg : -fracDelta G p M = ratListSum G.allA lhsA + ratListSum G.allB lhsB := by
    have hA : -manFracDelta G p M = ratListSum G.allA lhsA := by
      unfold manFracDelta manEval
      rw [ratListSum_neg_eq]
      refine ratListSum_congr fun a _ => ?_
      rw [Rat.neg_add]
      congr 1
      · rw [ratListSum_neg_eq]
        refine ratListSum_congr fun b' _ => ?_
        rw [G.voteA_antisymm a (M.partnerA a) (some b'), Rat.intCast_neg, Rat.mul_neg]
      · rw [G.voteA_antisymm a (M.partnerA a) none, Rat.intCast_neg, Rat.mul_neg]
    have hB : -manFracDelta G.op p.op M.op = ratListSum G.allB lhsB := by
      unfold manFracDelta manEval
      rw [ratListSum_neg_eq]
      refine ratListSum_congr fun b _ => ?_
      rw [Rat.neg_add]
      congr 1
      · rw [ratListSum_neg_eq]
        refine ratListSum_congr fun a' _ => ?_
        rw [voteA_op_eq_voteB, G.voteB_antisymm b (M.partnerB b) (some a'), Rat.intCast_neg, Rat.mul_neg]
        rfl
      · rw [voteA_op_eq_voteB, G.voteB_antisymm b (M.partnerB b) none, Rat.intCast_neg, Rat.mul_neg]
        rfl
    unfold fracDelta; rw [Rat.neg_add, hA, hB]
  let partA : α → Rat := fun a =>
    match M.partnerA a with
    | none => lhsA a - αA a
    | some b => (lhsA a + lhsB b) - (αA a + αB b)
  let partB : β → Rat := fun b =>
    match M.partnerB b with
    | none => lhsB b - αB b
    | some _ => 0
  have hswap : ratListSum G.allA (fun a =>
      match M.partnerA a with | none => 0 | some b => lhsB b - αB b) =
      ratListSum G.allB (fun b =>
        match M.partnerB b with | none => 0 | some _ => lhsB b - αB b) := by
    have h1 : ratListSum G.allA (fun a =>
        match M.partnerA a with | none => 0 | some b => lhsB b - αB b) =
        ratListSum G.allA (fun a => ratListSum G.allB (fun b =>
          if M.partnerA a = some b then lhsB b - αB b else 0)) := by
      refine ratListSum_congr fun a _ => ?_
      cases ha : M.partnerA a with
      | none => exact (ratListSum_eq_zero_of_forall fun b _ => by simp).symm
      | some b₀ =>
          rw [ratListSum_eq_single G.nodupB (G.memB b₀)]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
    have h2 : ratListSum G.allB (fun b =>
        match M.partnerB b with | none => 0 | some _ => lhsB b - αB b) =
        ratListSum G.allB (fun b => ratListSum G.allA (fun a =>
          if M.partnerA a = some b then lhsB b - αB b else 0)) := by
      refine ratListSum_congr fun b _ => ?_
      cases hb : M.partnerB b with
      | none =>
          exact (ratListSum_eq_zero_of_forall fun a _ => by
            by_cases h : M.partnerA a = some b
            · have hs := (M.symm a b).mp h; rw [hb] at hs; cases hs
            · simp [h]).symm
      | some a₀ =>
          have ha₀ := (M.symm a₀ b).mpr hb
          rw [ratListSum_eq_single G.nodupA (G.memA a₀)]
          · simp [ha₀]
          · intro a _ hne
            by_cases h : M.partnerA a = some b
            · have hs := (M.symm a b).mp h; rw [hb] at hs; cases hs; exact absurd rfl hne
            · simp [h]
    rw [h1, h2, ratListSum_swap]
  have hdecompA : ratListSum G.allA (fun a => lhsA a - αA a) +
      ratListSum G.allA (fun a => match M.partnerA a with | none => 0 | some b => lhsB b - αB b) =
      ratListSum G.allA partA := by
    rw [← ratListSum_add]
    refine ratListSum_congr fun a _ => ?_
    cases ha : M.partnerA a with
    | none => simp [partA, ha, Rat.add_zero]
    | some b =>
        simp only [partA, ha]
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
          Rat.add_assoc, ← Rat.add_assoc (-αA a), Rat.add_comm (-αA a) (lhsB b),
          Rat.add_assoc (lhsB b), ← Rat.add_assoc]
  have hdecompB : ratListSum G.allB (fun b => lhsB b - αB b) =
      ratListSum G.allB (fun b => match M.partnerB b with | none => 0 | some _ => lhsB b - αB b) +
      ratListSum G.allB partB := by
    rw [← ratListSum_add]
    refine ratListSum_congr fun b _ => ?_
    cases hb : M.partnerB b with
    | none => simp [partB, hb, Rat.zero_add]
    | some _ => simp [partB, hb, Rat.add_zero]
  have hsubA : ratListSum G.allA lhsA - ratListSum G.allA αA =
      ratListSum G.allA (fun a => lhsA a - αA a) := by
    rw [Rat.sub_eq_add_neg, ratListSum_neg_eq, ← ratListSum_add]
    exact ratListSum_congr fun _ _ => (Rat.sub_eq_add_neg _ _).symm
  have hsubB : ratListSum G.allB lhsB - ratListSum G.allB αB =
      ratListSum G.allB (fun b => lhsB b - αB b) := by
    rw [Rat.sub_eq_add_neg, ratListSum_neg_eq, ← ratListSum_add]
    exact ratListSum_congr fun _ _ => (Rat.sub_eq_add_neg _ _).symm
  have hsub_all : (ratListSum G.allA lhsA + ratListSum G.allB lhsB) -
      (ratListSum G.allA αA + ratListSum G.allB αB) =
      ratListSum G.allA partA + ratListSum G.allB partB := by
    have hjoin : (ratListSum G.allA lhsA + ratListSum G.allB lhsB) -
        (ratListSum G.allA αA + ratListSum G.allB αB) =
        (ratListSum G.allA lhsA - ratListSum G.allA αA) +
          (ratListSum G.allB lhsB - ratListSum G.allB αB) := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc, ← Rat.add_assoc (ratListSum G.allB lhsB),
        Rat.add_comm (ratListSum G.allB lhsB), Rat.add_assoc (-ratListSum G.allA αA),
        ← Rat.add_assoc]
    rw [hjoin, hsubA, hsubB, hdecompB, ← hswap, ← Rat.add_assoc, hdecompA]
  have hpA : ratListSum G.allA partA ≤ 0 := by
    rw [← ratListSum_zero G.allA]
    refine ratListSum_le_ratListSum fun a _ => ?_
    cases ha : M.partnerA a with
    | none =>
        simp only [partA, ha]
        have hlhs : lhsA a = valuePALast G p a := by simp only [lhsA, ha, valuePALast, manEval]
        rw [hlhs]
        exact FracMatching.rat_sub_nonpos_of_le (hw.lastA_ineq a)
    | some b =>
        simp only [partA, ha]
        have hvb : M.partnerB b = some a := (M.symm a b).mp ha
        have hval : lhsA a + lhsB b = valueP G p a b := by
          simp only [lhsA, lhsB, ha, hvb, valueP, manEval]; rfl
        rw [hval]
        exact FracMatching.rat_sub_nonpos_of_le (hw.edge_ineq a b (M.adj a b ha))
  have hpB : ratListSum G.allB partB ≤ 0 := by
    rw [← ratListSum_zero G.allB]
    refine ratListSum_le_ratListSum fun b _ => ?_
    cases hb : M.partnerB b with
    | none =>
        simp only [partB, hb]
        have hlhs : lhsB b = valuePBLast G p b := by
          simp only [lhsB, hb, valuePBLast, manEval]; rfl
        rw [hlhs]
        exact FracMatching.rat_sub_nonpos_of_le (hw.lastB_ineq b)
    | some _ => simp only [partB, hb]; exact Rat.le_refl
  have hsum_le : ratListSum G.allA partA + ratListSum G.allB partB ≤ 0 :=
    Rat.le_trans (Rat.add_le_add_right.mpr hpA) (by rwa [Rat.zero_add])
  rw [← hsub_all, hw.sum_zero] at hsum_le
  have hle0 := FracMatching.rat_le_of_sub_nonpos hsum_le
  rw [← hneg] at hle0
  have hpos := Rat.neg_le_neg hle0
  rwa [Rat.neg_neg, Rat.neg_zero] at hpos


end PNP.Kavitha16
