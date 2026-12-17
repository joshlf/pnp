/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore

/-!
# Tree Unsplittable Flow & `k`-TreePacking LP Core (`Friggstad & Gao 2015`)

Formalizes the foundational combinatorial and linear-programming objects of
Zachary Friggstad and Zhihan Gao, *"On Linear Programming Relaxations for Unsplittable Flow
in Trees"* (*APPROX/RANDOM 2015*, LIPIcs Vol. 40, pp. 265-283,
`doi:10.4230/LIPIcs.APPROX-RANDOM.2015.265`), using strictly Lean 4 core `Rat` and the
zero-Mathlib summation anchor `PNP.Kamiyama10QuasiAdditiveLPDualityCore`:

1. **Core `Rat` & Pure-`Nat` Logarithm Helpers (`Section 1`):**
   - Extended `ratListSum` algebra (`ratListSum_sub`, `ratListSum_neg`, `ratListSum_filter`,
     `ratListSum_const`, `ratListSum_gate_le`, `ratListSum_fin_bij`, division-order lemmas)
     and subtraction-free pure-`Nat` logarithms `phiLog2 m = 1 + floor(log2 m)` and `ceilLog2 n`.
   - Computable Boolean mask enumeration `allMasks` for exact finite `rank` and `optIntWeight`.
2. **Finite Rooted Trees, Arbitrary-Root Paths, & Minimal Subtrees (`Section 2`):**
   - `RootedTree m` on `Fin (m + 1)` with root `0` and `parent_lt`, ancestor predicate `isAnc`,
     unique paths `P(u, v)` and `P(e, v)`, orientation `nearEnd` / `farEnd` toward any root `r`,
     and minimal spanning subtrees `edgeInSubtree` / `vertInSubtree`.
3. **`k-TreePacking`, `UFP-tree`, Blocking Sets, `Compact-LP`, & `Dual-LP` (`Section 3`):**
   - `TreePackingInst` and `UFPTreeInst` (embedded as `k = 2`), `NatLPFeasible`,
     `CompactLPFeasible`, `RankLPFeasible`, `DualLPFeasible`, and algebraic weak duality
     (`compactLP_weak_duality`) via `ratListSum_swap`.
   - **Lemmas 3 & 19:** Blocking sets `C(i, v, a)` are pairwise infeasible cliques of rank `≤ 1`.
4. **Staircase `Nat-LP` `Ω(n)` Integrality Gap (`Section 4`):**
   - Staircase `UFP-tree` instance (`p. 266`) proving `Nat-LP` integrality gap `≥ n / 2`
     (`x_i = 1/2` feasible with value `n / 2`, while `optIntWeight ≤ 1`).
-/

set_option autoImplicit false

namespace PNP.FriggstadGao15TreeUnsplittableFlowLPCore

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

/-! ## Section 1: Core `Rat` Algebra, Pure-`Nat` Logarithms, & Finite Mask Enumeration -/

/-- Additivity of `≤` on `Rat`. -/
theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

/-- Strict-plus-weak inequality on `Rat`: `a < b` and `c ≤ d` imply `a + c < b + d`. -/
theorem rat_add_lt_add_of_lt_of_le {a b c d : Rat} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d := by
  have h1 := (Rat.add_lt_add_right (c := c)).mpr hab
  have h2 := (Rat.add_le_add_left (c := b)).mpr hcd
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  exact ⟨Rat.le_trans h1.1 h2, fun hge => h1.2 (Rat.le_trans h2 hge)⟩

/-- Transitivity combining `a ≤ b` and `b < c` on `Rat`. -/
theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at hbc ⊢
  exact ⟨Rat.le_trans hab hbc.1, fun hca => hbc.2 (Rat.le_trans hca hab)⟩

/-- Transitivity combining `a < b` and `b ≤ c` on `Rat`. -/
theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at hab ⊢
  exact ⟨Rat.le_trans hab.1 hbc, fun hca => hab.2 (Rat.le_trans hbc hca)⟩

/-- Division order equivalence `a / b ≤ c ↔ a ≤ c * b` for `0 < b`. -/
theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b :=
  ⟨fun h => by simpa [Rat.div_mul_cancel (Rat.ne_of_gt hb)] using
      Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb),
   fun h => by
      have hmul := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hb))
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel b (Rat.ne_of_gt hb), Rat.mul_one] at hmul⟩

/-- Division order equivalence `a ≤ b / c ↔ a * c ≤ b` for `0 < c`. -/
theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b :=
  ⟨fun h => by simpa [Rat.div_mul_cancel (Rat.ne_of_gt hc)] using
      Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc),
   fun h => by
      have hmul := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel c (Rat.ne_of_gt hc), Rat.mul_one] at hmul⟩

/-- Nonnegativity of `a / b` when `0 ≤ a` and `0 ≤ b`. -/
theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  by_cases h0 : b = 0
  · subst h0; simp [Rat.div_def]
  · exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne hb (Ne.symm h0))))

/-- Reciprocal reverses order on positive rationals: `0 < a → a ≤ b → b⁻¹ ≤ a⁻¹`. -/
theorem rat_inv_le_inv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have h1 : 1 / b ≤ a⁻¹ := by
    rw [rat_div_le_iff (rat_lt_of_lt_of_le ha hab)]
    simpa [Rat.inv_mul_cancel a (Rat.ne_of_gt ha)] using
      Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (Rat.inv_pos.mpr ha))
  simpa [Rat.div_def, Rat.one_mul] using h1

/-- Arithmetic helper `(1 : Rat) + 1 = 2`. -/
theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by simpa using (Rat.natCast_add 1 1).symm

/-- Arithmetic helper `(0 : Rat) < 2`. -/
theorem rat_two_pos : (0 : Rat) < 2 := (Rat.natCast_pos (a := 2)).mpr (by decide)

/-- Arithmetic helper `(2 : Rat) ≠ 0`. -/
theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := Rat.ne_of_gt rat_two_pos

/-- Arithmetic helper `(0 : Rat) ≤ 1 / 2`. -/
theorem rat_zero_le_half : (0 : Rat) ≤ (1 : Rat) / 2 :=
  rat_div_nonneg (Rat.natCast_nonneg (a := 1)) (Rat.natCast_nonneg (a := 2))

/-- Arithmetic helper `(1 : Rat) / 2 ≤ 1`. -/
theorem rat_half_le_one : (1 : Rat) / 2 ≤ 1 := by
  rw [rat_div_le_iff rat_two_pos, Rat.one_mul]
  exact (Rat.natCast_le_natCast (a := 1) (b := 2)).mpr (by decide)

/-- Nonnegative product monotonicity `a ≤ b` and `c ≤ d` with `0 ≤ c` and `0 ≤ b`. -/
theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc) (Rat.mul_le_mul_of_nonneg_left hcd hb)

/-- Subtracting two `ratListSum`s distributes pointwise. -/
theorem ratListSum_sub {α : Type} (l : List α) (f g : α → Rat) :
    ratListSum l (fun x => f x - g x) = ratListSum l f - ratListSum l g := by
  induction l with
  | nil => simp [Rat.sub_self]
  | cons a l ih =>
      rw [ratListSum_cons, ratListSum_cons, ratListSum_cons, ih]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
      congr 1
      rw [← Rat.add_assoc (-g a), Rat.add_comm (-g a) (ratListSum l f), Rat.add_assoc]

/-- Negating a `ratListSum` negates each summand. -/
theorem ratListSum_neg {α : Type} (l : List α) (f : α → Rat) :
    ratListSum l (fun x => -f x) = -ratListSum l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [ratListSum_cons, ih, Rat.neg_add]

/-- `ratListSum` of a constant equals `(l.length : Rat) * c`. -/
theorem ratListSum_const {α : Type} (l : List α) (c : Rat) :
    ratListSum l (fun _ => c) = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons _ l ih =>
      rw [ratListSum_cons, ih, List.length_cons, Rat.natCast_add, Rat.add_mul]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1, Rat.one_mul, Rat.add_comm]

/-- Rewriting `ratListSum` over `l.filter p` as a gated `ratListSum` over `l`. -/
theorem ratListSum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Rat) :
    ratListSum (l.filter p) f = ratListSum l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, ratListSum_cons]
      cases p a <;> simp [ih, Rat.zero_add]

/-- Rewriting `ratListSum` over `l.map g` as `ratListSum l (f ∘ g)`. -/
theorem ratListSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Rat) :
    ratListSum (l.map g) f = ratListSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ratListSum_cons, ih]

/-- Single nonnegative member term is bounded above by the full `ratListSum`. -/
theorem single_le_ratListSum {α : Type} {l : List α} {f : α → Rat}
    (hnn : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) : f a ≤ ratListSum l f := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
      simp only [ratListSum_cons]
      rcases List.mem_cons.mp ha with rfl | hl
      · have hrest : 0 ≤ ratListSum l f :=
          ratListSum_nonneg (fun z hz => hnn z (List.mem_cons_of_mem a hz))
        simpa [Rat.add_zero] using Rat.add_le_add_left.mpr hrest
      · have hb : 0 ≤ f b := hnn b List.mem_cons_self
        have hih := ih (fun z hz => hnn z (List.mem_cons_of_mem b hz)) hl
        simpa [Rat.zero_add] using rat_add_le_add hb hih

/-- Two distinct nonnegative terms sum to at most the full `ratListSum` on a `Nodup` list. -/
theorem pair_le_ratListSum {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {f : α → Rat} (hnn : ∀ x ∈ l, 0 ≤ f x) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) : f a + f b ≤ ratListSum l f := by
  rw [ratListSum_split_mem hnd f ha]
  apply Rat.add_le_add_left.mpr
  have hnn' : ∀ x ∈ l, 0 ≤ (if x = a then 0 else f x) := fun x hx => by
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hxa]; exact hnn x hx
  simpa [hne.symm] using single_le_ratListSum hnn' hb

/-- Pointwise gated monotonicity: strengthening a Boolean gate increases a nonnegative sum. -/
theorem ratListSum_gate_le {α : Type} {l : List α} {p q : α → Bool} {f : α → Rat}
    (himp : ∀ x ∈ l, p x = true → q x = true) (hnn : ∀ x ∈ l, 0 ≤ f x) :
    ratListSum l (fun x => if p x then f x else 0) ≤
      ratListSum l (fun x => if q x then f x else 0) := by
  refine ratListSum_le_ratListSum fun x hx => ?_
  cases hp : p x
  · cases q x
    · exact Rat.le_refl
    · simpa using hnn x hx
  · rw [himp x hx hp]; exact Rat.le_refl

/-- `ratListSum` of a `Bool` indicator equals `(l.countP p : Rat)`. -/
theorem ratListSum_countP {α : Type} (l : List α) (p : α → Bool) :
    ratListSum l (fun x => if p x then (1 : Rat) else 0) = ((l.countP p : Nat) : Rat) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [ratListSum_cons, List.countP_cons, ih]
      cases p a
      · simp [Rat.zero_add]
      · simp [Rat.natCast_add, Rat.add_comm]

/-- Helper: mapping an injective function preserves `List.Nodup`. -/
theorem list_nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
      exact hnd.1 (hinj b a hfb ▸ hb)

/-- `ratListSum` is preserved under a bijection between `Fin n` and `Fin n`. -/
theorem ratListSum_fin_bij {n : Nat} (π πInv : Fin n → Fin n)
    (hL : ∀ i, πInv (π i) = i) (hR : ∀ j, π (πInv j) = j) (f : Fin n → Rat) :
    ratListSum (List.finRange n) (fun i => f (π i)) = ratListSum (List.finRange n) f := by
  have hsum : ∀ l : List (Fin n), l.Nodup → ∀ g : Fin n → Rat,
      ratListSum l g = ratListSum (List.finRange n) (fun j => if j ∈ l then g j else 0) := by
    intro l
    induction l with
    | nil => intro _ g; symm; exact ratListSum_eq_zero_of_forall fun _ _ => by simp
    | cons a l ih =>
        intro hnd g
        rw [List.nodup_cons] at hnd
        rw [ratListSum_cons, ih hnd.2 g,
          ratListSum_split_mem (List.nodup_finRange n)
            (fun j => if j ∈ a :: l then g j else 0) (List.mem_finRange a)]
        simp only [List.mem_cons_self, ↓reduceIte]
        congr 1
        refine ratListSum_congr fun j _ => ?_
        by_cases hja : j = a
        · subst hja; simp [hnd.1]
        · simp [hja]
  have hmap_nd : ((List.finRange n).map π).Nodup :=
    list_nodup_map_of_inj (fun a b hab => by have := congrArg πInv hab; rwa [hL, hL] at this)
      (List.nodup_finRange n)
  have hmem_map : ∀ j : Fin n, j ∈ (List.finRange n).map π := fun j =>
    List.mem_map.mpr ⟨πInv j, List.mem_finRange _, hR j⟩
  rw [← ratListSum_map (List.finRange n) π f, hsum _ hmap_nd f]
  exact ratListSum_congr fun j _ => by simp [hmem_map j]

/-- Pure-`Nat` logarithm factor `phiLog2 m = 1 + floor(log2 m)` (with `phiLog2 0 = 1`),
avoiding the `log2(m/2) = 0` division-by-zero edge case at `m = 2`. -/
def phiLog2 (m : Nat) : Nat :=
  if m ≤ 1 then 1 else 1 + phiLog2 (m / 2)
termination_by m

/-- `phiLog2 m ≥ 1` for every `m : Nat`. -/
theorem phiLog2_pos (m : Nat) : 1 ≤ phiLog2 m := by
  rw [phiLog2.eq_def]; split <;> omega

/-- Exact recurrence `phiLog2 m = 1 + phiLog2 (m / 2)` for every `m ≥ 2`. -/
theorem phiLog2_eq_succ_half {m : Nat} (hm : 2 ≤ m) :
    phiLog2 m = 1 + phiLog2 (m / 2) := by
  rw [phiLog2.eq_def]
  have hnot : ¬ (m ≤ 1) := by omega
  simp [hnot]

/-- Monotonicity of `phiLog2`. -/
theorem phiLog2_mono {a b : Nat} (hab : a ≤ b) : phiLog2 a ≤ phiLog2 b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
      by_cases ha : a ≤ 1
      · have h1 : phiLog2 a = 1 := by rw [phiLog2.eq_def]; simp [ha]
        rw [h1]; exact phiLog2_pos b
      · rw [phiLog2_eq_succ_half (m := a) (by omega), phiLog2_eq_succ_half (m := b) (by omega)]
        have hih := ih (b / 2) (by omega) (Nat.div_le_div_right hab)
        omega

/-- Pure-`Nat` ceiling binary logarithm `ceilLog2 n`, satisfying `n ≤ 2 ^ ceilLog2 n`. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + ceilLog2 ((n + 1) / 2)
termination_by n

/-- For every `n ≥ 1`, `n ≤ 2 ^ ceilLog2 n`. -/
theorem le_two_pow_ceilLog2 {n : Nat} (hn : 1 ≤ n) : n ≤ 2 ^ ceilLog2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h1 : n ≤ 1
      · have hn1 : n = 1 := by omega
        subst hn1; rw [ceilLog2.eq_def]; simp
      · rw [ceilLog2.eq_def]; simp only [h1, ↓reduceIte]
        have hih := ih ((n + 1) / 2) (by omega) (by omega)
        rw [Nat.pow_add, Nat.pow_one]; omega

/-- For every `n ≥ 2`, `1 ≤ ceilLog2 n`. -/
theorem ceilLog2_pos {n : Nat} (hn : 2 ≤ n) : 1 ≤ ceilLog2 n := by
  rw [ceilLog2.eq_def]
  have hnot : ¬ (n ≤ 1) := by omega
  simp [hnot]

/-- Computable enumeration of all Boolean masks `Fin n → Bool`. -/
def allMasks : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allMasks n).map (fun f i => Fin.cases false f i) ++
      (allMasks n).map (fun f i => Fin.cases true f i)

/-- Every Boolean mask `Fin n → Bool` belongs to `allMasks n`. -/
theorem mem_allMasks {n : Nat} (f : Fin n → Bool) : f ∈ allMasks n := by
  induction n with
  | zero => simp only [allMasks, List.mem_singleton]; funext i; exact Fin.elim0 i
  | succ n ih =>
      simp only [allMasks, List.mem_append, List.mem_map]
      let g : Fin n → Bool := fun j => f j.succ
      have hg : g ∈ allMasks n := ih g
      cases h0 : f 0
      · left; refine ⟨g, hg, ?_⟩; funext i; refine Fin.cases ?_ (fun _ => rfl) i; simp [h0]
      · right; refine ⟨g, hg, ?_⟩; funext i; refine Fin.cases ?_ (fun _ => rfl) i; simp [h0]

/-- Cardinality of a Boolean mask on `Fin n`. -/
def maskCard {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

/-- `maskCard S` cast to `Rat` equals `ratListSum` of its `0/1` indicator. -/
theorem maskCard_ratCast {n : Nat} (S : Fin n → Bool) :
    ((maskCard S : Nat) : Rat) =
      ratListSum (List.finRange n) (fun i => if S i then (1 : Rat) else 0) :=
  (ratListSum_countP (List.finRange n) S).symm

/-- Monotonicity of `maskCard` under pointwise implication. -/
theorem maskCard_le_of_imp {n : Nat} {S T : Fin n → Bool}
    (h : ∀ i, S i = true → T i = true) : maskCard S ≤ maskCard T := by
  have hrat : ((maskCard S : Nat) : Rat) ≤ ((maskCard T : Nat) : Rat) := by
    rw [maskCard_ratCast, maskCard_ratCast]
    exact ratListSum_gate_le (fun i _ hi => h i hi) (fun _ _ => by decide)
  exact Rat.natCast_le_natCast.mp hrat

/-- `maskCard` of the empty mask is `0`. -/
theorem maskCard_empty (n : Nat) : maskCard (fun _ : Fin n => false) = 0 := by
  have hrat : ((maskCard (fun _ : Fin n => false) : Nat) : Rat) = 0 := by
    rw [maskCard_ratCast]; exact ratListSum_eq_zero_of_forall fun _ _ => rfl
  exact Rat.natCast_eq_zero_iff.mp hrat

/-- `maskCard` of a singleton mask `{a}` is `1`. -/
theorem maskCard_singleton {n : Nat} (a : Fin n) :
    maskCard (fun i : Fin n => decide (i = a)) = 1 := by
  have hrat : ((maskCard (fun i : Fin n => decide (i = a)) : Nat) : Rat) = 1 := by
    rw [maskCard_ratCast, ratListSum_eq_single (List.nodup_finRange n) (List.mem_finRange a)]
    · simp
    · intro b _ hne; simp [hne]
  exact Rat.natCast_inj.mp hrat

/-! ## Section 2: Finite Rooted Trees, Arbitrary-Root Paths, & Minimal Subtrees -/

/-- A finite rooted tree with `m` edges and `m + 1` vertices `Fin (m + 1)` rooted at `0`.
Each edge `e : Fin m` connects `e.succ` to its strictly smaller parent `parent e`. -/
structure RootedTree (m : Nat) where
  -- Parent vertex of edge `e` (connecting `parent e` to `e.succ`).
  parent : Fin m → Fin (m + 1)
  -- Acyclic preorder invariant: `(parent e).val < (e.succ).val`.
  parent_lt : ∀ e : Fin m, (parent e).val < e.val + 1

/-- Strict parent-index decrease above any non-root vertex `v`. -/
theorem RootedTree.parent_up_lt {m : Nat} (T : RootedTree m) (v : Fin (m + 1))
    (hv : 0 < v.val) : (T.parent ⟨v.val - 1, by have := v.isLt; omega⟩).val < v.val := by
  have h := T.parent_lt ⟨v.val - 1, by have := v.isLt; omega⟩
  simp at h; omega

/-- Ancestor relation `isAnc T u v`: `true` iff `u` lies on the unique path from `v` to root `0`. -/
def RootedTree.isAnc {m : Nat} (T : RootedTree m) (u v : Fin (m + 1)) : Bool :=
  if u == v then true
  else if hv : 0 < v.val then
    have _ := T.parent_up_lt v hv
    T.isAnc u (T.parent ⟨v.val - 1, by have := v.isLt; omega⟩)
  else false
termination_by v.val

/-- Reflexivity of `isAnc`. -/
theorem RootedTree.isAnc_refl {m : Nat} (T : RootedTree m) (v : Fin (m + 1)) :
    T.isAnc v v = true := by
  rw [RootedTree.isAnc.eq_def]; simp

/-- Step unfolding of `isAnc` at a non-root vertex `v` when `u ≠ v`. -/
theorem RootedTree.isAnc_ne_pos {m : Nat} (T : RootedTree m) {u v : Fin (m + 1)}
    (hne : u ≠ v) (hv : 0 < v.val) :
    T.isAnc u v = T.isAnc u (T.parent ⟨v.val - 1, by have := v.isLt; omega⟩) := by
  rw [RootedTree.isAnc.eq_def]
  have hbeq : (u == v) = false := beq_false_of_ne hne
  simp [hbeq, hv]

/-- At the root `0`, the only ancestor is `0` itself. -/
theorem RootedTree.isAnc_zero_right {m : Nat} (T : RootedTree m) (u : Fin (m + 1)) :
    T.isAnc u 0 = true ↔ u = 0 := by
  rw [RootedTree.isAnc.eq_def]
  by_cases h : u = 0
  · subst h; simp
  · have hbeq : (u == (0 : Fin (m + 1))) = false := beq_false_of_ne h
    simp [hbeq, h]

/-- Every ancestor has vertex index at most the descendant's index. -/
theorem RootedTree.isAnc_le {m : Nat} (T : RootedTree m) {u v : Fin (m + 1)}
    (h : T.isAnc u v = true) : u.val ≤ v.val := by
  induction hv : v.val using Nat.strongRecOn generalizing v with
  | ind n ih =>
      by_cases huv : u = v
      · subst huv; omega
      · by_cases hpos : 0 < v.val
        · rw [T.isAnc_ne_pos huv hpos] at h
          have hlt := T.parent_up_lt v hpos
          have hle := ih (T.parent ⟨v.val - 1, by have := v.isLt; omega⟩).val (by omega) h rfl
          omega
        · have hv0 : v = 0 := Fin.ext (show v.val = 0 by omega)
          subst hv0; exact absurd ((T.isAnc_zero_right u).mp h) huv

/-- Antisymmetry of `isAnc`. -/
theorem RootedTree.isAnc_antisymm {m : Nat} (T : RootedTree m) {u v : Fin (m + 1)}
    (h1 : T.isAnc u v = true) (h2 : T.isAnc v u = true) : u = v :=
  Fin.ext (Nat.le_antisymm (T.isAnc_le h1) (T.isAnc_le h2))

/-- Transitivity of `isAnc`. -/
theorem RootedTree.isAnc_trans {m : Nat} (T : RootedTree m) {u v w : Fin (m + 1)}
    (h1 : T.isAnc u v = true) (h2 : T.isAnc v w = true) : T.isAnc u w = true := by
  induction hw : w.val using Nat.strongRecOn generalizing w with
  | ind n ih =>
      by_cases hvw : v = w
      · subst hvw; exact h1
      · by_cases hpos : 0 < w.val
        · rw [T.isAnc_ne_pos hvw hpos] at h2
          have hlt := T.parent_up_lt w hpos
          have hih := ih (T.parent ⟨w.val - 1, by have := w.isLt; omega⟩).val (by omega) h2 rfl
          by_cases huw : u = w
          · subst huw; exact T.isAnc_refl u
          · rw [T.isAnc_ne_pos huw hpos]; exact hih
        · have hw0 : w = 0 := Fin.ext (show w.val = 0 by omega)
          subst hw0; exact absurd ((T.isAnc_zero_right v).mp h2) hvw

/-- Root `0` is an ancestor of every vertex `v`. -/
theorem RootedTree.isAnc_zero_left {m : Nat} (T : RootedTree m) (v : Fin (m + 1)) :
    T.isAnc 0 v = true := by
  induction hv : v.val using Nat.strongRecOn generalizing v with
  | ind n ih =>
      by_cases h0 : (0 : Fin (m + 1)) = v
      · subst h0; exact T.isAnc_refl 0
      · have hpos : 0 < v.val := by
          have : v.val ≠ 0 := fun hz => h0 (Fin.ext hz.symm); omega
        rw [T.isAnc_ne_pos h0 hpos]
        have hlt := T.parent_up_lt v hpos
        exact ih (T.parent ⟨v.val - 1, by have := v.isLt; omega⟩).val (by omega)
          (T.parent ⟨v.val - 1, by have := v.isLt; omega⟩) rfl

/-- `parent e` is a strict ancestor of `e.succ`. -/
theorem RootedTree.isAnc_parent {m : Nat} (T : RootedTree m) (e : Fin m) :
    T.isAnc (T.parent e) e.succ = true := by
  have hne : T.parent e ≠ e.succ := fun h => by
    have hlt := T.parent_lt e; rw [h] at hlt; simp at hlt
  rw [T.isAnc_ne_pos hne (Nat.succ_pos e.val)]
  have heq : (⟨e.succ.val - 1, by have := e.isLt; omega⟩ : Fin m) = e := Fin.ext (by simp)
  rw [heq]; exact T.isAnc_refl _

/-- Strict ancestor characterization at `e.succ`. -/
theorem RootedTree.isAnc_succ_iff {m : Nat} (T : RootedTree m) (u : Fin (m + 1)) (e : Fin m) :
    T.isAnc u e.succ = true ↔ u = e.succ ∨ T.isAnc u (T.parent e) = true := by
  constructor
  · intro h
    by_cases heq : u = e.succ
    · exact Or.inl heq
    · right
      rw [T.isAnc_ne_pos heq (Nat.succ_pos e.val)] at h
      have hidx : (⟨e.succ.val - 1, by have := e.isLt; omega⟩ : Fin m) = e := Fin.ext (by simp)
      rwa [hidx] at h
  · intro h
    rcases h with rfl | h
    · exact T.isAnc_refl _
    · exact T.isAnc_trans h (T.isAnc_parent e)

/-- For distinct edges `e' ≠ e`, `e'.succ` is an ancestor of `e.succ` iff it is an ancestor of
`T.parent e`. -/
theorem RootedTree.isAnc_succ_eq_parent {m : Nat} (T : RootedTree m) {e' e : Fin m}
    (hne : e' ≠ e) : T.isAnc e'.succ e.succ = T.isAnc e'.succ (T.parent e) := by
  apply Bool.eq_iff_iff.mpr
  rw [T.isAnc_succ_iff]
  constructor
  · rintro (h | h)
    · exact absurd (Fin.ext (Nat.succ.inj (congrArg Fin.val h))) hne
    · exact h
  · exact Or.inr

/-- Ancestors of any common vertex `w` are totally ordered by `isAnc`. -/
theorem RootedTree.isAnc_total_of_common {m : Nat} (T : RootedTree m) {u v w : Fin (m + 1)}
    (hu : T.isAnc u w = true) (hv : T.isAnc v w = true) :
    T.isAnc u v = true ∨ T.isAnc v u = true := by
  induction hw : w.val using Nat.strongRecOn generalizing w with
  | ind n ih =>
      by_cases huw : u = w
      · subst huw; exact Or.inr hv
      · by_cases hvw : v = w
        · subst hvw; exact Or.inl hu
        · by_cases hpos : 0 < w.val
          · rw [T.isAnc_ne_pos huw hpos] at hu
            rw [T.isAnc_ne_pos hvw hpos] at hv
            have hlt := T.parent_up_lt w hpos
            exact ih (T.parent ⟨w.val - 1, by have := w.isLt; omega⟩).val (by omega) hu hv rfl
          · have hw0 : w = 0 := Fin.ext (show w.val = 0 by omega)
            subst hw0; exact absurd ((T.isAnc_zero_right u).mp hu) huw

/-- Unique path `P(u, v)` between vertices `u` and `v`. -/
def RootedTree.edgeInPath {m : Nat} (T : RootedTree m) (u v : Fin (m + 1)) (e : Fin m) : Bool :=
  xor (T.isAnc e.succ u) (T.isAnc e.succ v)

/-- Symmetry of `edgeInPath`. -/
theorem RootedTree.edgeInPath_symm {m : Nat} (T : RootedTree m) (u v : Fin (m + 1)) (e : Fin m) :
    T.edgeInPath u v e = T.edgeInPath v u e := by
  unfold RootedTree.edgeInPath; cases T.isAnc e.succ u <;> cases T.isAnc e.succ v <;> rfl

/-- Path to root `P(v, 0)` consists of all edges whose child is an ancestor of `v`. -/
theorem RootedTree.edgeInPath_zero {m : Nat} (T : RootedTree m) (v : Fin (m + 1)) (e : Fin m) :
    T.edgeInPath v 0 e = T.isAnc e.succ v := by
  unfold RootedTree.edgeInPath
  have h0 : T.isAnc e.succ 0 = false := by
    cases h : T.isAnc e.succ 0
    · rfl
    · exact absurd (congrArg Fin.val ((T.isAnc_zero_right e.succ).mp h)) (Nat.succ_ne_zero e.val)
  rw [h0]; cases T.isAnc e.succ v <;> rfl

/-- Endpoint of edge `e` closer to an arbitrary target root `r`. -/
def RootedTree.nearEnd {m : Nat} (T : RootedTree m) (r : Fin (m + 1)) (e : Fin m) : Fin (m + 1) :=
  if T.isAnc e.succ r then e.succ else T.parent e

/-- Endpoint of edge `e` further from an arbitrary target root `r`. -/
def RootedTree.farEnd {m : Nat} (T : RootedTree m) (r : Fin (m + 1)) (e : Fin m) : Fin (m + 1) :=
  if T.isAnc e.succ r then T.parent e else e.succ

/-- `farEnd T r e` is never equal to `r`. -/
theorem RootedTree.farEnd_ne_root {m : Nat} (T : RootedTree m) (r : Fin (m + 1)) (e : Fin m) :
    T.farEnd r e ≠ r := by
  unfold RootedTree.farEnd
  cases h : T.isAnc e.succ r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro heq; rw [heq, T.isAnc_refl] at h; cases h
  · simp only [↓reduceIte]
    intro heq
    have hle := T.isAnc_le h
    have hlt := T.parent_lt e
    rw [heq] at hlt; simp at hle; omega

/-- `farEnd T r` is injective on `Fin m`. -/
theorem RootedTree.farEnd_inj {m : Nat} (T : RootedTree m) (r : Fin (m + 1)) {e₁ e₂ : Fin m}
    (heq : T.farEnd r e₁ = T.farEnd r e₂) : e₁ = e₂ := by
  unfold RootedTree.farEnd at heq
  cases h1 : T.isAnc e₁.succ r <;> cases h2 : T.isAnc e₂.succ r
  all_goals simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq
  · exact Fin.ext (Nat.succ.inj (congrArg Fin.val heq))
  · exfalso; have htr := T.isAnc_trans (heq ▸ T.isAnc_parent e₂) h2; rw [htr] at h1; cases h1
  · exfalso; have htr := T.isAnc_trans (heq.symm ▸ T.isAnc_parent e₁) h1; rw [htr] at h2; cases h2
  · by_cases hne : e₁ = e₂
    · exact hne
    · exfalso
      rcases T.isAnc_total_of_common h1 h2 with hc | hc
      · rw [T.isAnc_succ_eq_parent hne, ← heq] at hc
        have hle := T.isAnc_le hc; have hlt := T.parent_lt e₁
        simp only [Fin.val_succ] at hle; omega
      · rw [T.isAnc_succ_eq_parent (Ne.symm hne), heq] at hc
        have hle := T.isAnc_le hc; have hlt := T.parent_lt e₂
        simp only [Fin.val_succ] at hle; omega

/-- Edge-to-vertex path `P(e, v)`: edges lying between edge `e` and vertex `v`, including `e`. -/
def RootedTree.edgeInEdgePath {m : Nat} (T : RootedTree m) (e : Fin m) (v : Fin (m + 1))
    (e' : Fin m) : Bool :=
  (e' == e) || (T.edgeInPath (T.parent e) v e' && T.edgeInPath e.succ v e')

/-- Exact `farEnd` identity: `P(e, r) = P(farEnd r e, r)` for every `e` and `r`. -/
theorem RootedTree.edgeInEdgePath_eq_edgeInPath_farEnd {m : Nat} (T : RootedTree m)
    (e : Fin m) (r : Fin (m + 1)) (e' : Fin m) :
    T.edgeInEdgePath e r e' = T.edgeInPath (T.farEnd r e) r e' := by
  by_cases heq : e' = e
  · subst heq
    simp only [RootedTree.edgeInEdgePath, beq_self_eq_true, Bool.true_or]
    unfold RootedTree.edgeInPath RootedTree.farEnd
    cases h : T.isAnc e'.succ r
    · simp [T.isAnc_refl]
    · simp only [↓reduceIte]
      have hf : T.isAnc e'.succ (T.parent e') = false := by
        cases hc : T.isAnc e'.succ (T.parent e')
        · rfl
        · exfalso; have hle := T.isAnc_le hc; have hlt := T.parent_lt e'
          simp only [Fin.val_succ] at hle; omega
      rw [hf]; rfl
  · have hbeq : (e' == e) = false := beq_false_of_ne heq
    unfold RootedTree.edgeInEdgePath RootedTree.edgeInPath RootedTree.farEnd
    rw [hbeq, Bool.false_or]
    cases T.isAnc e.succ r
    · simp only [Bool.false_eq_true, ↓reduceIte, T.isAnc_succ_eq_parent heq]
      cases xor (T.isAnc e'.succ (T.parent e)) (T.isAnc e'.succ r) <;> rfl
    · simp only [↓reduceIte, T.isAnc_succ_eq_parent heq]
      cases xor (T.isAnc e'.succ (T.parent e)) (T.isAnc e'.succ r) <;> rfl

/-- Any two edges `e₁, e₂` on a common path `P(a, v)` are ordered along the path toward `v`. -/
theorem RootedTree.edgeInPath_pair_ordered {m : Nat} (T : RootedTree m)
    {a v : Fin (m + 1)} {e₁ e₂ : Fin m}
    (h1 : T.edgeInPath a v e₁ = true) (h2 : T.edgeInPath a v e₂ = true) :
    T.edgeInEdgePath e₁ v e₂ = true ∨ T.edgeInEdgePath e₂ v e₁ = true := by
  by_cases heq : e₁ = e₂
  · subst heq; left; simp [RootedTree.edgeInEdgePath]
  · unfold RootedTree.edgeInPath at h1 h2
    have hnot_par : ∀ {x y : Fin m},
        T.isAnc x.succ y.succ = false → T.isAnc x.succ (T.parent y) = false := fun {x y} hxy => by
      cases hp : T.isAnc x.succ (T.parent y)
      · rfl
      · exfalso; have := T.isAnc_trans hp (T.isAnc_parent y); rw [this] at hxy; cases hxy
    have hnot_rev : ∀ {x y : Fin m},
        T.isAnc x.succ y.succ = true → x ≠ y → T.isAnc y.succ x.succ = false := fun {x y} hxy hne => by
      cases hc : T.isAnc y.succ x.succ
      · rfl
      · exact absurd (Fin.ext (Nat.succ.inj (congrArg Fin.val (T.isAnc_antisymm hxy hc)))) hne
    cases ha1 : T.isAnc e₁.succ a <;> cases hv1 : T.isAnc e₁.succ v <;>
      cases ha2 : T.isAnc e₂.succ a <;> cases hv2 : T.isAnc e₂.succ v
    all_goals simp [ha1, hv1, ha2, hv2] at h1 h2
    · rcases T.isAnc_total_of_common hv1 hv2 with h12 | h21
      · left; have hnr := hnot_rev h12 heq
        simp [RootedTree.edgeInEdgePath, RootedTree.edgeInPath, hnot_par hnr, hnr, hv2]
      · right; have hnr := hnot_rev h21 (Ne.symm heq)
        simp [RootedTree.edgeInEdgePath, RootedTree.edgeInPath, hnot_par hnr, hnr, hv1]
    · right
      have h12 : T.isAnc e₁.succ e₂.succ = false := by
        cases hc : T.isAnc e₁.succ e₂.succ
        · rfl
        · exfalso; have := T.isAnc_trans hc ha2; rw [this] at ha1; cases ha1
      simp [RootedTree.edgeInEdgePath, RootedTree.edgeInPath, hnot_par h12, h12, hv1]
    · left
      have h21 : T.isAnc e₂.succ e₁.succ = false := by
        cases hc : T.isAnc e₂.succ e₁.succ
        · rfl
        · exfalso; have := T.isAnc_trans hc ha1; rw [this] at ha2; cases ha2
      simp [RootedTree.edgeInEdgePath, RootedTree.edgeInPath, hnot_par h21, h21, hv2]
    · rcases T.isAnc_total_of_common ha1 ha2 with h12 | h21
      · right
        have hp2 : T.isAnc e₁.succ (T.parent e₂) = true := by
          rw [← T.isAnc_succ_eq_parent heq]; exact h12
        simp [RootedTree.edgeInEdgePath, RootedTree.edgeInPath, hp2, h12, hv1]
      · left
        have hp1 : T.isAnc e₂.succ (T.parent e₁) = true := by
          rw [← T.isAnc_succ_eq_parent (Ne.symm heq)]; exact h21
        simp [RootedTree.edgeInEdgePath, RootedTree.edgeInPath, hp1, h21, hv2]

/-- Suffix closure of paths toward `r`: if `e ∈ P(a, r)` and `e' ∈ P(e, r)`, then `e' ∈ P(a, r)`. -/
theorem RootedTree.edgeInPath_of_edgeInEdgePath {m : Nat} (T : RootedTree m)
    {a r : Fin (m + 1)} {e e' : Fin m}
    (he : T.edgeInPath a r e = true) (hep : T.edgeInEdgePath e r e' = true) :
    T.edgeInPath a r e' = true := by
  by_cases heq : e' = e
  · subst heq; exact he
  · rw [T.edgeInEdgePath_eq_edgeInPath_farEnd] at hep
    unfold RootedTree.edgeInPath at he hep ⊢
    unfold RootedTree.farEnd at hep
    cases hr : T.isAnc e.succ r
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at he hep
      have ha : T.isAnc e.succ a = true := by cases h : T.isAnc e.succ a <;> simp_all
      cases he'r : T.isAnc e'.succ r
      · simp only [he'r, Bool.bne_false] at hep ⊢
        exact T.isAnc_trans hep ha
      · simp only [he'r, Bool.bne_true] at hep ⊢
        cases hc : T.isAnc e'.succ a
        · rfl
        · exfalso
          rcases T.isAnc_total_of_common hc ha with h1 | h2
          · rw [h1] at hep; cases hep
          · have := T.isAnc_trans h2 he'r; rw [this] at hr; cases hr
    · simp only [hr, Bool.bne_true, ↓reduceIte] at he hep
      have ha : T.isAnc e.succ a = false := by cases h : T.isAnc e.succ a <;> simp_all
      have he'_eq := T.isAnc_succ_eq_parent heq
      cases he'r : T.isAnc e'.succ r
      · simp only [he'r, Bool.bne_false] at hep ⊢
        rw [← he'_eq] at hep
        exfalso; have := T.isAnc_trans hep hr; rw [this] at he'r; cases he'r
      · simp only [he'r, Bool.bne_true] at hep ⊢
        rw [← he'_eq] at hep
        cases hc : T.isAnc e'.succ a
        · rfl
        · exfalso
          rcases T.isAnc_total_of_common he'r hr with h1 | h2
          · rw [h1] at hep; cases hep
          · have := T.isAnc_trans h2 hc; rw [this] at ha; cases ha

/-- Transitivity of `edgeInEdgePath` toward a fixed root `r`. -/
theorem RootedTree.edgeInEdgePath_trans {m : Nat} (T : RootedTree m) {r : Fin (m + 1)}
    {e₁ e₂ e₃ : Fin m}
    (h12 : T.edgeInEdgePath e₁ r e₂ = true) (h23 : T.edgeInEdgePath e₂ r e₃ = true) :
    T.edgeInEdgePath e₁ r e₃ = true := by
  rw [T.edgeInEdgePath_eq_edgeInPath_farEnd] at h12 ⊢
  exact T.edgeInPath_of_edgeInEdgePath h12 h23

/-- Antisymmetry of `edgeInEdgePath` toward a fixed root `r`. -/
theorem RootedTree.edgeInEdgePath_antisymm {m : Nat} (T : RootedTree m) {r : Fin (m + 1)}
    {e₁ e₂ : Fin m}
    (h12 : T.edgeInEdgePath e₁ r e₂ = true) (h21 : T.edgeInEdgePath e₂ r e₁ = true) :
    e₁ = e₂ := by
  by_cases hne : e₁ = e₂
  · exact hne
  · exfalso
    rw [T.edgeInEdgePath_eq_edgeInPath_farEnd] at h12 h21
    unfold RootedTree.edgeInPath RootedTree.farEnd at h12 h21
    have h1 := T.isAnc_succ_eq_parent (Ne.symm hne)
    have h2 := T.isAnc_succ_eq_parent hne
    cases hr1 : T.isAnc e₁.succ r <;> cases hr2 : T.isAnc e₂.succ r
    all_goals simp only [hr1, hr2, Bool.false_eq_true, ↓reduceIte, Bool.bne_false,
      Bool.bne_true] at h12 h21
    · exact hne (Fin.ext (Nat.succ.inj (congrArg Fin.val (T.isAnc_antisymm h21 h12))))
    · rw [← h2] at h21
      have := T.isAnc_trans h21 hr2; rw [this] at hr1; cases hr1
    · rw [← h1] at h12
      have := T.isAnc_trans h12 hr1; rw [this] at hr2; cases hr2
    · rw [← h1] at h12; rw [← h2] at h21
      rcases T.isAnc_total_of_common hr1 hr2 with hc | hc
      · rw [hc] at h21; cases h21
      · rw [hc] at h12; cases h12

/-- Edge `e` lies in the minimal spanning subtree of `terms` iff `terms` meets both sides of `e`. -/
def RootedTree.edgeInSubtree {m : Nat} (T : RootedTree m) (terms : List (Fin (m + 1)))
    (e : Fin m) : Bool :=
  terms.any (fun a => T.isAnc e.succ a) && terms.any (fun b => !(T.isAnc e.succ b))

/-- Vertex `v` lies in the minimal spanning subtree of `terms` iff `v ∈ terms` or `v` is incident
to some edge of `edgeInSubtree T terms`. -/
def RootedTree.vertInSubtree {m : Nat} (T : RootedTree m) (terms : List (Fin (m + 1)))
    (v : Fin (m + 1)) : Bool :=
  terms.any (fun a => a == v) ||
  (List.finRange m).any (fun e =>
    T.edgeInSubtree terms e && ((T.parent e == v) || (e.succ == v)))

/-- For a two-terminal path `[s, t]`, `edgeInSubtree` coincides with `edgeInPath`. -/
theorem RootedTree.edgeInSubtree_pair {m : Nat} (T : RootedTree m)
    (s t : Fin (m + 1)) (e : Fin m) :
    T.edgeInSubtree [s, t] e = T.edgeInPath s t e := by
  unfold RootedTree.edgeInSubtree RootedTree.edgeInPath
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases T.isAnc e.succ s <;> cases T.isAnc e.succ t <;> rfl

/-- Any vertex `v` in the minimal subtree of `terms` has some terminal on the same side of `e`. -/
theorem RootedTree.exists_term_same_side {m : Nat} (T : RootedTree m)
    {terms : List (Fin (m + 1))} {v : Fin (m + 1)} (hv : T.vertInSubtree terms v = true)
    (e : Fin m) :
    ∃ t ∈ terms, T.isAnc e.succ t = T.isAnc e.succ v := by
  unfold RootedTree.vertInSubtree at hv
  rw [Bool.or_eq_true] at hv
  rcases hv with hmem | hedge
  · rcases List.any_eq_true.mp hmem with ⟨a, ha, haeq⟩
    exact ⟨a, ha, by rw [eq_of_beq haeq]⟩
  · rcases List.any_eq_true.mp hedge with ⟨e₀, _, he₀⟩
    rw [Bool.and_eq_true, Bool.or_eq_true] at he₀
    rcases he₀ with ⟨hsub, hinc⟩
    unfold RootedTree.edgeInSubtree at hsub
    rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hsub
    rcases hsub with ⟨⟨a, ha, ha_anc⟩, ⟨b, hb, hb_not⟩⟩
    have hb_false : T.isAnc e₀.succ b = false := by cases h : T.isAnc e₀.succ b <;> simp_all
    cases hside : T.isAnc e.succ v
    · by_cases heq : e = e₀
      · subst heq; exact ⟨b, hb, hb_false⟩
      · cases hanc_e₀ : T.isAnc e.succ e₀.succ
        · cases hrev : T.isAnc e₀.succ e.succ
          · refine ⟨a, ha, ?_⟩
            cases hc : T.isAnc e.succ a
            · rfl
            · exfalso
              rcases T.isAnc_total_of_common hc ha_anc with h1 | h2
              · rw [h1] at hanc_e₀; cases hanc_e₀
              · rw [h2] at hrev; cases hrev
          · refine ⟨b, hb, ?_⟩
            cases hc : T.isAnc e.succ b
            · rfl
            · exfalso; have := T.isAnc_trans hrev hc; rw [this] at hb_false; cases hb_false
        · exfalso
          rcases hinc with hp | hc
          · rw [← eq_of_beq hp] at hside
            rw [T.isAnc_succ_eq_parent heq] at hanc_e₀
            rw [hanc_e₀] at hside; cases hside
          · rw [← eq_of_beq hc] at hside; rw [hanc_e₀] at hside; cases hside
    · refine ⟨a, ha, ?_⟩
      rcases hinc with hp | hc
      · rw [← eq_of_beq hp] at hside
        exact T.isAnc_trans hside (T.isAnc_trans (T.isAnc_parent e₀) ha_anc)
      · rw [← eq_of_beq hc] at hside
        exact T.isAnc_trans hside ha_anc

/-- Path closure of minimal subtrees. -/
theorem RootedTree.edgeInSubtree_of_edgeInPath {m : Nat} (T : RootedTree m)
    {terms : List (Fin (m + 1))} {u v : Fin (m + 1)} {e : Fin m}
    (hu : T.vertInSubtree terms u = true) (hv : T.vertInSubtree terms v = true)
    (hpath : T.edgeInPath u v e = true) : T.edgeInSubtree terms e = true := by
  obtain ⟨t₁, ht₁, h1⟩ := T.exists_term_same_side hu e
  obtain ⟨t₂, ht₂, h2⟩ := T.exists_term_same_side hv e
  unfold RootedTree.edgeInSubtree
  unfold RootedTree.edgeInPath at hpath
  rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
  cases hsu : T.isAnc e.succ u <;> cases hsv : T.isAnc e.succ v
  all_goals simp [hsu, hsv] at hpath
  · exact ⟨⟨t₂, ht₂, by rw [h2, hsv]⟩, ⟨t₁, ht₁, by rw [h1, hsu]; rfl⟩⟩
  · exact ⟨⟨t₁, ht₁, by rw [h1, hsu]⟩, ⟨t₂, ht₂, by rw [h2, hsv]; rfl⟩⟩

/-- Edge-path closure of minimal subtrees. -/
theorem RootedTree.edgeInSubtree_of_edgeInEdgePath {m : Nat} (T : RootedTree m)
    {terms : List (Fin (m + 1))} {e e' : Fin m} {v : Fin (m + 1)}
    (he : T.edgeInSubtree terms e = true) (hv : T.vertInSubtree terms v = true)
    (hep : T.edgeInEdgePath e v e' = true) : T.edgeInSubtree terms e' = true := by
  unfold RootedTree.edgeInEdgePath at hep
  rw [Bool.or_eq_true] at hep
  rcases hep with heq | hboth
  · rw [eq_of_beq heq]; exact he
  · rw [Bool.and_eq_true] at hboth
    have hvc : T.vertInSubtree terms e.succ = true := by
      unfold RootedTree.vertInSubtree; rw [Bool.or_eq_true]; right
      rw [List.any_eq_true]; exact ⟨e, List.mem_finRange e, by simp [he]⟩
    exact T.edgeInSubtree_of_edgeInPath hvc hv hboth.2

/-- Every terminal in `terms` lies in `vertInSubtree T terms`. -/
theorem RootedTree.vertInSubtree_of_mem {m : Nat} (T : RootedTree m)
    {terms : List (Fin (m + 1))} {a : Fin (m + 1)} (ha : a ∈ terms) :
    T.vertInSubtree terms a = true := by
  unfold RootedTree.vertInSubtree; rw [Bool.or_eq_true]; left
  rw [List.any_eq_true]; exact ⟨a, ha, by simp⟩

/-- When a minimal subtree spans arbitrary root `r`, `e` lies in it iff `e ∈ P(a, r)` for some
terminal `a ∈ terms`. -/
theorem RootedTree.edgeInSubtree_iff_of_vert {m : Nat} (T : RootedTree m)
    {terms : List (Fin (m + 1))} {r : Fin (m + 1)} (hr : T.vertInSubtree terms r = true)
    (e : Fin m) :
    T.edgeInSubtree terms e = true ↔ ∃ a ∈ terms, T.edgeInPath a r e = true := by
  constructor
  · intro he
    unfold RootedTree.edgeInSubtree at he
    rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at he
    rcases he with ⟨⟨a, ha, hta⟩, ⟨b, hb, hfb⟩⟩
    have hbf : T.isAnc e.succ b = false := by cases h : T.isAnc e.succ b <;> simp_all
    cases hsr : T.isAnc e.succ r
    · exact ⟨a, ha, by simp [RootedTree.edgeInPath, hta, hsr]⟩
    · exact ⟨b, hb, by simp [RootedTree.edgeInPath, hbf, hsr]⟩
  · rintro ⟨a, ha, hp⟩
    exact T.edgeInSubtree_of_edgeInPath (T.vertInSubtree_of_mem ha) hr hp

/-! ## Section 3: `k-TreePacking`, `UFP-tree`, Blocking Sets, `Compact-LP`, & `Dual-LP` -/

/-- A general `k-TreePacking` instance on a rooted tree `T` with `m` edges and `n` subtree tasks. -/
structure TreePackingInst where
  -- Number of edges in the host tree.
  m : Nat
  -- Number of tasks.
  n : Nat
  -- Upper bound on the number of terminals per task.
  k : Nat
  -- Host rooted tree on `m + 1` vertices and `m` edges.
  tree : RootedTree m
  -- Nonnegative rational capacity `c_e` of each edge `e`.
  cap : Fin m → Rat
  -- Proof that every edge capacity is nonnegative.
  cap_nonneg : ∀ e, 0 ≤ cap e
  -- Terminal vertex list defining each task's minimal spanning subtree `T_i`.
  terminals : Fin n → List (Fin (m + 1))
  -- Every task has at least one terminal vertex.
  terminals_nonempty : ∀ i, terminals i ≠ []
  -- Every task has at most `k` terminals.
  terminals_le_k : ∀ i, (terminals i).length ≤ k
  -- Nonnegative rational demand `d_i` of each task `i`.
  demand : Fin n → Rat
  -- Proof that every task demand is nonnegative.
  demand_nonneg : ∀ i, 0 ≤ demand i
  -- Nonnegative rational weight `w_i` of each task `i`.
  weight : Fin n → Rat
  -- Proof that every task weight is nonnegative.
  weight_nonneg : ∀ i, 0 ≤ weight i

/-- A `UFP-tree` instance on a rooted tree `T` (`k = 2` special case with endpoints `s_i, t_i`). -/
structure UFPTreeInst where
  -- Number of edges in the host tree.
  m : Nat
  -- Number of path tasks.
  n : Nat
  -- Host rooted tree on `m + 1` vertices and `m` edges.
  tree : RootedTree m
  -- Nonnegative edge capacities.
  cap : Fin m → Rat
  -- Nonnegativity of capacities.
  cap_nonneg : ∀ e, 0 ≤ cap e
  -- First endpoint `s_i` of task `i`.
  s : Fin n → Fin (m + 1)
  -- Second endpoint `t_i` of task `i`.
  t : Fin n → Fin (m + 1)
  -- Nonnegative task demands.
  demand : Fin n → Rat
  -- Nonnegativity of demands.
  demand_nonneg : ∀ i, 0 ≤ demand i
  -- Nonnegative task weights.
  weight : Fin n → Rat
  -- Nonnegativity of weights.
  weight_nonneg : ∀ i, 0 ≤ weight i

/-- Canonical embedding of `UFPTreeInst` into `TreePackingInst` with `k = 2`. -/
def UFPTreeInst.toTreePacking (U : UFPTreeInst) : TreePackingInst where
  m := U.m; n := U.n; k := 2; tree := U.tree; cap := U.cap; cap_nonneg := U.cap_nonneg
  terminals i := [U.s i, U.t i]
  terminals_nonempty _ := by simp
  terminals_le_k _ := by simp
  demand := U.demand; demand_nonneg := U.demand_nonneg
  weight := U.weight; weight_nonneg := U.weight_nonneg

/-- Edge membership `e ∈ span(i)` in a `TreePackingInst`. -/
def TreePackingInst.span (I : TreePackingInst) (i : Fin I.n) (e : Fin I.m) : Bool :=
  I.tree.edgeInSubtree (I.terminals i) e

/-- Vertex membership `v ∈ T_i` in a `TreePackingInst`. -/
def TreePackingInst.spansVert (I : TreePackingInst) (i : Fin I.n) (v : Fin (I.m + 1)) : Bool :=
  I.tree.vertInSubtree (I.terminals i) v

/-- For a `UFPTreeInst`, `span` agrees with `edgeInPath (s i) (t i)`. -/
theorem UFPTreeInst.toTreePacking_span (U : UFPTreeInst) (i : Fin U.n) (e : Fin U.m) :
    U.toTreePacking.span i e = U.tree.edgeInPath (U.s i) (U.t i) e :=
  U.tree.edgeInSubtree_pair (U.s i) (U.t i) e

/-- Every singleton `{i}` fits on every edge of `span(i)`. -/
def TreePackingInst.IsSingletonFeasible (I : TreePackingInst) : Prop :=
  ∀ i e, I.span i e = true → I.demand i ≤ I.cap e

/-- All tasks in `I` span a common vertex `r`. -/
def TreePackingInst.IsIntersectingAt (I : TreePackingInst) (r : Fin (I.m + 1)) : Prop :=
  ∀ i, I.spansVert i r = true

/-- All tasks in `I` have unit weight `w_i = 1`. -/
def TreePackingInst.IsUnitWeight (I : TreePackingInst) : Prop :=
  ∀ i, I.weight i = 1

/-- Demand load placed on edge `e` by a Boolean subset of tasks `S`. -/
def TreePackingInst.subsetLoad (I : TreePackingInst) (S : Fin I.n → Bool) (e : Fin I.m) : Rat :=
  ratListSum (List.finRange I.n) (fun i => if S i && I.span i e then I.demand i else 0)

/-- Integer feasibility of a Boolean subset of tasks `S`. -/
def TreePackingInst.FeasibleSubset (I : TreePackingInst) (S : Fin I.n → Bool) : Prop :=
  ∀ e, I.subsetLoad S e ≤ I.cap e

/-- Decidable Boolean check for `FeasibleSubset`. -/
def TreePackingInst.isFeasibleBool (I : TreePackingInst) (S : Fin I.n → Bool) : Bool :=
  (List.finRange I.m).all (fun e => decide (I.subsetLoad S e ≤ I.cap e))

/-- `isFeasibleBool` reflects `FeasibleSubset`. -/
theorem TreePackingInst.isFeasibleBool_eq_true (I : TreePackingInst) (S : Fin I.n → Bool) :
    I.isFeasibleBool S = true ↔ I.FeasibleSubset S := by
  unfold TreePackingInst.isFeasibleBool TreePackingInst.FeasibleSubset
  simp [List.all_eq_true]

/-- Total weight `∑_{i ∈ S} w_i` of a Boolean subset of tasks `S`. -/
def TreePackingInst.totalWeight (I : TreePackingInst) (S : Fin I.n → Bool) : Rat :=
  ratListSum (List.finRange I.n) (fun i => if S i then I.weight i else 0)

/-- Objective value `∑_i w_i * x_i` of a fractional vector `x`. -/
def TreePackingInst.lpObj (I : TreePackingInst) (x : Fin I.n → Rat) : Rat :=
  ratListSum (List.finRange I.n) (fun i => I.weight i * x i)

/-- Indicator vector `x_i ∈ {0, 1}` of a Boolean mask `S`. -/
def indVec {n : Nat} (S : Fin n → Bool) (i : Fin n) : Rat :=
  if S i then 1 else 0

/-- `lpObj` on `indVec S` equals `totalWeight I S`. -/
theorem TreePackingInst.lpObj_indVec (I : TreePackingInst) (S : Fin I.n → Bool) :
    I.lpObj (indVec S) = I.totalWeight S :=
  ratListSum_congr fun i _ => by unfold indVec; cases S i <;> simp

/-- For unit-weight instances, `totalWeight I S` equals `(maskCard S : Rat)`. -/
theorem TreePackingInst.totalWeight_unit (I : TreePackingInst) (hu : I.IsUnitWeight)
    (S : Fin I.n → Bool) : I.totalWeight S = (maskCard S : Rat) := by
  rw [maskCard_ratCast]
  exact ratListSum_congr fun i _ => by cases S i <;> simp [hu i]

/-- For unit-weight instances, `lpObj I x` equals `ratListSum (List.finRange I.n) x`. -/
theorem TreePackingInst.lpObj_unit (I : TreePackingInst) (hu : I.IsUnitWeight)
    (x : Fin I.n → Rat) : I.lpObj x = ratListSum (List.finRange I.n) x :=
  ratListSum_congr fun i _ => by simp [hu i]

/-- Pairwise feasibility of two tasks `i` and `j`. -/
def TreePackingInst.PairFeasible (I : TreePackingInst) (i j : Fin I.n) : Prop :=
  ∀ e, I.span i e = true → I.span j e = true → I.demand i + I.demand j ≤ I.cap e

/-- Any two distinct tasks in a feasible subset `S` are pair-feasible. -/
theorem TreePackingInst.pairFeasible_of_feasibleSubset (I : TreePackingInst)
    {S : Fin I.n → Bool} (hS : I.FeasibleSubset S) {i j : Fin I.n}
    (hi : S i = true) (hj : S j = true) (hne : i ≠ j) : I.PairFeasible i j := by
  intro e hei hej
  have hle := pair_le_ratListSum (List.nodup_finRange I.n)
    (f := fun t => if S t && I.span t e then I.demand t else 0)
    (fun t _ => by cases S t && I.span t e <;> simp [I.demand_nonneg t])
    (List.mem_finRange i) (List.mem_finRange j) hne
  simp only [hi, hj, hei, hej, Bool.and_self, ↓reduceIte] at hle
  exact Rat.le_trans hle (hS e)

/-- A Boolean subset `S` is a pairwise infeasible clique if no two distinct tasks in `S` are
pair-feasible. -/
def TreePackingInst.PairwiseInfeasibleClique (I : TreePackingInst) (S : Fin I.n → Bool) : Prop :=
  ∀ i j, S i = true → S j = true → i ≠ j → ¬ I.PairFeasible i j

/-- Computable `rank(S)`: maximum cardinality of a feasible subset `M ⊆ S`. -/
def TreePackingInst.rank (I : TreePackingInst) (S : Fin I.n → Bool) : Nat :=
  (allMasks I.n).foldl (fun acc M =>
    if (List.finRange I.n).all (fun i => !M i || S i) && I.isFeasibleBool M then
      Nat.max acc (maskCard M)
    else acc) 0

private theorem foldl_max_ge {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) (acc : Nat) :
    acc ≤ l.foldl (fun a x => if p x then Nat.max a (f x) else a) acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
      simp only [List.foldl_cons]; cases p x
      · exact ih acc
      · exact Nat.le_trans (Nat.le_max_left acc (f x)) (ih _)

private theorem le_foldl_max {α : Type} {l : List α} {p : α → Bool} {f : α → Nat}
    {x : α} (hx : x ∈ l) (hp : p x = true) (acc : Nat) :
    f x ≤ l.foldl (fun a y => if p y then Nat.max a (f y) else a) acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y l ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hl
      · simp only [hp, ↓reduceIte]; exact Nat.le_trans (Nat.le_max_right acc (f x)) (foldl_max_ge l p f _)
      · cases p y <;> exact ih hl _

private theorem foldl_max_le {α : Type} {l : List α} {p : α → Bool} {f : α → Nat} {B acc : Nat}
    (hacc : acc ≤ B) (hall : ∀ x ∈ l, p x = true → f x ≤ B) :
    l.foldl (fun a y => if p y then Nat.max a (f y) else a) acc ≤ B := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons y l ih =>
      simp only [List.foldl_cons]; cases hy : p y
      · exact ih hacc fun x hx => hall x (List.mem_cons_of_mem y hx)
      · exact ih (Nat.max_le.mpr ⟨hacc, hall y List.mem_cons_self hy⟩)
          fun x hx => hall x (List.mem_cons_of_mem y hx)

/-- Every feasible subset `M ⊆ S` has `maskCard M ≤ I.rank S`. -/
theorem TreePackingInst.le_rank_of_feasible (I : TreePackingInst) {S M : Fin I.n → Bool}
    (hsub : ∀ i, M i = true → S i = true) (hfeas : I.FeasibleSubset M) :
    maskCard M ≤ I.rank S := by
  unfold TreePackingInst.rank; apply le_foldl_max (mem_allMasks M)
  rw [Bool.and_eq_true, List.all_eq_true, I.isFeasibleBool_eq_true]
  exact ⟨fun i _ => by cases hMi : M i <;> simp [hsub i, hMi], hfeas⟩

/-- Upper bound on `rank S`: if every feasible `M ⊆ S` has `maskCard M ≤ B`, then `I.rank S ≤ B`. -/
theorem TreePackingInst.rank_le_of_forall (I : TreePackingInst) {S : Fin I.n → Bool} {B : Nat}
    (h : ∀ M, (∀ i, M i = true → S i = true) → I.FeasibleSubset M → maskCard M ≤ B) :
    I.rank S ≤ B := by
  unfold TreePackingInst.rank
  refine foldl_max_le (Nat.zero_le B) fun M _ hM => ?_
  rw [Bool.and_eq_true, List.all_eq_true, I.isFeasibleBool_eq_true] at hM
  exact h M (fun i hMi => by have hi := hM.1 i (List.mem_finRange i); simp [hMi] at hi; exact hi) hM.2

/-- Computable optimal integer weight `optIntWeight I`. -/
def TreePackingInst.optIntWeight (I : TreePackingInst) : Rat :=
  (allMasks I.n).foldl (fun acc M =>
    if I.isFeasibleBool M then max acc (I.totalWeight M) else acc) 0

private theorem rat_foldl_max_ge {α : Type} (l : List α) (p : α → Bool) (f : α → Rat) (acc : Rat) :
    acc ≤ l.foldl (fun a x => if p x then max a (f x) else a) acc := by
  induction l generalizing acc with
  | nil => exact Rat.le_refl
  | cons x l ih =>
      simp only [List.foldl_cons]; cases p x
      · exact ih acc
      · refine Rat.le_trans ?_ (ih (max acc (f x)))
        rw [Rat.max_def]; split <;> first | assumption | exact Rat.le_refl

private theorem rat_le_foldl_max {α : Type} {l : List α} {p : α → Bool} {f : α → Rat}
    {x : α} (hx : x ∈ l) (hp : p x = true) (acc : Rat) :
    f x ≤ l.foldl (fun a y => if p y then max a (f y) else a) acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y l ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hl
      · simp only [hp, ↓reduceIte]
        refine Rat.le_trans ?_ (rat_foldl_max_ge l p f _)
        rw [Rat.max_def]; split
        · exact Rat.le_refl
        · next h => exact Rat.le_of_lt (Rat.not_le.mp h)
      · cases p y <;> exact ih hl _

private theorem rat_foldl_max_le {α : Type} {l : List α} {p : α → Bool} {f : α → Rat}
    {B acc : Rat} (hacc : acc ≤ B) (hall : ∀ x ∈ l, p x = true → f x ≤ B) :
    l.foldl (fun a y => if p y then max a (f y) else a) acc ≤ B := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons y l ih =>
      simp only [List.foldl_cons]; cases hy : p y
      · exact ih hacc fun x hx => hall x (List.mem_cons_of_mem y hx)
      · refine ih (by rw [Rat.max_def]; by_cases h : acc ≤ f y <;> simp [h, hacc, hall y List.mem_cons_self hy])
          fun x hx => hall x (List.mem_cons_of_mem y hx)

/-- Every feasible subset `M` has weight at most `I.optIntWeight`. -/
theorem TreePackingInst.totalWeight_le_optIntWeight (I : TreePackingInst) {M : Fin I.n → Bool}
    (hM : I.FeasibleSubset M) : I.totalWeight M ≤ I.optIntWeight := by
  unfold TreePackingInst.optIntWeight
  exact rat_le_foldl_max (mem_allMasks M) ((I.isFeasibleBool_eq_true M).mpr hM) 0

/-- If every feasible subset has weight `≤ B` (with `0 ≤ B`), then `I.optIntWeight ≤ B`. -/
theorem TreePackingInst.optIntWeight_le_of_forall (I : TreePackingInst) {B : Rat} (hB : 0 ≤ B)
    (h : ∀ M, I.FeasibleSubset M → I.totalWeight M ≤ B) : I.optIntWeight ≤ B := by
  unfold TreePackingInst.optIntWeight
  exact rat_foldl_max_le hB fun M _ hM => h M ((I.isFeasibleBool_eq_true M).mp hM)

/-- **Definition 2 / Appendix B:** Blocking set `C(i, v, a)` for task `i`, vertex `v ∈ T_i`, and
terminal `a ∈ terminals i`. -/
def TreePackingInst.inBlockingSet (I : TreePackingInst) (i : Fin I.n) (v a : Fin (I.m + 1))
    (j : Fin I.n) : Bool :=
  decide (j = i) ||
  (I.spansVert j v && decide (I.demand i ≤ I.demand j) &&
   (List.finRange I.m).any (fun e =>
     I.tree.edgeInPath a v e && I.span j e && decide (I.cap e < I.demand i + I.demand j)))

/-- **Lemma 3 (UFP-tree) & Appendix B (k-TreePacking):** Every blocking set `C(i, v, a)` is a
pairwise infeasible clique. -/
theorem TreePackingInst.lemma3_blockingSet_pairwise_infeasible (I : TreePackingInst)
    {i : Fin I.n} {v a : Fin (I.m + 1)}
    (hv : I.spansVert i v = true) (ha : a ∈ I.terminals i) :
    I.PairwiseInfeasibleClique (I.inBlockingSet i v a) := by
  intro j₁ j₂ hj₁ hj₂ hne hfeas
  have hmem_i : ∀ {j : Fin I.n}, I.inBlockingSet i v a j = true → j ≠ i →
      I.spansVert j v = true ∧ I.demand i ≤ I.demand j ∧
      ∃ e : Fin I.m, I.tree.edgeInPath a v e = true ∧ I.span j e = true ∧
        I.cap e < I.demand i + I.demand j := by
    intro j hj hji
    unfold TreePackingInst.inBlockingSet at hj
    simp only [hji, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_finRange, true_and] at hj
    rcases hj with ⟨⟨hsv, hle⟩, ⟨e, ⟨he1, he2⟩, hlt⟩⟩
    exact ⟨hsv, hle, e, he1, he2, hlt⟩
  by_cases h1i : j₁ = i
  · subst h1i
    obtain ⟨_, _, e, hpath, hspan2, hlt⟩ := hmem_i hj₂ (Ne.symm hne)
    have hspan1 := I.tree.edgeInSubtree_of_edgeInPath (I.tree.vertInSubtree_of_mem ha) hv hpath
    exact Rat.not_le.mpr hlt (hfeas e hspan1 hspan2)
  · by_cases h2i : j₂ = i
    · subst h2i
      obtain ⟨_, _, e, hpath, hspan1, hlt⟩ := hmem_i hj₁ h1i
      have hspan2 := I.tree.edgeInSubtree_of_edgeInPath (I.tree.vertInSubtree_of_mem ha) hv hpath
      have hlt' : I.cap e < I.demand j₁ + I.demand j₂ := by rwa [Rat.add_comm] at hlt
      exact Rat.not_le.mpr hlt' (hfeas e hspan1 hspan2)
    · obtain ⟨hsv1, hd1, e₁, hp1, hsp1, hlt1⟩ := hmem_i hj₁ h1i
      obtain ⟨hsv2, hd2, e₂, hp2, hsp2, hlt2⟩ := hmem_i hj₂ h2i
      rcases I.tree.edgeInPath_pair_ordered hp1 hp2 with h12 | h21
      · have hj1_e2 := I.tree.edgeInSubtree_of_edgeInEdgePath hsp1 hsv1 h12
        exact Rat.not_le.mpr (rat_lt_of_lt_of_le hlt2 (Rat.add_le_add_right.mpr hd1))
          (hfeas e₂ hj1_e2 hsp2)
      · have hj2_e1 := I.tree.edgeInSubtree_of_edgeInEdgePath hsp2 hsv2 h21
        have hsum : I.cap e₁ < I.demand j₁ + I.demand j₂ := by
          have h1 := (Rat.add_le_add_right (c := I.demand j₁)).mpr hd2
          rw [Rat.add_comm (I.demand j₂)] at h1
          exact rat_lt_of_lt_of_le hlt1 h1
        exact Rat.not_le.mpr hsum (hfeas e₁ hsp1 hj2_e1)

/-- Any pairwise infeasible clique `S` has `rank(S) ≤ 1`. -/
theorem TreePackingInst.rank_le_one_of_clique (I : TreePackingInst) {S : Fin I.n → Bool}
    (hclique : I.PairwiseInfeasibleClique S) : I.rank S ≤ 1 := by
  refine I.rank_le_of_forall fun M hsub hfeas => ?_
  by_cases h0 : maskCard M = 0
  · omega
  · have hex : ∃ i : Fin I.n, M i = true := by
      cases hall : (List.finRange I.n).any M
      · exfalso
        have hzero : ((maskCard M : Nat) : Rat) = 0 := by
          rw [maskCard_ratCast]
          refine ratListSum_eq_zero_of_forall fun i _ => ?_
          cases hMi : M i
          · rfl
          · exfalso
            have : (List.finRange I.n).any M = true :=
              List.any_eq_true.mpr ⟨i, List.mem_finRange i, hMi⟩
            rw [this] at hall; cases hall
        exact h0 (Rat.natCast_eq_zero_iff.mp hzero)
      · rcases List.any_eq_true.mp hall with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    rcases hex with ⟨i₀, hi₀⟩
    have huniq : ∀ j : Fin I.n, M j = true → j = i₀ := fun j hj => by
      by_cases hne : j = i₀
      · exact hne
      · exact absurd (I.pairFeasible_of_feasibleSubset hfeas hj hi₀ hne)
          (hclique j i₀ (hsub j hj) (hsub i₀ hi₀) hne)
    have hle := maskCard_le_of_imp (S := M) (T := fun j => decide (j = i₀)) fun j hj => by
      simp [huniq j hj]
    rwa [maskCard_singleton i₀] at hle

/-- **Lemma 19 (`Appendix B`):** Every blocking set `C(i, v, a)` has `rank(C(i, v, a)) ≤ 1`. -/
theorem TreePackingInst.lemma19_blockingSet_rank_le_one (I : TreePackingInst)
    {i : Fin I.n} {v a : Fin (I.m + 1)}
    (hv : I.spansVert i v = true) (ha : a ∈ I.terminals i) :
    I.rank (I.inBlockingSet i v a) ≤ 1 :=
  I.rank_le_one_of_clique (I.lemma3_blockingSet_pairwise_infeasible hv ha)

/-- Natural LP relaxation `Nat-LP` (`p. 266`). -/
structure NatLPFeasible (I : TreePackingInst) (x : Fin I.n → Rat) : Prop where
  -- Lower bound `0 ≤ x_i`.
  x_nonneg : ∀ i, 0 ≤ x i
  -- Upper bound `x_i ≤ 1`.
  x_le_one : ∀ i, x i ≤ 1
  -- Edge capacity constraints `∑_{i : e ∈ span(i)} d_i x_i ≤ c_e`.
  cap_le : ∀ e, ratListSum (List.finRange I.n)
    (fun i => if I.span i e then I.demand i * x i else 0) ≤ I.cap e

/-- Polynomial-size LP relaxation `Compact-LP` (`p. 269` & `Appendix B`). -/
structure CompactLPFeasible (I : TreePackingInst) (x : Fin I.n → Rat) : Prop extends
    NatLPFeasible I x where
  -- Blocking-set clique constraints `∑_{j ∈ C(i, v, a)} x_j ≤ 1`.
  blocking_le : ∀ (i : Fin I.n) (v a : Fin (I.m + 1)),
    I.spansVert i v = true → a ∈ I.terminals i →
    ratListSum (List.finRange I.n) (fun j => if I.inBlockingSet i v a j then x j else 0) ≤ 1

/-- Strong `Rank-LP` relaxation (`p. 269` & `Appendix B`). -/
structure RankLPFeasible (I : TreePackingInst) (x : Fin I.n → Rat) : Prop extends
    NatLPFeasible I x where
  -- Rank constraint `∑_{i ∈ S} x_i ≤ rank(S)` for every intersecting task set `S`.
  rank_le : ∀ (S : Fin I.n → Bool),
    (∃ r : Fin (I.m + 1), ∀ i, S i = true → I.spansVert i r = true) →
    ratListSum (List.finRange I.n) (fun i => if S i then x i else 0) ≤ (I.rank S : Rat)

/-- Every feasible integer subset `S` embeds as a `Compact-LP`-feasible indicator `indVec S`. -/
theorem TreePackingInst.feasibleSubset_to_compactLP (I : TreePackingInst)
    {S : Fin I.n → Bool} (hS : I.FeasibleSubset S) : CompactLPFeasible I (indVec S) where
  x_nonneg i := by unfold indVec; cases S i <;> decide
  x_le_one i := by unfold indVec; cases S i <;> decide
  cap_le e := by
    have heq : ratListSum (List.finRange I.n)
        (fun i => if I.span i e then I.demand i * indVec S i else 0) = I.subsetLoad S e :=
      ratListSum_congr fun i _ => by unfold indVec; cases S i <;> cases I.span i e <;> simp
    rw [heq]; exact hS e
  blocking_le i v a hv ha := by
    let M : Fin I.n → Bool := fun j => S j && I.inBlockingSet i v a j
    have hM_feas : I.FeasibleSubset M := fun e =>
      Rat.le_trans (ratListSum_gate_le (fun j _ hj => by
        simp only [M, Bool.and_eq_true] at hj ⊢; exact ⟨hj.1.1, hj.2⟩)
        (fun j _ => I.demand_nonneg j)) (hS e)
    have hcard : maskCard M ≤ 1 := Nat.le_trans
      (I.le_rank_of_feasible (fun j hj => by simp only [M, Bool.and_eq_true] at hj; exact hj.2) hM_feas)
      (I.lemma19_blockingSet_rank_le_one hv ha)
    have hsum : ratListSum (List.finRange I.n)
        (fun j => if I.inBlockingSet i v a j then indVec S j else 0) = ((maskCard M : Nat) : Rat) := by
      rw [maskCard_ratCast]
      exact ratListSum_congr fun j _ => by
        unfold indVec M; cases S j <;> cases I.inBlockingSet i v a j <;> simp
    rw [hsum]; exact Rat.natCast_le_natCast.mpr hcard

/-- Canonical `O(n · m · k)` enumeration of valid blocking-set triples `(i, v, a)`. -/
def TreePackingInst.validBlockingTriples (I : TreePackingInst) :
    List (Fin I.n × Fin (I.m + 1) × Fin (I.m + 1)) :=
  (List.finRange I.n).flatMap fun i =>
    ((List.finRange (I.m + 1)).filter (fun v => I.spansVert i v)).flatMap fun v =>
      (I.terminals i).map fun a => (i, v, a)

/-- Membership characterization for `validBlockingTriples`. -/
theorem TreePackingInst.mem_validBlockingTriples (I : TreePackingInst)
    (t : Fin I.n × Fin (I.m + 1) × Fin (I.m + 1)) :
    t ∈ I.validBlockingTriples ↔ I.spansVert t.1 t.2.1 = true ∧ t.2.2 ∈ I.terminals t.1 := by
  rcases t with ⟨i, v, a⟩
  unfold TreePackingInst.validBlockingTriples
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i', v', hv', a', ha', rfl, rfl, rfl⟩; exact ⟨hv', ha'⟩
  · rintro ⟨hv, ha⟩; exact ⟨i, v, hv, a, ha, rfl, rfl, rfl⟩

/-- `validBlockingTriples I` has length at most `n * ((m + 1) * k)` (`O(n · m · k)` constraints). -/
theorem TreePackingInst.validBlockingTriples_length_le (I : TreePackingInst) :
    I.validBlockingTriples.length ≤ I.n * ((I.m + 1) * I.k) := by
  have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α β l f B hf
    induction l with
    | nil => simp
    | cons x l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (l.length * B) B]
        exact Nat.add_le_add (hf x List.mem_cons_self)
          (ih (fun y hy => hf y (List.mem_cons_of_mem x hy)))
  unfold TreePackingInst.validBlockingTriples
  refine Nat.le_trans (hflat _ _ ((I.m + 1) * I.k) fun i _ => ?_) (by simp [List.length_finRange])
  refine Nat.le_trans (hflat _ _ I.k fun _ _ => by rw [List.length_map]; exact I.terminals_le_k i) ?_
  have hfl : ((List.finRange (I.m + 1)).filter (fun v => I.spansVert i v)).length ≤ I.m + 1 := by
    simpa [List.length_finRange] using List.length_filter_le (fun v => I.spansVert i v)
      (List.finRange (I.m + 1))
  exact Nat.mul_le_mul_right I.k hfl

/-- Exact LP dual `Dual-LP` of unit-weight `Compact-LP` (`Section 2.1`, eq. `(4)`). -/
structure DualLPFeasible (I : TreePackingInst)
    (y : Fin I.m → Rat)
    (z : Fin I.n × Fin (I.m + 1) × Fin (I.m + 1) → Rat)
    (z' : Fin I.n → Rat) : Prop where
  -- Nonnegativity `y_e ≥ 0`.
  y_nonneg : ∀ e, 0 ≤ y e
  -- Nonnegativity `z_C ≥ 0`.
  z_nonneg : ∀ t, 0 ≤ z t
  -- Nonnegativity `z'_i ≥ 0`.
  z'_nonneg : ∀ i, 0 ≤ z' i
  -- Dual covering constraint `(4)` for every task `i`.
  dual_cover : ∀ i : Fin I.n,
    1 ≤ ratListSum (List.finRange I.m) (fun e => if I.span i e then I.demand i * y e else 0) +
        ratListSum I.validBlockingTriples
          (fun t => if I.inBlockingSet t.1 t.2.1 t.2.2 i then z t else 0) +
        z' i

/-- Objective value `∑ c_e y_e + ∑ z_C + ∑ z'_i` of `Dual-LP`. -/
def TreePackingInst.dualObj (I : TreePackingInst)
    (y : Fin I.m → Rat)
    (z : Fin I.n × Fin (I.m + 1) × Fin (I.m + 1) → Rat)
    (z' : Fin I.n → Rat) : Rat :=
  ratListSum (List.finRange I.m) (fun e => I.cap e * y e) +
  ratListSum I.validBlockingTriples z +
  ratListSum (List.finRange I.n) z'

/-- **Algebraic Weak Duality (`Compact-LP ≤ Dual-LP`):** For unit-weight `I`, every feasible
primal `x` has `lpObj I x ≤ dualObj I y z z'`, proved directly via `ratListSum_swap`. -/
theorem TreePackingInst.compactLP_weak_duality (I : TreePackingInst) (hu : I.IsUnitWeight)
    {x : Fin I.n → Rat} {y : Fin I.m → Rat}
    {z : Fin I.n × Fin (I.m + 1) × Fin (I.m + 1) → Rat} {z' : Fin I.n → Rat}
    (hp : CompactLPFeasible I x) (hd : DualLPFeasible I y z z') :
    I.lpObj x ≤ I.dualObj y z z' := by
  rw [I.lpObj_unit hu]
  let f1 : Fin I.n → Rat := fun i =>
    ratListSum (List.finRange I.m) (fun e => if I.span i e then I.demand i * y e else 0)
  let f2 : Fin I.n → Rat := fun i =>
    ratListSum I.validBlockingTriples (fun t => if I.inBlockingSet t.1 t.2.1 t.2.2 i then z t else 0)
  have hstep1 : ratListSum (List.finRange I.n) x ≤
      ratListSum (List.finRange I.n) (fun i => x i * f1 i) +
      ratListSum (List.finRange I.n) (fun i => x i * f2 i) +
      ratListSum (List.finRange I.n) (fun i => x i * z' i) := by
    rw [← ratListSum_add, ← ratListSum_add]
    refine ratListSum_le_ratListSum fun i _ => ?_
    have hmul := Rat.mul_le_mul_of_nonneg_left (hd.dual_cover i) (hp.x_nonneg i)
    simpa only [Rat.mul_one, Rat.mul_add] using hmul
  have hterm1 : ratListSum (List.finRange I.n) (fun i => x i * f1 i) ≤
      ratListSum (List.finRange I.m) (fun e => I.cap e * y e) := by
    have ha : ratListSum (List.finRange I.n) (fun i => x i * f1 i) =
        ratListSum (List.finRange I.n) (fun i => ratListSum (List.finRange I.m)
          (fun e => if I.span i e then (I.demand i * x i) * y e else 0)) :=
      ratListSum_congr fun i _ => by
        rw [ratListSum_mul_left]; refine ratListSum_congr fun e _ => ?_
        cases I.span i e
        · simp
        · simp only [↓reduceIte]; rw [← Rat.mul_assoc, Rat.mul_comm (x i) (I.demand i)]
    rw [ha, ratListSum_swap]
    refine ratListSum_le_ratListSum fun e _ => ?_
    have he : ratListSum (List.finRange I.n)
        (fun i => if I.span i e then (I.demand i * x i) * y e else 0) =
        ratListSum (List.finRange I.n) (fun i => if I.span i e then I.demand i * x i else 0) * y e := by
      rw [ratListSum_mul_right]; exact ratListSum_congr fun i _ => by cases I.span i e <;> simp
    rw [he]; exact Rat.mul_le_mul_of_nonneg_right (hp.cap_le e) (hd.y_nonneg e)
  have hterm2 : ratListSum (List.finRange I.n) (fun i => x i * f2 i) ≤
      ratListSum I.validBlockingTriples z := by
    have ha : ratListSum (List.finRange I.n) (fun i => x i * f2 i) =
        ratListSum (List.finRange I.n) (fun i => ratListSum I.validBlockingTriples
          (fun t => if I.inBlockingSet t.1 t.2.1 t.2.2 i then x i * z t else 0)) :=
      ratListSum_congr fun i _ => by
        rw [ratListSum_mul_left]
        exact ratListSum_congr fun t _ => by cases I.inBlockingSet t.1 t.2.1 t.2.2 i <;> simp
    rw [ha, ratListSum_swap]
    refine ratListSum_le_ratListSum fun t ht => ?_
    have he : ratListSum (List.finRange I.n)
        (fun i => if I.inBlockingSet t.1 t.2.1 t.2.2 i then x i * z t else 0) =
        ratListSum (List.finRange I.n)
          (fun i => if I.inBlockingSet t.1 t.2.1 t.2.2 i then x i else 0) * z t := by
      rw [ratListSum_mul_right]
      exact ratListSum_congr fun i _ => by cases I.inBlockingSet t.1 t.2.1 t.2.2 i <;> simp
    rw [he]; obtain ⟨hv, ha'⟩ := (I.mem_validBlockingTriples t).mp ht
    simpa [Rat.one_mul] using
      Rat.mul_le_mul_of_nonneg_right (hp.blocking_le t.1 t.2.1 t.2.2 hv ha') (hd.z_nonneg t)
  have hterm3 : ratListSum (List.finRange I.n) (fun i => x i * z' i) ≤
      ratListSum (List.finRange I.n) z' :=
    ratListSum_le_ratListSum fun i _ => by
      simpa [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right (hp.x_le_one i) (hd.z'_nonneg i)
  exact Rat.le_trans hstep1 (rat_add_le_add (rat_add_le_add hterm1 hterm2) hterm3)

/-! ## Section 4: Staircase `Nat-LP` `Ω(n)` Integrality Gap (`p. 266`) -/

/-- Path rooted tree `0 — 1 — ... — m`. -/
def pathTree (m : Nat) : RootedTree m where
  parent e := e.castSucc
  parent_lt e := by simp

/-- Ancestor characterization on `pathTree m`: `u` is an ancestor of `v` iff `u.val ≤ v.val`. -/
theorem pathTree_isAnc {m : Nat} (u v : Fin (m + 1)) :
    (pathTree m).isAnc u v = true ↔ u.val ≤ v.val := by
  constructor
  · exact (pathTree m).isAnc_le
  · intro hle
    induction hv : v.val using Nat.strongRecOn generalizing v with
    | ind k ih =>
        by_cases huv : u = v
        · subst huv; exact (pathTree m).isAnc_refl u
        · have hpos : 0 < v.val := by
            have : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
          rw [(pathTree m).isAnc_ne_pos huv hpos]
          have hpar : (pathTree m).parent ⟨v.val - 1, by have := v.isLt; omega⟩ =
              ⟨v.val - 1, by have := v.isLt; omega⟩ := rfl
          rw [hpar]
          have hlt : u.val ≤ v.val - 1 := by
            have : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
          exact ih (v.val - 1) (by omega) ⟨v.val - 1, by have := v.isLt; omega⟩ hlt rfl

/-- Staircase `UFP-tree` instance (`p. 266`): path `0..n`, `c_e = 2^{-(e+1)}`, task `i` spans
`0 — (i+1)` with demand `2^{-(i+1)}` and weight `1`. -/
def staircaseInst (n : Nat) : UFPTreeInst where
  m := n; n := n; tree := pathTree n
  cap e := (1 : Rat) / ((2 ^ (e.val + 1) : Nat) : Rat)
  cap_nonneg _ := rat_div_nonneg (by decide) Rat.natCast_nonneg
  s _ := 0; t i := i.succ
  demand i := (1 : Rat) / ((2 ^ (i.val + 1) : Nat) : Rat)
  demand_nonneg _ := rat_div_nonneg (by decide) Rat.natCast_nonneg
  weight _ := 1; weight_nonneg _ := by decide

/-- On `staircaseInst n`, task `i` spans edge `e` iff `e.val ≤ i.val`. -/
theorem staircaseInst_span (n : Nat) (i e : Fin n) :
    (staircaseInst n).toTreePacking.span i e = true ↔ e.val ≤ i.val := by
  have hsp := (staircaseInst n).toTreePacking_span i e
  change (staircaseInst n).toTreePacking.span i e =
    (pathTree n).edgeInPath 0 i.succ e at hsp
  rw [hsp, RootedTree.edgeInPath_symm, RootedTree.edgeInPath_zero, pathTree_isAnc]; simp

private theorem rat_two_pow_half (t : Nat) :
    (1 : Rat) / ((2 ^ (t + 1) : Nat) : Rat) + (1 : Rat) / ((2 ^ (t + 1) : Nat) : Rat) =
      (1 : Rat) / ((2 ^ t : Nat) : Rat) := by
  have h2t : ((2 ^ (t + 1) : Nat) : Rat) = ((2 ^ t : Nat) : Rat) * 2 := by
    rw [Nat.pow_succ, Rat.natCast_mul]; rfl
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, rat_one_add_one, h2t, Rat.inv_mul_rev,
    ← Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero, Rat.one_mul]

private theorem geom_half_sum_le (k a : Nat) :
    ratListSum (List.finRange k)
      (fun j => if a ≤ j.val then ((1 : Rat) / ((2 ^ (j.val + 1) : Nat) : Rat)) * (1 / 2) else 0) ≤
    (1 : Rat) / ((2 ^ (a + 1) : Nat) : Rat) := by
  have htelesc : ∀ t : Nat, a ≤ t →
      ratListSum (List.finRange t)
        (fun j => if a ≤ j.val then ((1 : Rat) / ((2 ^ (j.val + 1) : Nat) : Rat)) else 0) +
      ((1 : Rat) / ((2 ^ t : Nat) : Rat)) = (1 : Rat) / ((2 ^ a : Nat) : Rat) := by
    intro t hat
    induction t with
    | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; simp [Rat.zero_add]
    | succ t iht =>
        rw [List.finRange_succ_last, ratListSum_append, ratListSum_map, ratListSum_cons,
          ratListSum_nil, Rat.add_zero]
        by_cases hat' : a ≤ t
        · simp only [Fin.val_castSucc, Fin.val_last, hat', ↓reduceIte]
          rw [Rat.add_assoc, rat_two_pow_half t]; exact iht hat'
        · have haeq : a = t + 1 := by omega
          subst haeq
          simp only [Fin.val_castSucc, Fin.val_last]
          have hzero : ratListSum (List.finRange t)
              (fun j : Fin t => if t + 1 ≤ j.val then
                (1 : Rat) / ((2 ^ (j.val + 1) : Nat) : Rat) else 0) = 0 :=
            ratListSum_eq_zero_of_forall fun j _ => by
              have hlt : ¬ (t + 1 ≤ j.val) := by omega
              simp [hlt]
          have hnot : ¬ (t + 1 ≤ t) := by omega
          rw [hzero]; simp [hnot, Rat.zero_add]
  have hmain : ratListSum (List.finRange k)
      (fun j => if a ≤ j.val then ((1 : Rat) / ((2 ^ (j.val + 1) : Nat) : Rat)) else 0) ≤
      (1 : Rat) / ((2 ^ a : Nat) : Rat) := by
    by_cases hak : a ≤ k
    · have hnn : 0 ≤ (1 : Rat) / ((2 ^ k : Nat) : Rat) :=
        rat_div_nonneg (by decide) Rat.natCast_nonneg
      have hle := (Rat.add_le_add_left (c := ratListSum (List.finRange k)
        (fun j => if a ≤ j.val then ((1 : Rat) / ((2 ^ (j.val + 1) : Nat) : Rat)) else 0))).mpr hnn
      rwa [Rat.add_zero, htelesc k hak] at hle
    · have hzero : ratListSum (List.finRange k)
          (fun j => if a ≤ j.val then ((1 : Rat) / ((2 ^ (j.val + 1) : Nat) : Rat)) else 0) = 0 :=
        ratListSum_eq_zero_of_forall fun j _ => by
          have hlt : ¬ (a ≤ j.val) := by omega
          simp [hlt]
      rw [hzero]; exact rat_div_nonneg (by decide) Rat.natCast_nonneg
  have hmul : ratListSum (List.finRange k)
      (fun j => if a ≤ j.val then ((1 : Rat) / ((2 ^ (j.val + 1) : Nat) : Rat)) * (1 / 2) else 0) =
      ratListSum (List.finRange k)
        (fun j => if a ≤ j.val then ((1 : Rat) / ((2 ^ (j.val + 1) : Nat) : Rat)) else 0) * (1 / 2) := by
    rw [ratListSum_mul_right]
    exact ratListSum_congr fun j _ => by split <;> simp
  rw [hmul]
  have hle := Rat.mul_le_mul_of_nonneg_right hmain rat_zero_le_half
  have h2a : ((1 : Rat) / ((2 ^ a : Nat) : Rat)) * (1 / 2) =
      (1 : Rat) / ((2 ^ (a + 1) : Nat) : Rat) := by
    rw [Nat.pow_succ, Rat.natCast_mul]
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    have h2 : ((2 : Nat) : Rat) = 2 := rfl
    rw [h2, Rat.mul_comm]
  rwa [h2a] at hle

/-- **Staircase `Nat-LP` `Ω(n)` Integrality Gap (`p. 266`):** On `staircaseInst n`, `x_i = 1/2` is
`Nat-LP`-feasible with objective `n / 2`, whereas `optIntWeight ≤ 1`. -/
theorem staircaseInst_natLP_gap (n : Nat) :
    let I := (staircaseInst n).toTreePacking
    NatLPFeasible I (fun _ => 1 / 2) ∧
    I.lpObj (fun _ => 1 / 2) = (n : Rat) / 2 ∧
    I.optIntWeight ≤ 1 := by
  intro I
  refine ⟨⟨fun _ => rat_zero_le_half, fun _ => rat_half_le_one, fun e => ?_⟩, ?_, ?_⟩
  · have hsum : ratListSum (List.finRange I.n)
        (fun i => if I.span i e then I.demand i * (1 / 2) else 0) =
        ratListSum (List.finRange n)
          (fun j => if e.val ≤ j.val then
            ((1 : Rat) / ((2 ^ (j.val + 1) : Nat) : Rat)) * (1 / 2) else 0) :=
      ratListSum_congr fun i _ => by
        by_cases hle : e.val ≤ i.val
        · have hsp : I.span i e = true := (staircaseInst_span n i e).mpr hle
          rw [hsp]; simp only [↓reduceIte, hle]; rfl
        · have hsp : I.span i e = false := by
            cases h : I.span i e
            · rfl
            · exact absurd ((staircaseInst_span n i e).mp h) hle
          rw [hsp]; simp [hle]
    rw [hsum]; exact geom_half_sum_le n e.val
  · rw [I.lpObj_unit (fun _ => rfl), ratListSum_const, List.length_finRange]
    change (n : Rat) * (1 / 2) = (n : Rat) / 2
    rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  · refine I.optIntWeight_le_of_forall (by decide) fun M hM => ?_
    rw [I.totalWeight_unit (fun _ => rfl)]
    have hclique : I.PairwiseInfeasibleClique (fun _ => true) := by
      have hfail : ∀ a b : Fin n, a.val < b.val → ¬ I.PairFeasible a b := fun a b hlt hpair => by
        have hcap := hpair a ((staircaseInst_span n a a).mpr (Nat.le_refl _))
          ((staircaseInst_span n b a).mpr (Nat.le_of_lt hlt))
        have hd_pos : 0 < I.demand b := by
          change 0 < (1 : Rat) / ((2 ^ (b.val + 1) : Nat) : Rat)
          rw [Rat.div_def, Rat.one_mul, Rat.inv_pos]
          exact Rat.natCast_pos.mpr (Nat.two_pow_pos _)
        have hlt_cap : I.cap a < I.demand a + I.demand b := by
          change I.demand a < I.demand a + I.demand b
          simpa [Rat.add_zero] using Rat.add_lt_add_left.mpr hd_pos
        exact Rat.not_le.mpr hlt_cap hcap
      intro i j _ _ hne hpair
      have hord : i.val < j.val ∨ j.val < i.val := by
        have : i.val ≠ j.val := fun h => hne (Fin.ext h); omega
      rcases hord with hlt | hlt
      · exact hfail i j hlt hpair
      · exact hfail j i hlt fun e hje hie => by rw [Rat.add_comm]; exact hpair e hie hje
    exact Rat.natCast_le_natCast.mpr
      (Nat.le_trans (I.le_rank_of_feasible (fun _ _ => rfl) hM) (I.rank_le_one_of_clique hclique))

end PNP.FriggstadGao15TreeUnsplittableFlowLPCore
