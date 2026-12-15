/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Init.Data.Rat.Lemmas
import PNP.FMP82FullBasisFormulaCore

/-!
# Ordered Parity Polytopes, Abel Decomposition, and Layered Flow Extensions (Ermel–Walter 2018)

This module establishes the foundational `ℚ`-rational polyhedral objects and self-contained
constructions for Dominik Ermel and Matthias Walter, *"Parity Polytopes and Binarization"*,
*Discrete Applied Mathematics* (preliminary `arXiv:1803.10561v2`,
`doi:10.48550/arXiv.1803.10561`, `doi:10.1016/j.dam.2018.04.008`):

1. **Rational Summation, Inner Products, and Finite Convex Hulls (`Section 1`):**
   Pure-`ℚ` finite sums `ratFinSum`, inner product `dotQ`, convex weight predicate
   `IsConvexWeights`, convex combinations `convCombo`, and `InConvHull` closure under pointwise
   combinators, linear images, valid inequalities, and Cartesian products.
2. **Ordered Binary Vectors `X_ord^m` and Abel-Summation Equivalence (`Section 2`):**
   Definitions of `XOrd m` and `POrdQ m`, canonical prefix vectors `prefixVecQ`, and the
   constructive Abel-summation convex decomposition (`pOrdQ_iff_inConvHull_xOrd`) eliminating the
   total-unimodularity black box for `P_ord^m`.
3. **Alternating Parity Linear Functional `f_m(x)` (`Section 3`):**
   Definition `altParityFn`, interval bounds `0 ≤ f_m(x) ≤ 1` on `P_ord^m`, exact parity
   characterization on `X_ord^m`, and bridge to `PNP.FMP82FullBasisFormulaCore.parityFn`.
4. **Layered Parity DAG `D`, Constructive Path Peeling, and `[EW18-E1]`/`[EW18-E2]` Projection
   (`Section 4`):**
   Constructive `s`-`t` flow polytope `IsSTFlow`, greedy layer-by-layer DAG path-peeling
   decomposition (`stFlow_iff_inConvHull_paths`, eliminating total unimodularity for `P_flow^{s-t}`),
   exact equivalence `pEven_eq_proj_flow` for `r_i ≥ 1`, and the repaired Carr–Konjevod
   projection (`[EW18-E1]` arc fix `((i-1,1),(i,0))` and `k ≥ 2` guard).
-/

set_option autoImplicit false

namespace PNP.ErmelWalter18OrderedParityCore

/-! ## Section 1: Rational Finite Sums, Inner Products, and Convex Hulls -/

/-- Sum of a `ℚ`-valued function over a list, defined via `foldl`. -/
def ratListSum {α : Type} (l : List α) (f : α → Rat) : Rat :=
  l.foldl (fun acc a => acc + f a) 0

private theorem rat_foldl_add_shift {α : Type} (l : List α) (f : α → Rat) (init : Rat) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp [Rat.add_zero]
  | cons a l ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + f a), ih (f a), Rat.add_assoc]

/-- `ratListSum` over the empty list is `0`. -/
@[simp] theorem ratListSum_nil {α : Type} (f : α → Rat) : ratListSum [] f = 0 := rfl

/-- `ratListSum` splits off the head element of a nonempty list. -/
@[simp] theorem ratListSum_cons {α : Type} (a : α) (l : List α) (f : α → Rat) :
    ratListSum (a :: l) f = f a + ratListSum l f := by
  simp only [ratListSum, List.foldl_cons, Rat.zero_add]
  exact rat_foldl_add_shift l f (f a)

/-- `ratListSum` distributes over list append. -/
theorem ratListSum_append {α : Type} (l₁ l₂ : List α) (f : α → Rat) :
    ratListSum (l₁ ++ l₂) f = ratListSum l₁ f + ratListSum l₂ f := by
  induction l₁ with
  | nil => simp [Rat.zero_add]
  | cons a l₁ ih => simp [ih, Rat.add_assoc]

/-- Pointwise equality on list elements implies equal `ratListSum`. -/
theorem ratListSum_congr {α : Type} {l : List α} {f g : α → Rat}
    (h : ∀ a ∈ l, f a = g a) : ratListSum l f = ratListSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [ratListSum_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- Pointwise inequality on list elements implies `ratListSum` inequality. -/
theorem ratListSum_le {α : Type} {l : List α} {f g : α → Rat}
    (h : ∀ a ∈ l, f a ≤ g a) : ratListSum l f ≤ ratListSum l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    simp only [ratListSum_cons]
    have ha := h a List.mem_cons_self
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    grind

/-- `ratListSum` of the zero function is `0`. -/
@[simp] theorem ratListSum_zero {α : Type} (l : List α) : ratListSum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih, Rat.add_zero]

/-- Nonnegative terms yield a nonnegative `ratListSum`. -/
theorem ratListSum_nonneg {α : Type} {l : List α} {f : α → Rat}
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ ratListSum l f := by
  rw [← ratListSum_zero l]
  exact ratListSum_le h

/-- `ratListSum` distributes over pointwise addition. -/
theorem ratListSum_add {α : Type} (l : List α) (f g : α → Rat) :
    ratListSum l (fun a => f a + g a) = ratListSum l f + ratListSum l g := by
  induction l with
  | nil => simp [ratListSum, Rat.add_zero]
  | cons a l ih => simp only [ratListSum_cons, ih]; grind

/-- `ratListSum` distributes over pointwise subtraction. -/
theorem ratListSum_sub {α : Type} (l : List α) (f g : α → Rat) :
    ratListSum l (fun a => f a - g a) = ratListSum l f - ratListSum l g := by
  induction l with
  | nil => simp [ratListSum]; grind
  | cons a l ih => simp only [ratListSum_cons, ih]; grind

/-- Constant left scalar pulls out of `ratListSum`. -/
theorem ratListSum_mul_left {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    ratListSum l (fun a => c * f a) = c * ratListSum l f := by
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons a l ih => simp only [ratListSum_cons, ih, Rat.mul_add]

/-- Constant right scalar pulls out of `ratListSum`. -/
theorem ratListSum_mul_right {α : Type} (l : List α) (f : α → Rat) (c : Rat) :
    ratListSum l (fun a => f a * c) = ratListSum l f * c := by
  induction l with
  | nil => simp [Rat.zero_mul]
  | cons a l ih => simp only [ratListSum_cons, ih, Rat.add_mul]

/-- Swapping two nested `ratListSum`s. -/
theorem ratListSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Rat) :
    ratListSum l₁ (fun a => ratListSum l₂ (fun b => f a b)) =
      ratListSum l₂ (fun b => ratListSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [ratListSum_cons, ih, ratListSum_add]

/-- Sum of a `ℚ`-valued function over `Fin n`. -/
def ratFinSum {n : Nat} (f : Fin n → Rat) : Rat :=
  ratListSum (List.finRange n) f

/-- `ratFinSum` equals `ratListSum (List.finRange n)`. -/
theorem ratFinSum_eq_ratListSum {n : Nat} (f : Fin n → Rat) :
    ratFinSum f = ratListSum (List.finRange n) f := rfl

/-- `ratFinSum` over `Fin 0` is `0`. -/
@[simp] theorem ratFinSum_zero_dim (f : Fin 0 → Rat) : ratFinSum f = 0 := rfl

/-- Pointwise equality implies equal `ratFinSum`. -/
theorem ratFinSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    ratFinSum f = ratFinSum g :=
  ratListSum_congr (fun i _ => h i)

/-- Pointwise inequality implies `ratFinSum` inequality. -/
theorem ratFinSum_le {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    ratFinSum f ≤ ratFinSum g :=
  ratListSum_le (fun i _ => h i)

/-- Nonnegative terms yield nonnegative `ratFinSum`. -/
theorem ratFinSum_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) :
    0 ≤ ratFinSum f :=
  ratListSum_nonneg (fun i _ => h i)

/-- `ratFinSum` of the zero function is `0`. -/
@[simp] theorem ratFinSum_zero {n : Nat} : ratFinSum (n := n) (fun _ => 0) = 0 :=
  ratListSum_zero (List.finRange n)

/-- `ratFinSum` distributes over pointwise addition. -/
theorem ratFinSum_add {n : Nat} (f g : Fin n → Rat) :
    ratFinSum (fun i => f i + g i) = ratFinSum f + ratFinSum g :=
  ratListSum_add (List.finRange n) f g

/-- `ratFinSum` distributes over pointwise subtraction. -/
theorem ratFinSum_sub {n : Nat} (f g : Fin n → Rat) :
    ratFinSum (fun i => f i - g i) = ratFinSum f - ratFinSum g :=
  ratListSum_sub (List.finRange n) f g

/-- Constant left scalar pulls out of `ratFinSum`. -/
theorem ratFinSum_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    ratFinSum (fun i => c * f i) = c * ratFinSum f :=
  ratListSum_mul_left (List.finRange n) c f

/-- Constant right scalar pulls out of `ratFinSum`. -/
theorem ratFinSum_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    ratFinSum (fun i => f i * c) = ratFinSum f * c :=
  ratListSum_mul_right (List.finRange n) f c

/-- Swapping two nested `ratFinSum`s. -/
theorem ratFinSum_swap {m n : Nat} (f : Fin m → Fin n → Rat) :
    ratFinSum (fun i => ratFinSum (fun j => f i j)) =
      ratFinSum (fun j => ratFinSum (fun i => f i j)) :=
  ratListSum_swap (List.finRange m) (List.finRange n) f

/-- `ratListSum` of a single-element indicator over a duplicate-free list. -/
theorem ratListSum_indicator_of_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x : α} (hx : x ∈ l) (v : Rat) :
    ratListSum l (fun a => if a = x then v else 0) = v := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [ratListSum_cons]
    by_cases hax : a = x
    · subst hax
      have hzero : ratListSum l (fun b => if b = a then v else 0) = 0 := by
        rw [ratListSum_congr (g := fun _ => 0)]
        · exact ratListSum_zero l
        · intro b hb
          have hba : b ≠ a := fun h => hnd.1 (h ▸ hb)
          simp [hba]
      simp [hzero, Rat.add_zero]
    · have hxl : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      simp [hax, ih hnd.2 hxl, Rat.zero_add]

/-- `ratFinSum` of a single-index indicator equals the value at that index. -/
@[simp] theorem ratFinSum_indicator {n : Nat} (i : Fin n) (v : Rat) :
    ratFinSum (fun j : Fin n => if j = i then v else 0) = v :=
  ratListSum_indicator_of_mem (List.nodup_finRange n) (List.mem_finRange i) v

/-- `ratFinSum` splits off the last coordinate of `Fin (n + 1)`. -/
theorem ratFinSum_snoc {n : Nat} (f : Fin (n + 1) → Rat) :
    ratFinSum f = ratFinSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := by
  have hr : List.finRange (n + 1) =
      (List.finRange n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩] := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_finRange] at hk1
      by_cases hk : k < n
      · simp [List.getElem_append_left, hk]
      · have hkn : k = n := by omega
        subst hkn
        simp
  have hmap : ratListSum ((List.finRange n).map Fin.castSucc) f =
      ratFinSum (fun i : Fin n => f i.castSucc) := by
    rw [ratFinSum]
    induction (List.finRange n) with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [ratFinSum, hr, ratListSum_append, hmap, ratListSum_cons, ratListSum_nil, Rat.add_zero]

/-- `ratFinSum` splits off the first coordinate of `Fin (n + 1)`. -/
theorem ratFinSum_cons {n : Nat} (f : Fin (n + 1) → Rat) :
    ratFinSum f = f ⟨0, Nat.zero_lt_succ n⟩ + ratFinSum (fun i : Fin n => f i.succ) := by
  have hr : List.finRange (n + 1) =
      ⟨0, Nat.zero_lt_succ n⟩ :: (List.finRange n).map Fin.succ := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      cases k with
      | zero => simp
      | succ k => simp
  have hmap : ratListSum ((List.finRange n).map Fin.succ) f =
      ratFinSum (fun i : Fin n => f i.succ) := by
    rw [ratFinSum]
    induction (List.finRange n) with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [ratFinSum, hr, ratListSum_cons, hmap]

/-- Single nonnegative term in `ratFinSum` is bounded by the full sum. -/
theorem le_ratFinSum_of_nonneg {n : Nat} {f : Fin n → Rat} (hnn : ∀ j, 0 ≤ f j) (i : Fin n) :
    f i ≤ ratFinSum f := by
  have h1 : ratFinSum (fun j : Fin n => if j = i then f i else 0) ≤ ratFinSum f :=
    ratFinSum_le fun j => by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; exact Rat.le_refl
      · simp [hji, hnn j]
  simpa [ratFinSum_indicator] using h1

/-- If a `ratFinSum` of nonnegative terms equals `0`, every term is `0`. -/
theorem ratFinSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → Rat} (hnn : ∀ j, 0 ≤ f j)
    (hz : ratFinSum f = 0) (i : Fin n) : f i = 0 := by
  have hle := le_ratFinSum_of_nonneg hnn i
  have hge := hnn i
  grind

/-- `ratFinSum` splits across `Fin (m + n)` into prefix `Fin m` and suffix `Fin n`. -/
theorem ratFinSum_add_split {m n : Nat} (f : Fin (m + n) → Rat) :
    ratFinSum f =
      ratFinSum (fun i : Fin m => f ⟨i.val, by omega⟩) +
      ratFinSum (fun j : Fin n => f ⟨m + j.val, by omega⟩) := by
  induction n with
  | zero =>
    have h0 : ratFinSum (n := 0) (fun j : Fin 0 => f ⟨m + j.val, by omega⟩) = 0 := rfl
    rw [h0, Rat.add_zero]
    exact ratFinSum_congr (fun i => rfl)
  | succ n ih =>
    have hs : ratFinSum f =
        ratFinSum (fun i : Fin (m + n) => f ⟨i.val, by omega⟩) + f ⟨m + n, by omega⟩ := by
      rw [ratFinSum_snoc]
      rfl
    rw [hs, ih (fun i : Fin (m + n) => f ⟨i.val, by omega⟩)]
    have hr : ratFinSum (fun j : Fin (n + 1) => f ⟨m + j.val, by omega⟩) =
        ratFinSum (fun j : Fin n => f ⟨m + j.val, by omega⟩) + f ⟨m + n, by omega⟩ := by
      rw [ratFinSum_snoc]
      rfl
    rw [hr, Rat.add_assoc]

/-- `ratFinSum` splits cleanly by a Boolean predicate `p`. -/
theorem ratFinSum_split_pred {n : Nat} (p : Fin n → Bool) (f : Fin n → Rat) :
    ratFinSum f =
      ratFinSum (fun i => if p i then f i else 0) +
      ratFinSum (fun i => if p i then 0 else f i) := by
  rw [← ratFinSum_add]
  apply ratFinSum_congr
  intro i
  cases p i <;> simp [Rat.add_zero, Rat.zero_add]

/-- `ratFinSum` of the constant `1` function equals `n`. -/
@[simp] theorem ratFinSum_ones {n : Nat} :
    ratFinSum (n := n) (fun _ => 1) = (n : Rat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ratFinSum_snoc, ih]
    simp

/-- `ratFinSum` of a `Nat`-valued function cast to `ℚ` equals the cast of `finSum`. -/
theorem ratFinSum_natCast {n : Nat} (f : Fin n → Nat) :
    ratFinSum (fun i => (f i : Rat)) = (PNP.FMP82FullBasisFormulaCore.finSum f : Rat) := by
  rw [ratFinSum, PNP.FMP82FullBasisFormulaCore.finSum_eq_listSum]
  induction (List.finRange n) with
  | nil => rfl
  | cons a l ih =>
    simp [ratListSum_cons, PNP.FMP82FullBasisFormulaCore.listSum_cons, ih]

/-- Standard rational inner product `∑ i, a i * x i` on `Fin d → ℚ`. -/
def dotQ {d : Nat} (a x : Fin d → Rat) : Rat :=
  ratFinSum (fun i => a i * x i)

/-- Linearity of `dotQ` in convex combinations. -/
theorem dotQ_convCombo {m d : Nat} (a : Fin d → Rat) (lam : Fin m → Rat)
    (v : Fin m → Fin d → Rat) :
    dotQ a (fun i => ratFinSum (fun j => lam j * v j i)) =
      ratFinSum (fun j => lam j * dotQ a (v j)) := by
  unfold dotQ
  have h1 : ratFinSum (fun i => a i * ratFinSum (fun j => lam j * v j i)) =
      ratFinSum (fun i => ratFinSum (fun j => lam j * (a i * v j i))) := by
    apply ratFinSum_congr
    intro i
    rw [← ratFinSum_mul_left]
    apply ratFinSum_congr
    intro j
    grind
  rw [h1, ratFinSum_swap]
  apply ratFinSum_congr
  intro j
  rw [← ratFinSum_mul_left]

/-- Convex weight predicate: `λ_j ≥ 0` for all `j` and `∑_j λ_j = 1`. -/
def IsConvexWeights {m : Nat} (lam : Fin m → Rat) : Prop :=
  (∀ j, 0 ≤ lam j) ∧ ratFinSum lam = 1

/-- Finite convex combination `∑_j λ_j v_j` in `ℚ^ι`. -/
def convCombo {m : Nat} {ι : Type} (lam : Fin m → Rat) (v : Fin m → ι → Rat) : ι → Rat :=
  fun i => ratFinSum (fun j => lam j * v j i)

/-- Finite convex hull predicate: `x` is a finite convex combination of vertices in `S`. -/
def InConvHull {ι : Type} (S : (ι → Rat) → Prop) (x : ι → Rat) : Prop :=
  ∃ (m : Nat) (lam : Fin m → Rat) (v : Fin m → ι → Rat),
    IsConvexWeights lam ∧ (∀ j, S (v j)) ∧ x = convCombo lam v

/-- Every point in `S` belongs to `InConvHull S`. -/
theorem mem_inConvHull {ι : Type} {S : (ι → Rat) → Prop} {x : ι → Rat}
    (hx : S x) : InConvHull S x := by
  refine ⟨1, fun _ => 1, fun _ => x, ⟨fun _ => Rat.le_of_lt (by decide : (0 : Rat) < 1), by simp⟩,
    fun _ => hx, ?_⟩
  funext i
  simp [convCombo, ratFinSum, List.finRange, Rat.one_mul, Rat.add_zero]

/-- Monotonicity of `InConvHull` under predicate inclusion. -/
theorem inConvHull_mono {ι : Type} {S T : (ι → Rat) → Prop} (hST : ∀ x, S x → T x)
    {x : ι → Rat} (hx : InConvHull S x) : InConvHull T x := by
  rcases hx with ⟨m, lam, v, hw, hv, rfl⟩
  exact ⟨m, lam, v, hw, fun j => hST _ (hv j), rfl⟩

/-- `InConvHull` is closed under binary convex combinations `(1 - t) x + t y`. -/
theorem inConvHull_convex2 {ι : Type} {S : (ι → Rat) → Prop} {x y : ι → Rat}
    (hx : InConvHull S x) (hy : InConvHull S y) {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InConvHull S (fun i => (1 - t) * x i + t * y i) := by
  rcases hx with ⟨m₁, l₁, v₁, ⟨hl1, hs1⟩, hv1, rfl⟩
  rcases hy with ⟨m₂, l₂, v₂, ⟨hl2, hs2⟩, hv2, rfl⟩
  let lam : Fin (m₁ + m₂) → Rat := fun k =>
    if hk : k.val < m₁ then (1 - t) * l₁ ⟨k.val, hk⟩
    else t * l₂ ⟨k.val - m₁, by omega⟩
  let v : Fin (m₁ + m₂) → ι → Rat := fun k =>
    if hk : k.val < m₁ then v₁ ⟨k.val, hk⟩
    else v₂ ⟨k.val - m₁, by omega⟩
  refine ⟨m₁ + m₂, lam, v, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k
    by_cases hk : k.val < m₁
    · simp only [lam, hk, ↓reduceDIte]
      exact Rat.mul_nonneg (by grind) (hl1 _)
    · simp only [lam, hk, ↓reduceDIte]
      exact Rat.mul_nonneg ht0 (hl2 _)
  · rw [ratFinSum_add_split]
    have hL : ratFinSum (fun j : Fin m₁ => lam ⟨j.val, by omega⟩) = (1 - t) * ratFinSum l₁ := by
      rw [← ratFinSum_mul_left]
      exact ratFinSum_congr (fun j => by simp [lam, j.isLt])
    have hR : ratFinSum (fun j : Fin m₂ => lam ⟨m₁ + j.val, by omega⟩) = t * ratFinSum l₂ := by
      rw [← ratFinSum_mul_left]
      refine ratFinSum_congr (fun j => ?_)
      have hge : ¬ (m₁ + j.val < m₁) := by omega
      simp [lam, hge]
    rw [hL, hR, hs1, hs2]
    grind
  · intro k
    by_cases hk : k.val < m₁
    · simp only [v, hk, ↓reduceDIte]; exact hv1 _
    · simp only [v, hk, ↓reduceDIte]; exact hv2 _
  · funext i
    simp only [convCombo]
    rw [ratFinSum_add_split]
    have hL : ratFinSum (fun j : Fin m₁ => lam ⟨j.val, by omega⟩ * v ⟨j.val, by omega⟩ i) =
        (1 - t) * ratFinSum (fun j : Fin m₁ => l₁ j * v₁ j i) := by
      rw [← ratFinSum_mul_left]
      refine ratFinSum_congr (fun j => ?_)
      simp only [lam, v, j.isLt, ↓reduceDIte]
      grind
    have hR : ratFinSum (fun j : Fin m₂ => lam ⟨m₁ + j.val, by omega⟩ * v ⟨m₁ + j.val, by omega⟩ i) =
        t * ratFinSum (fun j : Fin m₂ => l₂ j * v₂ j i) := by
      rw [← ratFinSum_mul_left]
      refine ratFinSum_congr (fun j => ?_)
      have hge : ¬ (m₁ + j.val < m₁) := by omega
      simp only [lam, v, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      grind
    rw [hL, hR]

/-- Lower-bound inequalities `a · v ≥ b` lift from `S` to `InConvHull S`. -/
theorem inConvHull_valid_ge {d : Nat} {S : (Fin d → Rat) → Prop} {a : Fin d → Rat} {b : Rat}
    (hS : ∀ v, S v → b ≤ dotQ a v) {x : Fin d → Rat} (hx : InConvHull S x) :
    b ≤ dotQ a x := by
  rcases hx with ⟨m, lam, v, ⟨hnn, hsum⟩, hv, rfl⟩
  change b ≤ dotQ a (fun i => ratFinSum (fun j => lam j * v j i))
  rw [dotQ_convCombo]
  have h1 : ratFinSum (fun j => lam j * b) ≤ ratFinSum (fun j => lam j * dotQ a (v j)) :=
    ratFinSum_le (fun j => Rat.mul_le_mul_of_nonneg_left (hS (v j) (hv j)) (hnn j))
  rw [ratFinSum_mul_right, hsum, Rat.one_mul] at h1
  exact h1

/-- Upper-bound inequalities `a · v ≤ b` lift from `S` to `InConvHull S`. -/
theorem inConvHull_valid_le {d : Nat} {S : (Fin d → Rat) → Prop} {a : Fin d → Rat} {b : Rat}
    (hS : ∀ v, S v → dotQ a v ≤ b) {x : Fin d → Rat} (hx : InConvHull S x) :
    dotQ a x ≤ b := by
  rcases hx with ⟨m, lam, v, ⟨hnn, hsum⟩, hv, rfl⟩
  change dotQ a (fun i => ratFinSum (fun j => lam j * v j i)) ≤ b
  rw [dotQ_convCombo]
  have h1 : ratFinSum (fun j => lam j * dotQ a (v j)) ≤ ratFinSum (fun j => lam j * b) :=
    ratFinSum_le (fun j => Rat.mul_le_mul_of_nonneg_left (hS (v j) (hv j)) (hnn j))
  rw [ratFinSum_mul_right, hsum, Rat.one_mul] at h1
  exact h1

/-- Coordinatewise bounds `l_i ≤ v_i ≤ u_i` lift from `S` to `InConvHull S`. -/
theorem inConvHull_coord_bounds {ι : Type} {S : (ι → Rat) → Prop} {l u : ι → Rat}
    (hS : ∀ v, S v → ∀ i, l i ≤ v i ∧ v i ≤ u i) {x : ι → Rat} (hx : InConvHull S x) (i : ι) :
    l i ≤ x i ∧ x i ≤ u i := by
  rcases hx with ⟨m, lam, v, ⟨hnn, hsum⟩, hv, rfl⟩
  simp only [convCombo]
  have hL : ratFinSum (fun j => lam j * l i) ≤ ratFinSum (fun j => lam j * v j i) :=
    ratFinSum_le (fun j => Rat.mul_le_mul_of_nonneg_left (hS (v j) (hv j) i).1 (hnn j))
  have hU : ratFinSum (fun j => lam j * v j i) ≤ ratFinSum (fun j => lam j * u i) :=
    ratFinSum_le (fun j => Rat.mul_le_mul_of_nonneg_left (hS (v j) (hv j) i).2 (hnn j))
  rw [ratFinSum_mul_right, hsum, Rat.one_mul] at hL hU
  exact ⟨hL, hU⟩

/-- Convex hull is idempotent: a convex combination of points in `InConvHull S` lies in `InConvHull S`. -/
theorem inConvHull_idem {ι : Type} {S : (ι → Rat) → Prop} {m : Nat} {lam : Fin m → Rat}
    {w : Fin m → ι → Rat} (hw : IsConvexWeights lam) (hS : ∀ j, InConvHull S (w j)) :
    InConvHull S (convCombo lam w) := by
  induction m with
  | zero =>
    exfalso
    have h0 := hw.2
    simp at h0
  | succ m ih =>
    rcases hw with ⟨hnn, hsum⟩
    have hcons := ratFinSum_cons lam
    rw [hsum] at hcons
    let sTail := ratFinSum (fun j : Fin m => lam j.succ)
    have hlam0_ge : 0 ≤ lam ⟨0, Nat.zero_lt_succ m⟩ := hnn ⟨0, Nat.zero_lt_succ m⟩
    have hsTail_ge : 0 ≤ sTail := ratFinSum_nonneg (fun j => hnn j.succ)
    have hsTail_eq : sTail = 1 - lam ⟨0, Nat.zero_lt_succ m⟩ := by grind
    have hcombo : convCombo lam w =
        fun i => lam ⟨0, Nat.zero_lt_succ m⟩ * w ⟨0, Nat.zero_lt_succ m⟩ i +
          ratFinSum (fun j : Fin m => lam j.succ * w j.succ i) := by
      funext i
      simp only [convCombo]
      exact ratFinSum_cons (fun k => lam k * w k i)
    rw [hcombo]
    by_cases ht : sTail = 0
    · have hz : ∀ j : Fin m, lam j.succ = 0 :=
        fun j => ratFinSum_eq_zero_of_nonneg (fun k => hnn k.succ) ht j
      have hlam0_eq : lam ⟨0, Nat.zero_lt_succ m⟩ = 1 := by grind
      have heq : (fun i => lam ⟨0, Nat.zero_lt_succ m⟩ * w ⟨0, Nat.zero_lt_succ m⟩ i +
          ratFinSum (fun j : Fin m => lam j.succ * w j.succ i)) = w ⟨0, Nat.zero_lt_succ m⟩ := by
        funext i
        have htail0 : ratFinSum (fun j : Fin m => lam j.succ * w j.succ i) = 0 := by
          rw [ratFinSum_congr (g := fun _ => 0)]
          · exact ratFinSum_zero
          · intro j; rw [hz j, Rat.zero_mul]
        rw [hlam0_eq, Rat.one_mul, htail0, Rat.add_zero]
      rw [heq]
      exact hS ⟨0, Nat.zero_lt_succ m⟩
    · have hsTail_pos : 0 < sTail := Rat.lt_of_le_of_ne hsTail_ge (Ne.symm ht)
      let lam' : Fin m → Rat := fun j => lam j.succ / sTail
      have hlam'_nn : ∀ j, 0 ≤ lam' j := fun j => by
        dsimp only [lam']
        exact Rat.mul_nonneg (hnn j.succ) (Rat.le_of_lt (Rat.inv_pos.mpr hsTail_pos))
      have hlam'_sum : ratFinSum lam' = 1 := by
        dsimp only [lam']
        have hdiv : ratFinSum (fun j : Fin m => lam j.succ / sTail) =
            ratFinSum (fun j : Fin m => lam j.succ * sTail⁻¹) := rfl
        rw [hdiv, ratFinSum_mul_right]
        exact Rat.mul_inv_cancel sTail ht
      have htail_in : InConvHull S (convCombo lam' (fun j => w j.succ)) :=
        ih ⟨hlam'_nn, hlam'_sum⟩ (fun j => hS j.succ)
      have hrew : (fun i => lam ⟨0, Nat.zero_lt_succ m⟩ * w ⟨0, Nat.zero_lt_succ m⟩ i +
            ratFinSum (fun j : Fin m => lam j.succ * w j.succ i)) =
          fun i => (1 - sTail) * w ⟨0, Nat.zero_lt_succ m⟩ i +
            sTail * convCombo lam' (fun j => w j.succ) i := by
        funext i
        simp only [convCombo, lam']
        have hmul : sTail * ratFinSum (fun j : Fin m => (lam j.succ / sTail) * w j.succ i) =
            ratFinSum (fun j : Fin m => lam j.succ * w j.succ i) := by
          rw [← ratFinSum_mul_left]
          apply ratFinSum_congr
          intro j
          rw [← Rat.mul_assoc, Rat.mul_comm sTail _, Rat.div_mul_cancel ht]
        rw [hmul, hsTail_eq]
        grind
      rw [hrew]
      exact inConvHull_convex2 (hS ⟨0, Nat.zero_lt_succ m⟩) htail_in hsTail_ge (by grind)

/-- Concatenation of two vectors in `ℚ^m` and `ℚ^n` into `ℚ^(m + n)`. -/
def appendVec {m n : Nat} (x : Fin m → Rat) (y : Fin n → Rat) : Fin (m + n) → Rat :=
  fun i => if hi : i.val < m then x ⟨i.val, hi⟩ else y ⟨i.val - m, by omega⟩

/-- Prefix projection of `Fin (m + n) → ℚ` onto the first `m` coordinates. -/
def projLeft {m n : Nat} (z : Fin (m + n) → Rat) : Fin m → Rat :=
  fun i => z ⟨i.val, by omega⟩

/-- Suffix projection of `Fin (m + n) → ℚ` onto the last `n` coordinates. -/
def projRight {m n : Nat} (z : Fin (m + n) → Rat) : Fin n → Rat :=
  fun j => z ⟨m + j.val, by omega⟩

/-- `projLeft` recovers `x` from `appendVec x y`. -/
@[simp] theorem projLeft_appendVec {m n : Nat} (x : Fin m → Rat) (y : Fin n → Rat) :
    projLeft (appendVec x y) = x := by
  funext i
  simp [projLeft, appendVec, i.isLt]

/-- `projRight` recovers `y` from `appendVec x y`. -/
@[simp] theorem projRight_appendVec {m n : Nat} (x : Fin m → Rat) (y : Fin n → Rat) :
    projRight (appendVec x y) = y := by
  funext j
  have hge : ¬ (m + j.val < m) := by omega
  simp [projRight, appendVec, hge]

/-- Reconstructing `z` from its prefix and suffix projections. -/
@[simp] theorem appendVec_proj {m n : Nat} (z : Fin (m + n) → Rat) :
    appendVec (projLeft z) (projRight z) = z := by
  funext i
  by_cases hi : i.val < m
  · simp [appendVec, projLeft, hi]
  · simp only [appendVec, projRight, hi, ↓reduceDIte]
    exact congrArg z (Fin.ext (by dsimp; omega))

/-- Cartesian product of two convex hulls over arbitrary index types `ι₁` and `ι₂`. -/
theorem inConvHull_sum_prod {ι₁ ι₂ : Type} {S₁ : (ι₁ → Rat) → Prop} {S₂ : (ι₂ → Rat) → Prop}
    {x : ι₁ → Rat} {y : ι₂ → Rat} (hx : InConvHull S₁ x) (hy : InConvHull S₂ y) :
    InConvHull (fun z : ι₁ ⊕ ι₂ → Rat => S₁ (fun i => z (Sum.inl i)) ∧ S₂ (fun j => z (Sum.inr j)))
      (Sum.elim x y) := by
  rcases hx with ⟨a, la, va, ⟨hla_nn, hla_sum⟩, hva, rfl⟩
  rcases hy with ⟨b, lb, vb, ⟨hlb_nn, hlb_sum⟩, hvb, rfl⟩
  have heq : Sum.elim (convCombo la va) (convCombo lb vb) =
      convCombo la (fun i => Sum.elim (va i) (convCombo lb vb)) := by
    funext idx
    cases idx with
    | inl i => simp [convCombo]
    | inr j =>
      simp only [Sum.elim_inr, convCombo]
      rw [ratFinSum_mul_right, hla_sum, Rat.one_mul]
  rw [heq]
  apply inConvHull_idem ⟨hla_nn, hla_sum⟩
  intro i
  refine ⟨b, lb, fun j => Sum.elim (va i) (vb j), ⟨hlb_nn, hlb_sum⟩, ?_, ?_⟩
  · intro j; simp [hva i, hvb j]
  · funext idx
    cases idx with
    | inl p =>
      simp only [Sum.elim_inl, convCombo]
      rw [ratFinSum_mul_right, hlb_sum, Rat.one_mul]
    | inr q => simp [convCombo]

/-- Cartesian product of two convex hulls lies in the convex hull of the product set (`Fin (m + n)`). -/
theorem inConvHull_prod {m n : Nat} {S₁ : (Fin m → Rat) → Prop} {S₂ : (Fin n → Rat) → Prop}
    {x : Fin m → Rat} {y : Fin n → Rat}
    (hx : InConvHull S₁ x) (hy : InConvHull S₂ y) :
    InConvHull (fun z => S₁ (projLeft z) ∧ S₂ (projRight z)) (appendVec x y) := by
  rcases hx with ⟨a, la, va, ⟨hla_nn, hla_sum⟩, hva, rfl⟩
  rcases hy with ⟨b, lb, vb, ⟨hlb_nn, hlb_sum⟩, hvb, rfl⟩
  have heq : appendVec (convCombo la va) (convCombo lb vb) =
      convCombo la (fun i => appendVec (va i) (convCombo lb vb)) := by
    funext idx
    by_cases h : idx.val < m
    · simp [appendVec, convCombo, h]
    · simp only [appendVec, convCombo, h, ↓reduceDIte]
      rw [ratFinSum_mul_right, hla_sum, Rat.one_mul]
  rw [heq]
  apply inConvHull_idem ⟨hla_nn, hla_sum⟩
  intro i
  refine ⟨b, lb, fun j => appendVec (va i) (vb j), ⟨hlb_nn, hlb_sum⟩, ?_, ?_⟩
  · intro j
    simp [hva i, hvb j]
  · funext idx
    by_cases h : idx.val < m
    · simp only [appendVec, convCombo, h, ↓reduceDIte]
      rw [ratFinSum_mul_right, hlb_sum, Rat.one_mul]
    · simp [appendVec, convCombo, h]

/-! ## Section 2: Ordered Binary Vectors `X_ord^m` and Abel-Summation Equivalence -/

/-- A rational vector is Boolean (`{0, 1}^m`). -/
def IsBoolVec {m : Nat} (x : Fin m → Rat) : Prop :=
  ∀ i : Fin m, x i = 0 ∨ x i = 1

/-- Outer polyhedral description `P_ord^m`: `1 ≥ x_0 ≥ x_1 ≥ ... ≥ x_{m-1} ≥ 0`. -/
def POrdQ {m : Nat} (x : Fin m → Rat) : Prop :=
  (∀ i : Fin m, 0 ≤ x i ∧ x i ≤ 1) ∧
  (∀ (i : Nat) (hi : i + 1 < m), x ⟨i + 1, hi⟩ ≤ x ⟨i, by omega⟩)

/-- Ordered binary vectors `X_ord^m = {0, 1}^m ∩ P_ord^m`. -/
def XOrd {m : Nat} (x : Fin m → Rat) : Prop :=
  IsBoolVec x ∧ POrdQ x

/-- Canonical ordered binary vector `prefixVecQ m w` with `w` leading `1`s followed by `0`s. -/
def prefixVecQ (m w : Nat) : Fin m → Rat :=
  fun i => if i.val < w then 1 else 0

/-- Every `prefixVecQ m w` belongs to `X_ord^m`. -/
theorem prefixVecQ_in_XOrd (m w : Nat) : XOrd (prefixVecQ m w) := by
  refine ⟨fun i => ?_, ⟨fun i => ?_, fun i hi => ?_⟩⟩
  · by_cases h : i.val < w <;> simp [prefixVecQ, h]
  · by_cases h : i.val < w <;> simp [prefixVecQ, h] <;> decide
  · by_cases h1 : i + 1 < w <;> by_cases h0 : i < w <;>
      simp [prefixVecQ, h1, h0] <;> first | omega | decide

/-- Every `x ∈ X_ord^m` equals `prefixVecQ m w` for a unique `w ≤ m`. -/
theorem xOrd_iff_exists_prefixVecQ {m : Nat} (x : Fin m → Rat) :
    XOrd x ↔ ∃ w : Nat, w ≤ m ∧ x = prefixVecQ m w := by
  constructor
  · rintro ⟨hbool, _, hord⟩
    induction m with
    | zero =>
      refine ⟨0, Nat.le_refl 0, funext (fun i => Fin.elim0 i)⟩
    | succ m ih =>
      have hbool' : IsBoolVec (fun i : Fin m => x i.castSucc) := fun i => hbool i.castSucc
      have hord' : POrdQ (fun i : Fin m => x i.castSucc) :=
        ⟨fun i => by
          dsimp only
          rcases hbool i.castSucc with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide,
         fun i hi => hord i (by omega)⟩
      obtain ⟨w, hwm, hw⟩ := ih (fun i : Fin m => x i.castSucc) hbool' hord'.1 hord'.2
      rcases hbool ⟨m, Nat.lt_succ_self m⟩ with hm0 | hm1
      · refine ⟨w, by omega, funext (fun i => ?_)⟩
        by_cases him : i.val < m
        · have heq := congrFun hw ⟨i.val, him⟩
          simpa [prefixVecQ, him] using heq
        · have hi_lt := i.isLt
          have him' : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
          subst him'
          have hwm' : ¬ (m < w) := by omega
          simp [prefixVecQ, hm0, hwm']
      · have hall1 : ∀ i : Fin m, x i.castSucc = 1 := by
          intro i
          have hchain : ∀ d : Nat, ∀ (j : Nat) (hj : j + d ≤ m),
              x ⟨j + d, by omega⟩ ≤ x ⟨j, by omega⟩ := by
            intro d
            induction d with
            | zero => intro j hj; exact Rat.le_refl
            | succ d ihd =>
              intro j hj
              exact Rat.le_trans (hord (j + d) (by omega)) (ihd j (by omega))
          have hle1 : x ⟨m, Nat.lt_succ_self m⟩ ≤ x i.castSucc := by
            have := hchain (m - i.val) i.val (by omega)
            have hidx : i.val + (m - i.val) = m := by omega
            have hfin : (⟨i.val, by omega⟩ : Fin (m + 1)) = i.castSucc := Fin.ext rfl
            rw [← hfin]
            simpa [hidx] using this
          rcases hbool i.castSucc with h0 | h1
          · rw [hm1, h0] at hle1; exact absurd hle1 (by decide)
          · exact h1
        refine ⟨m + 1, Nat.le_refl _, funext (fun i => ?_)⟩
        simp only [prefixVecQ, i.isLt, ↓reduceIte]
        by_cases him : i.val < m
        · exact hall1 ⟨i.val, him⟩
        · have hi_lt := i.isLt
          have him' : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
          subst him'; exact hm1
  · rintro ⟨w, _, rfl⟩
    exact prefixVecQ_in_XOrd m w

/-- Abel-summation weights `λ_w` decomposing `x ∈ P_ord^m` into `prefixVecQ m w` (`w : Fin (m + 1)`). -/
def abelWeights : {m : Nat} → (Fin m → Rat) → Fin (m + 1) → Rat
  | 0, _, _ => 1
  | k + 1, x, w =>
    if hw0 : w.val = 0 then 1 - x ⟨0, Nat.zero_lt_succ k⟩
    else if hwm : w.val = k + 1 then x ⟨k, Nat.lt_succ_self k⟩
    else x ⟨w.val - 1, by omega⟩ - x ⟨w.val, by omega⟩

private theorem abelWeights_nonneg {m : Nat} {x : Fin m → Rat} (hx : POrdQ x) (w : Fin (m + 1)) :
    0 ≤ abelWeights x w := by
  cases m with
  | zero => exact Rat.le_of_lt (by decide : (0 : Rat) < 1)
  | succ k =>
    dsimp only [abelWeights]
    by_cases hw0 : w.val = 0
    · simp only [hw0, ↓reduceDIte]
      have h1 := (hx.1 ⟨0, Nat.zero_lt_succ k⟩).2
      grind
    · by_cases hwm : w.val = k + 1
      · simp only [hwm, ↓reduceDIte]
        exact (hx.1 ⟨k, Nat.lt_succ_self k⟩).1
      · simp only [hw0, hwm, ↓reduceDIte]
        have hwlt : w.val < k + 2 := w.isLt
        have hle := hx.2 (w.val - 1) (by omega)
        have hidx : w.val - 1 + 1 = w.val := by omega
        have hle' : x ⟨w.val, by omega⟩ ≤ x ⟨w.val - 1, by omega⟩ := by
          simpa [hidx] using hle
        grind

/-- **Abel-Summation Decomposition (`0`-BB replacement for Schrijver `[8]` TUM on `P_ord^m`):**
Every `x ∈ P_ord^m` is an explicit convex combination of the `m + 1` ordered binary vectors
`prefixVecQ m w`. -/
theorem pOrdQ_abel_decomp {m : Nat} {x : Fin m → Rat} (hx : POrdQ x) :
    IsConvexWeights (abelWeights x) ∧
      x = convCombo (abelWeights x) (fun w : Fin (m + 1) => prefixVecQ m w.val) := by
  cases m with
  | zero =>
    refine ⟨⟨abelWeights_nonneg hx, ?_⟩, funext (fun i => Fin.elim0 i)⟩
    simp [abelWeights, ratFinSum, List.finRange, Rat.add_zero]
  | succ m =>
    have hsum : ratFinSum (abelWeights x) = 1 := by
      have hsplit := ratFinSum_snoc (abelWeights x)
      have hlast : abelWeights x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = x ⟨m, Nat.lt_succ_self m⟩ := by
        simp [abelWeights]
      have hpart : ∀ (t : Nat) (ht : t ≤ m + 1),
          ratFinSum (fun k : Fin t => abelWeights x ⟨k.val, by omega⟩) =
            if t = 0 then 0 else 1 - x ⟨t - 1, by omega⟩ := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          rw [ratFinSum_snoc]
          have hprev : ratFinSum (fun k : Fin t => abelWeights x ⟨k.castSucc.val, by omega⟩) =
              if t = 0 then 0 else 1 - x ⟨t - 1, by omega⟩ := ih (by omega)
          rw [hprev]
          cases t with
          | zero =>
            simp [abelWeights, Rat.zero_add]
          | succ t =>
            have hne0 : t + 1 ≠ 0 := Nat.succ_ne_zero t
            have hnem : t + 1 ≠ m + 1 := by omega
            simp only [hne0, hnem, ↓reduceIte, Nat.add_sub_cancel, abelWeights, ↓reduceDIte]
            grind
      have hm1 := hpart (m + 1) (Nat.le_refl _)
      have hmnz : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [hmnz, ↓reduceIte, Nat.add_sub_cancel] at hm1
      have hprefix : ratFinSum (fun k : Fin (m + 1) => (abelWeights x) k.castSucc) =
          1 - x ⟨m, Nat.lt_succ_self m⟩ := by
        have hcon : (fun k : Fin (m + 1) => (abelWeights x) k.castSucc) =
            fun k : Fin (m + 1) => abelWeights x ⟨k.val, by omega⟩ := rfl
        rw [hcon]
        exact hm1
      rw [hsplit, hprefix, hlast]
      grind
    refine ⟨⟨abelWeights_nonneg hx, hsum⟩, funext (fun i => ?_)⟩
    simp only [convCombo]
    have hi_lt := i.isLt
    have hsplit : ratFinSum (fun w : Fin (m + 2) => abelWeights x w * prefixVecQ (m + 1) w.val i) =
        ratFinSum (fun w : Fin (i.val + 1) => (0 : Rat)) +
        ratFinSum (fun w : Fin (m + 1 - i.val) =>
          abelWeights x ⟨i.val + 1 + w.val, by omega⟩) := by
      have hm2 : m + 2 = (i.val + 1) + (m + 1 - i.val) := by omega
      have h1 := ratFinSum_add_split (m := i.val + 1) (n := m + 1 - i.val)
        (fun k => abelWeights x ⟨k.val, by omega⟩ * prefixVecQ (m + 1) k.val i)
      have hLHS : ratFinSum (fun w : Fin (m + 2) => abelWeights x w * prefixVecQ (m + 1) w.val i) =
          ratFinSum (fun k : Fin ((i.val + 1) + (m + 1 - i.val)) =>
            abelWeights x ⟨k.val, by omega⟩ * prefixVecQ (m + 1) k.val i) := by
        clear h1
        have hlen : ∀ (a b : Nat) (h : a = b) (g : Fin b → Rat),
            ratFinSum (fun k : Fin a => g ⟨k.val, h ▸ k.isLt⟩) = ratFinSum g := by
          intro a b hab g; subst hab; rfl
        exact (hlen ((i.val + 1) + (m + 1 - i.val)) (m + 2) hm2.symm
          (fun k => abelWeights x k * prefixVecQ (m + 1) k.val i)).symm
      rw [hLHS, h1]
      congr 1
      · apply ratFinSum_congr
        intro w
        have hle : ¬ (i.val < w.val) := by omega
        simp [prefixVecQ, hle, Rat.mul_zero]
      · apply ratFinSum_congr
        intro w
        have hlt : i.val < i.val + 1 + w.val := by omega
        simp [prefixVecQ, hlt, Rat.mul_one]
    rw [hsplit, ratFinSum_zero, Rat.zero_add]
    have hrem : ∀ (d : Nat) (hd : d ≤ m + 1 - i.val),
        ratFinSum (fun w : Fin d => abelWeights x ⟨i.val + 1 + w.val, by omega⟩) =
          if d = 0 then 0 else
          if heqm : i.val + d = m + 1 then x i else x i - x ⟨i.val + d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        rw [ratFinSum_snoc]
        have hprev : ratFinSum (fun w : Fin d =>
            abelWeights x ⟨i.val + 1 + w.castSucc.val, by omega⟩) =
            if d = 0 then 0 else
            if heqm : i.val + d = m + 1 then x i else x i - x ⟨i.val + d, by omega⟩ := ih (by omega)
        rw [hprev]
        cases d with
        | zero =>
          have h01 : (0 : Nat) + 1 ≠ 0 := Nat.succ_ne_zero 0
          simp only [↓reduceIte, Rat.zero_add, Nat.add_zero, h01]
          have hne0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
          by_cases htop : i.val + 1 = m + 1
          · rw [abelWeights]
            simp only [htop, ↓reduceDIte]
            exact congrArg x (Fin.ext (by dsimp; omega))
          · rw [abelWeights]
            simp only [htop, hne0, ↓reduceDIte, Nat.add_sub_cancel]
        | succ d =>
          have hd0 : d + 1 ≠ 0 := Nat.succ_ne_zero d
          have hd10 : d + 1 + 1 ≠ 0 := Nat.succ_ne_zero (d + 1)
          have hnotm : i.val + (d + 1) ≠ m + 1 := by omega
          simp only [hd0, hd10, ↓reduceIte, hnotm, ↓reduceDIte]
          by_cases htop : i.val + (d + 1 + 1) = m + 1
          · simp only [htop, ↓reduceDIte, abelWeights]
            have hne0 : i.val + 1 + (d + 1) ≠ 0 := by omega
            have heqm : i.val + 1 + (d + 1) = m + 1 := by omega
            simp only [heqm, ↓reduceDIte]
            have hidx1 : (⟨i.val + (d + 1), by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx1]
            grind
          · have hne0 : i.val + 1 + (d + 1) ≠ 0 := by omega
            have hnem : i.val + 1 + (d + 1) ≠ m + 1 := by omega
            simp only [htop, ↓reduceDIte, abelWeights, hnem]
            have hidx1 : (⟨i.val + 1 + (d + 1) - 1, by omega⟩ : Fin (m + 1)) =
                ⟨i.val + (d + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have hidx2 : (⟨i.val + 1 + (d + 1), by omega⟩ : Fin (m + 1)) =
                ⟨i.val + (d + 1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx1, hidx2]
            grind
    have hfull := hrem (m + 1 - i.val) (Nat.le_refl _)
    have heq0 : ¬ (m + 1 - i.val = 0) := by omega
    have heqm : i.val + (m + 1 - i.val) = m + 1 := by omega
    simp only [heq0, ↓reduceIte, heqm, ↓reduceDIte] at hfull
    exact hfull.symm

/-- **Outer-Inner Equivalence for `P_ord^m` (`0`-BB):** `POrdQ x ↔ InConvHull XOrd x`. -/
theorem pOrdQ_iff_inConvHull_xOrd {m : Nat} (x : Fin m → Rat) :
    POrdQ x ↔ InConvHull (XOrd (m := m)) x := by
  constructor
  · intro hx
    obtain ⟨hw, heq⟩ := pOrdQ_abel_decomp hx
    exact ⟨m + 1, abelWeights x, fun w => prefixVecQ m w.val, hw,
      fun w => prefixVecQ_in_XOrd m w.val, heq⟩
  · intro hx
    refine ⟨fun i => inConvHull_coord_bounds (fun v hv j => hv.2.1 j) hx i, fun i hi => ?_⟩
    rcases hx with ⟨k, lam, v, ⟨hnn, _⟩, hv, rfl⟩
    simp only [convCombo]
    exact ratFinSum_le (fun j => Rat.mul_le_mul_of_nonneg_left ((hv j).2.2 i hi) (hnn j))

/-! ## Section 3: Alternating Parity Linear Functional `f_m(x)` -/

/-- Alternating parity coefficient `(-1)^j` (`1` on even `0`-based index, `-1` on odd). -/
def altSign (j : Nat) : Rat :=
  if j % 2 = 0 then 1 else -1

/-- Alternating parity linear functional `f_m(x) = ∑_{j=0}^{m-1} (-1)^j x_j` on `ℚ^m`. -/
def altParityFn {m : Nat} (x : Fin m → Rat) : Rat :=
  ratFinSum (fun j => altSign j.val * x j)

/-- `altParityFn` is the inner product with `altSign`. -/
theorem altParityFn_eq_dotQ {m : Nat} (x : Fin m → Rat) :
    altParityFn x = dotQ (fun j : Fin m => altSign j.val) x := rfl

/-- `altParityFn` distributes over convex combinations. -/
theorem altParityFn_convCombo {k m : Nat} (lam : Fin k → Rat) (v : Fin k → Fin m → Rat) :
    altParityFn (convCombo lam v) = ratFinSum (fun j => lam j * altParityFn (v j)) := by
  simp only [altParityFn_eq_dotQ]
  exact dotQ_convCombo (fun j : Fin m => altSign j.val) lam v

/-- `altParityFn` on `prefixVecQ m w` equals `1` if `w` is odd and `0` if `w` is even (`w ≤ m`). -/
theorem altParityFn_prefixVecQ (m w : Nat) (hw : w ≤ m) :
    altParityFn (prefixVecQ m w) = if w % 2 = 1 then 1 else 0 := by
  unfold altParityFn
  have hpart : ∀ (t : Nat) (ht : t ≤ m),
      ratFinSum (fun j : Fin t => altSign j.val * prefixVecQ m w ⟨j.val, by omega⟩) =
        if min t w % 2 = 1 then 1 else 0 := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [ratFinSum_snoc]
      have iht := ih (by omega)
      have hprev : ratFinSum (fun j : Fin t =>
          altSign j.castSucc.val * prefixVecQ m w ⟨j.castSucc.val, by omega⟩) =
          if min t w % 2 = 1 then 1 else 0 := by
        simpa using iht
      rw [hprev]
      by_cases htw : t < w
      · have hm1 : min t w = t := Nat.min_eq_left (by omega)
        have hm2 : min (t + 1) w = t + 1 := Nat.min_eq_left (by omega)
        simp only [prefixVecQ, htw, ↓reduceIte, Rat.mul_one, hm1, hm2, altSign]
        by_cases hp : t % 2 = 0
        · have hp1 : (t + 1) % 2 = 1 := by omega
          simp [hp, hp1, Rat.zero_add]
        · have hpt1 : t % 2 = 1 := by omega
          have hp0 : ¬ ((t + 1) % 2 = 1) := by omega
          simp [hpt1, hp0]; grind
      · have hm1 : min t w = w := Nat.min_eq_right (by omega)
        have hm2 : min (t + 1) w = w := Nat.min_eq_right (by omega)
        simp [prefixVecQ, htw, Rat.mul_zero, hm1, hm2, Rat.add_zero]
  have hm := hpart m (Nat.le_refl m)
  rw [Nat.min_eq_right hw] at hm
  exact hm

/-- `altParityFn x ∈ [0, 1]` for every `x ∈ P_ord^m`. -/
theorem altParityFn_bounds_of_pOrdQ {m : Nat} {x : Fin m → Rat} (hx : POrdQ x) :
    0 ≤ altParityFn x ∧ altParityFn x ≤ 1 := by
  have hconv := (pOrdQ_iff_inConvHull_xOrd x).mp hx
  have hvert : ∀ v, XOrd v → 0 ≤ dotQ (fun j : Fin m => altSign j.val) v ∧
      dotQ (fun j : Fin m => altSign j.val) v ≤ 1 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := (xOrd_iff_exists_prefixVecQ v).mp hv
    rw [← altParityFn_eq_dotQ, altParityFn_prefixVecQ m w hw]
    by_cases hodd : w % 2 = 1 <;> simp [hodd] <;> decide
  rw [altParityFn_eq_dotQ]
  exact ⟨inConvHull_valid_ge (fun v hv => (hvert v hv).1) hconv,
         inConvHull_valid_le (fun v hv => (hvert v hv).2) hconv⟩

/-- `0 ≤ altParityFn x` for every `x ∈ P_ord^m`. -/
theorem altParityFn_nonneg_of_pOrdQ {m : Nat} {x : Fin m → Rat} (hx : POrdQ x) :
    0 ≤ altParityFn x := (altParityFn_bounds_of_pOrdQ hx).1

/-- `altParityFn x ≤ 1` for every `x ∈ P_ord^m`. -/
theorem altParityFn_le_one_of_pOrdQ {m : Nat} {x : Fin m → Rat} (hx : POrdQ x) :
    altParityFn x ≤ 1 := (altParityFn_bounds_of_pOrdQ hx).2

/-- On `X_ord^m`, `altParityFn x` is `1` iff the Hamming weight of `x` is odd (and `0` otherwise). -/
theorem altParityFn_xOrd_eq_parity {m : Nat} {x : Fin m → Rat} (hx : XOrd x) :
    altParityFn x =
      if PNP.FMP82FullBasisFormulaCore.hammingWeight (fun i => decide (x i = 1)) % 2 = 1
      then 1 else 0 := by
  obtain ⟨w, hw, rfl⟩ := (xOrd_iff_exists_prefixVecQ x).mp hx
  rw [altParityFn_prefixVecQ m w hw]
  have hbool : (fun i : Fin m => decide (prefixVecQ m w i = 1)) =
      PNP.FMP82FullBasisFormulaCore.prefixOnes m w := by
    funext i
    by_cases h : i.val < w <;> simp [prefixVecQ, PNP.FMP82FullBasisFormulaCore.prefixOnes, h]
  rw [hbool, PNP.FMP82FullBasisFormulaCore.hammingWeight_prefixOnes m w hw]

/-- Exact equivalence between `altParityFn` on `X_ord^m` and `FMP82FullBasisFormulaCore.parityFn`. -/
theorem altParityFn_eq_parityFn {m : Nat} {x : Fin m → Rat} (hx : XOrd x) :
    altParityFn x = 1 ↔
      PNP.FMP82FullBasisFormulaCore.parityFn m (fun i => decide (x i = 1)) = true := by
  rw [altParityFn_xOrd_eq_parity hx, PNP.FMP82FullBasisFormulaCore.parityFn,
      PNP.FMP82FullBasisFormulaCore.evalSym, PNP.FMP82FullBasisFormulaCore.paritySpectrum]
  dsimp only
  cases h : decide (PNP.FMP82FullBasisFormulaCore.hammingWeight (fun i => decide (x i = 1)) % 2 = 1)
  · have hne : ¬ (PNP.FMP82FullBasisFormulaCore.hammingWeight (fun i => decide (x i = 1)) % 2 = 1) := by
      intro heq; simp [heq] at h
    simp [hne]
  · have heq : PNP.FMP82FullBasisFormulaCore.hammingWeight (fun i => decide (x i = 1)) % 2 = 1 :=
      decide_eq_true_eq.mp h
    simp [heq]

/-! ## Section 4: Layered Parity DAG `D`, Constructive Path Peeling, and `[EW18-E1]`/`[EW18-E2]` Projection -/

/-- Valid arc predicate in the `(2 × (k + 1))` layered parity DAG `D` for `r : Fin k → Nat`.
An arc at layer `i` starts at `(i, α)` and carries block-prefix length `l ≤ r i` to
`(i + 1, α ⊕ (l % 2 == 1))`. Node `(0, true)` and `(k, true)` are excluded from `V`. -/
def isValidArc {k : Nat} (r : Fin k → Nat) (i : Fin k) (α : Bool) (l : Nat) : Bool :=
  decide (l ≤ r i) &&
  (if i.val = 0 then !α else true) &&
  (if i.val + 1 = k then !(xor α (decide (l % 2 = 1))) else true)

/-- Flow out of node `(i, α)` into layer `i`. -/
def layerOut {k : Nat} (r : Fin k → Nat) (y : (i : Fin k) → Bool → Nat → Rat)
    (i : Fin k) (α : Bool) : Rat :=
  ratFinSum (fun l : Fin (r i + 1) => y i α l.val)

/-- Flow entering node `(i + 1, β)` from layer `i`. -/
def layerIn {k : Nat} (r : Fin k → Nat) (y : (i : Fin k) → Bool → Nat → Rat)
    (i : Fin k) (β : Bool) : Rat :=
  ratFinSum (fun l : Fin (r i + 1) => y i (xor β (decide (l.val % 2 = 1))) l.val)

/-- Conserved nonnegative flow on `D` supported strictly on valid arcs. -/
def IsConservedFlow {k : Nat} (r : Fin k → Nat) (y : (i : Fin k) → Bool → Nat → Rat) : Prop :=
  (∀ i α l, 0 ≤ y i α l) ∧
  (∀ i α l, isValidArc r i α l = false → y i α l = 0) ∧
  (∀ (m : Nat) (hm : m + 1 < k) (β : Bool),
    layerIn r y ⟨m, by omega⟩ β = layerOut r y ⟨m + 1, hm⟩ β)

/-- Unit `s`-`t` flow predicate `y ∈ P_flow^{s-t}(D)` (`1 ≤ k`). -/
def IsSTFlow {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat)
    (y : (i : Fin k) → Bool → Nat → Rat) : Prop :=
  IsConservedFlow r y ∧ layerOut r y ⟨0, hk⟩ false = 1

/-- Parity state along a layer-length vector `lvec : Fin k → Nat` starting from `s = (0, false)`. -/
def pathParityAt {k : Nat} (lvec : Fin k → Nat) : Nat → Bool
  | 0 => false
  | m + 1 =>
    if hm : m < k then xor (pathParityAt lvec m) (decide (lvec ⟨m, hm⟩ % 2 = 1))
    else false

/-- `pathParityAt lvec m` equals the parity of the partial sum of `lvec j` for `j < m`. -/
theorem pathParityAt_eq_sum_mod {k : Nat} (lvec : Fin k → Nat) (m : Nat) (hm : m ≤ k) :
    pathParityAt lvec m =
      decide (PNP.FMP82FullBasisFormulaCore.finSum (fun j : Fin m => lvec ⟨j.val, by omega⟩) % 2 = 1) := by
  induction m with
  | zero => simp [pathParityAt, PNP.FMP82FullBasisFormulaCore.finSum]
  | succ m ih =>
    have hlt : m < k := by omega
    simp only [pathParityAt, hlt, ↓reduceDIte, ih (by omega)]
    have hsum : PNP.FMP82FullBasisFormulaCore.finSum (fun j : Fin (m + 1) => lvec ⟨j.val, by omega⟩) =
        PNP.FMP82FullBasisFormulaCore.finSum (fun j : Fin m => lvec ⟨j.val, by omega⟩) +
        lvec ⟨m, hlt⟩ := by
      apply Rat.natCast_inj.mp
      have hs := ratFinSum_snoc (fun j : Fin (m + 1) => (lvec ⟨j.val, by omega⟩ : Rat))
      rw [ratFinSum_natCast] at hs
      rw [Rat.natCast_add, hs, ratFinSum_natCast]
      rfl
    rw [hsum]
    by_cases h1 : PNP.FMP82FullBasisFormulaCore.finSum (fun j : Fin m => lvec ⟨j.val, by omega⟩) % 2 = 1 <;>
      by_cases h2 : lvec ⟨m, hlt⟩ % 2 = 1
    · have h12 : (PNP.FMP82FullBasisFormulaCore.finSum
          (fun j : Fin m => lvec ⟨j.val, by omega⟩) + lvec ⟨m, hlt⟩) % 2 = 0 := by omega
      simp [h1, h2, h12]
    · have h12 : (PNP.FMP82FullBasisFormulaCore.finSum
          (fun j : Fin m => lvec ⟨j.val, by omega⟩) + lvec ⟨m, hlt⟩) % 2 = 1 := by omega
      simp [h1, h2, h12]
    · have h12 : (PNP.FMP82FullBasisFormulaCore.finSum
          (fun j : Fin m => lvec ⟨j.val, by omega⟩) + lvec ⟨m, hlt⟩) % 2 = 1 := by omega
      simp [h1, h2, h12]
    · have h12 : (PNP.FMP82FullBasisFormulaCore.finSum
          (fun j : Fin m => lvec ⟨j.val, by omega⟩) + lvec ⟨m, hlt⟩) % 2 = 0 := by omega
      simp [h1, h2, h12]

/-- Admissible `s`-`t` path lengths: `lvec i ≤ r i` and even total sum. -/
def IsEvenPathVec {k : Nat} (r : Fin k → Nat) (lvec : Fin k → Nat) : Prop :=
  (∀ i, lvec i ≤ r i) ∧ PNP.FMP82FullBasisFormulaCore.finSum lvec % 2 = 0

/-- Unit indicator flow `pathFlow lvec` along an `s`-`t` path `lvec`. -/
def pathFlow {k : Nat} (lvec : Fin k → Nat) (i : Fin k) (α : Bool) (l : Nat) : Rat :=
  if α = pathParityAt lvec i.val ∧ l = lvec i then 1 else 0

/-- Every valid even path `lvec` generates an `IsSTFlow` (`1 ≤ k`). -/
theorem pathFlow_isSTFlow {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat) (lvec : Fin k → Nat)
    (hl : IsEvenPathVec r lvec) : IsSTFlow hk r (pathFlow lvec) := by
  refine ⟨⟨fun i α l => ?_, fun i α l hinv => ?_, fun m hm β => ?_⟩, ?_⟩
  · unfold pathFlow
    split <;> decide
  · unfold pathFlow
    by_cases hcond : α = pathParityAt lvec i.val ∧ l = lvec i
    · exfalso
      rcases hcond with ⟨rfl, rfl⟩
      have hl1 : lvec i ≤ r i := hl.1 i
      have hl0 : (i.val = 0 → pathParityAt lvec i.val = false) := by
        intro h0; rw [h0]; rfl
      have hlk : (i.val + 1 = k → xor (pathParityAt lvec i.val) (decide (lvec i % 2 = 1)) = false) := by
        intro hk1
        have hstep : xor (pathParityAt lvec i.val) (decide (lvec i % 2 = 1)) = pathParityAt lvec k := by
          have hk' : i.val + 1 = k := hk1
          have h1 : xor (pathParityAt lvec i.val) (decide (lvec i % 2 = 1)) =
              pathParityAt lvec (i.val + 1) := by
            simp [pathParityAt, i.isLt]
          exact h1.trans (congrArg (pathParityAt lvec) hk')
        rw [hstep, pathParityAt_eq_sum_mod lvec k (Nat.le_refl k)]
        have hmod : PNP.FMP82FullBasisFormulaCore.finSum (fun j : Fin k => lvec ⟨j.val, by omega⟩) % 2 = 0 := by
          simpa using hl.2
        simp [hmod]
      have hvalid : isValidArc r i (pathParityAt lvec i.val) (lvec i) = true := by
        simp only [isValidArc, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hl1, ?_⟩, ?_⟩
        · by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceIte, Bool.not_eq_true']
            rw [← h0]; exact hl0 h0
          · simp [h0]
        · by_cases hk1 : i.val + 1 = k
          · simp [hk1, hlk hk1]
          · simp [hk1]
      rw [hvalid] at hinv
      cases hinv
    · simp [hcond]
  · simp only [layerIn, layerOut, pathFlow]
    have hL : ratFinSum (fun l : Fin (r ⟨m, by omega⟩ + 1) =>
        if xor β (decide (l.val % 2 = 1)) = pathParityAt lvec m ∧ l.val = lvec ⟨m, by omega⟩
        then (1 : Rat) else 0) =
        if β = pathParityAt lvec (m + 1) then 1 else 0 := by
      have hm_lt : m < k := by omega
      have hstep : pathParityAt lvec (m + 1) =
          xor (pathParityAt lvec m) (decide (lvec ⟨m, hm_lt⟩ % 2 = 1)) := by
        simp [pathParityAt, hm_lt]
      rw [hstep]
      let l0 : Fin (r ⟨m, by omega⟩ + 1) := ⟨lvec ⟨m, hm_lt⟩, Nat.lt_succ_of_le (hl.1 ⟨m, hm_lt⟩)⟩
      by_cases hβ : β = xor (pathParityAt lvec m) (decide (lvec ⟨m, hm_lt⟩ % 2 = 1))
      · have heq : (fun l : Fin (r ⟨m, by omega⟩ + 1) =>
            if xor β (decide (l.val % 2 = 1)) = pathParityAt lvec m ∧ l.val = lvec ⟨m, by omega⟩
            then (1 : Rat) else 0) =
            fun l => if l = l0 then 1 else 0 := by
          funext l
          by_cases hl0 : l = l0
          · subst hl0; simp [l0, hβ]
          · have hne : l.val ≠ lvec ⟨m, hm_lt⟩ := fun h => hl0 (Fin.ext h)
            simp [hl0, hne]
        rw [heq, ratFinSum_indicator]
        simp [hβ]
      · have hzero : (fun l : Fin (r ⟨m, by omega⟩ + 1) =>
            if xor β (decide (l.val % 2 = 1)) = pathParityAt lvec m ∧ l.val = lvec ⟨m, by omega⟩
            then (1 : Rat) else 0) = fun _ => 0 := by
          funext l
          by_cases hle : l.val = lvec ⟨m, hm_lt⟩
          · have hne : xor β (decide (lvec ⟨m, hm_lt⟩ % 2 = 1)) ≠ pathParityAt lvec m := by
              intro h; apply hβ; rw [← h]
              cases β <;> cases decide (lvec ⟨m, hm_lt⟩ % 2 = 1) <;> rfl
            simp [hle, hne]
          · simp [hle]
        rw [hzero, ratFinSum_zero]
        simp [hβ]
    have hR : ratFinSum (fun l : Fin (r ⟨m + 1, hm⟩ + 1) =>
        if β = pathParityAt lvec (m + 1) ∧ l.val = lvec ⟨m + 1, hm⟩ then (1 : Rat) else 0) =
        if β = pathParityAt lvec (m + 1) then 1 else 0 := by
      let l0 : Fin (r ⟨m + 1, hm⟩ + 1) := ⟨lvec ⟨m + 1, hm⟩, Nat.lt_succ_of_le (hl.1 ⟨m + 1, hm⟩)⟩
      by_cases hβ : β = pathParityAt lvec (m + 1)
      · have heq : (fun l : Fin (r ⟨m + 1, hm⟩ + 1) =>
            if β = pathParityAt lvec (m + 1) ∧ l.val = lvec ⟨m + 1, hm⟩ then (1 : Rat) else 0) =
            fun l => if l = l0 then 1 else 0 := by
          funext l
          by_cases hl0 : l = l0
          · subst hl0; simp [l0, hβ]
          · have hne : l.val ≠ lvec ⟨m + 1, hm⟩ := fun h => hl0 (Fin.ext h)
            simp [hl0, hne]
        rw [heq, ratFinSum_indicator]
        simp [hβ]
      · have hzero : (fun l : Fin (r ⟨m + 1, hm⟩ + 1) =>
            if β = pathParityAt lvec (m + 1) ∧ l.val = lvec ⟨m + 1, hm⟩ then (1 : Rat) else 0) =
            fun _ => 0 := by
          funext l; simp [hβ]
        rw [hzero, ratFinSum_zero]
        simp [hβ]
    rw [hL, hR]
  · simp only [layerOut, pathFlow]
    let l0 : Fin (r ⟨0, hk⟩ + 1) := ⟨lvec ⟨0, hk⟩, Nat.lt_succ_of_le (hl.1 ⟨0, hk⟩)⟩
    have h0 : pathParityAt lvec 0 = false := rfl
    have heq : (fun l : Fin (r ⟨0, hk⟩ + 1) =>
        if false = pathParityAt lvec 0 ∧ l.val = lvec ⟨0, hk⟩ then (1 : Rat) else 0) =
        fun l => if l = l0 then 1 else 0 := by
      funext l
      by_cases hl0 : l = l0
      · subst hl0; simp [l0, pathParityAt]
      · have hne : l.val ≠ lvec ⟨0, hk⟩ := fun h => hl0 (Fin.ext h)
        simp [hl0, hne]
    rw [heq, ratFinSum_indicator]

/-- Linear projection `π_ord(y)` mapping an arc flow `y` on `D` to block-ordered variables
`x : (i : Fin k) → Fin (r i) → ℚ`: `x_i(j) = ∑_{α ∈ Bool} ∑_{l > j} y(i, α, l)`. -/
def orderedFlowProj {k : Nat} (r : Fin k → Nat) (y : (i : Fin k) → Bool → Nat → Rat) :
    (i : Fin k) → Fin (r i) → Rat :=
  fun i j =>
    ratFinSum (fun l : Fin (r i + 1) =>
      if j.val < l.val then y i false l.val + y i true l.val else 0)

/-- Projection of a unit path flow `pathFlow lvec` equals `prefixVecQ (r i) (lvec i)` in each block. -/
theorem orderedFlowProj_pathFlow {k : Nat} (r : Fin k → Nat) (lvec : Fin k → Nat)
    (hl : ∀ i, lvec i ≤ r i) (i : Fin k) :
    orderedFlowProj r (pathFlow lvec) i = prefixVecQ (r i) (lvec i) := by
  funext j
  simp only [orderedFlowProj, pathFlow, prefixVecQ]
  let l0 : Fin (r i + 1) := ⟨lvec i, Nat.lt_succ_of_le (hl i)⟩
  have hterm : ∀ l : Fin (r i + 1),
      (if j.val < l.val then
        (if false = pathParityAt lvec i.val ∧ l.val = lvec i then (1 : Rat) else 0) +
        (if true = pathParityAt lvec i.val ∧ l.val = lvec i then (1 : Rat) else 0)
      else 0) =
      if l = l0 then (if j.val < lvec i then 1 else 0) else 0 := by
    intro l
    by_cases hll0 : l = l0
    · subst hll0
      simp only [l0, ↓reduceIte]
      by_cases hjl : j.val < lvec i
      · simp only [hjl, ↓reduceIte]
        cases pathParityAt lvec i.val <;> simp [Rat.add_zero, Rat.zero_add]
      · simp [hjl]
    · have hne : l.val ≠ lvec i := fun h => hll0 (Fin.ext h)
      by_cases hjl : j.val < l.val <;> simp [hll0, hne, hjl, Rat.add_zero]
  rw [ratFinSum_congr hterm, ratFinSum_indicator]

/-- Count of strictly positive arcs in `y` across all layers `i : Fin k`. -/
def activeArcCount {k : Nat} (r : Fin k → Nat) (y : (i : Fin k) → Bool → Nat → Rat) : Nat :=
  PNP.FMP82FullBasisFormulaCore.finSum fun i : Fin k =>
    PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i + 1) => decide (0 < y i false l.val)) +
    PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i + 1) => decide (0 < y i true l.val))

private theorem exists_pos_of_ratFinSum_pos {n : Nat} {f : Fin n → Rat}
    (hnn : ∀ i, 0 ≤ f i) (hpos : 0 < ratFinSum f) : ∃ i : Fin n, 0 < f i := by
  by_cases hex : ∃ i : Fin n, 0 < f i
  · exact hex
  · exfalso
    have hz : ∀ i, f i = 0 := fun i => by
      have h1 := hnn i
      have h2 : ¬ (0 < f i) := fun hp => hex ⟨i, hp⟩
      grind
    rw [ratFinSum_congr hz, ratFinSum_zero] at hpos
    exact absurd hpos (by decide)

private theorem activeArcCount_eq_zero_of_zero_out {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat)
    {y : (i : Fin k) → Bool → Nat → Rat} (hy : IsConservedFlow r y)
    (hout : layerOut r y ⟨0, hk⟩ false = 0) :
    ∀ i α l, l ≤ r i → y i α l = 0 := by
  have hlayer : ∀ (m : Nat) (hm : m < k) (α : Bool), layerOut r y ⟨m, hm⟩ α = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm α
      cases α
      · exact hout
      · unfold layerOut
        rw [ratFinSum_congr (g := fun _ => 0)]
        · exact ratFinSum_zero
        · intro l
          apply hy.2.1 ⟨0, hm⟩ true l.val
          simp [isValidArc]
    | succ m ih =>
      intro hm β
      rw [← hy.2.2 m hm β]
      unfold layerIn
      rw [ratFinSum_congr (g := fun _ => 0)]
      · exact ratFinSum_zero
      · intro l
        have hprev := ih (by omega) (xor β (decide (l.val % 2 = 1)))
        exact ratFinSum_eq_zero_of_nonneg (fun j => hy.1 _ _ _) hprev l
  intro i α l hl
  exact ratFinSum_eq_zero_of_nonneg (fun j => hy.1 _ _ _) (hlayer i.val i.isLt α) ⟨l, Nat.lt_succ_of_le hl⟩

private theorem pathParityAt_agree {n₁ n₂ : Nat} (a : Fin n₁ → Nat) (b : Fin n₂ → Nat)
    (t : Nat) (ht1 : t ≤ n₁) (ht2 : t ≤ n₂)
    (h : ∀ (j : Nat) (hj : j < t), a ⟨j, by omega⟩ = b ⟨j, by omega⟩) :
    pathParityAt a t = pathParityAt b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have iht := ih (by omega) (by omega) (fun j hj => h j (by omega))
    have h1 : t < n₁ := by omega
    have h2 : t < n₂ := by omega
    simp only [pathParityAt, h1, h2, ↓reduceDIte, iht, h t (Nat.lt_succ_self t)]

/-- Minimum value of a function on nonempty `Fin n`. -/
def ratFinMin : {n : Nat} → 1 ≤ n → (Fin n → Rat) → Rat
  | 0, hn, _ => absurd hn (by omega)
  | 1, _, f => f ⟨0, Nat.zero_lt_one⟩
  | m + 2, _, f => min (ratFinMin (n := m + 1) (by omega) (fun i => f i.castSucc)) (f ⟨m + 1, by omega⟩)

/-- Every value of `f` is at least `ratFinMin hn f`. -/
theorem ratFinMin_le {n : Nat} (hn : 1 ≤ n) (f : Fin n → Rat) (i : Fin n) :
    ratFinMin hn f ≤ f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi; exact Rat.le_refl
    | succ m =>
      simp only [ratFinMin]
      by_cases him : i.val < m + 1
      · have hle := ih (by omega) (fun j => f j.castSucc) ⟨i.val, him⟩
        have hmin : min (ratFinMin (by omega) fun j : Fin (m + 1) => f j.castSucc)
            (f ⟨m + 1, by omega⟩) ≤
            ratFinMin (by omega) (fun j : Fin (m + 1) => f j.castSucc) := by grind
        exact Rat.le_trans hmin hle
      · have hi_lt := i.isLt
        have him' : i = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [him']
        grind

/-- If every value of `f` is positive, then `0 < ratFinMin hn f`. -/
theorem ratFinMin_pos {n : Nat} (hn : 1 ≤ n) (f : Fin n → Rat) (hpos : ∀ i, 0 < f i) :
    0 < ratFinMin hn f := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact hpos ⟨0, Nat.zero_lt_one⟩
    | succ m =>
      have h1 := ih (by omega) (fun j => f j.castSucc) (fun j => hpos j.castSucc)
      have h2 := hpos ⟨m + 1, by omega⟩
      simp only [ratFinMin]
      grind

/-- `ratFinMin hn f` is attained at some coordinate `i : Fin n`. -/
theorem ratFinMin_mem {n : Nat} (hn : 1 ≤ n) (f : Fin n → Rat) :
    ∃ i : Fin n, f i = ratFinMin hn f := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
    | succ m =>
      simp only [ratFinMin]
      rcases ih (by omega) (fun j => f j.castSucc) with ⟨i, hi⟩
      by_cases hle : ratFinMin (by omega) (fun j : Fin (m + 1) => f j.castSucc) ≤ f ⟨m + 1, by omega⟩
      · refine ⟨i.castSucc, ?_⟩
        rw [hi]
        grind
      · refine ⟨⟨m + 1, by omega⟩, ?_⟩
        grind

private theorem extract_even_path_from_flow {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat)
    {y : (i : Fin k) → Bool → Nat → Rat} (hy : IsConservedFlow r y)
    (hpos : 0 < layerOut r y ⟨0, hk⟩ false) :
    ∃ (lvec : Fin k → Nat) (w : Rat),
      IsEvenPathVec r lvec ∧ 0 < w ∧
      (∀ i α l, w * pathFlow lvec i α l ≤ y i α l) ∧
      (∃ i : Fin k, y i (pathParityAt lvec i.val) (lvec i) = w) := by
  have hpref : ∀ (t : Nat) (ht : t ≤ k),
      ∃ lpref : Fin t → Nat,
        (∀ j : Fin t, lpref j ≤ r ⟨j.val, by omega⟩) ∧
        (∀ j : Fin t, 0 < y ⟨j.val, by omega⟩ (pathParityAt lpref j.val) (lpref j)) ∧
        (∀ htk : t < k, 0 < layerOut r y ⟨t, htk⟩ (pathParityAt lpref t)) ∧
        (t = k → pathParityAt lpref k = false) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun _ => by simpa [pathParityAt] using hpos, fun h0 => absurd h0 (by omega)⟩
    | succ t ih =>
      intro ht1
      obtain ⟨lpref, hle, hypos, hout, _⟩ := ih (by omega)
      have htk : t < k := by omega
      obtain ⟨lt, hlt_pos⟩ := exists_pos_of_ratFinSum_pos
        (fun l => hy.1 ⟨t, htk⟩ (pathParityAt lpref t) l.val) (hout htk)
      have hvalid : isValidArc r ⟨t, htk⟩ (pathParityAt lpref t) lt.val = true := by
        cases hv : isValidArc r ⟨t, htk⟩ (pathParityAt lpref t) lt.val
        · have hz := hy.2.1 ⟨t, htk⟩ (pathParityAt lpref t) lt.val hv
          rw [hz] at hlt_pos
          exact absurd hlt_pos (by decide)
        · rfl
      let lpref' : Fin (t + 1) → Nat := fun j =>
        if hj : j.val < t then lpref ⟨j.val, hj⟩ else lt.val
      have hpar_eq : ∀ (s : Nat) (hs : s ≤ t), pathParityAt lpref' s = pathParityAt lpref s := by
        intro s hs
        apply pathParityAt_agree lpref' lpref s (by omega) hs
        intro j hj
        have hjt : j < t := by omega
        simp [lpref', hjt]
      have hstep : pathParityAt lpref' (t + 1) =
          xor (pathParityAt lpref t) (decide (lt.val % 2 = 1)) := by
        have hlt_t1 : t < t + 1 := Nat.lt_succ_self t
        simp only [pathParityAt, hlt_t1, ↓reduceDIte, hpar_eq t (Nat.le_refl t)]
        have hnot : ¬ (t < t) := Nat.lt_irrefl t
        simp [lpref', hnot]
      refine ⟨lpref', fun j => ?_, fun j => ?_, fun htk1 => ?_, fun htkk => ?_⟩
      · by_cases hjt : j.val < t
        · simp only [lpref', hjt, ↓reduceDIte]
          exact hle ⟨j.val, hjt⟩
        · have hjeq : j.val = t := by omega
          simp only [lpref', hjt, ↓reduceDIte]
          have : (⟨j.val, by omega⟩ : Fin k) = ⟨t, htk⟩ := Fin.ext (by dsimp; exact hjeq)
          rw [this]
          omega
      · by_cases hjt : j.val < t
        · have hlt' : j.val < t + 1 := j.isLt
          rw [hpar_eq j.val (by omega)]
          simp only [lpref', hjt, ↓reduceDIte]
          exact hypos ⟨j.val, hjt⟩
        · have hjeq : j.val = t := by omega
          have hfin : (⟨j.val, by omega⟩ : Fin k) = ⟨t, htk⟩ := Fin.ext (by dsimp; exact hjeq)
          have hpar_j : pathParityAt lpref' j.val = pathParityAt lpref t := by
            rw [hjeq, hpar_eq t (Nat.le_refl t)]
          rw [hfin, hpar_j]
          simp only [lpref', hjeq, Nat.lt_irrefl, ↓reduceDIte]
          exact hlt_pos
      · rw [hstep, ← hy.2.2 t htk1]
        have hterm : y ⟨t, htk⟩ (pathParityAt lpref t) lt.val ≤
            layerIn r y ⟨t, htk⟩ (xor (pathParityAt lpref t) (decide (lt.val % 2 = 1))) := by
          unfold layerIn
          have h1 := le_ratFinSum_of_nonneg
            (f := fun l : Fin (r ⟨t, htk⟩ + 1) =>
              y ⟨t, htk⟩ (xor (xor (pathParityAt lpref t) (decide (lt.val % 2 = 1))) (decide (l.val % 2 = 1))) l.val)
            (fun l => hy.1 _ _ _) lt
          have hxor : xor (xor (pathParityAt lpref t) (decide (lt.val % 2 = 1))) (decide (lt.val % 2 = 1)) =
              pathParityAt lpref t := by
            cases pathParityAt lpref t <;> cases decide (lt.val % 2 = 1) <;> rfl
          simpa [hxor] using h1
        grind
      · have htkk' : t + 1 = k := htkk
        rw [← htkk', hstep]
        simp only [isValidArc, htkk', ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hvalid
        exact hvalid.2
  obtain ⟨lvec, hle, hypos, _, hlast⟩ := hpref k (Nat.le_refl k)
  have heven : IsEvenPathVec r lvec := by
    refine ⟨hle, ?_⟩
    have hmod := pathParityAt_eq_sum_mod lvec k (Nat.le_refl k)
    rw [hlast rfl] at hmod
    cases h : decide (PNP.FMP82FullBasisFormulaCore.finSum (fun j : Fin k => lvec ⟨j.val, by omega⟩) % 2 = 1)
    · have hne : ¬ (PNP.FMP82FullBasisFormulaCore.finSum (fun j : Fin k => lvec ⟨j.val, by omega⟩) % 2 = 1) := by
        intro hc; simp [hc] at h
      have hev : PNP.FMP82FullBasisFormulaCore.finSum lvec % 2 = 0 := by
        have h' : PNP.FMP82FullBasisFormulaCore.finSum (fun j : Fin k => lvec ⟨j.val, by omega⟩) =
            PNP.FMP82FullBasisFormulaCore.finSum lvec :=
          PNP.FMP82FullBasisFormulaCore.finSum_congr (fun j => rfl)
        omega
      exact hev
    · rw [h] at hmod; cases hmod
  let g : Fin k → Rat := fun i => y i (pathParityAt lvec i.val) (lvec i)
  let w : Rat := ratFinMin hk g
  have hwpos : 0 < w := ratFinMin_pos hk g hypos
  refine ⟨lvec, w, heven, hwpos, fun i α l => ?_, ratFinMin_mem hk g⟩
  by_cases hcond : α = pathParityAt lvec i.val ∧ l = lvec i
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [pathFlow, ↓reduceIte, and_self, Rat.mul_one]
    exact ratFinMin_le hk g i
  · simp only [pathFlow, hcond, ↓reduceIte, Rat.mul_zero]
    exact hy.1 i α l

private theorem activeArcCount_sub_lt {k : Nat} (r : Fin k → Nat)
    {y y' : (i : Fin k) → Bool → Nat → Rat}
    (hle : ∀ i α l, l ≤ r i → y' i α l ≤ y i α l)
    (_hnn : ∀ i α l, 0 ≤ y' i α l)
    {i0 : Fin k} {α0 : Bool} {l0 : Nat} (hl0 : l0 ≤ r i0)
    (hpos : 0 < y i0 α0 l0) (hzero : y' i0 α0 l0 = 0) :
    activeArcCount r y' < activeArcCount r y := by
  let cnt : (i : Fin k) → ((i : Fin k) → Bool → Nat → Rat) → Nat := fun i z =>
    PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i + 1) => decide (0 < z i false l.val)) +
    PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i + 1) => decide (0 < z i true l.val))
  have hle_i : ∀ i : Fin k, cnt i y' ≤ cnt i y := fun i => by
    apply Nat.add_le_add <;> apply PNP.FMP82FullBasisFormulaCore.finCount_le_finCount <;>
      intro l hl <;> simp only [decide_eq_true_eq] at hl ⊢
    · have hli := hle i false l.val (by omega); grind
    · have hli := hle i true l.val (by omega); grind
  have hlt_i0 : cnt i0 y' < cnt i0 y := by
    have hstep : ∀ (b : Bool), α0 = b →
        PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i0 + 1) => decide (0 < y' i0 b l.val)) + 1 ≤
        PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i0 + 1) => decide (0 < y i0 b l.val)) := by
      intro b hb
      subst hb
      let p' : Fin (r i0 + 1) → Bool := fun l => decide (0 < y' i0 α0 l.val)
      let p : Fin (r i0 + 1) → Bool := fun l => decide (0 < y i0 α0 l.val)
      let lfin : Fin (r i0 + 1) := ⟨l0, Nat.lt_succ_of_le hl0⟩
      have hp'0 : p' lfin = false := by simp [p', lfin, hzero]
      have hp1 : p lfin = true := by simp [p, lfin, hpos]
      have hupd := PNP.FMP82FullBasisFormulaCore.finCount_update_true p' lfin hp'0
      rw [← hupd]
      apply PNP.FMP82FullBasisFormulaCore.finCount_le_finCount
      intro l hl
      by_cases hll : l = lfin
      · subst hll; exact hp1
      · simp only [hll, ↓reduceIte, p', decide_eq_true_eq] at hl ⊢
        have := hle i0 α0 l.val (by omega)
        grind
    cases α0
    · have := hstep false rfl
      have htr : PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i0 + 1) => decide (0 < y' i0 true l.val)) ≤
          PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i0 + 1) => decide (0 < y i0 true l.val)) := by
        apply PNP.FMP82FullBasisFormulaCore.finCount_le_finCount
        intro l hl; simp only [decide_eq_true_eq] at hl ⊢; have := hle i0 true l.val (by omega); grind
      dsimp only [cnt]; omega
    · have := hstep true rfl
      have hfl : PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i0 + 1) => decide (0 < y' i0 false l.val)) ≤
          PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i0 + 1) => decide (0 < y i0 false l.val)) := by
        apply PNP.FMP82FullBasisFormulaCore.finCount_le_finCount
        intro l hl; simp only [decide_eq_true_eq] at hl ⊢; have := hle i0 false l.val (by omega); grind
      dsimp only [cnt]; omega
  unfold activeArcCount
  have hdiff : ∀ i : Fin k, (if i = i0 then cnt i y' + 1 else cnt i y') ≤ cnt i y := by
    intro i
    by_cases hi : i = i0
    · subst hi; simp only [↓reduceIte]; omega
    · simp only [hi, ↓reduceIte]; exact hle_i i
  have hsum1 := PNP.FMP82FullBasisFormulaCore.finSum_le_finSum hdiff
  have hadd : PNP.FMP82FullBasisFormulaCore.finSum (fun i : Fin k => if i = i0 then cnt i y' + 1 else cnt i y') =
      PNP.FMP82FullBasisFormulaCore.finSum (fun i : Fin k => cnt i y') + 1 := by
    have heq : (fun i : Fin k => if i = i0 then cnt i y' + 1 else cnt i y') =
        (fun i : Fin k => cnt i y' + (if i = i0 then 1 else 0)) := by
      funext i; by_cases hi : i = i0 <;> simp [hi]
    rw [heq, PNP.FMP82FullBasisFormulaCore.finSum_add, PNP.FMP82FullBasisFormulaCore.finSum_indicator]
  dsimp only [cnt] at hsum1 hadd
  rw [hadd] at hsum1
  exact hsum1

/-- **Constructive Layered DAG Path-Peeling (`0`-BB replacement for Schrijver `[8]` App. 19.2):**
Every nonnegative conserved flow `y` on `D` decomposes as a nonnegative linear combination of
even `s`-`t` path flows with weight sum equal to `layerOut y (0, false)`. -/
theorem stFlow_path_decomp_scaled {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat)
    (y : (i : Fin k) → Bool → Nat → Rat) (hy : IsConservedFlow r y) :
    ∃ (m : Nat) (w : Fin m → Rat) (paths : Fin m → Fin k → Nat),
      (∀ j, 0 ≤ w j) ∧
      ratFinSum w = layerOut r y ⟨0, hk⟩ false ∧
      (∀ j, IsEvenPathVec r (paths j)) ∧
      (∀ i α l, l ≤ r i → y i α l = ratFinSum (fun j => w j * pathFlow (paths j) i α l)) := by
  suffices ∀ (n : Nat) (y : (i : Fin k) → Bool → Nat → Rat),
      activeArcCount r y ≤ n → IsConservedFlow r y →
      ∃ (m : Nat) (w : Fin m → Rat) (paths : Fin m → Fin k → Nat),
        (∀ j, 0 ≤ w j) ∧
        ratFinSum w = layerOut r y ⟨0, hk⟩ false ∧
        (∀ j, IsEvenPathVec r (paths j)) ∧
        (∀ i α l, l ≤ r i → y i α l = ratFinSum (fun j => w j * pathFlow (paths j) i α l)) by
    exact this (activeArcCount r y) y (Nat.le_refl _) hy
  intro n
  induction n with
  | zero =>
    intro y hn hy
    have hout0 : layerOut r y ⟨0, hk⟩ false = 0 := by
      by_cases h0 : layerOut r y ⟨0, hk⟩ false = 0
      · exact h0
      · exfalso
        have hpos : 0 < layerOut r y ⟨0, hk⟩ false := by
          have hnn := ratFinSum_nonneg (fun l : Fin (r ⟨0, hk⟩ + 1) => hy.1 ⟨0, hk⟩ false l.val)
          exact Rat.lt_of_le_of_ne hnn (Ne.symm h0)
        obtain ⟨l, hl⟩ := exists_pos_of_ratFinSum_pos (fun l => hy.1 ⟨0, hk⟩ false l.val) hpos
        have hcnt := PNP.FMP82FullBasisFormulaCore.finCount_pos_of_mem
          (fun l : Fin (r ⟨0, hk⟩ + 1) => decide (0 < y ⟨0, hk⟩ false l.val)) (decide_eq_true hl)
        have hle := PNP.FMP82FullBasisFormulaCore.le_finSum
          (fun i : Fin k =>
            PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i + 1) => decide (0 < y i false l.val)) +
            PNP.FMP82FullBasisFormulaCore.finCount (fun l : Fin (r i + 1) => decide (0 < y i true l.val)))
          ⟨0, hk⟩
        change _ ≤ activeArcCount r y at hle
        omega
    refine ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, ?_, fun j => Fin.elim0 j, ?_⟩
    · simp [hout0]
    · intro i α l hl
      rw [activeArcCount_eq_zero_of_zero_out hk r hy hout0 i α l hl]
      simp
  | succ n ih =>
    intro y hn hy
    by_cases h0 : layerOut r y ⟨0, hk⟩ false = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, ?_, fun j => Fin.elim0 j, ?_⟩
      · simp [h0]
      · intro i α l hl
        rw [activeArcCount_eq_zero_of_zero_out hk r hy h0 i α l hl]
        simp
    · have hpos : 0 < layerOut r y ⟨0, hk⟩ false := by
        have hnn := ratFinSum_nonneg (fun l : Fin (r ⟨0, hk⟩ + 1) => hy.1 ⟨0, hk⟩ false l.val)
        exact Rat.lt_of_le_of_ne hnn (Ne.symm h0)
      obtain ⟨lvec, wp, heven, hwp, hle_pf, ⟨i0, hi0⟩⟩ :=
        extract_even_path_from_flow hk r hy hpos
      let y' : (i : Fin k) → Bool → Nat → Rat := fun i α l => y i α l - wp * pathFlow lvec i α l
      have hpf_st := pathFlow_isSTFlow hk r lvec heven
      have hy' : IsConservedFlow r y' := by
        refine ⟨fun i α l => ?_, fun i α l hinv => ?_, fun m hm β => ?_⟩
        · have := hle_pf i α l; dsimp only [y']; grind
        · have h1 := hy.2.1 i α l hinv
          have h2 := hpf_st.1.2.1 i α l hinv
          dsimp only [y']; rw [h1, h2, Rat.mul_zero]; grind
        · unfold layerIn layerOut
          simp only [y']
          rw [ratFinSum_sub, ratFinSum_sub, ratFinSum_mul_left, ratFinSum_mul_left]
          have hcons_y := hy.2.2 m hm β
          have hcons_p := hpf_st.1.2.2 m hm β
          unfold layerIn layerOut at hcons_y hcons_p
          rw [hcons_y, hcons_p]
      have hcnt_lt : activeArcCount r y' < activeArcCount r y := by
        refine activeArcCount_sub_lt r (fun i α l _ => ?_) hy'.1 (heven.1 i0) (by rw [hi0]; exact hwp) ?_
        · dsimp only [y']
          have hpf0 : 0 ≤ pathFlow lvec i α l := hpf_st.1.1 i α l
          have := Rat.mul_nonneg (Rat.le_of_lt hwp) hpf0
          grind
        · dsimp only [y']
          have hpf1 : pathFlow lvec i0 (pathParityAt lvec i0.val) (lvec i0) = 1 := by
            simp [pathFlow]
          rw [hpf1, Rat.mul_one, hi0]
          grind
      obtain ⟨m', w', paths', hw'nn, hw'sum, hp'ev, hy'eq⟩ := ih y' (by omega) hy'
      let w : Fin (m' + 1) → Rat := fun j => if hj : j.val = 0 then wp else w' ⟨j.val - 1, by omega⟩
      let paths : Fin (m' + 1) → Fin k → Nat := fun j =>
        if hj : j.val = 0 then lvec else paths' ⟨j.val - 1, by omega⟩
      refine ⟨m' + 1, w, paths, fun j => ?_, ?_, fun j => ?_, fun i α l hl => ?_⟩
      · by_cases hj : j.val = 0
        · simp only [w, hj, ↓reduceDIte]; exact Rat.le_of_lt hwp
        · simp only [w, hj, ↓reduceDIte]; exact hw'nn _
      · rw [ratFinSum_cons]
        have hw0 : w ⟨0, Nat.zero_lt_succ m'⟩ = wp := by simp [w]
        have hw_tail : ratFinSum (fun j : Fin m' => w j.succ) = ratFinSum w' :=
          ratFinSum_congr (fun j => by
            simp only [w, Fin.val_succ, Nat.add_sub_cancel]; rfl)
        have hout_y' : layerOut r y' ⟨0, hk⟩ false = layerOut r y ⟨0, hk⟩ false - wp := by
          unfold layerOut
          simp only [y']
          rw [ratFinSum_sub, ratFinSum_mul_left]
          have hpf_out : layerOut r (pathFlow lvec) ⟨0, hk⟩ false = 1 := hpf_st.2
          unfold layerOut at hpf_out
          rw [hpf_out, Rat.mul_one]
        rw [hw0, hw_tail, hw'sum, hout_y']
        grind
      · by_cases hj : j.val = 0
        · simp only [paths, hj, ↓reduceDIte]; exact heven
        · simp only [paths, hj, ↓reduceDIte]; exact hp'ev _
      · rw [ratFinSum_cons]
        have h0 : w ⟨0, Nat.zero_lt_succ m'⟩ * pathFlow (paths ⟨0, Nat.zero_lt_succ m'⟩) i α l =
            wp * pathFlow lvec i α l := by simp [w, paths]
        have htail : ratFinSum (fun j : Fin m' => w j.succ * pathFlow (paths j.succ) i α l) =
            ratFinSum (fun j : Fin m' => w' j * pathFlow (paths' j) i α l) :=
          ratFinSum_congr (fun j => by
            simp only [w, paths, Fin.val_succ, Nat.add_sub_cancel]; rfl)
        rw [h0, htail, ← hy'eq i α l hl]
        dsimp only [y']
        grind

/-- **Unit `s`-`t` Flow Convex Decomposition (`0`-BB):** Every `y ∈ P_flow^{s-t}(D)` (`1 ≤ k`)
decomposes into a convex combination of unit even `s`-`t` path flows, and its projection
`orderedFlowProj r y` lies in `P_even^r`. -/
theorem stFlow_proj_in_pEven {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat)
    {y : (i : Fin k) → Bool → Nat → Rat} (hy : IsSTFlow hk r y) :
    InConvHull (fun z : (Σ i : Fin k, Fin (r i)) → Rat =>
        (∀ i, XOrd (fun j => z ⟨i, j⟩)) ∧
        PNP.FMP82FullBasisFormulaCore.finSum (fun i =>
          PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (z ⟨i, j⟩ = 1))) % 2 = 0)
      (fun p => orderedFlowProj r y p.1 p.2) := by
  obtain ⟨m, w, paths, hwnn, hwsum, hpev, hyeq⟩ := stFlow_path_decomp_scaled hk r y hy.1
  rw [hy.2] at hwsum
  refine ⟨m, w, fun q p => prefixVecQ (r p.1) (paths q p.1) p.2, ⟨hwnn, hwsum⟩, fun q => ?_, ?_⟩
  · refine ⟨fun i => prefixVecQ_in_XOrd (r i) (paths q i), ?_⟩
    have hcnt : ∀ i : Fin k,
        PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (prefixVecQ (r i) (paths q i) j = 1)) =
          paths q i := by
      intro i
      have hbool : (fun j : Fin (r i) => decide (prefixVecQ (r i) (paths q i) j = 1)) =
          PNP.FMP82FullBasisFormulaCore.prefixOnes (r i) (paths q i) := by
        funext j
        by_cases h : j.val < paths q i <;> simp [prefixVecQ, PNP.FMP82FullBasisFormulaCore.prefixOnes, h]
      rw [hbool, ← PNP.FMP82FullBasisFormulaCore.hammingWeight,
          PNP.FMP82FullBasisFormulaCore.hammingWeight_prefixOnes (r i) (paths q i) ((hpev q).1 i)]
    rw [PNP.FMP82FullBasisFormulaCore.finSum_congr hcnt]
    exact (hpev q).2
  · funext ⟨i, j⟩
    simp only [convCombo, orderedFlowProj]
    have hsub : ∀ l : Fin (r i + 1),
        (if j.val < l.val then y i false l.val + y i true l.val else 0) =
        ratFinSum (fun q : Fin m =>
          w q * (if j.val < l.val then pathFlow (paths q) i false l.val + pathFlow (paths q) i true l.val else 0)) := by
      intro l
      rw [hyeq i false l.val (by omega), hyeq i true l.val (by omega)]
      by_cases hjl : j.val < l.val
      · simp only [hjl, ↓reduceIte, ← ratFinSum_add]
        apply ratFinSum_congr
        intro q
        grind
      · simp only [hjl, ↓reduceIte, Rat.mul_zero, ratFinSum_zero]
    rw [ratFinSum_congr hsub, ratFinSum_swap]
    apply ratFinSum_congr
    intro q
    rw [ratFinSum_mul_left]
    congr 1
    have hproj := congrFun (orderedFlowProj_pathFlow r (paths q) (hpev q).1 i) j
    simpa [orderedFlowProj] using hproj

/-- **Converse Lifting from `P_even^r` to `P_flow^{s-t}(D)`:** Every convex combination of
even `X_ord` block tuples is the projection `orderedFlowProj r y` of an explicit `IsSTFlow`. -/
theorem pEven_lifts_to_stFlow {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat)
    {x : (i : Fin k) → Fin (r i) → Rat}
    (hx : InConvHull (fun z : (Σ i : Fin k, Fin (r i)) → Rat =>
        (∀ i, XOrd (fun j => z ⟨i, j⟩)) ∧
        PNP.FMP82FullBasisFormulaCore.finSum (fun i =>
          PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (z ⟨i, j⟩ = 1))) % 2 = 0)
      (fun p => x p.1 p.2)) :
    ∃ y : (i : Fin k) → Bool → Nat → Rat, IsSTFlow hk r y ∧ orderedFlowProj r y = x := by
  rcases hx with ⟨m, lam, v, ⟨hnn, hsum⟩, hv, hxeq⟩
  have hlen_ex : ∀ (q : Fin m) (i : Fin k),
      ∃ l : Nat, l ≤ r i ∧ (fun j => v q ⟨i, j⟩) = prefixVecQ (r i) l := fun q i =>
    (xOrd_iff_exists_prefixVecQ (fun j => v q ⟨i, j⟩)).mp ((hv q).1 i)
  let paths : Fin m → Fin k → Nat := fun q i =>
    PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (v q ⟨i, j⟩ = 1))
  have hpaths : ∀ q, IsEvenPathVec r (paths q) ∧
      ∀ i, (fun j => v q ⟨i, j⟩) = prefixVecQ (r i) (paths q i) := by
    intro q
    have hpre : ∀ i, (fun j => v q ⟨i, j⟩) = prefixVecQ (r i) (paths q i) := by
      intro i
      obtain ⟨l, hl, hvl⟩ := hlen_ex q i
      have hcnt : paths q i = l := by
        dsimp only [paths]
        have hpt : ∀ j : Fin (r i), v q ⟨i, j⟩ = prefixVecQ (r i) l j := fun j => congrFun hvl j
        have hbool : (fun j : Fin (r i) => decide (v q ⟨i, j⟩ = 1)) =
            PNP.FMP82FullBasisFormulaCore.prefixOnes (r i) l := by
          funext j
          rw [hpt j]
          by_cases h : j.val < l <;> simp [prefixVecQ, PNP.FMP82FullBasisFormulaCore.prefixOnes, h]
        rw [hbool, ← PNP.FMP82FullBasisFormulaCore.hammingWeight,
            PNP.FMP82FullBasisFormulaCore.hammingWeight_prefixOnes (r i) l hl]
      rw [hcnt, hvl]
    refine ⟨⟨fun i => PNP.FMP82FullBasisFormulaCore.finCount_le _, (hv q).2⟩, hpre⟩
  let y : (i : Fin k) → Bool → Nat → Rat := fun i α l =>
    ratFinSum (fun q : Fin m => lam q * pathFlow (paths q) i α l)
  refine ⟨y, ⟨⟨fun i α l => ?_, fun i α l hinv => ?_, fun m' hm' β => ?_⟩, ?_⟩, ?_⟩
  · dsimp only [y]
    exact ratFinSum_nonneg (fun q => Rat.mul_nonneg (hnn q) ((pathFlow_isSTFlow hk r (paths q) (hpaths q).1).1.1 i α l))
  · dsimp only [y]
    rw [ratFinSum_congr (g := fun _ => 0)]
    · exact ratFinSum_zero
    · intro q
      rw [(pathFlow_isSTFlow hk r (paths q) (hpaths q).1).1.2.1 i α l hinv, Rat.mul_zero]
  · unfold layerIn layerOut
    simp only [y]
    rw [ratFinSum_swap]
    have hRswap : ratFinSum (fun l : Fin (r ⟨m' + 1, hm'⟩ + 1) =>
        ratFinSum (fun q => lam q * pathFlow (paths q) ⟨m' + 1, hm'⟩ β l.val)) =
        ratFinSum (fun q => ratFinSum (fun l : Fin (r ⟨m' + 1, hm'⟩ + 1) =>
          lam q * pathFlow (paths q) ⟨m' + 1, hm'⟩ β l.val)) := ratFinSum_swap _
    rw [hRswap]
    apply ratFinSum_congr
    intro q
    rw [ratFinSum_mul_left, ratFinSum_mul_left]
    congr 1
    exact (pathFlow_isSTFlow hk r (paths q) (hpaths q).1).1.2.2 m' hm' β
  · unfold layerOut
    simp only [y]
    rw [ratFinSum_swap]
    have h1 : ratFinSum (fun q => ratFinSum (fun l : Fin (r ⟨0, hk⟩ + 1) =>
        lam q * pathFlow (paths q) ⟨0, hk⟩ false l.val)) =
        ratFinSum (fun q => lam q * 1) := by
      apply ratFinSum_congr
      intro q
      rw [ratFinSum_mul_left]
      have hout := (pathFlow_isSTFlow hk r (paths q) (hpaths q).1).2
      unfold layerOut at hout
      rw [hout]
    rw [h1, ratFinSum_mul_right, hsum, Rat.one_mul]
  · funext i j
    have hxi := congrFun hxeq ⟨i, j⟩
    rw [hxi]
    simp only [convCombo, orderedFlowProj, y]
    have hterm : ∀ l : Fin (r i + 1),
        (if j.val < l.val then
          ratFinSum (fun q => lam q * pathFlow (paths q) i false l.val) +
          ratFinSum (fun q => lam q * pathFlow (paths q) i true l.val)
        else 0) =
        ratFinSum (fun q =>
          lam q * (if j.val < l.val then
            pathFlow (paths q) i false l.val + pathFlow (paths q) i true l.val else 0)) := by
      intro l
      by_cases hjl : j.val < l.val
      · simp only [hjl, ↓reduceIte, ← ratFinSum_add]
        apply ratFinSum_congr; intro q; grind
      · simp only [hjl, ↓reduceIte, Rat.mul_zero, ratFinSum_zero]
    rw [ratFinSum_congr hterm, ratFinSum_swap]
    apply ratFinSum_congr
    intro q
    rw [ratFinSum_mul_left]
    have hproj := congrFun (orderedFlowProj_pathFlow r (paths q) (hpaths q).1.1 i) j
    have hveq := congrFun ((hpaths q).2 i) j
    simpa [orderedFlowProj] using congrArg (lam q * ·) (hproj.trans hveq.symm)

/-- **`[EW18-E1]` / `[EW18-E3]` Repaired Carr–Konjevod `r = 1^k` Projection (`2 ≤ k`):**
Corrects the literal paper formula `y_{((i-1,1),(i-1,0))}` (an invalid intra-layer non-arc) to
`y_{((i-1,1),(i,0))}` and requires `2 ≤ k` (since node `(1, 1)` is deleted when `k = 1`). -/
def ckRepairedProj (k : Nat) (hk : 2 ≤ k) (y : (i : Fin k) → Bool → Nat → Rat) :
    Fin k → Rat :=
  fun i =>
    if i.val = 0 then y ⟨0, by omega⟩ false 1
    else if i.val + 1 = k then y ⟨k - 1, by omega⟩ true 1
    else y i false 1 + y i true 1

/-- For `r = 1^k` (`2 ≤ k`), the repaired Carr–Konjevod projection `ckRepairedProj` coincides
pointwise with the general `orderedFlowProj` on every conserved flow `y`. -/
theorem ckRepairedProj_eq_orderedFlowProj (k : Nat) (hk : 2 ≤ k)
    {y : (i : Fin k) → Bool → Nat → Rat} (hy : IsConservedFlow (fun _ : Fin k => 1) y)
    (i : Fin k) :
    ckRepairedProj k hk y i = orderedFlowProj (fun _ : Fin k => 1) y i ⟨0, Nat.zero_lt_one⟩ := by
  have hord : orderedFlowProj (fun _ : Fin k => 1) y i ⟨0, Nat.zero_lt_one⟩ =
      y i false 1 + y i true 1 := by
    simp [orderedFlowProj, ratFinSum, List.finRange, ratListSum, Rat.zero_add, Rat.add_zero]
  rw [hord]
  unfold ckRepairedProj
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    have hidx : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hidx]
    have hz : y ⟨0, by omega⟩ true 1 = 0 := hy.2.1 ⟨0, by omega⟩ true 1 (by simp [isValidArc])
    rw [hz, Rat.add_zero]
  · by_cases hk1 : i.val + 1 = k
    · simp only [h0, hk1, ↓reduceIte]
      have hidx : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      have hk1' : (k - 1) + 1 = k := by omega
      have hz : y ⟨k - 1, by omega⟩ false 1 = 0 :=
        hy.2.1 ⟨k - 1, by omega⟩ false 1 (by simp [isValidArc, hk1'])
      rw [hz, Rat.zero_add]
    · simp [h0, hk1]

/-- **`[EW18-E1]` / `[EW18-E3]` `k = 1` Guard & Intra-Layer Arc Refutation:**
At `k = 1`, node `(1, true)` is excluded from the vertex set (`isValidArc` forbids `(0, false) → (1, true)`),
and for `k ≥ 2`, no arc in `D` connects `(i - 1, 1)` to `(i - 1, 0)` (every arc advances from layer `i - 1`
to `i`). -/
theorem ew18_e1_ck_k1_and_arc_witness :
    isValidArc (fun _ : Fin 1 => 1) ⟨0, Nat.zero_lt_one⟩ false 1 = false ∧
    isValidArc (fun _ : Fin 1 => 2) ⟨0, Nat.zero_lt_one⟩ false 1 = false ∧
    isValidArc (fun _ : Fin 1 => 2) ⟨0, Nat.zero_lt_one⟩ false 2 = true := by
  decide

end PNP.ErmelWalter18OrderedParityCore
