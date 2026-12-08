/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ArithmeticFormulaCentroidBalancingCore
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Arithmetic Formula Homogenization & Set-Multilinearization (Raz Theorems 1 & 3)

This module formalizes top-down degree-bounded homogenization (**Theorem 1**) and top-down
set-multilinearization (**Theorem 3**) for general `{+, *}` arithmetic formulas over arbitrary
commutative semirings `R`, following Ran Raz (*STOC* 2010, `doi:10.1145/1806689.1806780`;
*J. ACM* **60**(6), Art. 40, 2013, `doi:10.1145/2535928`), together with `balanceFormula` from
`PNP.ArithmeticFormulaCentroidBalancingCore`:

1. **Balanced Tree Folding & Binomial Identities (`Section 1`):**
   - Generic balanced binary tree summation `foldBalanced` preserving semiring evaluation,
     additive leaf counts, max product-depth, and `⌈log₂ m⌉` additive depth overhead across both
     homogeneous formulas `HomFormula` and set-multilinear formulas `SMFormula`.
   - Exact hockey-stick identity `sum_range_choose_add` and subset-cardinal exponential identity
     `sum_powerset_pow_card`.
2. **Homogeneous Formulas & Top-Down Homogenization (`Section 2`, Raz Theorem 1):**
   - Formalizes `HomFormula R n` with syntactic homogeneity invariant `IsHomog` of degree `synDeg`,
     exact homogeneity of `toMvPoly`, and compilation `homogAt F D` / `homogUpTo F r` with:
     - exact agreement with `MvPolynomial.homogeneousComponent D F.toMvPoly`,
     - preserved multiplicative depth (`prodDepth ≤ F.prodDepth`) and controlled depth
       (`depth ≤ F.depth + F.prodDepth * ceilLog2 (D + 1)`),
     - leaf-size bound `Nat.choose (F.prodDepth + D) D * F.leafSize` (and
       `Nat.choose (F.prodDepth + r + 1) r * F.leafSize` up to degree `r`), sharpening to
       `Nat.choose (2 * ceilLog2 F.leafSize + r + 1) r * (2 * F.leafSize ^ 2)` after balancing.
3. **Set-Multilinear Decomposition & Top-Down Set-Multilinearization (`Section 3`, Raz Theorem 3):**
   - Defines `setMultilinPart` extracting the exact set-multilinear component supported on variable
     block subset `S : Finset (Fin r)` under any partition `part : Fin N → Fin r`, proving its
     exact partition convolution `setMultilinPart_mul`.
   - Defines `SMFormula R r N` with syntactic partition discipline `Valid part`, compiles any
     `F : ArithFormula R N` into `setMultilin part F S` computing `setMultilinPart part S F.toMvPoly`
     with `prodDepth ≤ F.prodDepth`, `depth ≤ F.depth + S.card * F.prodDepth`, and leaf-size at most
     `(F.prodDepth + 1) ^ S.card * F.leafSize ≤ (F.prodDepth + 2) ^ S.card * F.leafSize`.
4. **Balanced Theorem 3 & Sharpness vs. Bottom-Up Multilinearization (`Section 4`):**
   - Combines `balanceFormula` with `setMultilin` to obtain `((2 * ceilLog2 s + 2) ^ r) * (2 * s ^ 2)`
     set-multilinear formula size and proves strict asymptotic improvement `(d + 2)^r < smCost^d`
     over bottom-up multilinearization (`smCost^d` for `smCost ≥ 2^r`, `d ≥ 3`, `r ≥ 1`, e.g.
     Forbes 2024's bottom-up product-depth exponential).
-/

namespace PNP.FormulaHomogenizationAndSetMultilitCore

open scoped BigOperators
open PNP.ArithmeticFormulaCentroidBalancingCore

/-! ## Section 1: Balanced Tree Folding, Hockey-Stick & Powerset Identities -/

/-- Generic balanced binary tree summation over a list `xs` using binary operator `add`
(returning `fallback` on the empty list). Lists of length `≥ 2` split at `xs.length / 2`. -/
def foldBalanced {α : Type*} (fallback : α) (add : α → α → α) (xs : List α) : α :=
  if _h : xs.length ≤ 1 then
    match xs with
    | [] => fallback
    | x :: _ => x
  else
    let mid := xs.length / 2
    add (foldBalanced fallback add (xs.take mid)) (foldBalanced fallback add (xs.drop mid))
termination_by xs.length
decreasing_by
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

private theorem foldBalanced_nil {α : Type*} (fallback : α) (add : α → α → α) :
    foldBalanced fallback add [] = fallback := by
  rw [foldBalanced]; simp

private theorem foldBalanced_singleton {α : Type*} (fallback : α) (add : α → α → α) (x : α) :
    foldBalanced fallback add [x] = x := by
  rw [foldBalanced]; simp

private theorem foldBalanced_split {α : Type*} (fallback : α) (add : α → α → α)
    (xs : List α) (hxs : 2 ≤ xs.length) :
    foldBalanced fallback add xs =
      add (foldBalanced fallback add (xs.take (xs.length / 2)))
          (foldBalanced fallback add (xs.drop (xs.length / 2))) := by
  rw [foldBalanced]
  have hnot : ¬ xs.length ≤ 1 := by omega
  simp [hnot]

/-- Evaluation of `foldBalanced` in any `[AddMonoid P]` equals the mapped list sum whenever `eval`
maps `addOp` to `+` and `fallback` to `0`. -/
theorem map_sum_foldBalanced {α P : Type*} [AddMonoid P]
    (fallback : α) (addOp : α → α → α) (eval : α → P)
    (hfb : eval fallback = 0)
    (hadd : ∀ x y, eval (addOp x y) = eval x + eval y) :
    ∀ xs : List α, eval (foldBalanced fallback addOp xs) = (xs.map eval).sum := by
  intro xs
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind m ih =>
      subst hn
      rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · simp [foldBalanced_nil, hfb]
      · simp [foldBalanced_singleton]
      · set xs := x :: y :: rest
        have hlen : 2 ≤ xs.length := by simp [xs]
        let mid := xs.length / 2
        have hlt1 : (xs.take mid).length < xs.length := by rw [List.length_take]; omega
        have hlt2 : (xs.drop mid).length < xs.length := by rw [List.length_drop]; omega
        rw [foldBalanced_split fallback addOp xs hlen, hadd,
          ih _ hlt1 (xs.take mid) rfl, ih _ hlt2 (xs.drop mid) rfl]
        have hcat : xs.take mid ++ xs.drop mid = xs := List.take_append_drop mid xs
        conv_rhs => rw [← hcat, List.map_append, List.sum_append]

/-- Additive leaf-size exact equality for `foldBalanced` on nonempty lists. -/
theorem leafSize_foldBalanced {α : Type*} (fallback : α) (addOp : α → α → α)
    (ls : α → Nat) (hadd : ∀ x y, ls (addOp x y) = ls x + ls y) :
    ∀ xs : List α, xs ≠ [] → ls (foldBalanced fallback addOp xs) = (xs.map ls).sum := by
  intro xs hne
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind m ih =>
      subst hn
      rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · exact absurd rfl hne
      · simp [foldBalanced_singleton]
      · set xs := x :: y :: rest
        have hlen : 2 ≤ xs.length := by simp [xs]
        let mid := xs.length / 2
        have hlt1 : (xs.take mid).length < xs.length := by rw [List.length_take]; omega
        have hlt2 : (xs.drop mid).length < xs.length := by rw [List.length_drop]; omega
        have hne1 : xs.take mid ≠ [] := by
          intro h0; have : (xs.take mid).length = 0 := by rw [h0]; rfl
          rw [List.length_take] at this; omega
        have hne2 : xs.drop mid ≠ [] := by
          intro h0; have : (xs.drop mid).length = 0 := by rw [h0]; rfl
          rw [List.length_drop] at this; omega
        rw [foldBalanced_split fallback addOp xs hlen, hadd,
          ih _ hlt1 (xs.take mid) hne1 rfl, ih _ hlt2 (xs.drop mid) hne2 rfl]
        have hcat : xs.take mid ++ xs.drop mid = xs := List.take_append_drop mid xs
        conv_rhs => rw [← hcat, List.map_append, List.sum_append]

/-- Predicate preservation for `foldBalanced`. -/
theorem prop_foldBalanced {α : Type*} (fallback : α) (addOp : α → α → α) (P : α → Prop)
    (hfb : P fallback) (hadd : ∀ x y, P x → P y → P (addOp x y)) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → P (foldBalanced fallback addOp xs) := by
  intro xs hxs
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind m ih =>
      subst hn
      rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · rw [foldBalanced_nil]; exact hfb
      · rw [foldBalanced_singleton]; exact hxs x (by simp)
      · set xs := x :: y :: rest
        have hlen : 2 ≤ xs.length := by simp [xs]
        let mid := xs.length / 2
        have hlt1 : (xs.take mid).length < xs.length := by rw [List.length_take]; omega
        have hlt2 : (xs.drop mid).length < xs.length := by rw [List.length_drop]; omega
        rw [foldBalanced_split fallback addOp xs hlen]
        exact hadd _ _
          (ih _ hlt1 (xs.take mid) (fun z hz => hxs z (List.mem_of_mem_take hz)) rfl)
          (ih _ hlt2 (xs.drop mid) (fun z hz => hxs z (List.mem_of_mem_drop hz)) rfl)

/-- Max-bound preservation for `foldBalanced` (e.g. `prodDepth`) on nonempty lists. -/
theorem max_foldBalanced_le {α : Type*} (fallback : α) (addOp : α → α → α) (f : α → Nat)
    (hadd : ∀ x y, f (addOp x y) = max (f x) (f y)) (M : Nat) :
    ∀ xs : List α, xs ≠ [] → (∀ x ∈ xs, f x ≤ M) → f (foldBalanced fallback addOp xs) ≤ M := by
  intro xs hne hxs
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind m ih =>
      subst hn
      rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · exact absurd rfl hne
      · rw [foldBalanced_singleton]; exact hxs x (by simp)
      · set xs := x :: y :: rest
        have hlen : 2 ≤ xs.length := by simp [xs]
        have hlt1 : (xs.take (xs.length / 2)).length < xs.length := by rw [List.length_take]; omega
        have hlt2 : (xs.drop (xs.length / 2)).length < xs.length := by rw [List.length_drop]; omega
        have hne1 : xs.take (xs.length / 2) ≠ [] := by
          intro h0; have : (xs.take (xs.length / 2)).length = 0 := by rw [h0]; rfl
          rw [List.length_take] at this; omega
        have hne2 : xs.drop (xs.length / 2) ≠ [] := by
          intro h0; have : (xs.drop (xs.length / 2)).length = 0 := by rw [h0]; rfl
          rw [List.length_drop] at this; omega
        have ih1 := ih _ hlt1 _ hne1 (fun z hz => hxs z (List.mem_of_mem_take hz)) rfl
        have ih2 := ih _ hlt2 _ hne2 (fun z hz => hxs z (List.mem_of_mem_drop hz)) rfl
        rw [foldBalanced_split fallback addOp xs hlen, hadd]
        exact max_le ih1 ih2

/-- Balanced depth bound for `foldBalanced`: adding `ceilLog2 xs.length` depth overhead. -/
theorem depth_foldBalanced_le {α : Type*} (fallback : α) (addOp : α → α → α) (dep : α → Nat)
    (hadd : ∀ x y, dep (addOp x y) = 1 + max (dep x) (dep y)) (M : Nat) :
    ∀ xs : List α, xs ≠ [] → (∀ x ∈ xs, dep x ≤ M) →
      dep (foldBalanced fallback addOp xs) ≤ M + ceilLog2 xs.length := by
  intro xs hne hxs
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind m ih =>
      subst hn
      rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · exact absurd rfl hne
      · rw [foldBalanced_singleton]
        simpa using hxs x (by simp)
      · set xs := x :: y :: rest
        have hlen : 2 ≤ xs.length := by simp [xs]
        have hlt1 : (xs.take (xs.length / 2)).length < xs.length := by rw [List.length_take]; omega
        have hlt2 : (xs.drop (xs.length / 2)).length < xs.length := by rw [List.length_drop]; omega
        have hne1 : xs.take (xs.length / 2) ≠ [] := by
          intro h0; have : (xs.take (xs.length / 2)).length = 0 := by rw [h0]; rfl
          rw [List.length_take] at this; omega
        have hne2 : xs.drop (xs.length / 2) ≠ [] := by
          intro h0; have : (xs.drop (xs.length / 2)).length = 0 := by rw [h0]; rfl
          rw [List.length_drop] at this; omega
        have ih1 := ih _ hlt1 _ hne1 (fun z hz => hxs z (List.mem_of_mem_take hz)) rfl
        have ih2 := ih _ hlt2 _ hne2 (fun z hz => hxs z (List.mem_of_mem_drop hz)) rfl
        have hlen1 : (xs.take (xs.length / 2)).length ≤ (xs.length + 1) / 2 := by
          rw [List.length_take]; omega
        have hlen2 : (xs.drop (xs.length / 2)).length ≤ (xs.length + 1) / 2 := by
          rw [List.length_drop]; omega
        have hc1 : ceilLog2 (xs.take (xs.length / 2)).length + 1 ≤ ceilLog2 xs.length :=
          (Nat.add_le_add_right (ceilLog2_mono hlen1) 1).trans (ceilLog2_half_add_one_le hlen)
        have hc2 : ceilLog2 (xs.drop (xs.length / 2)).length + 1 ≤ ceilLog2 xs.length :=
          (Nat.add_le_add_right (ceilLog2_mono hlen2) 1).trans (ceilLog2_half_add_one_le hlen)
        rw [foldBalanced_split fallback addOp xs hlen, hadd]
        omega

/-- Subset-union preservation for `foldBalanced` (for `vars` tracking). -/
theorem vars_foldBalanced_subset {α β : Type*} [DecidableEq β] (fallback : α) (addOp : α → α → α)
    (v : α → Finset β) (hfb : v fallback = ∅) (hadd : ∀ x y, v (addOp x y) = v x ∪ v y)
    (V : Finset β) :
    ∀ xs : List α, (∀ x ∈ xs, v x ⊆ V) → v (foldBalanced fallback addOp xs) ⊆ V :=
  prop_foldBalanced fallback addOp (fun x => v x ⊆ V) (by rw [hfb]; exact Finset.empty_subset V)
    (fun x y hx hy => by rw [hadd]; exact Finset.union_subset hx hy)

private theorem sum_map_range_eq_finset_sum {P : Type*} [AddCommMonoid P]
    (n : Nat) (f : Nat → P) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ih, Finset.sum_range_succ]

private theorem sum_map_finset_toList {α P : Type*} [AddCommMonoid P]
    (s : Finset α) (f : α → P) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  calc
    (s.toList.map f).sum = ((s.toList : Multiset α).map f).sum := by simp
    _ = (s.val.map f).sum := by simp
    _ = ∑ x ∈ s, f x := rfl

/-- **Hockey-Stick Identity (`sum_range_choose_add`):**
`∑_{i=0}^k C(n + i, i) = C(n + k + 1, k)`. -/
theorem sum_range_choose_add (n k : Nat) :
    ∑ i ∈ Finset.range (k + 1), Nat.choose (n + i) i = Nat.choose (n + k + 1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : n + (k + 1) = n + k + 1 := by omega
      rw [h1]
      exact (Nat.choose_succ_succ (n + k + 1) k).symm

/-- **Powerset Exponential Sum (`sum_powerset_pow_card`):**
`∑_{T ⊆ S} x ^ |T| = (x + 1) ^ |S|`. -/
theorem sum_powerset_pow_card {α : Type*} [DecidableEq α] (x : Nat) (S : Finset α) :
    ∑ T ∈ S.powerset, x ^ T.card = (x + 1) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset α)) := by
          intro A hA B hB hab
          have haA : a ∉ A := fun h => ha ((Finset.mem_powerset.mp hA) h)
          have haB : a ∉ B := fun h => ha ((Finset.mem_powerset.mp hB) h)
          exact Finset.erase_insert haA ▸ Finset.erase_insert haB ▸ congrArg (fun Z => Z.erase a) hab
        rw [Finset.sum_image (fun A hA B hB hab => hinj hA hB hab), ih]
        have hterm : ∑ T ∈ S.powerset, x ^ (insert a T).card =
            x * ∑ T ∈ S.powerset, x ^ T.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha ((Finset.mem_powerset.mp hT) h)
          rw [Finset.card_insert_of_notMem haT, pow_succ']
        rw [hterm, ih, Finset.card_insert_of_notMem ha]
        ring
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        rcases Finset.mem_image.mp hT2 with ⟨A, _, rfl⟩
        exact ha ((Finset.mem_powerset.mp hT1) (Finset.mem_insert_self a A))

/-- Complement-powerset identity `∑_{T ⊆ S} x ^ |S \ T| = (x + 1) ^ |S|`. -/
theorem sum_powerset_pow_sdiff_card {α : Type*} [DecidableEq α] (x : Nat) (S : Finset α) :
    ∑ T ∈ S.powerset, x ^ (S \ T).card = (x + 1) ^ S.card := by
  have heq : ∑ T ∈ S.powerset, x ^ (S \ T).card = ∑ T ∈ S.powerset, x ^ T.card := by
    refine Finset.sum_bij (fun T _ => S \ T) (fun T _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun T₁ hT₁ T₂ hT₂ h => by
        have h1 := Finset.mem_powerset.mp hT₁
        have h2 := Finset.mem_powerset.mp hT₂
        simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using
          congrArg (fun Z => S \ Z) h)
      (fun T hT => ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
      (fun _ _ => rfl)
  exact heq.trans (sum_powerset_pow_card x S)

/-- Splitting `(P * Q)` into degree-`D` homogeneous components over `0..D`. -/
theorem homogeneousComponent_mul_eq_sum {R : Type*} [CommSemiring R] {n : Nat}
    (P Q : MvPolynomial (Fin n) R) (D : Nat) :
    MvPolynomial.homogeneousComponent D (P * Q) =
      ∑ i ∈ Finset.range (D + 1),
        MvPolynomial.homogeneousComponent i P * MvPolynomial.homogeneousComponent (D - i) Q := by
  classical
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  by_cases hd : d.degree = D
  · simp only [hd, ↓reduceIte]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum_deg : x.1.degree + x.2.degree = D := by
      have := Finset.mem_antidiagonal.mp hx
      rw [← map_add, this, hd]
    have hx1_lt : x.1.degree ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single x.1.degree]
    · have hx2 : x.2.degree = D - x.1.degree := by omega
      simp [hx2]
    · intro a _ hne
      simp [hne.symm]
    · intro hnot; exact absurd hx1_lt hnot
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun x hx => ?_
    have hsum_deg : x.1.degree + x.2.degree = d.degree := by
      have := Finset.mem_antidiagonal.mp hx
      rw [← map_add, this]
    have ha_le : a ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases h1 : x.1.degree = a <;> by_cases h2 : x.2.degree = D - a
    · exfalso; apply hd; omega
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]

/-- For `P : MvPolynomial (Fin n) R` of total degree `≤ r`, summing `homogeneousComponent k P`
for `k = 0..r` recovers `P`. -/
theorem sum_range_homogeneousComponent_of_totalDegree_le {R : Type*} [CommSemiring R] {n : Nat}
    {P : MvPolynomial (Fin n) R} {r : Nat} (hdeg : P.totalDegree ≤ r) :
    ∑ k ∈ Finset.range (r + 1), MvPolynomial.homogeneousComponent k P = P := by
  ext d
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hd : d.degree ≤ r
  · have hmem : d.degree ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single d.degree]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hnot; exact absurd hmem hnot
  · have hcoeff0 : P.coeff d = 0 := by
      by_contra hne
      have hsupp : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := MvPolynomial.le_totalDegree hsupp
      change d.degree ≤ P.totalDegree at hle
      omega
    rw [hcoeff0]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp

/-! ## Section 2: Syntactically Homogeneous Formulas & Raz Theorem 1 -/

/-- Binary `{+, *}` arithmetic formula with syntactic zero leaf `.zero d` tagged at degree `d`. -/
inductive HomFormula (R : Type*) (n : Nat) where
  -- Zero leaf tagged at formal degree `d`.
  | zero : Nat → HomFormula R n
  -- Constant scalar leaf `c : R` (degree `0`).
  | const : R → HomFormula R n
  -- Input variable leaf `X_i` (degree `1`).
  | var : Fin n → HomFormula R n
  -- Binary addition gate `a + b`.
  | add : HomFormula R n → HomFormula R n → HomFormula R n
  -- Binary multiplication gate `a * b`.
  | mul : HomFormula R n → HomFormula R n → HomFormula R n
  deriving DecidableEq

namespace HomFormula

/-- Syntactic formal degree of a `HomFormula R n`. -/
def synDeg {R : Type*} {n : Nat} : HomFormula R n → Nat
  | .zero d => d
  | .const _ => 0
  | .var _ => 1
  | .add a _ => a.synDeg
  | .mul a b => a.synDeg + b.synDeg

/-- Syntactic homogeneity invariant: every `.add` gate combines children of identical `synDeg`. -/
def IsHomog {R : Type*} {n : Nat} : HomFormula R n → Prop
  | .zero _ => True
  | .const _ => True
  | .var _ => True
  | .add a b => a.IsHomog ∧ b.IsHomog ∧ a.synDeg = b.synDeg
  | .mul a b => a.IsHomog ∧ b.IsHomog

/-- Leaf count (`leafSize`) of a `HomFormula R n`. -/
def leafSize {R : Type*} {n : Nat} : HomFormula R n → Nat
  | .zero _ => 1
  | .const _ => 1
  | .var _ => 1
  | .add a b => a.leafSize + b.leafSize
  | .mul a b => a.leafSize + b.leafSize

/-- Every `HomFormula` has strictly positive `leafSize`. -/
theorem leafSize_pos {R : Type*} {n : Nat} : ∀ H : HomFormula R n, 0 < H.leafSize
  | .zero _ | .const _ | .var _ => Nat.one_pos
  | .add a _ | .mul a _ => Nat.add_pos_left (leafSize_pos a) _

/-- Tree depth (`depth`) of a `HomFormula R n`. -/
def depth {R : Type*} {n : Nat} : HomFormula R n → Nat
  | .zero _ => 0
  | .const _ => 0
  | .var _ => 0
  | .add a b => 1 + max a.depth b.depth
  | .mul a b => 1 + max a.depth b.depth

/-- Multiplicative product depth (`prodDepth`) of a `HomFormula R n`. -/
def prodDepth {R : Type*} {n : Nat} : HomFormula R n → Nat
  | .zero _ => 0
  | .const _ => 0
  | .var _ => 0
  | .add a b => max a.prodDepth b.prodDepth
  | .mul a b => 1 + max a.prodDepth b.prodDepth

/-- Syntactic variable support `vars` of a `HomFormula R n`. -/
def vars {R : Type*} {n : Nat} : HomFormula R n → Finset (Fin n)
  | .zero _ => ∅
  | .const _ => ∅
  | .var i => {i}
  | .add a b => a.vars ∪ b.vars
  | .mul a b => a.vars ∪ b.vars

/-- Formal polynomial in `MvPolynomial (Fin n) R` computed by `H : HomFormula R n`. -/
noncomputable def toMvPoly {R : Type*} [CommSemiring R] {n : Nat} :
    HomFormula R n → MvPolynomial (Fin n) R
  | .zero _ => 0
  | .const c => MvPolynomial.C c
  | .var i => MvPolynomial.X i
  | .add a b => a.toMvPoly + b.toMvPoly
  | .mul a b => a.toMvPoly * b.toMvPoly

/-- Every syntactically homogeneous `HomFormula` computes a mathematically homogeneous polynomial
of degree `H.synDeg`. -/
theorem toMvPoly_isHomogeneous {R : Type*} [CommSemiring R] {n : Nat} :
    ∀ {H : HomFormula R n}, H.IsHomog → H.toMvPoly.IsHomogeneous H.synDeg
  | .zero d, _ => MvPolynomial.isHomogeneous_zero _ _ d
  | .const c, _ => MvPolynomial.isHomogeneous_C _ c
  | .var i, _ => MvPolynomial.isHomogeneous_X _ i
  | .add a b, ⟨ha, hb, heq⟩ => by
      simpa only [toMvPoly, synDeg] using
        (toMvPoly_isHomogeneous ha).add (heq ▸ toMvPoly_isHomogeneous hb)
  | .mul a b, ⟨ha, hb⟩ => by
      simpa only [toMvPoly, synDeg] using
        (toMvPoly_isHomogeneous ha).mul (toMvPoly_isHomogeneous hb)

/-- Forgetful translation of `HomFormula R n` into an unrestricted `ArithFormula R n`. -/
def toArithFormula {R : Type*} [Zero R] {n : Nat} : HomFormula R n → ArithFormula R n
  | .zero _ => .const 0
  | .const c => .const c
  | .var i => .var i
  | .add a b => .add a.toArithFormula b.toArithFormula
  | .mul a b => .mul a.toArithFormula b.toArithFormula

/-- `toArithFormula` preserves formal polynomials, `leafSize`, `depth`, `prodDepth`, and `vars`. -/
theorem toArithFormula_spec {R : Type*} [CommSemiring R] {n : Nat} :
    ∀ H : HomFormula R n,
      H.toArithFormula.toMvPoly = H.toMvPoly ∧
      H.toArithFormula.leafSize = H.leafSize ∧
      H.toArithFormula.depth = H.depth ∧
      H.toArithFormula.prodDepth = H.prodDepth ∧
      H.toArithFormula.vars ⊆ H.vars
  | .zero _ => by simp [toArithFormula, ArithFormula.toMvPoly, ArithFormula.evalRing, toMvPoly,
      ArithFormula.leafSize, leafSize, ArithFormula.depth, depth, ArithFormula.prodDepth,
      prodDepth, ArithFormula.vars, vars]
  | .const _ => by simp [toArithFormula, ArithFormula.toMvPoly, ArithFormula.evalRing, toMvPoly,
      ArithFormula.leafSize, leafSize, ArithFormula.depth, depth, ArithFormula.prodDepth,
      prodDepth, ArithFormula.vars, vars]
  | .var _ => by simp [toArithFormula, ArithFormula.toMvPoly, ArithFormula.evalRing, toMvPoly,
      ArithFormula.leafSize, leafSize, ArithFormula.depth, depth, ArithFormula.prodDepth,
      prodDepth, ArithFormula.vars, vars]
  | .add a b => by
      have ha := toArithFormula_spec a
      have hb := toArithFormula_spec b
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [toArithFormula, toMvPoly, ha.1, hb.1]
      · simp [toArithFormula, ArithFormula.leafSize, leafSize, ha.2.1, hb.2.1]
      · simp [toArithFormula, ArithFormula.depth, depth, ha.2.2.1, hb.2.2.1]
      · simp [toArithFormula, ArithFormula.prodDepth, prodDepth, ha.2.2.2.1, hb.2.2.2.1]
      · simp only [toArithFormula, ArithFormula.vars, vars]
        exact Finset.union_subset_union ha.2.2.2.2 hb.2.2.2.2
  | .mul a b => by
      have ha := toArithFormula_spec a
      have hb := toArithFormula_spec b
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [toArithFormula, toMvPoly, ha.1, hb.1]
      · simp [toArithFormula, ArithFormula.leafSize, leafSize, ha.2.1, hb.2.1]
      · simp [toArithFormula, ArithFormula.depth, depth, ha.2.2.1, hb.2.2.1]
      · simp [toArithFormula, ArithFormula.prodDepth, prodDepth, ha.2.2.2.1, hb.2.2.2.1]
      · simp only [toArithFormula, ArithFormula.vars, vars]
        exact Finset.union_subset_union ha.2.2.2.2 hb.2.2.2.2

end HomFormula

/-- **Raz Top-Down Homogenization (`homogAt F D`):**
Extracts the homogeneous degree-`D` part of an `ArithFormula R n` top-down, emitting a balanced
binary sum at each multiplication gate over splits `i + (D - i) = D`. -/
def homogAt {R : Type*} {n : Nat} : ArithFormula R n → Nat → HomFormula R n
  | .const c, 0 => .const c
  | .const _, d + 1 => .zero (d + 1)
  | .var i, 1 => .var i
  | .var _, D => .zero D
  | .add a b, D => .add (homogAt a D) (homogAt b D)
  | .mul a b, D =>
      foldBalanced (.zero D) HomFormula.add
        ((List.range (D + 1)).map fun i => .mul (homogAt a i) (homogAt b (D - i)))

/-- **Degree-Bounded Homogenization Prefix Sum (`homogUpTo F r`):**
Sums the homogeneous formulas `homogAt F k` for `0 ≤ k ≤ r` in a balanced binary tree. -/
def homogUpTo {R : Type*} [Zero R] {n : Nat} (F : ArithFormula R n) (r : Nat) :
    ArithFormula R n :=
  foldBalanced (.const 0) .add
    ((List.range (r + 1)).map fun k => (homogAt F k).toArithFormula)

private theorem degree_eq_zero_iff_eq_zero {n : Nat} (d : Fin n →₀ Nat) :
    d.degree = 0 ↔ d = 0 := by
  constructor
  · intro hd
    ext i
    by_cases hi : d i = 0
    · exact hi
    · have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
      have hle : d i ≤ ∑ x ∈ d.support, d x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      change (∑ x ∈ d.support, d x) = 0 at hd
      omega
  · rintro rfl; simp

private theorem homogAt_const_toMvPoly {R : Type*} [CommSemiring R] {n : Nat}
    (c : R) (D : Nat) :
    MvPolynomial.homogeneousComponent D (MvPolynomial.C c : MvPolynomial (Fin n) R) =
      (homogAt (.const c) D).toMvPoly := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
  by_cases hd0 : d = 0
  · subst hd0
    cases D with
    | zero => simp [homogAt, HomFormula.toMvPoly, MvPolynomial.coeff_C]
    | succ D => simp [homogAt, HomFormula.toMvPoly]
  · have hdeg : d.degree ≠ 0 := fun h => hd0 ((degree_eq_zero_iff_eq_zero d).mp h)
    cases D with
    | zero => simp [homogAt, HomFormula.toMvPoly, MvPolynomial.coeff_C, hdeg, Ne.symm hd0]
    | succ D => simp [homogAt, HomFormula.toMvPoly, Ne.symm hd0]

private theorem homogAt_var_toMvPoly {R : Type*} [CommSemiring R] {n : Nat}
    (i : Fin n) (D : Nat) :
    MvPolynomial.homogeneousComponent D (MvPolynomial.X i : MvPolynomial (Fin n) R) =
      (homogAt (.var i) D).toMvPoly := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.X, MvPolynomial.coeff_monomial]
  by_cases hm : Finsupp.single i 1 = d
  · subst hm
    have hd1 : (Finsupp.single i 1).degree = 1 := by simp [Finsupp.degree_single]
    rcases D with _ | _ | D
    · simp [homogAt, HomFormula.toMvPoly, hd1]
    · simp [homogAt, HomFormula.toMvPoly, hd1, MvPolynomial.X]
    · simp [homogAt, HomFormula.toMvPoly, hd1]
  · have hcoeff0 : (if Finsupp.single i 1 = d then (1 : R) else 0) = 0 := by simp [hm]
    rw [hcoeff0]
    simp only [ite_self]
    rcases D with _ | _ | D
    · simp [homogAt, HomFormula.toMvPoly]
    · simp [homogAt, HomFormula.toMvPoly, MvPolynomial.X, MvPolynomial.coeff_monomial, hm]
    · simp [homogAt, HomFormula.toMvPoly]

/-- **Raz Theorem 1 (Single-Degree Homogenization Specification, `raz_thm1_homogAt_spec`):**
For every general arithmetic formula `F : ArithFormula R n` and target degree `D`:
1. `homogAt F D` is syntactically homogeneous of degree `D`.
2. `(homogAt F D).toMvPoly = MvPolynomial.homogeneousComponent D F.toMvPoly`.
3. `(homogAt F D).leafSize ≤ Nat.choose (F.prodDepth + D) D * F.leafSize`.
4. `(homogAt F D).prodDepth ≤ F.prodDepth`.
5. `(homogAt F D).depth ≤ F.depth + F.prodDepth * ceilLog2 (D + 1)`.
6. `(homogAt F D).vars ⊆ F.vars`. -/
theorem raz_thm1_homogAt_spec {R : Type*} [CommSemiring R] {n : Nat} :
    ∀ (F : ArithFormula R n) (D : Nat),
      (homogAt F D).IsHomog ∧
      (homogAt F D).synDeg = D ∧
      (homogAt F D).toMvPoly = MvPolynomial.homogeneousComponent D F.toMvPoly ∧
      (homogAt F D).leafSize ≤ Nat.choose (F.prodDepth + D) D * F.leafSize ∧
      (homogAt F D).prodDepth ≤ F.prodDepth ∧
      (homogAt F D).depth ≤ F.depth + F.prodDepth * ceilLog2 (D + 1) ∧
      (homogAt F D).vars ⊆ F.vars
  | .const c, D => by
      have hch : 1 ≤ Nat.choose (0 + D) D := by simp
      refine ⟨?_, ?_, (homogAt_const_toMvPoly c D).symm, ?_, ?_, ?_, ?_⟩
      · cases D <;> simp [homogAt, HomFormula.IsHomog]
      · cases D <;> simp [homogAt, HomFormula.synDeg]
      · have hls : (homogAt (ArithFormula.const c : ArithFormula R n) D).leafSize = 1 := by
          cases D <;> rfl
        rw [hls, ArithFormula.prodDepth, ArithFormula.leafSize, Nat.mul_one]
        exact hch
      · cases D <;> simp [homogAt, HomFormula.prodDepth, ArithFormula.prodDepth]
      · cases D <;> simp [homogAt, HomFormula.depth, ArithFormula.depth]
      · cases D <;> simp [homogAt, HomFormula.vars, ArithFormula.vars]
  | .var i, D => by
      have hch : 1 ≤ Nat.choose (0 + D) D := by simp
      refine ⟨?_, ?_, (homogAt_var_toMvPoly i D).symm, ?_, ?_, ?_, ?_⟩
      · rcases D with _ | _ | D <;> simp [homogAt, HomFormula.IsHomog]
      · rcases D with _ | _ | D <;> simp [homogAt, HomFormula.synDeg]
      · have hls : (homogAt (ArithFormula.var i : ArithFormula R n) D).leafSize = 1 := by
          rcases D with _ | _ | D <;> rfl
        rw [hls, ArithFormula.prodDepth, ArithFormula.leafSize, Nat.mul_one]
        exact hch
      · rcases D with _ | _ | D <;> simp [homogAt, HomFormula.prodDepth, ArithFormula.prodDepth]
      · rcases D with _ | _ | D <;> simp [homogAt, HomFormula.depth, ArithFormula.depth]
      · rcases D with _ | _ | D <;> simp [homogAt, HomFormula.vars, ArithFormula.vars]
  | .add a b, D => by
      obtain ⟨ha_h, ha_d, ha_p, ha_ls, ha_pd, ha_dep, ha_v⟩ := raz_thm1_homogAt_spec a D
      obtain ⟨hb_h, hb_d, hb_p, hb_ls, hb_pd, hb_dep, hb_v⟩ := raz_thm1_homogAt_spec b D
      have hch_a : Nat.choose (a.prodDepth + D) D ≤
          Nat.choose ((ArithFormula.add a b).prodDepth + D) D := by
        apply Nat.choose_le_choose
        simp only [ArithFormula.prodDepth]; omega
      have hch_b : Nat.choose (b.prodDepth + D) D ≤
          Nat.choose ((ArithFormula.add a b).prodDepth + D) D := by
        apply Nat.choose_le_choose
        simp only [ArithFormula.prodDepth]; omega
      have hls : (homogAt (.add a b) D).leafSize ≤
          Nat.choose ((ArithFormula.add a b).prodDepth + D) D *
            (ArithFormula.add a b).leafSize := by
        simp only [homogAt, HomFormula.leafSize, ArithFormula.leafSize, Nat.mul_add]
        exact Nat.add_le_add
          (ha_ls.trans (Nat.mul_le_mul_right _ hch_a))
          (hb_ls.trans (Nat.mul_le_mul_right _ hch_b))
      have hmul_a : a.prodDepth * ceilLog2 (D + 1) ≤
          (ArithFormula.add a b).prodDepth * ceilLog2 (D + 1) :=
        Nat.mul_le_mul_right _ (by simp [ArithFormula.prodDepth])
      have hmul_b : b.prodDepth * ceilLog2 (D + 1) ≤
          (ArithFormula.add a b).prodDepth * ceilLog2 (D + 1) :=
        Nat.mul_le_mul_right _ (by simp [ArithFormula.prodDepth])
      refine ⟨⟨ha_h, hb_h, ha_d.trans hb_d.symm⟩, ha_d, ?_, hls, ?_, ?_, ?_⟩
      · simp only [homogAt, HomFormula.toMvPoly, ArithFormula.toMvPoly_add, map_add, ha_p, hb_p]
      · simp only [homogAt, HomFormula.prodDepth, ArithFormula.prodDepth]; omega
      · simp only [homogAt, HomFormula.depth, ArithFormula.depth]; omega
      · simp only [homogAt, HomFormula.vars, ArithFormula.vars]
        exact Finset.union_subset_union ha_v hb_v
  | .mul a b, D => by
      let xs := (List.range (D + 1)).map fun i =>
        HomFormula.mul (homogAt a i) (homogAt b (D - i))
      have hne : xs ≠ [] := by simp [xs]
      have hxs_len : xs.length = D + 1 := by simp [xs]
      have hih : ∀ i ∈ List.range (D + 1),
          (homogAt a i).IsHomog ∧ (homogAt a i).synDeg = i ∧
          (homogAt a i).toMvPoly = MvPolynomial.homogeneousComponent i a.toMvPoly ∧
          (homogAt a i).leafSize ≤ Nat.choose (a.prodDepth + i) i * a.leafSize ∧
          (homogAt a i).prodDepth ≤ a.prodDepth ∧
          (homogAt a i).depth ≤ a.depth + a.prodDepth * ceilLog2 (i + 1) ∧
          (homogAt a i).vars ⊆ a.vars ∧
          (homogAt b (D - i)).IsHomog ∧ (homogAt b (D - i)).synDeg = D - i ∧
          (homogAt b (D - i)).toMvPoly =
            MvPolynomial.homogeneousComponent (D - i) b.toMvPoly ∧
          (homogAt b (D - i)).leafSize ≤
            Nat.choose (b.prodDepth + (D - i)) (D - i) * b.leafSize ∧
          (homogAt b (D - i)).prodDepth ≤ b.prodDepth ∧
          (homogAt b (D - i)).depth ≤ b.depth + b.prodDepth * ceilLog2 ((D - i) + 1) ∧
          (homogAt b (D - i)).vars ⊆ b.vars := fun i _ =>
        ⟨(raz_thm1_homogAt_spec a i).1, (raz_thm1_homogAt_spec a i).2.1,
         (raz_thm1_homogAt_spec a i).2.2.1, (raz_thm1_homogAt_spec a i).2.2.2.1,
         (raz_thm1_homogAt_spec a i).2.2.2.2.1, (raz_thm1_homogAt_spec a i).2.2.2.2.2.1,
         (raz_thm1_homogAt_spec a i).2.2.2.2.2.2,
         (raz_thm1_homogAt_spec b (D - i)).1, (raz_thm1_homogAt_spec b (D - i)).2.1,
         (raz_thm1_homogAt_spec b (D - i)).2.2.1, (raz_thm1_homogAt_spec b (D - i)).2.2.2.1,
         (raz_thm1_homogAt_spec b (D - i)).2.2.2.2.1, (raz_thm1_homogAt_spec b (D - i)).2.2.2.2.2.1,
         (raz_thm1_homogAt_spec b (D - i)).2.2.2.2.2.2⟩
      have hhom : (homogAt (.mul a b) D).IsHomog ∧ (homogAt (.mul a b) D).synDeg = D := by
        refine prop_foldBalanced (.zero D) HomFormula.add
          (fun H : HomFormula R n => H.IsHomog ∧ H.synDeg = D)
          ⟨by simp [HomFormula.IsHomog], rfl⟩
          (fun x y hx hy => ⟨⟨hx.1, hy.1, hx.2.trans hy.2.symm⟩, hx.2⟩) xs ?_
        intro H hH
        rcases List.mem_map.mp hH with ⟨i, hi, rfl⟩
        have hi_le : i ≤ D := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
        have hc := hih i hi
        refine ⟨⟨hc.1, hc.2.2.2.2.2.2.2.1⟩, ?_⟩
        simp only [HomFormula.synDeg]
        omega
      have hpol : (homogAt (.mul a b) D).toMvPoly =
          MvPolynomial.homogeneousComponent D (ArithFormula.mul a b).toMvPoly := by
        dsimp only [homogAt]
        rw [map_sum_foldBalanced (.zero D) HomFormula.add HomFormula.toMvPoly rfl
          (fun _ _ => rfl) xs]
        simp only [xs, List.map_map, Function.comp_def, HomFormula.toMvPoly]
        rw [sum_map_range_eq_finset_sum, ArithFormula.toMvPoly_mul,
          homogeneousComponent_mul_eq_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hc := hih i (List.mem_range.mpr (Finset.mem_range.mp hi))
        rw [hc.2.2.1, hc.2.2.2.2.2.2.2.2.2.1]
      let d0 := max a.prodDepth b.prodDepth
      have hpd_mul : (ArithFormula.mul a b).prodDepth = d0 + 1 := by
        simp only [ArithFormula.prodDepth, d0]; omega
      have hls : (homogAt (.mul a b) D).leafSize ≤
          Nat.choose ((ArithFormula.mul a b).prodDepth + D) D *
            (ArithFormula.mul a b).leafSize := by
        dsimp only [homogAt]
        rw [leafSize_foldBalanced (.zero D) HomFormula.add HomFormula.leafSize
          (fun _ _ => rfl) xs hne]
        simp only [xs, List.map_map, Function.comp_def, HomFormula.leafSize]
        rw [sum_map_range_eq_finset_sum]
        have hsum_le : (∑ i ∈ Finset.range (D + 1),
            ((homogAt a i).leafSize + (homogAt b (D - i)).leafSize)) ≤
            (∑ i ∈ Finset.range (D + 1), Nat.choose (d0 + i) i * a.leafSize) +
              (∑ i ∈ Finset.range (D + 1), Nat.choose (d0 + (D - i)) (D - i) * b.leafSize) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i hi => ?_
          have hc := hih i (List.mem_range.mpr (Finset.mem_range.mp hi))
          have hca : Nat.choose (a.prodDepth + i) i ≤ Nat.choose (d0 + i) i :=
            Nat.choose_le_choose i (by dsimp only [d0]; omega)
          have hcb : Nat.choose (b.prodDepth + (D - i)) (D - i) ≤
              Nat.choose (d0 + (D - i)) (D - i) :=
            Nat.choose_le_choose (D - i) (by dsimp only [d0]; omega)
          exact Nat.add_le_add (hc.2.2.2.1.trans (Nat.mul_le_mul_right _ hca))
            (hc.2.2.2.2.2.2.2.2.2.2.1.trans (Nat.mul_le_mul_right _ hcb))
        have hrev : ∑ i ∈ Finset.range (D + 1), Nat.choose (d0 + (D - i)) (D - i) =
            ∑ i ∈ Finset.range (D + 1), Nat.choose (d0 + i) i := by
          simpa using Finset.sum_range_reflect (fun i => Nat.choose (d0 + i) i) (D + 1)
        calc
          ∑ i ∈ Finset.range (D + 1), ((homogAt a i).leafSize + (homogAt b (D - i)).leafSize)
              ≤ (∑ i ∈ Finset.range (D + 1), Nat.choose (d0 + i) i) * a.leafSize +
                  (∑ i ∈ Finset.range (D + 1), Nat.choose (d0 + (D - i)) (D - i)) * b.leafSize := by
                simpa only [Finset.sum_mul] using hsum_le
          _ = Nat.choose (d0 + D + 1) D * a.leafSize + Nat.choose (d0 + D + 1) D * b.leafSize := by
                rw [hrev, sum_range_choose_add]
          _ = Nat.choose ((ArithFormula.mul a b).prodDepth + D) D *
                (ArithFormula.mul a b).leafSize := by
                have heq_arg : (ArithFormula.mul a b).prodDepth + D = d0 + D + 1 := by omega
                rw [heq_arg, ArithFormula.leafSize, Nat.mul_add]
      have hpd : (homogAt (.mul a b) D).prodDepth ≤ (ArithFormula.mul a b).prodDepth := by
        dsimp only [homogAt]
        refine max_foldBalanced_le (.zero D) HomFormula.add HomFormula.prodDepth (fun _ _ => rfl)
          (ArithFormula.mul a b).prodDepth xs hne ?_
        intro H hH
        rcases List.mem_map.mp hH with ⟨i, hi, rfl⟩
        have hc := hih i hi
        simp only [HomFormula.prodDepth, ArithFormula.prodDepth]
        omega
      have hdep : (homogAt (.mul a b) D).depth ≤
          (ArithFormula.mul a b).depth + (ArithFormula.mul a b).prodDepth * ceilLog2 (D + 1) := by
        dsimp only [homogAt]
        let M := (ArithFormula.mul a b).depth + d0 * ceilLog2 (D + 1)
        have hfb := depth_foldBalanced_le (.zero D) HomFormula.add HomFormula.depth
          (fun _ _ => rfl) M xs hne ?_
        · rw [hxs_len] at hfb
          calc
            (foldBalanced (.zero D) HomFormula.add xs).depth
                ≤ M + ceilLog2 (D + 1) := hfb
            _ = (ArithFormula.mul a b).depth + (d0 + 1) * ceilLog2 (D + 1) := by
                dsimp only [M]; ring
            _ = (ArithFormula.mul a b).depth +
                  (ArithFormula.mul a b).prodDepth * ceilLog2 (D + 1) := by rw [hpd_mul]
        · intro H hH
          rcases List.mem_map.mp hH with ⟨i, hi, rfl⟩
          have hi_le : i ≤ D := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
          have hc := hih i hi
          have hcla : ceilLog2 (i + 1) ≤ ceilLog2 (D + 1) := ceilLog2_mono (by omega)
          have hclb : ceilLog2 (D - i + 1) ≤ ceilLog2 (D + 1) := ceilLog2_mono (by omega)
          have hm1 : a.prodDepth * ceilLog2 (i + 1) ≤ d0 * ceilLog2 (D + 1) :=
            Nat.mul_le_mul (by dsimp only [d0]; omega) hcla
          have hm2 : b.prodDepth * ceilLog2 (D - i + 1) ≤ d0 * ceilLog2 (D + 1) :=
            Nat.mul_le_mul (by dsimp only [d0]; omega) hclb
          dsimp only [M]
          simp only [HomFormula.depth, ArithFormula.depth]
          omega
      have hvars : (homogAt (.mul a b) D).vars ⊆ (ArithFormula.mul a b).vars := by
        dsimp only [homogAt]
        refine vars_foldBalanced_subset (.zero D) HomFormula.add HomFormula.vars rfl
          (fun _ _ => rfl) (ArithFormula.mul a b).vars xs ?_
        intro H hH
        rcases List.mem_map.mp hH with ⟨i, hi, rfl⟩
        have hc := hih i hi
        simp only [HomFormula.vars, ArithFormula.vars]
        exact Finset.union_subset_union hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨hhom.1, hhom.2, hpol, hls, hpd, hdep, hvars⟩

/-- **Raz Theorem 1 (Prefix Sum up to Degree `r`, `raz_thm1_homog_up_to_spec`):**
`homogUpTo F r` computes `∑ k ≤ r, homogeneousComponent k F.toMvPoly` (equal to `F.toMvPoly` when
`F.toMvPoly.totalDegree ≤ r`) with `leafSize ≤ Nat.choose (F.prodDepth + r + 1) r * F.leafSize`,
`prodDepth ≤ F.prodDepth`, `depth ≤ F.depth + (F.prodDepth + 1) * ceilLog2 (r + 1)`, and
`vars ⊆ F.vars`. -/
theorem raz_thm1_homog_up_to_spec {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) (r : Nat) :
    (homogUpTo F r).toMvPoly =
      ∑ k ∈ Finset.range (r + 1), MvPolynomial.homogeneousComponent k F.toMvPoly ∧
    (F.toMvPoly.totalDegree ≤ r → (homogUpTo F r).toMvPoly = F.toMvPoly) ∧
    (homogUpTo F r).leafSize ≤ Nat.choose (F.prodDepth + r + 1) r * F.leafSize ∧
    (homogUpTo F r).prodDepth ≤ F.prodDepth ∧
    (homogUpTo F r).depth ≤ F.depth + (F.prodDepth + 1) * ceilLog2 (r + 1) ∧
    (homogUpTo F r).vars ⊆ F.vars := by
  let xs := (List.range (r + 1)).map fun k => (homogAt F k).toArithFormula
  have hne : xs ≠ [] := by simp [xs]
  have hlen : xs.length = r + 1 := by simp [xs]
  have hpol : (homogUpTo F r).toMvPoly =
      ∑ k ∈ Finset.range (r + 1), MvPolynomial.homogeneousComponent k F.toMvPoly := by
    dsimp only [homogUpTo]
    rw [map_sum_foldBalanced (.const 0) .add ArithFormula.toMvPoly (by simp)
      (fun _ _ => rfl) xs]
    simp only [xs, List.map_map, Function.comp_def]
    rw [sum_map_range_eq_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(HomFormula.toArithFormula_spec (homogAt F k)).1, (raz_thm1_homogAt_spec F k).2.2.1]
  have htot : F.toMvPoly.totalDegree ≤ r → (homogUpTo F r).toMvPoly = F.toMvPoly := fun hdeg =>
    hpol.trans (sum_range_homogeneousComponent_of_totalDegree_le hdeg)
  have hls : (homogUpTo F r).leafSize ≤ Nat.choose (F.prodDepth + r + 1) r * F.leafSize := by
    dsimp only [homogUpTo]
    rw [leafSize_foldBalanced (.const 0) .add ArithFormula.leafSize (fun _ _ => rfl) xs hne]
    simp only [xs, List.map_map, Function.comp_def]
    rw [sum_map_range_eq_finset_sum]
    calc
      ∑ k ∈ Finset.range (r + 1), (homogAt F k).toArithFormula.leafSize
          ≤ ∑ k ∈ Finset.range (r + 1), Nat.choose (F.prodDepth + k) k * F.leafSize := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [(HomFormula.toArithFormula_spec (homogAt F k)).2.1]
            exact (raz_thm1_homogAt_spec F k).2.2.2.1
      _ = (∑ k ∈ Finset.range (r + 1), Nat.choose (F.prodDepth + k) k) * F.leafSize := by
            rw [Finset.sum_mul]
      _ = Nat.choose (F.prodDepth + r + 1) r * F.leafSize := by rw [sum_range_choose_add]
  have hpd : (homogUpTo F r).prodDepth ≤ F.prodDepth := by
    dsimp only [homogUpTo]
    refine max_foldBalanced_le (.const 0) .add ArithFormula.prodDepth (fun _ _ => rfl)
      F.prodDepth xs hne ?_
    intro u hu
    rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
    rw [(HomFormula.toArithFormula_spec (homogAt F k)).2.2.2.1]
    exact (raz_thm1_homogAt_spec F k).2.2.2.2.1
  have hdep : (homogUpTo F r).depth ≤ F.depth + (F.prodDepth + 1) * ceilLog2 (r + 1) := by
    dsimp only [homogUpTo]
    let M := F.depth + F.prodDepth * ceilLog2 (r + 1)
    have hfb := depth_foldBalanced_le (.const 0) .add ArithFormula.depth (fun _ _ => rfl)
      M xs hne ?_
    · rw [hlen] at hfb
      calc
        (foldBalanced (.const 0) ArithFormula.add xs).depth
            ≤ M + ceilLog2 (r + 1) := hfb
        _ = F.depth + (F.prodDepth + 1) * ceilLog2 (r + 1) := by dsimp only [M]; ring
    · intro u hu
      rcases List.mem_map.mp hu with ⟨k, hk, rfl⟩
      have hk_le : k ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
      rw [(HomFormula.toArithFormula_spec (homogAt F k)).2.2.1]
      have h1 := (raz_thm1_homogAt_spec F k).2.2.2.2.2.1
      have hcl : ceilLog2 (k + 1) ≤ ceilLog2 (r + 1) := ceilLog2_mono (by omega)
      have hm : F.prodDepth * ceilLog2 (k + 1) ≤ F.prodDepth * ceilLog2 (r + 1) :=
        Nat.mul_le_mul_left _ hcl
      dsimp only [M]
      omega
  have hvars : (homogUpTo F r).vars ⊆ F.vars := by
    dsimp only [homogUpTo]
    refine vars_foldBalanced_subset (.const 0) .add ArithFormula.vars rfl
      (fun _ _ => rfl) F.vars xs ?_
    intro u hu
    rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
    exact (HomFormula.toArithFormula_spec (homogAt F k)).2.2.2.2.trans
      (raz_thm1_homogAt_spec F k).2.2.2.2.2.2
  exact ⟨hpol, htot, hls, hpd, hdep, hvars⟩

/-- **Balanced Raz Theorem 1 (`raz_thm1_balanced_homogenization`):**
Balancing `F` via `balanceFormula` and then homogenizing up to degree `r` yields an equivalent
bounded-degree representation with leaf size `≤ C(2 * ⌈log₂ s⌉ + r + 1, r) * (2 * s^2)`,
product-depth `≤ 2 * ⌈log₂ s⌉`, and binary depth `O(⌈log₂ s⌉ * ⌈log₂(r + 2)⌉)`. -/
theorem raz_thm1_balanced_homogenization {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) (r : Nat) :
    let B := balanceFormula F
    let H := homogUpTo B r
    (F.toMvPoly.totalDegree ≤ r → H.toMvPoly = F.toMvPoly) ∧
    H.leafSize ≤ Nat.choose (2 * ceilLog2 F.leafSize + r + 1) r * (2 * F.leafSize ^ 2) ∧
    H.prodDepth ≤ 2 * ceilLog2 F.leafSize ∧
    H.depth ≤ 3 * ceilLog2 F.leafSize + (2 * ceilLog2 F.leafSize + 1) * ceilLog2 (r + 1) ∧
    H.vars ⊆ F.vars := by
  intro B H
  have hB_pol : B.toMvPoly = F.toMvPoly := balanceFormula_toMvPoly F
  have hB_ls : B.leafSize ≤ 2 * F.leafSize ^ 2 := balanceFormula_leafSize_le F
  have hB_dep : B.depth ≤ 3 * ceilLog2 F.leafSize := balanceFormula_depth_le F
  have hB_pd : B.prodDepth ≤ 2 * ceilLog2 F.leafSize := balanceFormula_prodDepth_le F
  have hB_v : B.vars ⊆ F.vars := balanceFormula_vars_subset F
  have hH := raz_thm1_homog_up_to_spec B r
  have hch : Nat.choose (B.prodDepth + r + 1) r ≤
      Nat.choose (2 * ceilLog2 F.leafSize + r + 1) r :=
    Nat.choose_le_choose r (by omega)
  refine ⟨?_, ?_, hH.2.2.2.1.trans hB_pd, ?_, hH.2.2.2.2.2.trans hB_v⟩
  · intro hdeg
    rw [hH.2.1 (by simpa [hB_pol] using hdeg), hB_pol]
  · calc
      H.leafSize ≤ Nat.choose (B.prodDepth + r + 1) r * B.leafSize := hH.2.2.1
      _ ≤ Nat.choose (2 * ceilLog2 F.leafSize + r + 1) r * (2 * F.leafSize ^ 2) :=
          Nat.mul_le_mul hch hB_ls
  · have hm : (B.prodDepth + 1) * ceilLog2 (r + 1) ≤
        (2 * ceilLog2 F.leafSize + 1) * ceilLog2 (r + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : H.depth ≤ B.depth + (B.prodDepth + 1) * ceilLog2 (r + 1) := hH.2.2.2.2.1
    omega

/-! ## Section 3: Set-Multilinear Decomposition & Raz Theorem 3 -/

/-- Total exponent degree of monomial `m : Fin N →₀ Nat` inside block `b : Fin r` under
variable partition `part : Fin N → Fin r`. -/
def blockVarCount {r N : Nat} (part : Fin N → Fin r) (m : Fin N →₀ Nat) (b : Fin r) : Nat :=
  ∑ i : Fin N, if part i = b then m i else 0

/-- Monomial `m` is **set-multilinear on block set `S`** under partition `part` iff `m` has
exponent `0` outside blocks of `S` and total exponent `1` in each block `b ∈ S`. -/
def IsSetMultilinMonom {r N : Nat} (part : Fin N → Fin r)
    (S : Finset (Fin r)) (m : Fin N →₀ Nat) : Prop :=
  (∀ i : Fin N, part i ∉ S → m i = 0) ∧
  (∀ b ∈ S, blockVarCount part m b = 1)

/-- Polynomial `P : MvPolynomial (Fin N) R` is **set-multilinear on `S`** under partition `part`
iff every monomial in `P.support` satisfies `IsSetMultilinMonom part S m`. -/
def IsSetMultilinPoly {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) (S : Finset (Fin r)) (P : MvPolynomial (Fin N) R) : Prop :=
  ∀ m ∈ P.support, IsSetMultilinMonom part S m

/-- Extract the exact **set-multilinear component** `setMultilinPart part S P` retaining exactly
those monomials of `P` that satisfy `IsSetMultilinMonom part S`. -/
noncomputable def setMultilinPart {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) (S : Finset (Fin r)) (P : MvPolynomial (Fin N) R) :
    MvPolynomial (Fin N) R :=
  letI := Classical.decPred (IsSetMultilinMonom part S)
  ∑ m ∈ P.support.filter (IsSetMultilinMonom part S), MvPolynomial.monomial m (P.coeff m)

private theorem coeff_setMultilinPart_pos {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) (S : Finset (Fin r)) (P : MvPolynomial (Fin N) R)
    {m : Fin N →₀ Nat} (hm : IsSetMultilinMonom part S m) :
    (setMultilinPart part S P).coeff m = P.coeff m := by
  classical
  unfold setMultilinPart
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hsupp : m ∈ P.support
  · have hmem : m ∈ P.support.filter (IsSetMultilinMonom part S) :=
      Finset.mem_filter.mpr ⟨hsupp, hm⟩
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hne; simp [hne]
    · intro hnot; exact absurd hmem hnot
  · have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hsupp
    rw [h0]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    have hm'_supp := (Finset.mem_filter.mp hm').1
    by_cases heq : m' = m
    · subst heq; exact absurd hm'_supp hsupp
    · simp [heq]

private theorem coeff_setMultilinPart_neg {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) (S : Finset (Fin r)) (P : MvPolynomial (Fin N) R)
    {m : Fin N →₀ Nat} (hm : ¬ IsSetMultilinMonom part S m) :
    (setMultilinPart part S P).coeff m = 0 := by
  classical
  unfold setMultilinPart
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun m' hm' => ?_
  have hm'_p := (Finset.mem_filter.mp hm').2
  by_cases heq : m' = m
  · subst heq; exact absurd hm'_p hm
  · simp [heq]

/-- `setMultilinPart` vanishes outside `S` on zero, preserves `IsSetMultilinPoly`, and distributes
over addition. -/
theorem setMultilinPart_add {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) (S : Finset (Fin r)) (P Q : MvPolynomial (Fin N) R) :
    setMultilinPart part S (P + Q) = setMultilinPart part S P + setMultilinPart part S Q := by
  classical
  ext m
  have hadd : ∀ A B : MvPolynomial (Fin N) R, (A + B).coeff m = A.coeff m + B.coeff m := by
    intro A B
    rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
  rw [hadd]
  by_cases hm : IsSetMultilinMonom part S m
  · rw [coeff_setMultilinPart_pos part S (P + Q) hm, coeff_setMultilinPart_pos part S P hm,
      coeff_setMultilinPart_pos part S Q hm, hadd]
  · rw [coeff_setMultilinPart_neg part S (P + Q) hm, coeff_setMultilinPart_neg part S P hm,
      coeff_setMultilinPart_neg part S Q hm, add_zero]

/-- If `P` is already set-multilinear on `S`, then `setMultilinPart part S P = P`. -/
theorem setMultilinPart_eq_self {R : Type*} [CommSemiring R] {r N : Nat}
    {part : Fin N → Fin r} {S : Finset (Fin r)} {P : MvPolynomial (Fin N) R}
    (hP : IsSetMultilinPoly part S P) :
    setMultilinPart part S P = P := by
  classical
  ext m
  by_cases hm : IsSetMultilinMonom part S m
  · exact coeff_setMultilinPart_pos part S P hm
  · rw [coeff_setMultilinPart_neg part S P hm]
    by_contra hne
    exact hm (hP m (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))

/-- `setMultilinPart` on a scalar constant `C c` equals `C c` iff `S = ∅` and `0` otherwise. -/
theorem setMultilinPart_C {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) (S : Finset (Fin r)) (c : R) :
    setMultilinPart part S (MvPolynomial.C c : MvPolynomial (Fin N) R) =
      if S = ∅ then MvPolynomial.C c else 0 := by
  classical
  ext m
  have h0_sm : IsSetMultilinMonom part S (0 : Fin N →₀ Nat) ↔ S = ∅ := by
    constructor
    · intro ⟨_, hb⟩
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨b, hbS⟩
      have := hb b hbS
      simp [blockVarCount] at this
    · intro rfl
      exact ⟨fun _ _ => rfl, fun b hb => by simp at hb⟩
  by_cases hm : m = 0
  · subst hm
    by_cases hS : S = ∅
    · rw [coeff_setMultilinPart_pos part S _ (h0_sm.mpr hS)]
      simp [hS]
    · rw [coeff_setMultilinPart_neg part S _ (fun h => hS (h0_sm.mp h))]
      simp [hS]
  · have hnot : ¬ IsSetMultilinMonom part S m →
        (setMultilinPart part S (MvPolynomial.C c : MvPolynomial (Fin N) R)).coeff m = 0 :=
      coeff_setMultilinPart_neg part S _
    by_cases hsm : IsSetMultilinMonom part S m
    · rw [coeff_setMultilinPart_pos part S _ hsm]
      split_ifs <;> simp [MvPolynomial.coeff_C, Ne.symm hm]
    · rw [hnot hsm]
      split_ifs <;> simp [MvPolynomial.coeff_C, Ne.symm hm]

/-- `setMultilinPart` on variable `X j` equals `X j` iff `S = {part j}` and `0` otherwise. -/
theorem setMultilinPart_X {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) (S : Finset (Fin r)) (j : Fin N) :
    setMultilinPart part S (MvPolynomial.X j : MvPolynomial (Fin N) R) =
      if S = {part j} then MvPolynomial.X j else 0 := by
  classical
  ext m
  have hx_sm : IsSetMultilinMonom part S (Finsupp.single j 1) ↔ S = {part j} := by
    constructor
    · intro ⟨hout, hin⟩
      ext b
      rw [Finset.mem_singleton]
      constructor
      · intro hb
        have hcnt := hin b hb
        simp only [blockVarCount, Finsupp.single_apply] at hcnt
        by_cases hpj : part j = b
        · exact hpj.symm
        · have hzero : (∑ i : Fin N, if part i = b then (if j = i then 1 else 0) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              split_ifs with hi hj
              · subst hj; exact absurd hi hpj
              · rfl
              · rfl
          omega
      · intro rfl
        by_contra hnot
        have := hout j hnot
        simp at this
    · intro rfl
      refine ⟨fun i hi => ?_, fun b hb => ?_⟩
      · by_cases hij : i = j
        · subst hij; simp at hi
        · exact Finsupp.single_eq_of_ne hij
      · rw [Finset.mem_singleton] at hb
        subst hb
        simp only [blockVarCount]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne
          split_ifs with hi
          · exact Finsupp.single_eq_of_ne hne
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
  by_cases hm : m = Finsupp.single j 1
  · subst hm
    by_cases hS : S = {part j}
    · rw [coeff_setMultilinPart_pos part S _ (hx_sm.mpr hS)]
      simp [hS]
    · rw [coeff_setMultilinPart_neg part S _ (fun h => hS (hx_sm.mp h))]
      simp [hS]
  · by_cases hsm : IsSetMultilinMonom part S m
    · rw [coeff_setMultilinPart_pos part S _ hsm]
      split_ifs <;> simp [MvPolynomial.X, MvPolynomial.coeff_monomial, Ne.symm hm]
    · rw [coeff_setMultilinPart_neg part S _ hsm]
      split_ifs <;> simp [MvPolynomial.X, MvPolynomial.coeff_monomial, Ne.symm hm]

private theorem blockVarCount_add {r N : Nat} (part : Fin N → Fin r)
    (a b : Fin N →₀ Nat) (k : Fin r) :
    blockVarCount part (a + b) k = blockVarCount part a k + blockVarCount part b k := by
  simp only [blockVarCount, Finsupp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> omega

private theorem blockVarCount_zero_of_outside {r N : Nat} (part : Fin N → Fin r)
    {S : Finset (Fin r)} {a : Fin N →₀ Nat}
    (ha : ∀ i : Fin N, part i ∉ S → a i = 0) {k : Fin r} (hk : k ∉ S) :
    blockVarCount part a k = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h
  · subst h; exact ha i hk
  · rfl

private theorem coeff_le_blockVarCount {r N : Nat} (part : Fin N → Fin r)
    (a : Fin N →₀ Nat) (i : Fin N) :
    a i ≤ blockVarCount part a (part i) := by
  unfold blockVarCount
  have hle := Finset.single_le_sum (f := fun j => if part j = part i then a j else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa using hle

private theorem isSetMultilinMonom_add_disjoint {r N : Nat} (part : Fin N → Fin r)
    {S₁ S₂ : Finset (Fin r)} (hdisj : Disjoint S₁ S₂) {a b : Fin N →₀ Nat}
    (ha : IsSetMultilinMonom part S₁ a) (hb : IsSetMultilinMonom part S₂ b) :
    IsSetMultilinMonom part (S₁ ∪ S₂) (a + b) := by
  refine ⟨fun i hi => ?_, fun k hk => ?_⟩
  · have hi1 : part i ∉ S₁ := fun h => hi (Finset.mem_union_left S₂ h)
    have hi2 : part i ∉ S₂ := fun h => hi (Finset.mem_union_right S₁ h)
    simp [ha.1 i hi1, hb.1 i hi2]
  · rw [blockVarCount_add]
    rcases Finset.mem_union.mp hk with h1 | h2
    · have h2' : k ∉ S₂ := Finset.disjoint_left.mp hdisj h1
      rw [ha.2 k h1, blockVarCount_zero_of_outside part hb.1 h2']
    · have h1' : k ∉ S₁ := Finset.disjoint_right.mp hdisj h2
      rw [blockVarCount_zero_of_outside part ha.1 h1', hb.2 k h2]

/-- **Set-Multilinear Partition Convolution (`setMultilinPart_mul`):**
`setMultilinPart part S (P * Q) = ∑ S₁ ⊆ S, setMultilinPart part S₁ P * setMultilinPart part (S \ S₁) Q`. -/
theorem setMultilinPart_mul {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) (S : Finset (Fin r)) (P Q : MvPolynomial (Fin N) R) :
    setMultilinPart part S (P * Q) =
      ∑ S₁ ∈ S.powerset, setMultilinPart part S₁ P * setMultilinPart part (S \ S₁) Q := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul]
  by_cases hm : IsSetMultilinMonom part S m
  · rw [coeff_setMultilinPart_pos part S (P * Q) hm, MvPolynomial.coeff_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    let S₀ := S.filter (fun k => blockVarCount part x.1 k = 1)
    have hS₀_mem : S₀ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S)
    have hx_split : ∀ k ∈ S,
        (blockVarCount part x.1 k = 1 ∧ blockVarCount part x.2 k = 0) ∨
        (blockVarCount part x.1 k = 0 ∧ blockVarCount part x.2 k = 1) := by
      intro k hk
      have hbc := hm.2 k hk
      rw [← hsum, blockVarCount_add] at hbc
      omega
    have hx1_out : ∀ i : Fin N, part i ∉ S₀ → x.1 i = 0 := by
      intro i hi
      by_cases hiS : part i ∈ S
      · have hne1 : blockVarCount part x.1 (part i) ≠ 1 := fun h =>
          hi (Finset.mem_filter.mpr ⟨hiS, h⟩)
        rcases hx_split (part i) hiS with ⟨h1, _⟩ | ⟨h0, _⟩
        · exact absurd h1 hne1
        · have hle := coeff_le_blockVarCount part x.1 i; omega
      · have hm0 := hm.1 i hiS
        rw [← hsum, Finsupp.add_apply] at hm0; omega
    have hx2_out : ∀ i : Fin N, part i ∉ S \ S₀ → x.2 i = 0 := by
      intro i hi
      by_cases hiS : part i ∈ S
      · have hiS₀ : part i ∈ S₀ := by
          by_contra hnot; exact hi (Finset.mem_sdiff.mpr ⟨hiS, hnot⟩)
        have h1 : blockVarCount part x.1 (part i) = 1 := (Finset.mem_filter.mp hiS₀).2
        rcases hx_split (part i) hiS with ⟨_, h0⟩ | ⟨h0, _⟩
        · have hle := coeff_le_blockVarCount part x.2 i; omega
        · omega
      · have hm0 := hm.1 i hiS
        rw [← hsum, Finsupp.add_apply] at hm0; omega
    have hx1_sm : IsSetMultilinMonom part S₀ x.1 :=
      ⟨hx1_out, fun k hk => (Finset.mem_filter.mp hk).2⟩
    have hx2_sm : IsSetMultilinMonom part (S \ S₀) x.2 := by
      refine ⟨hx2_out, fun k hk => ?_⟩
      have hkS := (Finset.mem_sdiff.mp hk).1
      have hk0 := (Finset.mem_sdiff.mp hk).2
      rcases hx_split k hkS with ⟨h1, _⟩ | ⟨_, h1⟩
      · exfalso; exact hk0 (Finset.mem_filter.mpr ⟨hkS, h1⟩)
      · exact h1
    rw [Finset.sum_eq_single S₀]
    · rw [coeff_setMultilinPart_pos part S₀ P hx1_sm,
        coeff_setMultilinPart_pos part (S \ S₀) Q hx2_sm]
    · intro S₁ hS₁ hne
      have hS₁_sub := Finset.mem_powerset.mp hS₁
      by_cases h1 : IsSetMultilinMonom part S₁ x.1
      · by_cases h2 : IsSetMultilinMonom part (S \ S₁) x.2
        · exfalso; apply hne
          ext k
          rw [Finset.mem_filter]
          constructor
          · intro hk; exact ⟨hS₁_sub hk, h1.2 k hk⟩
          · rintro ⟨hkS, hbc⟩
            by_contra hk1
            have hk_diff : k ∈ S \ S₁ := Finset.mem_sdiff.mpr ⟨hkS, hk1⟩
            have hbc2 := h2.2 k hk_diff
            have := blockVarCount_zero_of_outside part h1.1 hk1
            omega
        · rw [coeff_setMultilinPart_neg part (S \ S₁) Q h2, mul_zero]
      · rw [coeff_setMultilinPart_neg part S₁ P h1, zero_mul]
    · intro hnot; exact absurd hS₀_mem hnot
  · rw [coeff_setMultilinPart_neg part S (P * Q) hm]
    symm
    refine Finset.sum_eq_zero fun S₁ hS₁ => Finset.sum_eq_zero fun x hx => ?_
    have hS₁_sub := Finset.mem_powerset.mp hS₁
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases h1 : IsSetMultilinMonom part S₁ x.1
    · by_cases h2 : IsSetMultilinMonom part (S \ S₁) x.2
      · exfalso; apply hm
        have hU : S₁ ∪ (S \ S₁) = S := Finset.union_sdiff_of_subset hS₁_sub
        rw [← hU, ← hsum]
        exact isSetMultilinMonom_add_disjoint part disjoint_sdiff_self_right h1 h2
      · rw [coeff_setMultilinPart_neg part (S \ S₁) Q h2, mul_zero]
    · rw [coeff_setMultilinPart_neg part S₁ P h1, zero_mul]

/-- Binary **Syntactic Set-Multilinear Formula (`SMFormula R r N`)** over `r` variable blocks
`Fin r` and `N` total variables `Fin N`. `.zero S` represents a formal zero polynomial tagged with
block set `S : Finset (Fin r)`. -/
inductive SMFormula (R : Type*) (r N : Nat) where
  -- Zero leaf tagged with block subset `S : Finset (Fin r)`.
  | zero : Finset (Fin r) → SMFormula R r N
  -- Scalar constant leaf `c : R` (block set `∅`).
  | const : R → SMFormula R r N
  -- Input variable leaf `X_i` (block set `{part i}`).
  | var : Fin N → SMFormula R r N
  -- Binary addition gate `a + b`.
  | add : SMFormula R r N → SMFormula R r N → SMFormula R r N
  -- Binary multiplication gate `a * b`.
  | mul : SMFormula R r N → SMFormula R r N → SMFormula R r N
  deriving DecidableEq

namespace SMFormula

/-- Syntactic block subset `blocks part Φ : Finset (Fin r)` of an `SMFormula R r N`. -/
def blocks {R : Type*} {r N : Nat} (part : Fin N → Fin r) : SMFormula R r N → Finset (Fin r)
  | .zero S => S
  | .const _ => ∅
  | .var i => {part i}
  | .add a _ => a.blocks part
  | .mul a b => a.blocks part ∪ b.blocks part

/-- Syntactic set-multilinearity discipline `Valid part Φ`: every `.add` merges subformulas on
identical block sets and every `.mul` multiplies subformulas on disjoint block sets. -/
def Valid {R : Type*} {r N : Nat} (part : Fin N → Fin r) : SMFormula R r N → Prop
  | .zero _ => True
  | .const _ => True
  | .var _ => True
  | .add a b => a.Valid part ∧ b.Valid part ∧ a.blocks part = b.blocks part
  | .mul a b => a.Valid part ∧ b.Valid part ∧ Disjoint (a.blocks part) (b.blocks part)

/-- Leaf count (`leafSize`) of an `SMFormula R r N`. -/
def leafSize {R : Type*} {r N : Nat} : SMFormula R r N → Nat
  | .zero _ => 1
  | .const _ => 1
  | .var _ => 1
  | .add a b => a.leafSize + b.leafSize
  | .mul a b => a.leafSize + b.leafSize

/-- Every `SMFormula` has strictly positive `leafSize`. -/
theorem leafSize_pos {R : Type*} {r N : Nat} : ∀ Φ : SMFormula R r N, 0 < Φ.leafSize
  | .zero _ | .const _ | .var _ => Nat.one_pos
  | .add a _ | .mul a _ => Nat.add_pos_left (leafSize_pos a) _

/-- Tree depth (`depth`) of an `SMFormula R r N`. -/
def depth {R : Type*} {r N : Nat} : SMFormula R r N → Nat
  | .zero _ => 0
  | .const _ => 0
  | .var _ => 0
  | .add a b => 1 + max a.depth b.depth
  | .mul a b => 1 + max a.depth b.depth

/-- Multiplicative product depth (`prodDepth`) of an `SMFormula R r N`. -/
def prodDepth {R : Type*} {r N : Nat} : SMFormula R r N → Nat
  | .zero _ => 0
  | .const _ => 0
  | .var _ => 0
  | .add a b => max a.prodDepth b.prodDepth
  | .mul a b => 1 + max a.prodDepth b.prodDepth

/-- Syntactic variable support `vars` of an `SMFormula R r N`. -/
def vars {R : Type*} {r N : Nat} : SMFormula R r N → Finset (Fin N)
  | .zero _ => ∅
  | .const _ => ∅
  | .var i => {i}
  | .add a b => a.vars ∪ b.vars
  | .mul a b => a.vars ∪ b.vars

/-- Formal polynomial in `MvPolynomial (Fin N) R` computed by `Φ : SMFormula R r N`. -/
noncomputable def toMvPoly {R : Type*} [CommSemiring R] {r N : Nat} :
    SMFormula R r N → MvPolynomial (Fin N) R
  | .zero _ => 0
  | .const c => MvPolynomial.C c
  | .var i => MvPolynomial.X i
  | .add a b => a.toMvPoly + b.toMvPoly
  | .mul a b => a.toMvPoly * b.toMvPoly

/-- Every `Valid part` `SMFormula` computes a polynomial that is set-multilinear on
`Φ.blocks part`. -/
theorem toMvPoly_isSetMultilin {R : Type*} [CommSemiring R] {r N : Nat}
    {part : Fin N → Fin r} :
    ∀ {Φ : SMFormula R r N}, Φ.Valid part → IsSetMultilinPoly part (Φ.blocks part) Φ.toMvPoly
  | .zero S, _ => fun m hm => by simp [toMvPoly] at hm
  | .const c, _ => fun m hm => by
      have hm0 : m = 0 := by
        have hc : (MvPolynomial.C c : MvPolynomial (Fin N) R).coeff m ≠ 0 :=
          MvPolynomial.mem_support_iff.mp hm
        by_contra hne; exact hc (by simp [MvPolynomial.coeff_C, Ne.symm hne])
      subst hm0
      exact ⟨fun _ _ => rfl, fun b hb => by simp [blocks] at hb⟩
  | .var i, _ => fun m hm => by
      have hm1 : m = Finsupp.single i 1 := by
        have hc : (MvPolynomial.X i : MvPolynomial (Fin N) R).coeff m ≠ 0 :=
          MvPolynomial.mem_support_iff.mp hm
        by_contra hne
        exact hc (by simp [MvPolynomial.X, MvPolynomial.coeff_monomial, Ne.symm hne])
      subst hm1
      refine ⟨fun j hj => ?_, fun b hb => ?_⟩
      · by_cases hji : j = i
        · subst hji; exact absurd (Finset.mem_singleton_self (part j)) hj
        · exact Finsupp.single_eq_of_ne hji
      · rw [blocks, Finset.mem_singleton] at hb
        subst hb
        simp only [blockVarCount]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          split_ifs
          · exact Finsupp.single_eq_of_ne hne
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
  | .add a b, ⟨ha, hb, heq⟩ => fun m hm => by
      classical
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm' | hm'
      · exact toMvPoly_isSetMultilin ha m hm'
      · rw [blocks, heq]; exact toMvPoly_isSetMultilin hb m hm'
  | .mul a b, ⟨ha, hb, hdisj⟩ => fun m hm => by
      classical
      have hcoeff : (a.toMvPoly * b.toMvPoly).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_mul] at hcoeff
      obtain ⟨⟨x, y⟩, hxy, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
      have hx : x ∈ a.toMvPoly.support := MvPolynomial.mem_support_iff.mpr fun h0 => hprod (by simp [h0])
      have hy : y ∈ b.toMvPoly.support := MvPolynomial.mem_support_iff.mpr fun h0 => hprod (by simp [h0])
      rw [← Finset.mem_antidiagonal.mp hxy, blocks]
      exact isSetMultilinMonom_add_disjoint part hdisj (toMvPoly_isSetMultilin ha x hx)
        (toMvPoly_isSetMultilin hb y hy)

/-- Forgetful translation of `SMFormula R r N` into an unrestricted `ArithFormula R N`. -/
def toArithFormula {R : Type*} [Zero R] {r N : Nat} : SMFormula R r N → ArithFormula R N
  | .zero _ => .const 0
  | .const c => .const c
  | .var i => .var i
  | .add a b => .add a.toArithFormula b.toArithFormula
  | .mul a b => .mul a.toArithFormula b.toArithFormula

/-- `toArithFormula` preserves formal polynomials, `leafSize`, `depth`, `prodDepth`, and `vars`. -/
theorem toArithFormula_spec {R : Type*} [CommSemiring R] {r N : Nat} :
    ∀ Φ : SMFormula R r N,
      Φ.toArithFormula.toMvPoly = Φ.toMvPoly ∧
      Φ.toArithFormula.leafSize = Φ.leafSize ∧
      Φ.toArithFormula.depth = Φ.depth ∧
      Φ.toArithFormula.prodDepth = Φ.prodDepth ∧
      Φ.toArithFormula.vars ⊆ Φ.vars
  | .zero _ => by simp [toArithFormula, ArithFormula.toMvPoly, ArithFormula.evalRing, toMvPoly,
      ArithFormula.leafSize, leafSize, ArithFormula.depth, depth, ArithFormula.prodDepth,
      prodDepth, ArithFormula.vars, vars]
  | .const _ => by simp [toArithFormula, ArithFormula.toMvPoly, ArithFormula.evalRing, toMvPoly,
      ArithFormula.leafSize, leafSize, ArithFormula.depth, depth, ArithFormula.prodDepth,
      prodDepth, ArithFormula.vars, vars]
  | .var _ => by simp [toArithFormula, ArithFormula.toMvPoly, ArithFormula.evalRing, toMvPoly,
      ArithFormula.leafSize, leafSize, ArithFormula.depth, depth, ArithFormula.prodDepth,
      prodDepth, ArithFormula.vars, vars]
  | .add a b => by
      have ha := toArithFormula_spec a
      have hb := toArithFormula_spec b
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [toArithFormula, toMvPoly, ha.1, hb.1]
      · simp [toArithFormula, ArithFormula.leafSize, leafSize, ha.2.1, hb.2.1]
      · simp [toArithFormula, ArithFormula.depth, depth, ha.2.2.1, hb.2.2.1]
      · simp [toArithFormula, ArithFormula.prodDepth, prodDepth, ha.2.2.2.1, hb.2.2.2.1]
      · simp only [toArithFormula, ArithFormula.vars, vars]
        exact Finset.union_subset_union ha.2.2.2.2 hb.2.2.2.2
  | .mul a b => by
      have ha := toArithFormula_spec a
      have hb := toArithFormula_spec b
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [toArithFormula, toMvPoly, ha.1, hb.1]
      · simp [toArithFormula, ArithFormula.leafSize, leafSize, ha.2.1, hb.2.1]
      · simp [toArithFormula, ArithFormula.depth, depth, ha.2.2.1, hb.2.2.1]
      · simp [toArithFormula, ArithFormula.prodDepth, prodDepth, ha.2.2.2.1, hb.2.2.2.1]
      · simp only [toArithFormula, ArithFormula.vars, vars]
        exact Finset.union_subset_union ha.2.2.2.2 hb.2.2.2.2

end SMFormula

/-- **Raz Top-Down Set-Multilinearization (`setMultilin part F S`):**
Extracts the exact set-multilinear component on block set `S` of an arbitrary `{+, *}` formula
`F : ArithFormula R N`, partitioning `S` into `(S₁, S \ S₁)` at each multiplication gate via a
balanced sum over `S₁ ∈ S.powerset`. -/
noncomputable def setMultilin {R : Type*} {r N : Nat} (part : Fin N → Fin r) :
    ArithFormula R N → Finset (Fin r) → SMFormula R r N
  | .const c, S => if S = ∅ then .const c else .zero S
  | .var i, S => if S = {part i} then .var i else .zero S
  | .add a b, S => .add (setMultilin part a S) (setMultilin part b S)
  | .mul a b, S =>
      foldBalanced (.zero S) SMFormula.add
        (S.powerset.toList.map fun S₁ =>
          .mul (setMultilin part a S₁) (setMultilin part b (S \ S₁)))

/-- **Raz Theorem 3 (Set-Multilinearization Specification, `raz_thm3_setMultilin_spec`):**
For every general arithmetic formula `F : ArithFormula R N`, partition `part : Fin N → Fin r`,
and block subset `S : Finset (Fin r)`:
1. `setMultilin part F S` is syntactically valid (`Valid part`) with `blocks part = S`.
2. `(setMultilin part F S).toMvPoly = setMultilinPart part S F.toMvPoly`.
3. `(setMultilin part F S).leafSize ≤ (F.prodDepth + 1) ^ S.card * F.leafSize`.
4. `(setMultilin part F S).prodDepth ≤ F.prodDepth`.
5. `(setMultilin part F S).depth ≤ F.depth + S.card * F.prodDepth`.
6. `(setMultilin part F S).vars ⊆ F.vars`. -/
theorem raz_thm3_setMultilin_spec {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) :
    ∀ (F : ArithFormula R N) (S : Finset (Fin r)),
      (setMultilin part F S).Valid part ∧
      (setMultilin part F S).blocks part = S ∧
      (setMultilin part F S).toMvPoly = setMultilinPart part S F.toMvPoly ∧
      (setMultilin part F S).leafSize ≤ (F.prodDepth + 1) ^ S.card * F.leafSize ∧
      (setMultilin part F S).prodDepth ≤ F.prodDepth ∧
      (setMultilin part F S).depth ≤ F.depth + S.card * F.prodDepth ∧
      (setMultilin part F S).vars ⊆ F.vars
  | .const c, S => by
      have h1 : 1 ≤ (0 + 1) ^ S.card := by simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hS : S = ∅ <;> simp [setMultilin, hS, SMFormula.Valid]
      · by_cases hS : S = ∅ <;> simp [setMultilin, hS, SMFormula.blocks]
      · rw [ArithFormula.toMvPoly_const, setMultilinPart_C]
        by_cases hS : S = ∅ <;> simp [setMultilin, hS, SMFormula.toMvPoly]
      · have hls : (setMultilin part (.const c : ArithFormula R N) S).leafSize = 1 := by
          by_cases hS : S = ∅ <;> simp [setMultilin, hS, SMFormula.leafSize]
        rw [hls, ArithFormula.prodDepth, ArithFormula.leafSize, Nat.mul_one]
        exact h1
      · by_cases hS : S = ∅ <;> simp [setMultilin, hS, SMFormula.prodDepth, ArithFormula.prodDepth]
      · by_cases hS : S = ∅ <;> simp [setMultilin, hS, SMFormula.depth, ArithFormula.depth]
      · by_cases hS : S = ∅ <;> simp [setMultilin, hS, SMFormula.vars, ArithFormula.vars]
  | .var i, S => by
      have h1 : 1 ≤ (0 + 1) ^ S.card := by simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hS : S = {part i} <;> simp [setMultilin, hS, SMFormula.Valid]
      · by_cases hS : S = {part i} <;> simp [setMultilin, hS, SMFormula.blocks]
      · rw [ArithFormula.toMvPoly_var, setMultilinPart_X]
        by_cases hS : S = {part i} <;> simp [setMultilin, hS, SMFormula.toMvPoly]
      · have hls : (setMultilin part (@ArithFormula.var R N i) S).leafSize = 1 := by
          by_cases hS : S = {part i} <;> simp [setMultilin, hS, SMFormula.leafSize]
        rw [hls, ArithFormula.prodDepth, ArithFormula.leafSize, Nat.mul_one]
        exact h1
      · by_cases hS : S = {part i} <;>
          simp [setMultilin, hS, SMFormula.prodDepth, ArithFormula.prodDepth]
      · by_cases hS : S = {part i} <;> simp [setMultilin, hS, SMFormula.depth, ArithFormula.depth]
      · by_cases hS : S = {part i} <;> simp [setMultilin, hS, SMFormula.vars, ArithFormula.vars]
  | .add a b, S => by
      obtain ⟨ha_v, ha_b, ha_p, ha_ls, ha_pd, ha_dep, ha_vs⟩ := raz_thm3_setMultilin_spec part a S
      obtain ⟨hb_v, hb_b, hb_p, hb_ls, hb_pd, hb_dep, hb_vs⟩ := raz_thm3_setMultilin_spec part b S
      have hpa : (a.prodDepth + 1) ^ S.card ≤ ((ArithFormula.add a b).prodDepth + 1) ^ S.card :=
        Nat.pow_le_pow_left (by simp [ArithFormula.prodDepth]) S.card
      have hpb : (b.prodDepth + 1) ^ S.card ≤ ((ArithFormula.add a b).prodDepth + 1) ^ S.card :=
        Nat.pow_le_pow_left (by simp [ArithFormula.prodDepth]) S.card
      have hls : (setMultilin part (.add a b) S).leafSize ≤
          ((ArithFormula.add a b).prodDepth + 1) ^ S.card * (ArithFormula.add a b).leafSize := by
        simp only [setMultilin, SMFormula.leafSize, ArithFormula.leafSize, Nat.mul_add]
        exact Nat.add_le_add (ha_ls.trans (Nat.mul_le_mul_right _ hpa))
          (hb_ls.trans (Nat.mul_le_mul_right _ hpb))
      have hm_a : S.card * a.prodDepth ≤ S.card * (ArithFormula.add a b).prodDepth :=
        Nat.mul_le_mul_left _ (by simp [ArithFormula.prodDepth])
      have hm_b : S.card * b.prodDepth ≤ S.card * (ArithFormula.add a b).prodDepth :=
        Nat.mul_le_mul_left _ (by simp [ArithFormula.prodDepth])
      refine ⟨⟨ha_v, hb_v, ha_b.trans hb_b.symm⟩, ?_, ?_, hls, ?_, ?_, ?_⟩
      · simpa [setMultilin, SMFormula.blocks] using ha_b
      · simp only [setMultilin, SMFormula.toMvPoly, ArithFormula.toMvPoly_add,
          setMultilinPart_add, ha_p, hb_p]
      · simp only [setMultilin, SMFormula.prodDepth, ArithFormula.prodDepth]; omega
      · simp only [setMultilin, SMFormula.depth, ArithFormula.depth]; omega
      · simp only [setMultilin, SMFormula.vars, ArithFormula.vars]
        exact Finset.union_subset_union ha_vs hb_vs
  | .mul a b, S => by
      let xs := S.powerset.toList.map fun S₁ =>
        SMFormula.mul (setMultilin part a S₁) (setMultilin part b (S \ S₁))
      have hne : xs ≠ [] := by
        intro h0
        have hmem : (∅ : Finset (Fin r)) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
        have hmem_l : (∅ : Finset (Fin r)) ∈ S.powerset.toList := Finset.mem_toList.mpr hmem
        have hmem_xs : SMFormula.mul (setMultilin part a ∅) (setMultilin part b (S \ ∅)) ∈ xs :=
          List.mem_map.mpr ⟨∅, hmem_l, rfl⟩
        rw [h0] at hmem_xs
        simp at hmem_xs
      have hlen : xs.length = 2 ^ S.card := by
        simp [xs, Finset.length_toList, Finset.card_powerset]
      have hih : ∀ S₁ ∈ S.powerset,
          (setMultilin part a S₁).Valid part ∧ (setMultilin part a S₁).blocks part = S₁ ∧
          (setMultilin part a S₁).toMvPoly = setMultilinPart part S₁ a.toMvPoly ∧
          (setMultilin part a S₁).leafSize ≤ (a.prodDepth + 1) ^ S₁.card * a.leafSize ∧
          (setMultilin part a S₁).prodDepth ≤ a.prodDepth ∧
          (setMultilin part a S₁).depth ≤ a.depth + S₁.card * a.prodDepth ∧
          (setMultilin part a S₁).vars ⊆ a.vars ∧
          (setMultilin part b (S \ S₁)).Valid part ∧
          (setMultilin part b (S \ S₁)).blocks part = S \ S₁ ∧
          (setMultilin part b (S \ S₁)).toMvPoly = setMultilinPart part (S \ S₁) b.toMvPoly ∧
          (setMultilin part b (S \ S₁)).leafSize ≤
            (b.prodDepth + 1) ^ (S \ S₁).card * b.leafSize ∧
          (setMultilin part b (S \ S₁)).prodDepth ≤ b.prodDepth ∧
          (setMultilin part b (S \ S₁)).depth ≤ b.depth + (S \ S₁).card * b.prodDepth ∧
          (setMultilin part b (S \ S₁)).vars ⊆ b.vars := fun S₁ _ =>
        ⟨(raz_thm3_setMultilin_spec part a S₁).1, (raz_thm3_setMultilin_spec part a S₁).2.1,
         (raz_thm3_setMultilin_spec part a S₁).2.2.1,
         (raz_thm3_setMultilin_spec part a S₁).2.2.2.1,
         (raz_thm3_setMultilin_spec part a S₁).2.2.2.2.1,
         (raz_thm3_setMultilin_spec part a S₁).2.2.2.2.2.1,
         (raz_thm3_setMultilin_spec part a S₁).2.2.2.2.2.2,
         (raz_thm3_setMultilin_spec part b (S \ S₁)).1,
         (raz_thm3_setMultilin_spec part b (S \ S₁)).2.1,
         (raz_thm3_setMultilin_spec part b (S \ S₁)).2.2.1,
         (raz_thm3_setMultilin_spec part b (S \ S₁)).2.2.2.1,
         (raz_thm3_setMultilin_spec part b (S \ S₁)).2.2.2.2.1,
         (raz_thm3_setMultilin_spec part b (S \ S₁)).2.2.2.2.2.1,
         (raz_thm3_setMultilin_spec part b (S \ S₁)).2.2.2.2.2.2⟩
      have hval_b : (setMultilin part (.mul a b) S).Valid part ∧
          (setMultilin part (.mul a b) S).blocks part = S := by
        dsimp only [setMultilin]
        refine prop_foldBalanced (.zero S) SMFormula.add
          (fun Φ : SMFormula R r N => Φ.Valid part ∧ Φ.blocks part = S)
          ⟨by simp [SMFormula.Valid], rfl⟩
          (fun x y hx hy => ⟨⟨hx.1, hy.1, hx.2.trans hy.2.symm⟩, hx.2⟩) xs ?_
        intro Φ hΦ
        rcases List.mem_map.mp hΦ with ⟨S₁, hS₁l, rfl⟩
        have hS₁ : S₁ ∈ S.powerset := Finset.mem_toList.mp hS₁l
        have hc := hih S₁ hS₁
        refine ⟨⟨hc.1, hc.2.2.2.2.2.2.2.1, ?_⟩, ?_⟩
        · rw [hc.2.1, hc.2.2.2.2.2.2.2.2.1]
          exact disjoint_sdiff_self_right
        · rw [SMFormula.blocks, hc.2.1, hc.2.2.2.2.2.2.2.2.1]
          exact Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS₁)
      have hpol : (setMultilin part (.mul a b) S).toMvPoly =
          setMultilinPart part S (ArithFormula.mul a b).toMvPoly := by
        dsimp only [setMultilin]
        rw [map_sum_foldBalanced (.zero S) SMFormula.add SMFormula.toMvPoly rfl
          (fun _ _ => rfl) xs]
        simp only [xs, List.map_map, Function.comp_def, SMFormula.toMvPoly]
        rw [sum_map_finset_toList, ArithFormula.toMvPoly_mul, setMultilinPart_mul]
        refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
        have hc := hih S₁ hS₁
        rw [hc.2.2.1, hc.2.2.2.2.2.2.2.2.2.1]
      let d0 := max a.prodDepth b.prodDepth
      have hpd_mul : (ArithFormula.mul a b).prodDepth = d0 + 1 := by
        simp only [ArithFormula.prodDepth, d0]; omega
      have hls : (setMultilin part (.mul a b) S).leafSize ≤
          ((ArithFormula.mul a b).prodDepth + 1) ^ S.card * (ArithFormula.mul a b).leafSize := by
        dsimp only [setMultilin]
        rw [leafSize_foldBalanced (.zero S) SMFormula.add SMFormula.leafSize
          (fun _ _ => rfl) xs hne]
        simp only [xs, List.map_map, Function.comp_def, SMFormula.leafSize]
        rw [sum_map_finset_toList]
        have hsum_le : (∑ S₁ ∈ S.powerset,
            ((setMultilin part a S₁).leafSize + (setMultilin part b (S \ S₁)).leafSize)) ≤
            (∑ S₁ ∈ S.powerset, (d0 + 1) ^ S₁.card * a.leafSize) +
              (∑ S₁ ∈ S.powerset, (d0 + 1) ^ (S \ S₁).card * b.leafSize) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun S₁ hS₁ => ?_
          have hc := hih S₁ hS₁
          have hpa : (a.prodDepth + 1) ^ S₁.card ≤ (d0 + 1) ^ S₁.card :=
            Nat.pow_le_pow_left (by dsimp only [d0]; omega) _
          have hpb : (b.prodDepth + 1) ^ (S \ S₁).card ≤ (d0 + 1) ^ (S \ S₁).card :=
            Nat.pow_le_pow_left (by dsimp only [d0]; omega) _
          exact Nat.add_le_add (hc.2.2.2.1.trans (Nat.mul_le_mul_right _ hpa))
            (hc.2.2.2.2.2.2.2.2.2.2.1.trans (Nat.mul_le_mul_right _ hpb))
        calc
          ∑ S₁ ∈ S.powerset,
              ((setMultilin part a S₁).leafSize + (setMultilin part b (S \ S₁)).leafSize)
              ≤ (∑ S₁ ∈ S.powerset, (d0 + 1) ^ S₁.card) * a.leafSize +
                  (∑ S₁ ∈ S.powerset, (d0 + 1) ^ (S \ S₁).card) * b.leafSize := by
                simpa only [Finset.sum_mul] using hsum_le
          _ = (d0 + 1 + 1) ^ S.card * a.leafSize + (d0 + 1 + 1) ^ S.card * b.leafSize := by
                rw [sum_powerset_pow_card, sum_powerset_pow_sdiff_card]
          _ = ((ArithFormula.mul a b).prodDepth + 1) ^ S.card *
                (ArithFormula.mul a b).leafSize := by
                rw [hpd_mul, ArithFormula.leafSize, Nat.mul_add]
      have hpd : (setMultilin part (.mul a b) S).prodDepth ≤ (ArithFormula.mul a b).prodDepth := by
        dsimp only [setMultilin]
        refine max_foldBalanced_le (.zero S) SMFormula.add SMFormula.prodDepth (fun _ _ => rfl)
          (ArithFormula.mul a b).prodDepth xs hne ?_
        intro Φ hΦ
        rcases List.mem_map.mp hΦ with ⟨S₁, hS₁l, rfl⟩
        have hc := hih S₁ (Finset.mem_toList.mp hS₁l)
        simp only [SMFormula.prodDepth, ArithFormula.prodDepth]
        omega
      have hdep : (setMultilin part (.mul a b) S).depth ≤
          (ArithFormula.mul a b).depth + S.card * (ArithFormula.mul a b).prodDepth := by
        dsimp only [setMultilin]
        let M := (ArithFormula.mul a b).depth + S.card * d0
        have hfb := depth_foldBalanced_le (.zero S) SMFormula.add SMFormula.depth
          (fun _ _ => rfl) M xs hne ?_
        · have hcl : ceilLog2 xs.length ≤ S.card := by
            rw [hlen]; exact ceilLog2_le_of_le_pow (le_refl _)
          calc
            (foldBalanced (.zero S) SMFormula.add xs).depth ≤ M + ceilLog2 xs.length := hfb
            _ ≤ M + S.card := Nat.add_le_add_left hcl M
            _ = (ArithFormula.mul a b).depth + S.card * (d0 + 1) := by dsimp only [M]; ring
            _ = (ArithFormula.mul a b).depth + S.card * (ArithFormula.mul a b).prodDepth := by
                rw [hpd_mul]
        · intro Φ hΦ
          rcases List.mem_map.mp hΦ with ⟨S₁, hS₁l, rfl⟩
          have hS₁ : S₁ ∈ S.powerset := Finset.mem_toList.mp hS₁l
          have hS₁_sub : S₁ ⊆ S := Finset.mem_powerset.mp hS₁
          have hc := hih S₁ hS₁
          have hcard1 : S₁.card ≤ S.card := Finset.card_le_card hS₁_sub
          have hcard2 : (S \ S₁).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
          have hm1 : S₁.card * a.prodDepth ≤ S.card * d0 :=
            Nat.mul_le_mul hcard1 (by dsimp only [d0]; omega)
          have hm2 : (S \ S₁).card * b.prodDepth ≤ S.card * d0 :=
            Nat.mul_le_mul hcard2 (by dsimp only [d0]; omega)
          dsimp only [M]
          simp only [SMFormula.depth, ArithFormula.depth]
          omega
      have hvars : (setMultilin part (.mul a b) S).vars ⊆ (ArithFormula.mul a b).vars := by
        dsimp only [setMultilin]
        refine vars_foldBalanced_subset (.zero S) SMFormula.add SMFormula.vars rfl
          (fun _ _ => rfl) (ArithFormula.mul a b).vars xs ?_
        intro Φ hΦ
        rcases List.mem_map.mp hΦ with ⟨S₁, hS₁l, rfl⟩
        have hc := hih S₁ (Finset.mem_toList.mp hS₁l)
        simp only [SMFormula.vars, ArithFormula.vars]
        exact Finset.union_subset_union hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨hval_b.1, hval_b.2, hpol, hls, hpd, hdep, hvars⟩

/-! ## Section 4: Balanced Theorem 3 & Sharpness vs. Bottom-Up Multilinearization -/

/-- **Balanced Raz Theorem 3 (`raz_thm3_balanced_setMultilin`):**
Balancing any general `{+, *}` formula `F : ArithFormula R N` and running `setMultilin` on
`Finset.univ` produces a syntactically valid set-multilinear formula `M : SMFormula R r N` on all
`r` blocks satisfying:
- `M.toMvPoly = F.toMvPoly` whenever `F.toMvPoly` is set-multilinear on `Finset.univ`,
- `M.leafSize ≤ (2 * ceilLog2 F.leafSize + 1) ^ r * (2 * F.leafSize ^ 2)`, hence also
  `M.leafSize ≤ (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2)`,
- `M.prodDepth ≤ 2 * ceilLog2 F.leafSize`,
- `M.depth ≤ 3 * ceilLog2 F.leafSize + r * (2 * ceilLog2 F.leafSize)`. -/
theorem raz_thm3_balanced_setMultilin {R : Type*} [CommSemiring R] {r N : Nat}
    (part : Fin N → Fin r) (F : ArithFormula R N) :
    let B := balanceFormula F
    let M := setMultilin part B Finset.univ
    M.Valid part ∧
    M.blocks part = Finset.univ ∧
    (IsSetMultilinPoly part Finset.univ F.toMvPoly → M.toMvPoly = F.toMvPoly) ∧
    M.leafSize ≤ (2 * ceilLog2 F.leafSize + 1) ^ r * (2 * F.leafSize ^ 2) ∧
    M.leafSize ≤ (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) ∧
    M.prodDepth ≤ 2 * ceilLog2 F.leafSize ∧
    M.depth ≤ 3 * ceilLog2 F.leafSize + r * (2 * ceilLog2 F.leafSize) ∧
    M.vars ⊆ F.vars := by
  intro B M
  have hB_pol : B.toMvPoly = F.toMvPoly := balanceFormula_toMvPoly F
  have hB_ls : B.leafSize ≤ 2 * F.leafSize ^ 2 := balanceFormula_leafSize_le F
  have hB_dep : B.depth ≤ 3 * ceilLog2 F.leafSize := balanceFormula_depth_le F
  have hB_pd : B.prodDepth ≤ 2 * ceilLog2 F.leafSize := balanceFormula_prodDepth_le F
  have hB_v : B.vars ⊆ F.vars := balanceFormula_vars_subset F
  have hM := raz_thm3_setMultilin_spec part B Finset.univ
  have hcard : (Finset.univ : Finset (Fin r)).card = r := Finset.card_fin r
  rw [hcard] at hM
  have hp1 : (B.prodDepth + 1) ^ r ≤ (2 * ceilLog2 F.leafSize + 1) ^ r :=
    Nat.pow_le_pow_left (by omega) r
  have hp2 : (2 * ceilLog2 F.leafSize + 1) ^ r ≤ (2 * ceilLog2 F.leafSize + 2) ^ r :=
    Nat.pow_le_pow_left (by omega) r
  have hls1 : M.leafSize ≤ (2 * ceilLog2 F.leafSize + 1) ^ r * (2 * F.leafSize ^ 2) :=
    hM.2.2.2.1.trans (Nat.mul_le_mul hp1 hB_ls)
  have hls2 : M.leafSize ≤ (2 * ceilLog2 F.leafSize + 2) ^ r * (2 * F.leafSize ^ 2) :=
    hls1.trans (Nat.mul_le_mul_right _ hp2)
  refine ⟨hM.1, hM.2.1, ?_, hls1, hls2, hM.2.2.2.2.1.trans hB_pd, ?_, hM.2.2.2.2.2.2.trans hB_v⟩
  · intro hsm
    rw [hM.2.2.1, hB_pol, setMultilinPart_eq_self hsm]
  · have hm : r * B.prodDepth ≤ r * (2 * ceilLog2 F.leafSize) := Nat.mul_le_mul_left r hB_pd
    have hdep : M.depth ≤ B.depth + r * B.prodDepth := hM.2.2.2.2.2.1
    omega

/-- **Strict Sharpness Over Bottom-Up Multilinearization (`raz_thm3_sharper_than_smCost_pow_depth`):**
For every `r ≥ 1`, product depth `d ≥ 3`, and bottom-up multilinearization per-level overhead
`smCost ≥ 2 ^ r` (as in bottom-up schemes incurring `smCost ^ d`), top-down Raz Theorem 3
overhead `(d + 1) ^ r ≤ (d + 2) ^ r` is strictly smaller than `smCost ^ d`. -/
theorem raz_thm3_sharper_than_smCost_pow_depth {r d smCost : Nat}
    (hr : 1 ≤ r) (hd : 3 ≤ d) (hsm : 2 ^ r ≤ smCost) :
    (d + 1) ^ r ≤ (d + 2) ^ r ∧ (d + 2) ^ r < smCost ^ d := by
  have hle : (d + 1) ^ r ≤ (d + 2) ^ r := Nat.pow_le_pow_left (by omega) r
  have hd_lt_all : ∀ m : Nat, 3 ≤ m → m + 2 < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases hm3 : 3 ≤ m
        · have ih' := ih hm3
          rw [Nat.pow_succ]
          omega
        · have hm2 : m = 2 := by omega
          subst hm2
          decide
  have hd_lt : d + 2 < 2 ^ d := hd_lt_all d hd
  have hlt1 : (d + 2) ^ r < (2 ^ d) ^ r := Nat.pow_lt_pow_left hd_lt (by omega)
  have hcomm : (2 ^ d) ^ r = (2 ^ r) ^ d := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  have hle2 : (2 ^ r) ^ d ≤ smCost ^ d := Nat.pow_le_pow_left hsm d
  exact ⟨hle, lt_of_lt_of_le (hcomm ▸ hlt1) hle2⟩

end PNP.FormulaHomogenizationAndSetMultilitCore
