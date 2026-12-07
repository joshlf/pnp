/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import PNP.Grolmusz00CompositeModSetSystemCore

/-!
# Ahlswede–Khachatrian (1997) Complete Uniform `t`-Intersection Theorem

This module mechanizes the Complete Intersection Theorem for uniform set systems on a Boolean
ground set `Fin n`, following Rudolf Ahlswede and Levon H. Khachatrian, *"The Complete
Intersection Theorem for Systems of Finite Sets"*, *European Journal of Combinatorics*
18(2):125–136 (1997), DOI `10.1006/eujc.1995.0092`.

## Key Results

1. **Frankl–Ahlswede–Khachatrian Extremal Configurations (`akFamily`, `akSize`):**
   For `n, k, t, r : Nat`, `akFamily n k t r` consists of all `k`-subsets `A ⊆ Fin n` sharing at
   least `t + r` elements with the initial `(t + 2 * r)`-prefix `{0, ..., t + 2 * r - 1}`:
   - `akFamily_isUniformTIntersecting`: `akFamily n k t r` is always `k`-uniform and
     `t`-intersecting.
   - `card_akFamily_eq_akSize`: for `t + 2 * r ≤ n`,
     `(akFamily n k t r).card = ∑_{i = t + r}^{t + 2 r} C(t + 2 r, i) · C(n - t - 2 r, k - i)`.

2. **Trivial Small-`n` Guard (`n ≤ 2 k - t` and `n < 2 k - t`, `ak97_trivial_small_n_max`):**
   Whenever `n + t ≤ 2 * k` (including `n < 2 * k - t`, strictly below the infimum of all
   non-trivial `r`-regime intervals), every two `k`-subsets of `Fin n` automatically intersect in
   at least `2 * k - n ≥ t` elements, so the entire `k`-uniform universe `powersetCard k univ` is
   `t`-intersecting and achieves the exact maximum `C(n, k)` (verified concretely at
   `(n, k, t) = (5, 4, 2)` where `2 * k - t = 6 > 5` and `max |F| = C(5, 4) = 5`).

3. **Erdős–Ko–Rado (`t = 1`, `n ≥ 2 k`) & Exact Boundary (`n = 2 k - t + 1`):**
   - `erdos_ko_rado_uniform_t1`: proved for all `1 ≤ k` and `2 * k ≤ n` by left-compression and
     last-coordinate Pascal induction from the complement-pairing base `n = 2 * k`, giving
     `F.card ≤ C(n - 1, k - 1) = akSize n k 1 0`.
   - `ak97_boundary_two_k_sub_t_add_one`: at `n = 2 * k - t + 1` (`1 ≤ t ≤ k`), set complementation
     `A ↦ Aᶜ` bijects `t`-intersecting `k`-uniform families with `1`-intersecting
     `(k - t + 1)`-uniform families, yielding `F.card ≤ C(2 * k - t, k) = akSize n k t (k - t)`.

4. **Complete Ahlswede–Khachatrian Theorem Across All `r ≥ 0` Regimes (`ak97_complete_intersect`):**
   For every `t ≥ 2` and `n ≥ 2 * k - t + 2` (`1 ≤ t ≤ k`), left-compression, minimal prefix
   generating sets, pushing-pulling on `G₁^{(i)}` vs. `G₁^{(j)}`, star-averaging over `{0, ..., l - 2}`,
   and complement-duality (`Fᶜ` left-compressed under order reversal, giving disjoint prefix/suffix
   supports `l + l' ≤ n`) establish that every `t`-intersecting `k`-uniform family `F` satisfies
   `F.card ≤ akSize n k t r₀` for an explicit valid `r₀ ≤ k - t` (`t + 2 * r₀ ≤ n`), and
   exact step-`2` comparison of `akSize n k t (r + 1)` vs. `akSize n k t r` pins down the exact
   optimal configuration `akFamily n k t r` on every regime
   `(k - t + 1) * (2 * (r + 1) + t - 1) ≤ n * (r + 1)` and
   `n * r ≤ (k - t + 1) * (2 * r + t - 1)` (strict optimum on strict inequalities, tied optima
   `akSize n k t r = akSize n k t (r + 1)` on boundary equalities).

5. **Decidable Finite Witnesses (`ak97_concrete_regime_witnesses`):**
   Kernel-checked `decide` witnesses at `(5, 4, 2)` (`max = C(5, 4) = 5`, `n < 2 k - t`),
   `(8, 4, 2)` (`17 > 15`, `r = 1` strictly beating the `2`-star `r = 0`), `(9, 4, 2)` (`21 = 21`
   boundary tie between `r = 0` and `r = 1`), `(9, 5, 2)` (`56 > 51 > 45 > 35` across
   `r = 3, 2, 1, 0`), `(10, 5, 2)` (`66 = 66 > 56` boundary tie between `r = 1` and `r = 2`), and
   `(11, 5, 2)` (`91 > 84` and `91 > 81`, `r = 1` unique optimum).

## Related Formalization Context

In `google-deepmind/formal-papers`, `PaperLib/InformationTheory/Coding/AhlswedeKhachatrian.lean`
formalizes the non-binary Hamming-space `q ≥ 3` coding-theoretic variant, and
`PaperLib/Combinatorics/SetFamily/HiltonMilner.lean` covers non-trivial `t = 1` intersecting
families. This module provides a complete, self-contained Boolean uniform (`q = 2`, arbitrary
`t ≥ 1`, all `r ≥ 0` regimes and small-`n` trivial regime) mechanization on `Finset (Fin n)`.
-/

namespace PNP.AhlswedeKhachatrian97CompleteIntersect

open scoped BigOperators

/-! ## Section 1: Uniform `t`-Intersecting Families, AK Configurations & Concrete Witnesses -/

/-- A family `F` of subsets of `Fin n` is **`k`-uniform and `t`-intersecting** if every member has
cardinality `k` and every pair of (not necessarily distinct) members intersects in at least `t`
elements. -/
def IsUniformTIntersecting (n k t : Nat) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card = k) ∧ (∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card)

/-- The initial `m`-element prefix `{x : Fin n | x.val < m}` of `Fin n`. -/
def prefixFinset (n m : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => x.val < m

/-- Exact cardinality `(prefixFinset n m).card = m` whenever `m ≤ n`. -/
theorem card_prefixFinset {n m : Nat} (hm : m ≤ n) :
    (prefixFinset n m).card = m := by
  have hbij : (prefixFinset n m).card = (Finset.range m).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ hEq
      exact Fin.ext hEq
    · intro v hv
      have hlt : v < m := Finset.mem_range.mp hv
      exact ⟨⟨v, lt_of_lt_of_le hlt hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Exact cardinality `(prefixFinset n m)ᶜ.card = n - m` whenever `m ≤ n`. -/
theorem card_compl_prefixFinset {n m : Nat} (hm : m ≤ n) :
    (prefixFinset n m)ᶜ.card = n - m := by
  rw [Finset.card_compl, Fintype.card_fin, card_prefixFinset hm]

/-- Upper bound `(prefixFinset n m).card ≤ m` for all `n, m : Nat`. -/
theorem card_prefixFinset_le (n m : Nat) :
    (prefixFinset n m).card ≤ m := by
  by_cases hm : m ≤ n
  · rw [card_prefixFinset hm]
  · have hsub : prefixFinset n m ⊆ Finset.univ := Finset.subset_univ _
    calc (prefixFinset n m).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card hsub
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ m := by omega

/-- **Frankl–Ahlswede–Khachatrian `r`-Configuration (`akFamily n k t r`):**
`{A ∈ C(Fin n, k) : |A ∩ {0, ..., t + 2r - 1}| ≥ t + r}`. -/
def akFamily (n k t r : Nat) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A =>
    t + r ≤ (A ∩ prefixFinset n (t + 2 * r)).card

/-- **Closed-Form Cardinality of `akFamily n k t r` (`akSize n k t r`):**
`∑_{i = t + r}^{t + 2r} C(t + 2r, i) * C(n - (t + 2r), k - i)` (gated by `i ≤ k` so `Nat`
subtraction `k - i` does not underflow when `k < i`). -/
def akSize (n k t r : Nat) : Nat :=
  ∑ i ∈ (Finset.Icc (t + r) (t + 2 * r)).filter (fun i => i ≤ k),
    Nat.choose (t + 2 * r) i * Nat.choose (n - (t + 2 * r)) (k - i)

/-- Every `akFamily n k t r` is `k`-uniform and `t`-intersecting for all `n, k, t, r : Nat`. -/
theorem akFamily_isUniformTIntersecting (n k t r : Nat) :
    IsUniformTIntersecting n k t (akFamily n k t r) := by
  refine ⟨fun A hA => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2, ?_⟩
  intro A hA B hB
  set P := prefixFinset n (t + 2 * r)
  have hAP : t + r ≤ (A ∩ P).card := (Finset.mem_filter.mp hA).2
  have hBP : t + r ≤ (B ∩ P).card := (Finset.mem_filter.mp hB).2
  have hP : P.card ≤ t + 2 * r := card_prefixFinset_le n (t + 2 * r)
  have hunion : ((A ∩ P) ∪ (B ∩ P)).card ≤ P.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hinter_eq : (A ∩ P) ∩ (B ∩ P) = (A ∩ B) ∩ P := by
    ext x; simp [and_left_comm]
  have hcard_add := Finset.card_union_add_card_inter (A ∩ P) (B ∩ P)
  rw [hinter_eq] at hcard_add
  have hle_ab : ((A ∩ B) ∩ P).card ≤ (A ∩ B).card := Finset.card_le_card Finset.inter_subset_left
  omega

/-- Exact decomposition bijection counting `{A ∈ C(Fin n, k) : (A ∩ P).card = i}` as
`C(|P|, i) * C(n - |P|, k - i)` whenever `i ≤ k`. -/
theorem card_powersetCard_inter_eq {n k i : Nat} (P : Finset (Fin n)) (hik : i ≤ k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A => (A ∩ P).card = i).card =
      Nat.choose P.card i * Nat.choose Pᶜ.card (k - i) := by
  classical
  let LHS := ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A => (A ∩ P).card = i
  let RHS := P.powersetCard i ×ˢ Pᶜ.powersetCard (k - i)
  have hbij : LHS.card = RHS.card := by
    refine Finset.card_bij (fun A _ => (A ∩ P, A ∩ Pᶜ)) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hkA, hiA⟩ := Finset.mem_filter.mp hA
      have hcardA : A.card = k := (Finset.mem_powersetCard.mp hkA).2
      have hpart : A = (A ∩ P) ∪ (A ∩ Pᶜ) := by
        ext x; by_cases hx : x ∈ P <;> simp [hx]
      have hdisj : Disjoint (A ∩ P) (A ∩ Pᶜ) :=
        Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      have hc2 : (A ∩ Pᶜ).card = k - i := by
        have hsum : A.card = (A ∩ P).card + (A ∩ Pᶜ).card := by
          conv_lhs => rw [hpart]
          exact Finset.card_union_of_disjoint hdisj
        omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hiA⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc2⟩⟩
    · intro A₁ _ A₂ _ hEq
      have h1 : A₁ ∩ P = A₂ ∩ P := (Prod.mk.inj hEq).1
      have h2 : A₁ ∩ Pᶜ = A₂ ∩ Pᶜ := (Prod.mk.inj hEq).2
      ext x
      by_cases hx : x ∈ P
      · have : x ∈ A₁ ∩ P ↔ x ∈ A₂ ∩ P := by rw [h1]
        simpa [hx] using this
      · have : x ∈ A₁ ∩ Pᶜ ↔ x ∈ A₂ ∩ Pᶜ := by rw [h2]
        simpa [hx] using this
    · rintro ⟨X, Y⟩ hXY
      obtain ⟨hX, hY⟩ := Finset.mem_product.mp hXY
      obtain ⟨hXP, hXc⟩ := Finset.mem_powersetCard.mp hX
      obtain ⟨hYPc, hYc⟩ := Finset.mem_powersetCard.mp hY
      have hdisj : Disjoint X Y :=
        Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_compl.mp (hYPc hy)) (hXP hx)
      have hcard : (X ∪ Y).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hXc, hYc]
        omega
      have hinterP : (X ∪ Y) ∩ P = X := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hy, hxP⟩
          · exact hx
          · exact absurd hxP (Finset.mem_compl.mp (hYPc hy))
        · intro hx; exact ⟨Or.inl hx, hXP hx⟩
      have hinterPc : (X ∪ Y) ∩ Pᶜ = Y := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hy, hxPc⟩
          · exact absurd (hXP hx) (Finset.mem_compl.mp hxPc)
          · exact hy
        · intro hy; exact ⟨Or.inr hy, hYPc hy⟩
      refine ⟨X ∪ Y, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, by rw [hinterP, hXc]⟩, ?_⟩
      simp [hinterP, hinterPc]
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]

/-- Exact cardinality `(akFamily n k t r).card = akSize n k t r` whenever `t + 2 * r ≤ n`. -/
theorem card_akFamily_eq_akSize {n k t r : Nat} (hle : t + 2 * r ≤ n) :
    (akFamily n k t r).card = akSize n k t r := by
  classical
  set P := prefixFinset n (t + 2 * r)
  have hPc : P.card = t + 2 * r := card_prefixFinset hle
  have hPcc : Pᶜ.card = n - (t + 2 * r) := card_compl_prefixFinset hle
  let idx := (Finset.Icc (t + r) (t + 2 * r)).filter fun i => i ≤ k
  have hpart : akFamily n k t r =
      idx.biUnion fun i =>
        ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A => (A ∩ P).card = i := by
    ext A
    simp only [akFamily, idx, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hkA, hge⟩
      have hcardA : A.card = k := (Finset.mem_powersetCard.mp hkA).2
      have hleP : (A ∩ P).card ≤ t + 2 * r :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hPc)
      have hlek : (A ∩ P).card ≤ k :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hcardA)
      exact ⟨(A ∩ P).card, ⟨⟨hge, hleP⟩, hlek⟩, hkA, rfl⟩
    · rintro ⟨i, ⟨⟨hge, _⟩, _⟩, hkA, hEq⟩
      exact ⟨hkA, hEq ▸ hge⟩
  rw [hpart, Finset.card_biUnion]
  · dsimp only [akSize, idx]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := (Finset.mem_filter.mp hi).2
    rw [card_powersetCard_inter_eq P hik, hPc, hPcc]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hAi hAj
    exact hij ((Finset.mem_filter.mp hAi).2.symm.trans (Finset.mem_filter.mp hAj).2)

/-- **Mandatory Trivial-Regime Theorem (`n + t ≤ 2 * k`, including `n < 2 * k - t`):**
Whenever `n + t ≤ 2 * k` (i.e. `n ≤ 2 * k - t`), the full `k`-uniform family
`(Finset.univ : Finset (Fin n)).powersetCard k` is itself `t`-intersecting of cardinality
`Nat.choose n k`, and every `k`-uniform `t`-intersecting family `F` satisfies
`F.card ≤ Nat.choose n k`. -/
theorem ak97_trivial_small_n_max {n k t : Nat} (htriv : n + t ≤ 2 * k) :
    IsUniformTIntersecting n k t ((Finset.univ : Finset (Fin n)).powersetCard k) ∧
    ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k ∧
    ∀ F : Finset (Finset (Fin n)), IsUniformTIntersecting n k t F → F.card ≤ Nat.choose n k := by
  have huniv_card : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨fun A hA => (Finset.mem_powersetCard.mp hA).2, fun A hA B hB => ?_⟩,
    huniv_card, fun F hF => ?_⟩
  · have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hBc : B.card = k := (Finset.mem_powersetCard.mp hB).2
    have hunion : (A ∪ B).card ≤ n := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    have hadd := Finset.card_union_add_card_inter A B
    omega
  · have hsub : F ⊆ (Finset.univ : Finset (Fin n)).powersetCard k :=
      fun A hA => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hF.1 A hA⟩
    exact le_trans (Finset.card_le_card hsub) (le_of_eq huniv_card)

/-- **Concrete `decide` Witnesses Across Trivial, Non-Star, and Boundary-Tie Regimes
(`ak97_concrete_regime_witnesses`):**
1. Trivial small-`n` guard `(n = 5, k = 4, t = 2)`: `5 < 2 * 4 - 2 = 6` (strictly below all
   non-trivial `r`-regime intervals), full `powersetCard 4 univ` has size `C(5, 4) = 5` and is
   `2`-intersecting.
2. First non-star regime `(n = 8, k = 4, t = 2)`: `akSize 8 4 2 1 = 17 > 15 = akSize 8 4 2 0`.
3. Boundary tie `(n = 9, k = 4, t = 2)`: `akSize 9 4 2 0 = 21 ∧ akSize 9 4 2 1 = 21`.
4. Higher-`r` progression `(n = 9, k = 5, t = 2)`:
   `akSize 9 5 2 3 = 56`, `akSize 9 5 2 2 = 51`, `akSize 9 5 2 1 = 45`, `akSize 9 5 2 0 = 35`
   (`56 > 51 > 45 > 35`), together with `(10, 5, 2)` (`66 = 66 > 56`) and `(11, 5, 2)`
   (`91 > 84` and `91 > 81`). -/
theorem ak97_concrete_regime_witnesses :
    (5 < 2 * 4 - 2 ∧ Nat.choose 5 4 = 5 ∧
      ∀ A ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4,
      ∀ B ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4, 2 ≤ (A ∩ B).card) ∧
    (akSize 8 4 2 1 = 17 ∧ akSize 8 4 2 0 = 15 ∧ akSize 8 4 2 0 < akSize 8 4 2 1) ∧
    (akSize 9 4 2 0 = 21 ∧ akSize 9 4 2 1 = 21 ∧ akSize 9 4 2 2 = 15) ∧
    (akSize 9 5 2 3 = 56 ∧ akSize 9 5 2 2 = 51 ∧ akSize 9 5 2 1 = 45 ∧ akSize 9 5 2 0 = 35) ∧
    (akSize 10 5 2 2 = 66 ∧ akSize 10 5 2 1 = 66 ∧ akSize 10 5 2 0 = 56) ∧
    (akSize 11 5 2 1 = 91 ∧ akSize 11 5 2 0 = 84 ∧ akSize 11 5 2 2 = 81) := by
  decide

/-! ## Section 2: Shifting (`leftCompress`), Prefix Upward Closure & Erdős–Ko–Rado (`t = 1`) -/

/-- Elementary `(i, j)`-shift on a single set `A`: replaces `j` by `i` when `j ∈ A` and `i ∉ A`. -/
def shiftSet {n : Nat} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

/-- `shiftSet i j` preserves set cardinality. -/
theorem card_shiftSet {n : Nat} (i j : Fin n) (A : Finset (Fin n)) :
    (shiftSet i j A).card = A.card := by
  dsimp only [shiftSet]
  split_ifs with h
  · have hnot : i ∉ A.erase j := fun hm => h.2 (Finset.mem_of_mem_erase hm)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem h.1]
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨j, h.1⟩
    omega
  · rfl

/-- `shiftSet i j (shiftSet i j A) = shiftSet i j A` when `i ≠ j`. -/
theorem shiftSet_idem {n : Nat} {i j : Fin n} (hij : i ≠ j) (A : Finset (Fin n)) :
    shiftSet i j (shiftSet i j A) = shiftSet i j A := by
  by_cases h1 : j ∈ A ∧ i ∉ A
  · have hsh : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, h1.1, h1.2]
    rw [hsh]
    have hj_not : j ∉ insert i (A.erase j) := by simp [hij.symm]
    simp [shiftSet, hj_not]
  · have hsh : shiftSet i j A = A := by simp [shiftSet, h1]
    rw [hsh, hsh]

/-- If `j ∈ A`, `i ∉ A`, `j ∈ B`, `i ∉ B`, and `shiftSet i j A = shiftSet i j B`, then `A = B`. -/
theorem shiftSet_inj_on_moved {n : Nat} (i j : Fin n) {A B : Finset (Fin n)}
    (hA : j ∈ A ∧ i ∉ A) (hB : j ∈ B ∧ i ∉ B)
    (hEq : insert i (A.erase j) = insert i (B.erase j)) : A = B := by
  ext x
  by_cases hxj : x = j
  · subst hxj; simp [hA.1, hB.1]
  · by_cases hxi : x = i
    · subst hxi; simp [hA.2, hB.2]
    · have hm : x ∈ insert i (A.erase j) ↔ x ∈ insert i (B.erase j) := by rw [hEq]
      simpa [hxi, hxj] using hm

/-- Family-level `(i, j)`-compression operator `shiftFamily i j F`: shifts `j → i` in `A ∈ F`
whenever `shiftSet i j A ∉ F`. -/
def shiftFamily {n : Nat} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  F.image fun A => if shiftSet i j A ∈ F then A else shiftSet i j A

/-- `shiftFamily i j F` preserves family cardinality whenever `i ≠ j`. -/
theorem card_shiftFamily {n : Nat} {i j : Fin n} (_hij : i ≠ j) (F : Finset (Finset (Fin n))) :
    (shiftFamily i j F).card = F.card := by
  dsimp only [shiftFamily]
  refine Finset.card_image_of_injOn fun A hA B hB hEq => ?_
  by_cases hAs : shiftSet i j A ∈ F <;> by_cases hBs : shiftSet i j B ∈ F
  · simpa [hAs, hBs] using hEq
  · simp only [hAs, hBs, ↓reduceIte] at hEq
    have hmemA : A ∈ F := hA
    rw [hEq] at hmemA
    exact absurd hmemA hBs
  · simp only [hAs, hBs, ↓reduceIte] at hEq
    have hmemB : B ∈ F := hB
    rw [← hEq] at hmemB
    exact absurd hmemB hAs
  · simp only [hAs, hBs, ↓reduceIte] at hEq
    have hmA : j ∈ A ∧ i ∉ A := by
      by_contra hn; simp [shiftSet, hn] at hAs; exact hAs hA
    have hmB : j ∈ B ∧ i ∉ B := by
      by_contra hn; simp [shiftSet, hn] at hBs; exact hBs hB
    have hshA : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hmA.1, hmA.2]
    have hshB : shiftSet i j B = insert i (B.erase j) := by simp [shiftSet, hmB.1, hmB.2]
    rw [hshA, hshB] at hEq
    exact shiftSet_inj_on_moved i j hmA hmB hEq

/-- Frankl's shifting lemma: `shiftFamily i j F` preserves `IsUniformTIntersecting n k t` whenever
`i ≠ j`. -/
theorem shiftFamily_isUniformTIntersecting {n k t : Nat} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} (hF : IsUniformTIntersecting n k t F) :
    IsUniformTIntersecting n k t (shiftFamily i j F) := by
  refine ⟨?_, ?_⟩
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    split_ifs
    · exact hF.1 A hA
    · rw [card_shiftSet]; exact hF.1 A hA
  · intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
    by_cases hAs : shiftSet i j A ∈ F <;> by_cases hBs : shiftSet i j B ∈ F
    · simp only [hAs, hBs, ↓reduceIte]
      exact hF.2 A hA B hB
    · -- `A' = A ∈ F` (with `shiftSet i j A ∈ F`) and `B' = shiftSet i j B ∉ F` (`j ∈ B, i ∉ B`).
      simp only [hAs, hBs, ↓reduceIte]
      have hmB : j ∈ B ∧ i ∉ B := by
        by_contra hn; simp [shiftSet, hn] at hBs; exact hBs hB
      have hB' : shiftSet i j B = insert i (B.erase j) := by simp [shiftSet, hmB.1, hmB.2]
      rw [hB']
      by_cases hjA : j ∈ A
      · by_cases hiA : i ∈ A
        · -- `j ∈ A` and `i ∈ A`: `A ∩ insert i (B.erase j) = insert i ((A ∩ B).erase j)`.
          have heq : A ∩ insert i (B.erase j) = insert i ((A ∩ B).erase j) := by
            ext x; by_cases hxi : x = i
            · subst x; simp [hiA]
            · by_cases hxj : x = j
              · subst x; simp [hxi]
              · simp [hxi, hxj]
          have hnot : i ∉ (A ∩ B).erase j := fun hm => hmB.2 (Finset.mem_inter.mp (Finset.mem_of_mem_erase hm)).2
          have hmem : j ∈ A ∩ B := Finset.mem_inter.mpr ⟨hjA, hmB.1⟩
          rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem]
          have hge := hF.2 A hA B hB
          have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨j, hmem⟩
          omega
        · -- `j ∈ A` and `i ∉ A`: `shiftSet i j A = insert i (A.erase j) ∈ F`, and
          -- `A ∩ insert i (B.erase j) = (shiftSet i j A) ∩ B`!
          have hA_sh : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hjA, hiA]
          have heq : A ∩ insert i (B.erase j) = shiftSet i j A ∩ B := by
            rw [hA_sh]
            ext x
            by_cases hxi : x = i
            · subst x; simp [hiA, hmB.2]
            · by_cases hxj : x = j
              · subst x; simp [hij.symm]
              · simp [hxi, hxj]
          rw [heq]
          exact hF.2 (shiftSet i j A) hAs B hB
      · -- `j ∉ A`: `A ∩ B ⊆ A ∩ insert i (B.erase j)`.
        have hsub : A ∩ B ⊆ A ∩ insert i (B.erase j) := by
          intro x hx
          obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
          have hne : x ≠ j := fun h => hjA (h ▸ hxA)
          exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hxB⟩)⟩
        exact le_trans (hF.2 A hA B hB) (Finset.card_le_card hsub)
    · -- Symmetric case: `A' = shiftSet i j A ∉ F` and `B' = B ∈ F` (`shiftSet i j B ∈ F`).
      simp only [hAs, hBs, ↓reduceIte]
      rw [Finset.inter_comm]
      have hmA : j ∈ A ∧ i ∉ A := by
        by_contra hn; simp [shiftSet, hn] at hAs; exact hAs hA
      have hA' : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hmA.1, hmA.2]
      rw [hA']
      by_cases hjB : j ∈ B
      · by_cases hiB : i ∈ B
        · have heq : B ∩ insert i (A.erase j) = insert i ((B ∩ A).erase j) := by
            ext x; by_cases hxi : x = i
            · subst x; simp [hiB]
            · by_cases hxj : x = j
              · subst x; simp [hxi]
              · simp [hxi, hxj]
          have hnot : i ∉ (B ∩ A).erase j := fun hm => hmA.2 (Finset.mem_inter.mp (Finset.mem_of_mem_erase hm)).2
          have hmem : j ∈ B ∩ A := Finset.mem_inter.mpr ⟨hjB, hmA.1⟩
          rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem]
          have hge := hF.2 B hB A hA
          have hpos : 1 ≤ (B ∩ A).card := Finset.card_pos.mpr ⟨j, hmem⟩
          omega
        · have hB_sh : shiftSet i j B = insert i (B.erase j) := by simp [shiftSet, hjB, hiB]
          have heq : B ∩ insert i (A.erase j) = shiftSet i j B ∩ A := by
            rw [hB_sh]
            ext x
            by_cases hxi : x = i
            · subst x; simp [hiB, hmA.2]
            · by_cases hxj : x = j
              · subst x; simp [hij.symm]
              · simp [hxi, hxj]
          rw [heq]
          exact hF.2 (shiftSet i j B) hBs A hA
      · have hsub : B ∩ A ⊆ B ∩ insert i (A.erase j) := by
          intro x hx
          obtain ⟨hxB, hxA⟩ := Finset.mem_inter.mp hx
          have hne : x ≠ j := fun h => hjB (h ▸ hxB)
          exact Finset.mem_inter.mpr ⟨hxB, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hxA⟩)⟩
        exact le_trans (hF.2 B hB A hA) (Finset.card_le_card hsub)
    · -- Both moved: `A' = shiftSet i j A ∉ F` and `B' = shiftSet i j B ∉ F`.
      simp only [hAs, hBs, ↓reduceIte]
      have hmA : j ∈ A ∧ i ∉ A := by
        by_contra hn; simp [shiftSet, hn] at hAs; exact hAs hA
      have hmB : j ∈ B ∧ i ∉ B := by
        by_contra hn; simp [shiftSet, hn] at hBs; exact hBs hB
      have hshA : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hmA.1, hmA.2]
      have hshB : shiftSet i j B = insert i (B.erase j) := by simp [shiftSet, hmB.1, hmB.2]
      rw [hshA, hshB]
      have heq : insert i (A.erase j) ∩ insert i (B.erase j) = insert i ((A ∩ B).erase j) := by
        ext x
        by_cases hxi : x = i
        · subst x; simp
        · by_cases hxj : x = j
          · subst x; simp [hxi]
          · simp [hxi, hxj]
      have hnot : i ∉ (A ∩ B).erase j := fun hm => hmA.2 (Finset.mem_inter.mp (Finset.mem_of_mem_erase hm)).1
      have hmem : j ∈ A ∩ B := Finset.mem_inter.mpr ⟨hmA.1, hmB.1⟩
      rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem]
      have hge := hF.2 A hA B hB
      have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨j, hmem⟩
      omega

/-- A family `F` on `Fin n` is **left-compressed** if shifting any `j` down to `i < j` stays inside `F`. -/
def IsLeftCompressed {n : Nat} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ i j : Fin n, i.val < j.val → j ∈ A → i ∉ A → insert i (A.erase j) ∈ F

/-- Index-weight potential `∑_{A ∈ F} ∑_{x ∈ A} x.val`, which strictly drops whenever a left-shift
moves at least one member of `F`. -/
def familyWeight {n : Nat} (F : Finset (Finset (Fin n))) : Nat :=
  ∑ A ∈ F, ∑ x ∈ A, x.val

/-- If `i.val < j.val` and some `A₀ ∈ F` satisfies `j ∈ A₀`, `i ∉ A₀`, and `insert i (A₀.erase j) ∉ F`,
then `familyWeight (shiftFamily i j F) < familyWeight F`. -/
theorem familyWeight_shiftFamily_lt {n : Nat} {i j : Fin n} (hij : i.val < j.val)
    {F : Finset (Finset (Fin n))} {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ F)
    (hj : j ∈ A₀) (hi : i ∉ A₀) (hnot : insert i (A₀.erase j) ∉ F) :
    familyWeight (shiftFamily i j F) < familyWeight F := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  let f (A : Finset (Fin n)) : Finset (Fin n) := if shiftSet i j A ∈ F then A else shiftSet i j A
  have hinj : Set.InjOn f (F : Set (Finset (Fin n))) := by
    intro A hA B hB hEq
    by_cases hAs : shiftSet i j A ∈ F <;> by_cases hBs : shiftSet i j B ∈ F
    · simpa [f, hAs, hBs] using hEq
    · simp only [f, hAs, hBs, ↓reduceIte] at hEq
      have hmemA : A ∈ F := hA; rw [hEq] at hmemA; exact absurd hmemA hBs
    · simp only [f, hAs, hBs, ↓reduceIte] at hEq
      have hmemB : B ∈ F := hB; rw [← hEq] at hmemB; exact absurd hmemB hAs
    · simp only [f, hAs, hBs, ↓reduceIte] at hEq
      have hmA : j ∈ A ∧ i ∉ A := by by_contra hn; simp [shiftSet, hn] at hAs; exact hAs hA
      have hmB : j ∈ B ∧ i ∉ B := by by_contra hn; simp [shiftSet, hn] at hBs; exact hBs hB
      have hshA : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hmA.1, hmA.2]
      have hshB : shiftSet i j B = insert i (B.erase j) := by simp [shiftSet, hmB.1, hmB.2]
      rw [hshA, hshB] at hEq
      exact shiftSet_inj_on_moved i j hmA hmB hEq
  dsimp only [familyWeight, shiftFamily]
  rw [Finset.sum_image hinj]
  have hle_each : ∀ A ∈ F, ∑ x ∈ f A, x.val ≤ ∑ x ∈ A, x.val := by
    intro A hA
    dsimp only [f]
    split_ifs with hAs
    · exact le_refl _
    · have hmA : j ∈ A ∧ i ∉ A := by by_contra hn; simp [shiftSet, hn] at hAs; exact hAs hA
      have hshA : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hmA.1, hmA.2]
      rw [hshA]
      have hnot_i : i ∉ A.erase j := fun hm => hmA.2 (Finset.mem_of_mem_erase hm)
      rw [Finset.sum_insert hnot_i]
      have hsplit := Finset.add_sum_erase A (fun x : Fin n => x.val) hmA.1
      omega
  have hlt_A₀ : ∑ x ∈ f A₀, x.val < ∑ x ∈ A₀, x.val := by
    have hf0 : f A₀ = insert i (A₀.erase j) := by simp [f, shiftSet, hj, hi, hnot]
    rw [hf0]
    have hnot_i : i ∉ A₀.erase j := fun hm => hi (Finset.mem_of_mem_erase hm)
    rw [Finset.sum_insert hnot_i]
    have hsplit := Finset.add_sum_erase A₀ (fun x : Fin n => x.val) hj
    omega
  exact Finset.sum_lt_sum hle_each ⟨A₀, hA₀, hlt_A₀⟩

/-- A `k`-uniform family `F` on `Fin n` is **prefix-upward-closed at `m`** if enlarging `A ∩ P_m`
inside another `k`-subset `B` preserves membership in `F`. -/
def IsPrefixUpward (n k m : Nat) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B : Finset (Fin n), B.card = k →
    A ∩ prefixFinset n m ⊆ B ∩ prefixFinset n m → B ∈ F

/-- Every `k`-uniform family `F` on `Fin n` is prefix-upward-closed at `m = n`. -/
theorem isPrefixUpward_self {n k : Nat} {F : Finset (Finset (Fin n))}
    (hunif : ∀ A ∈ F, A.card = k) : IsPrefixUpward n k n F := by
  intro A hA B hBc hsub
  have hPn : prefixFinset n n = Finset.univ := by
    ext x; simp [prefixFinset]
  rw [hPn, Finset.inter_univ, Finset.inter_univ] at hsub
  have hEq : A = B := Finset.eq_of_subset_of_card_le hsub (by rw [hunif A hA, hBc])
  rwa [← hEq]

/-- `shiftFamily i j` preserves `IsPrefixUpward n k m` for every `i.val < j.val`. -/
theorem shiftFamily_preserves_isPrefixUpward {n k m : Nat} {i j : Fin n} (hij : i.val < j.val)
    {F : Finset (Finset (Fin n))} (hunif : ∀ A ∈ F, A.card = k)
    (hup : IsPrefixUpward n k m F) :
    IsPrefixUpward n k m (shiftFamily i j F) := by
  set P := prefixFinset n m
  by_cases hjm : m ≤ j.val
  · -- When `m ≤ j.val`, `j ∉ P`, so every moved set already lies in `F`, i.e. `shiftFamily i j F = F`.
    have hstay : shiftFamily i j F = F := by
      ext A'
      simp only [shiftFamily, Finset.mem_image]
      constructor
      · rintro ⟨A, hA, rfl⟩
        by_cases hAs : shiftSet i j A ∈ F
        · simp [hAs, hA]
        · exfalso
          have hmA : j ∈ A ∧ i ∉ A := by by_contra hn; simp [shiftSet, hn] at hAs; exact hAs hA
          have hsub : A ∩ P ⊆ insert i (A.erase j) ∩ P := by
            intro x hx
            obtain ⟨hxA, hxP⟩ := Finset.mem_inter.mp hx
            have hlt : x.val < m := (Finset.mem_filter.mp hxP).2
            have hnej : x ≠ j := fun h => by rw [h] at hlt; omega
            exact Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnej, hxA⟩), hxP⟩
          have hc' : (insert i (A.erase j)).card = k := by
            have := card_shiftSet i j A
            simpa [shiftSet, hmA, hunif A hA] using this
          exact hAs (by simpa [shiftSet, hmA] using hup A hA _ hc' hsub)
      · intro hA'
        by_cases hAs : shiftSet i j A' ∈ F
        · exact ⟨A', hA', by simp [hAs]⟩
        · exfalso
          have hmA : j ∈ A' ∧ i ∉ A' := by by_contra hn; simp [shiftSet, hn] at hAs; exact hAs hA'
          have hsub : A' ∩ P ⊆ insert i (A'.erase j) ∩ P := by
            intro x hx
            obtain ⟨hxA, hxP⟩ := Finset.mem_inter.mp hx
            have hlt : x.val < m := (Finset.mem_filter.mp hxP).2
            have hnej : x ≠ j := fun h => by rw [h] at hlt; omega
            exact Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnej, hxA⟩), hxP⟩
          have hc' : (insert i (A'.erase j)).card = k := by
            have := card_shiftSet i j A'
            simpa [shiftSet, hmA, hunif A' hA'] using this
          exact hAs (by simpa [shiftSet, hmA] using hup A' hA' _ hc' hsub)
    rwa [hstay]
  · -- When `i.val < j.val < m`, both `i ∈ P` and `j ∈ P`.
    have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    have hne : i ≠ j := fun h => by rw [h] at hij; omega
    intro A' hA' B' hB'c hXY
    obtain ⟨A, hA, hA_eq⟩ := Finset.mem_image.mp hA'
    by_cases hiB' : i ∈ B'
    · -- `i ∈ B'`, so `shiftSet i j B' = B'`: suffices to show `B' ∈ F` or `B' = shiftSet i j B` for some `B ∈ F`.
      have hshB' : shiftSet i j B' = B' := by simp [shiftSet, hiB']
      by_cases hAs : shiftSet i j A ∈ F
      · simp only [hAs, ↓reduceIte] at hA_eq
        rw [← hA_eq] at hXY
        have hB'_in : B' ∈ F := hup A hA B' hB'c hXY
        exact Finset.mem_image.mpr ⟨B', hB'_in, by simp [hshB', hB'_in]⟩
      · simp only [hAs, ↓reduceIte] at hA_eq
        have hmA : j ∈ A ∧ i ∉ A := by by_contra hn; simp [shiftSet, hn] at hAs; exact hAs hA
        have hA'_def : A' = insert i (A.erase j) := by
          rw [← hA_eq]; simp [shiftSet, hmA.1, hmA.2]
        by_cases hjB' : j ∈ B'
        · have hsubAB' : A ∩ P ⊆ B' ∩ P := by
            intro x hx
            obtain ⟨hxA, hxP⟩ := Finset.mem_inter.mp hx
            by_cases hxj : x = j
            · subst x; exact Finset.mem_inter.mpr ⟨hjB', hjP⟩
            · have hxA' : x ∈ A' ∩ P := by
                rw [hA'_def]
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxA⟩), hxP⟩
              exact hXY hxA'
          have hB'_in : B' ∈ F := hup A hA B' hB'c hsubAB'
          exact Finset.mem_image.mpr ⟨B', hB'_in, by simp [hshB', hB'_in]⟩
        · -- Construct preimage `B := insert j (B'.erase i)`.
          let B : Finset (Fin n) := insert j (B'.erase i)
          have hnot_j : j ∉ B'.erase i := fun hm => hjB' (Finset.mem_of_mem_erase hm)
          have hBc : B.card = k := by
            rw [Finset.card_insert_of_notMem hnot_j, Finset.card_erase_of_mem hiB']
            have hpos : 1 ≤ B'.card := Finset.card_pos.mpr ⟨i, hiB'⟩
            omega
          have hsubAB : A ∩ P ⊆ B ∩ P := by
            intro x hx
            obtain ⟨hxA, hxP⟩ := Finset.mem_inter.mp hx
            by_cases hxj : x = j
            · subst x; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self j _, hjP⟩
            · have hxi : x ≠ i := fun h => hmA.2 (h ▸ hxA)
              have hxA' : x ∈ A' ∩ P := by
                rw [hA'_def]
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxA⟩), hxP⟩
              have hxB' : x ∈ B' := (Finset.mem_inter.mp (hXY hxA')).1
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxB'⟩), hxP⟩
          have hB_in : B ∈ F := hup A hA B hBc hsubAB
          have hshB : shiftSet i j B = B' := by
            have hjB : j ∈ B := Finset.mem_insert_self j _
            have hiB : i ∉ B := by simp [B, hne]
            have hsh_def : shiftSet i j B = insert i (B.erase j) := by simp [shiftSet, hjB, hiB]
            rw [hsh_def]
            ext x
            by_cases hxi : x = i
            · subst x; simp [hiB']
            · by_cases hxj : x = j
              · subst x; simp [hjB', hxi]
              · simp [B, hxi, hxj]
          by_cases hB'F : B' ∈ F
          · exact Finset.mem_image.mpr ⟨B', hB'F, by simp [hshB', hB'F]⟩
          · exact Finset.mem_image.mpr ⟨B, hB_in, by simp [hshB, hB'F]⟩
    · -- `i ∉ B'`, so `i ∉ A'` as well (since `i ∈ P` and `A' ∩ P ⊆ B' ∩ P`).
      have hiA' : i ∉ A' := fun hiA =>
        hiB' (Finset.mem_inter.mp (hXY (Finset.mem_inter.mpr ⟨hiA, hiP⟩))).1
      have hAs : shiftSet i j A ∈ F := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hA_eq
        have hmA : j ∈ A ∧ i ∉ A := by by_contra hn; simp [shiftSet, hn] at hnot; exact hnot hA
        have : i ∈ A' := by rw [← hA_eq]; simp [shiftSet, hmA.1, hmA.2]
        exact hiA' this
      simp only [hAs, ↓reduceIte] at hA_eq
      rw [← hA_eq] at hXY hiA'
      have hB'_in : B' ∈ F := hup A hA B' hB'c hXY
      have hshB'_in : shiftSet i j B' ∈ F := by
        by_cases hjB' : j ∈ B'
        · have hsh_def : shiftSet i j B' = insert i (B'.erase j) := by
            simp [shiftSet, hjB', hiB']
          rw [hsh_def]
          have hc' : (insert i (B'.erase j)).card = k := by
            rw [← hsh_def, card_shiftSet]; exact hB'c
          by_cases hjA : j ∈ A
          · have hshA : shiftSet i j A = insert i (A.erase j) := by
              simp [shiftSet, hjA, hiA']
            rw [hshA] at hAs
            have hsub : insert i (A.erase j) ∩ P ⊆ insert i (B'.erase j) ∩ P := by
              intro x hx
              obtain ⟨hx1, hxP⟩ := Finset.mem_inter.mp hx
              rcases Finset.mem_insert.mp hx1 with hxi | hxe
              · subst x; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self i _, hiP⟩
              · obtain ⟨hxj, hxA⟩ := Finset.mem_erase.mp hxe
                have hxB' := (Finset.mem_inter.mp (hXY (Finset.mem_inter.mpr ⟨hxA, hxP⟩))).1
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxB'⟩), hxP⟩
            exact hup _ hAs _ hc' hsub
          · have hsub : A ∩ P ⊆ insert i (B'.erase j) ∩ P := by
              intro x hx
              obtain ⟨hxA, hxP⟩ := Finset.mem_inter.mp hx
              have hxj : x ≠ j := fun h => hjA (h ▸ hxA)
              have hxB' := (Finset.mem_inter.mp (hXY hx)).1
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxB'⟩), hxP⟩
            exact hup A hA _ hc' hsub
        · simpa [shiftSet, hjB'] using hB'_in
      exact Finset.mem_image.mpr ⟨B', hB'_in, by simp [hshB'_in]⟩

/-- Repeated left-compression terminates at a left-compressed `t`-intersecting `k`-uniform family
of identical cardinality, preserving any `IsPrefixUpward n k m` bound. -/
theorem exists_leftCompressed_preserving {n k t m : Nat}
    (F : Finset (Finset (Fin n))) (hF : IsUniformTIntersecting n k t F)
    (hup : IsPrefixUpward n k m F) :
    ∃ F' : Finset (Finset (Fin n)),
      F'.card = F.card ∧
      IsUniformTIntersecting n k t F' ∧
      IsLeftCompressed F' ∧
      IsPrefixUpward n k m F' := by
  classical
  suffices ∀ W : Nat, ∀ G : Finset (Finset (Fin n)),
      familyWeight G ≤ W → IsUniformTIntersecting n k t G → IsPrefixUpward n k m G →
      ∃ F' : Finset (Finset (Fin n)),
        F'.card = G.card ∧ IsUniformTIntersecting n k t F' ∧
        IsLeftCompressed F' ∧ IsPrefixUpward n k m F' by
    exact this (familyWeight F) F (le_refl _) hF hup
  intro W
  induction W with
  | zero =>
      intro G hW hG hGup
      by_cases hlc : IsLeftCompressed G
      · exact ⟨G, rfl, hG, hlc, hGup⟩
      · exfalso
        dsimp only [IsLeftCompressed] at hlc
        push Not at hlc
        obtain ⟨A₀, hA₀, i, j, hij, hj, hi, hnot⟩ := hlc
        have hlt := familyWeight_shiftFamily_lt hij hA₀ hj hi hnot
        omega
  | succ W ih =>
      intro G hW hG hGup
      by_cases hlc : IsLeftCompressed G
      · exact ⟨G, rfl, hG, hlc, hGup⟩
      · dsimp only [IsLeftCompressed] at hlc
        push Not at hlc
        obtain ⟨A₀, hA₀, i, j, hij, hj, hi, hnot⟩ := hlc
        have hne : i ≠ j := fun h => by rw [h] at hij; omega
        have hlt := familyWeight_shiftFamily_lt hij hA₀ hj hi hnot
        have hG' := shiftFamily_isUniformTIntersecting hne hG
        have hup' := shiftFamily_preserves_isPrefixUpward hij hG.1 hGup
        obtain ⟨F', hcard, hF', hlc', hupF'⟩ := ih (shiftFamily i j G) (by omega) hG' hup'
        exact ⟨F', hcard.trans (card_shiftFamily hne G), hF', hlc', hupF'⟩

/-- **Erdős–Ko–Rado Theorem (`t = 1`, `1 ≤ k`, `2 * k ≤ n`, `erdos_ko_rado_uniform_t1`):**
Every `1`-intersecting `k`-uniform family `F` on `Fin n` with `1 ≤ k` and `2 * k ≤ n` satisfies
`F.card ≤ Nat.choose (n - 1) (k - 1)`. -/
theorem erdos_ko_rado_uniform_t1 :
    ∀ {n k : Nat}, 1 ≤ k → 2 * k ≤ n →
      ∀ F : Finset (Finset (Fin n)), IsUniformTIntersecting n k 1 F →
        F.card ≤ Nat.choose (n - 1) (k - 1) := by
  intro n
  induction n with
  | zero =>
      intro k hk h2k _ _
      omega
  | succ n ih =>
      intro k hk h2k F hF
      by_cases hk1 : k = 1
      · -- `k = 1`: any two members intersect in `≥ 1`, hence are equal, so `F.card ≤ 1`.
        subst hk1
        simp only [Nat.sub_self, Nat.choose_zero_right]
        refine Finset.card_le_one.mpr fun A hA B hB => ?_
        have hAc : A.card = 1 := hF.1 A hA
        have hBc : B.card = 1 := hF.1 B hB
        have hinter : 1 ≤ (A ∩ B).card := hF.2 A hA B hB
        have h1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact h1.symm.trans h2
      · have hk2 : 2 ≤ k := by omega
        by_cases hbase : 2 * k = n + 1
        · -- Complement pairing at `n + 1 = 2 * k`: `F` and `F.image (·ᶜ)` are disjoint in `powersetCard k univ`.
          classical
          let Fc : Finset (Finset (Fin (n + 1))) := F.image fun A => Aᶜ
          have hdisj : Disjoint F Fc := by
            rw [Finset.disjoint_left]
            intro A hA hAc
            obtain ⟨B, hB, hEq⟩ := Finset.mem_image.mp hAc
            have hinter : 1 ≤ (A ∩ B).card := hF.2 A hA B hB
            have hBA : B = Aᶜ := by rw [← compl_compl B, hEq]
            have hempty : A ∩ Aᶜ = ∅ := by ext x; simp
            rw [hBA, hempty, Finset.card_empty] at hinter
            omega
          have hFc_card : Fc.card = F.card :=
            Finset.card_image_of_injective F fun A B h => compl_inj_iff.mp h
          have hunion_sub : F ∪ Fc ⊆ (Finset.univ : Finset (Fin (n + 1))).powersetCard k := by
            intro A hA
            rcases Finset.mem_union.mp hA with h1 | h2
            · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF.1 A h1⟩
            · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h2
              refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
              rw [Finset.card_compl, Fintype.card_fin, hF.1 B hB]
              omega
          have h2card : 2 * F.card ≤ Nat.choose (n + 1) k := by
            have hle := Finset.card_le_card hunion_sub
            rw [Finset.card_union_of_disjoint hdisj, hFc_card, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin] at hle
            linarith
          -- Use `C(2k, k) = C(2k - 1, k - 1) + C(2k - 1, k) = 2 * C(2k - 1, k - 1)`.
          have hchoose_double : Nat.choose (n + 1) k = 2 * Nat.choose n (k - 1) := by
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            rw [Nat.choose_succ_succ n k', Nat.succ_sub_one]
            have hsymm : Nat.choose n (k' + 1) = Nat.choose n k' := by
              have hsub : k' = n - (k' + 1) := by omega
              conv_rhs => rw [hsub]
              exact (Nat.choose_symm (by omega : k' + 1 ≤ n)).symm
            rw [hsymm]; ring
          rw [hchoose_double] at h2card
          simp only [Nat.add_sub_cancel]
          omega
        · -- Inductive step `2 * k ≤ n`: left-compress `F`, then split on `Fin.last n`.
          have h2kn : 2 * k ≤ n := by omega
          obtain ⟨F', hcardF', hF', hlc, _⟩ :=
            exists_leftCompressed_preserving F hF (isPrefixUpward_self hF.1)
          rw [← hcardF']
          classical
          let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
          let emb : Fin n ↪ Fin (n + 1) :=
            ⟨fun x => ⟨x.val, lt_trans x.isLt (Nat.lt_succ_self n)⟩,
             fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          let pull (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
            Finset.univ.filter fun x : Fin n => emb x ∈ A
          have hmap_pull_no_last : ∀ A : Finset (Fin (n + 1)), last ∉ A →
              (pull A).map emb = A := by
            intro A hno
            ext y
            simp only [pull, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hxA, rfl⟩; exact hxA
            · intro hyA
              have hne : y.val ≠ n := fun h => hno (by
                have : y = last := Fin.ext h
                rwa [← this])
              exact ⟨⟨y.val, by omega⟩, hyA, Fin.ext rfl⟩
          have hmap_pull_with_last : ∀ A : Finset (Fin (n + 1)), last ∈ A →
              insert last ((pull A).map emb) = A := by
            intro A hyes
            ext y
            simp only [pull, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨x, hxA, rfl⟩)
              · exact hyes
              · exact hxA
            · intro hyA
              by_cases hyn : y.val = n
              · exact Or.inl (Fin.ext hyn)
              · exact Or.inr ⟨⟨y.val, by omega⟩, hyA, Fin.ext rfl⟩
          let F₀_raw := F'.filter fun A => last ∉ A
          let F₁_raw := F'.filter fun A => last ∈ A
          have hsplit : F'.card = F₀_raw.card + F₁_raw.card := by
            have hunion : F' = F₀_raw ∪ F₁_raw := by
              ext A; by_cases h : last ∈ A <;> simp [F₀_raw, F₁_raw, h]
            have hdisj : Disjoint F₀_raw F₁_raw := by
              rw [Finset.disjoint_left]
              intro A h0 h1
              exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
            rw [hunion, Finset.card_union_of_disjoint hdisj]
          let F₀ : Finset (Finset (Fin n)) := F₀_raw.image pull
          let F₁ : Finset (Finset (Fin n)) := F₁_raw.image pull
          have hF₀_card : F₀_raw.card = F₀.card := by
            symm
            refine Finset.card_image_of_injOn fun A hA B hB hEq => ?_
            have h1 := hmap_pull_no_last A (Finset.mem_filter.mp hA).2
            have h2 := hmap_pull_no_last B (Finset.mem_filter.mp hB).2
            rw [← h1, ← h2, hEq]
          have hF₁_card : F₁_raw.card = F₁.card := by
            symm
            refine Finset.card_image_of_injOn fun A hA B hB hEq => ?_
            have h1 := hmap_pull_with_last A (Finset.mem_filter.mp hA).2
            have h2 := hmap_pull_with_last B (Finset.mem_filter.mp hB).2
            rw [← h1, ← h2, hEq]
          have hF₀_int : IsUniformTIntersecting n k 1 F₀ := by
            refine ⟨?_, ?_⟩
            · intro X hX
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              have hmap := hmap_pull_no_last A (Finset.mem_filter.mp hA).2
              have hc : ((pull A).map emb).card = k := by
                rw [hmap]; exact hF'.1 A (Finset.mem_filter.mp hA).1
              rwa [Finset.card_map] at hc
            · intro X hX Y hY
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
              have h1 := hmap_pull_no_last A (Finset.mem_filter.mp hA).2
              have h2 := hmap_pull_no_last B (Finset.mem_filter.mp hB).2
              have hinter : ((pull A ∩ pull B).map emb) = A ∩ B := by
                rw [Finset.map_inter, h1, h2]
              have hge := hF'.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
              rwa [← hinter, Finset.card_map] at hge
          have hF₁_int : IsUniformTIntersecting n (k - 1) 1 F₁ := by
            have hlast_not_map : ∀ X : Finset (Fin n), last ∉ X.map emb := by
              intro X hm
              obtain ⟨x, _, hEq⟩ := Finset.mem_map.mp hm
              have : x.val = n := congrArg Fin.val hEq
              exact absurd this (Nat.ne_of_lt x.isLt)
            refine ⟨?_, ?_⟩
            · intro X hX
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              have hmap := hmap_pull_with_last A (Finset.mem_filter.mp hA).2
              have hc : (insert last ((pull A).map emb)).card = k := by
                rw [hmap]; exact hF'.1 A (Finset.mem_filter.mp hA).1
              rw [Finset.card_insert_of_notMem (hlast_not_map _), Finset.card_map] at hc
              omega
            · intro X hX Y hY
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
              have hAF' := (Finset.mem_filter.mp hA).1
              have hBF' := (Finset.mem_filter.mp hB).1
              have hlA := (Finset.mem_filter.mp hA).2
              have hlB := (Finset.mem_filter.mp hB).2
              have hmapA := hmap_pull_with_last A hlA
              have hmapB := hmap_pull_with_last B hlB
              have hcX : (pull A).card = k - 1 := by
                have hc : (insert last ((pull A).map emb)).card = k := by
                  rw [hmapA]; exact hF'.1 A hAF'
                rw [Finset.card_insert_of_notMem (hlast_not_map _), Finset.card_map] at hc
                omega
              have hcY : (pull B).card = k - 1 := by
                have hc : (insert last ((pull B).map emb)).card = k := by
                  rw [hmapB]; exact hF'.1 B hBF'
                rw [Finset.card_insert_of_notMem (hlast_not_map _), Finset.card_map] at hc
                omega
              by_contra hdisj0
              have hempty : pull A ∩ pull B = ∅ :=
                Finset.card_eq_zero.mp (by omega)
              -- Since `|(pull A ∪ pull B)| ≤ 2k - 2 < n`, choose `u ∈ Fin n \ (pull A ∪ pull B)`.
              have hunion_lt : (pull A ∪ pull B).card < (Finset.univ : Finset (Fin n)).card := by
                rw [Finset.card_univ, Fintype.card_fin]
                have hle := Finset.card_union_le (pull A) (pull B)
                omega
              obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
              have huA : emb u ∉ A := by
                intro hm
                have : u ∈ pull A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hm⟩
                exact hu_not (Finset.mem_union_left _ this)
              have huB : emb u ∉ B := by
                intro hm
                have : u ∈ pull B := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hm⟩
                exact hu_not (Finset.mem_union_right _ this)
              have hlt_last : (emb u).val < last.val := u.isLt
              -- By left-compression, `A_sh := insert (emb u) (A.erase last) ∈ F'`.
              have hAsh_mem : insert (emb u) (A.erase last) ∈ F' :=
                hlc A hAF' (emb u) last hlt_last hlA huA
              have hAsh_eq : A.erase last = (pull A).map emb := by
                conv_lhs => rw [← hmapA]
                exact Finset.erase_insert (hlast_not_map _)
              -- Intersect `insert (emb u) ((pull A).map emb)` with `B = insert last ((pull B).map emb)`:
              have hinter_empty : insert (emb u) (A.erase last) ∩ B = ∅ := by
                rw [hAsh_eq, ← hmapB]
                ext z
                simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false,
                  not_and]
                rintro (h1 | hzA) (h2 | hzB)
                · rw [h1] at h2
                  exact absurd (congrArg Fin.val h2) (Nat.ne_of_lt u.isLt)
                · rw [h1] at hzB
                  exact huB (by rw [← hmapB]; exact Finset.mem_insert_of_mem hzB)
                · rw [h2] at hzA
                  exact hlast_not_map _ hzA
                · have : z ∈ (pull A).map emb ∩ (pull B).map emb :=
                    Finset.mem_inter.mpr ⟨hzA, hzB⟩
                  rw [← Finset.map_inter, hempty, Finset.map_empty] at this
                  exact Finset.notMem_empty z this
              have hge1 := hF'.2 _ hAsh_mem B hBF'
              rw [hinter_empty, Finset.card_empty] at hge1
              omega
          have hb0 : F₀.card ≤ Nat.choose (n - 1) (k - 1) := ih hk h2kn F₀ hF₀_int
          have hk1_pos : 1 ≤ k - 1 := by omega
          have h2k1 : 2 * (k - 1) ≤ n := by omega
          have hb1 : F₁.card ≤ Nat.choose (n - 1) ((k - 1) - 1) :=
            ih hk1_pos h2k1 F₁ hF₁_int
          rw [show (k - 1) - 1 = k - 2 by omega] at hb1
          rw [hsplit, hF₀_card, hF₁_card, Nat.add_sub_cancel]
          have hpascal : Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) (k - 2) =
              Nat.choose n (k - 1) := by
            have hn1 : n = (n - 1) + 1 := by omega
            have hk1' : k - 1 = (k - 2) + 1 := by omega
            conv_rhs => rw [hn1, hk1', Nat.choose_succ_succ]
            have hsucc_eq : (k - 2).succ = k - 1 := by omega
            rw [hsucc_eq, Nat.add_comm]
          omega

/-- **Exact Boundary `n = 2 * k - t + 1` (`ak97_boundary_two_k_sub_t_add_one`):**
For `1 ≤ t ≤ k` and `n = 2 * k - t + 1`, set complementation bijects `t`-intersecting `k`-uniform
families with `1`-intersecting `(k - t + 1)`-uniform families, yielding
`F.card ≤ Nat.choose (2 * k - t) k = akSize n k t (k - t)`. -/
theorem ak97_boundary_two_k_sub_t_add_one {n k t : Nat} (ht : 1 ≤ t) (htk : t ≤ k)
    (hn : n = 2 * k - t + 1) (F : Finset (Finset (Fin n)))
    (hF : IsUniformTIntersecting n k t F) :
    F.card ≤ Nat.choose (2 * k - t) k ∧
    akSize n k t (k - t) = Nat.choose (2 * k - t) k := by
  classical
  let Fc : Finset (Finset (Fin n)) := F.image fun A => Aᶜ
  have hcard : Fc.card = F.card :=
    Finset.card_image_of_injective F fun A B h => compl_inj_iff.mp h
  have hFc : IsUniformTIntersecting n (k - t + 1) 1 Fc := by
    refine ⟨?_, ?_⟩
    · intro X hX
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
      rw [Finset.card_compl, Fintype.card_fin, hF.1 A hA]
      omega
    · intro X hX Y hY
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
      have hinter : t ≤ (A ∩ B).card := hF.2 A hA B hB
      have hAc : A.card = k := hF.1 A hA
      have hBc : B.card = k := hF.1 B hB
      have hcomp : (Aᶜ ∩ Bᶜ) = (A ∪ B)ᶜ := (Finset.compl_union A B).symm
      rw [hcomp, Finset.card_compl, Fintype.card_fin]
      have hadd := Finset.card_union_add_card_inter A B
      omega
  have hekr : Fc.card ≤ Nat.choose (n - 1) ((k - t + 1) - 1) :=
    erdos_ko_rado_uniform_t1 (by omega) (by omega) Fc hFc
  rw [hcard, show n - 1 = 2 * k - t by omega, show (k - t + 1) - 1 = k - t by omega] at hekr
  have hsymm : Nat.choose (2 * k - t) (k - t) = Nat.choose (2 * k - t) k := by
    have hsub : k - t = (2 * k - t) - k := by omega
    rw [hsub]
    exact Nat.choose_symm (by omega : k ≤ 2 * k - t)
  rw [hsymm] at hekr
  refine ⟨hekr, ?_⟩
  -- Compute `akSize (2k - t + 1) k t (k - t)`: here `t + r = k` and `i ≤ k` leaves only `i = k`!
  dsimp only [akSize]
  have hfilt : ((Finset.Icc (t + (k - t)) (t + 2 * (k - t))).filter fun i => i ≤ k) = {k} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right, Nat.mul_one]
  congr 1; omega

/-! ## Section 3: Minimal Prefix Generators, Pushing-Pulling & Star-Averaging (`t ≥ 2`) -/

/-- The `k`-uniform upset `{A ∈ C(Fin n, k) : E ⊆ A}` generated by `E ⊆ Fin n`. -/
def kUpset (n k : Nat) (E : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A => E ⊆ A

/-- Helper: inside any `S : Finset α`, given `X ⊆ S` and `b ≤ S.card`, there exists `Y ⊆ S` of
cardinality `b` minimizing `(X ∩ Y).card` at `X.card + b - S.card`. -/
theorem exists_subset_card_min_inter {α : Type*} [DecidableEq α]
    (S X : Finset α) (hXS : X ⊆ S) {b : Nat} (hb : b ≤ S.card) :
    ∃ Y : Finset α, Y ⊆ S ∧ Y.card = b ∧ (X ∩ Y).card = X.card + b - S.card := by
  have hdiff_card : (S \ X).card = S.card - X.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXS]
  have hXle : X.card ≤ S.card := Finset.card_le_card hXS
  by_cases hle : b ≤ S.card - X.card
  · obtain ⟨Y, hYsub, hYc⟩ := Finset.exists_subset_card_eq (hdiff_card ▸ hle)
    refine ⟨Y, Finset.Subset.trans hYsub Finset.sdiff_subset, hYc, ?_⟩
    have hempty : X ∩ Y = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxX hxY
      exact (Finset.mem_sdiff.mp (hYsub hxY)).2 hxX
    rw [hempty, Finset.card_empty]
    omega
  · have hrem : b - (S.card - X.card) ≤ X.card := by omega
    obtain ⟨Z, hZX, hZc⟩ := Finset.exists_subset_card_eq hrem
    let Y := (S \ X) ∪ Z
    have hdisj : Disjoint (S \ X) Z :=
      Finset.disjoint_left.mpr fun x hx hz => (Finset.mem_sdiff.mp hx).2 (hZX hz)
    have hYS : Y ⊆ S := Finset.union_subset Finset.sdiff_subset (Finset.Subset.trans hZX hXS)
    have hYc : Y.card = b := by
      dsimp only [Y]
      rw [Finset.card_union_of_disjoint hdisj, hdiff_card, hZc]
      omega
    have hinter : X ∩ Y = Z := by
      ext x
      simp only [Y, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxX, ⟨_, hnot⟩ | hxZ⟩
        · exact absurd hxX hnot
        · exact hxZ
      · intro hxZ; exact ⟨hZX hxZ, Or.inr hxZ⟩
    refine ⟨Y, hYS, hYc, ?_⟩
    rw [hinter, hZc]
    omega

/-- Cross-`t`-intersection characterization for `kUpset`: when `k ≤ n`, `2 * k < n + t`,
`E₁.card ≤ k`, and `E₂.card ≤ k`, every `A ∈ kUpset n k E₁` and `B ∈ kUpset n k E₂` satisfy
`t ≤ (A ∩ B).card` **if and only if** `t ≤ (E₁ ∩ E₂).card`. -/
theorem kUpset_cross_t_intersect_iff {n k t : Nat} (hkn : k ≤ n) (hn : 2 * k < n + t)
    {E₁ E₂ : Finset (Fin n)} (hE₁ : E₁.card ≤ k) (hE₂ : E₂.card ≤ k) :
    (∀ A ∈ kUpset n k E₁, ∀ B ∈ kUpset n k E₂, t ≤ (A ∩ B).card) ↔ t ≤ (E₁ ∩ E₂).card := by
  constructor
  · intro hcross
    -- Extend `E₁` outside `E₂` as much as possible, then extend `E₂` outside `A` as much as possible.
    let U₁ := (Finset.univ : Finset (Fin n)) \ E₁
    have hU₁ : U₁.card = n - E₁.card := by
      dsimp only [U₁]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hX₁ : E₂ \ E₁ ⊆ U₁ := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    obtain ⟨Y₁, hY₁U, hY₁c, hY₁i⟩ :=
      exists_subset_card_min_inter U₁ (E₂ \ E₁) hX₁ (by rw [hU₁]; omega : k - E₁.card ≤ U₁.card)
    let A := E₁ ∪ Y₁
    have hdisj₁ : Disjoint E₁ Y₁ :=
      Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp (hY₁U hy)).2 hx
    have hAc : A.card = k := by
      rw [Finset.card_union_of_disjoint hdisj₁, hY₁c]; omega
    have hA_mem : A ∈ kUpset n k E₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAc⟩,
        Finset.subset_union_left⟩
    -- Notice `(A ∩ E₂).card = (E₁ ∩ E₂).card + ((E₂ \ E₁) ∩ Y₁).card`:
    have hAE₂ : (A ∩ E₂).card = (E₁ ∩ E₂).card + ((E₂ \ E₁) ∩ Y₁).card := by
      have heq : A ∩ E₂ = (E₁ ∩ E₂) ∪ ((E₂ \ E₁) ∩ Y₁) := by
        ext x; simp only [A, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hd : Disjoint (E₁ ∩ E₂) ((E₂ \ E₁) ∩ Y₁) :=
        Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      rw [heq, Finset.card_union_of_disjoint hd]
    -- Now extend `E₂` inside `U₂ := univ \ E₂` avoiding `A \ E₂` as much as possible:
    let U₂ := (Finset.univ : Finset (Fin n)) \ E₂
    have hU₂ : U₂.card = n - E₂.card := by
      dsimp only [U₂]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hX₂ : A \ E₂ ⊆ U₂ := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    obtain ⟨Y₂, hY₂U, hY₂c, hY₂i⟩ :=
      exists_subset_card_min_inter U₂ (A \ E₂) hX₂ (by rw [hU₂]; omega : k - E₂.card ≤ U₂.card)
    let B := E₂ ∪ Y₂
    have hdisj₂ : Disjoint E₂ Y₂ :=
      Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp (hY₂U hy)).2 hx
    have hBc : B.card = k := by
      rw [Finset.card_union_of_disjoint hdisj₂, hY₂c]; omega
    have hB_mem : B ∈ kUpset n k E₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBc⟩,
        Finset.subset_union_left⟩
    have hAB : (A ∩ B).card = (A ∩ E₂).card + ((A \ E₂) ∩ Y₂).card := by
      have heq : A ∩ B = (A ∩ E₂) ∪ ((A \ E₂) ∩ Y₂) := by
        ext x; simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hd : Disjoint (A ∩ E₂) ((A \ E₂) ∩ Y₂) :=
        Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).2
      rw [heq, Finset.card_union_of_disjoint hd]
    have hge := hcross A hA_mem B hB_mem
    have hE₂diff : (E₂ \ E₁).card = E₂.card - (E₁ ∩ E₂).card := by
      have := Finset.card_sdiff_add_card_inter E₂ E₁
      rw [Finset.inter_comm] at this; omega
    have hAdiff : (A \ E₂).card = k - (A ∩ E₂).card := by
      have := Finset.card_sdiff_add_card_inter A E₂
      omega
    rw [hAB, hY₂i, hU₂, hAdiff, hAE₂, hY₁i, hU₁, hE₂diff] at hge
    have hinter_le₁ : (E₁ ∩ E₂).card ≤ E₁.card := Finset.card_le_card Finset.inter_subset_left
    have hinter_le₂ : (E₁ ∩ E₂).card ≤ E₂.card := Finset.card_le_card Finset.inter_subset_right
    omega
  · intro hge A hA B hB
    have hEA : E₁ ⊆ A := (Finset.mem_filter.mp hA).2
    have hEB : E₂ ⊆ B := (Finset.mem_filter.mp hB).2
    exact le_trans hge (Finset.card_le_card (Finset.inter_subset_inter hEA hEB))

/-- Binomial ratio identity `(a + 1) * C(N, a + 1) = (N - a) * C(N, a)` for ALL `N, a : Nat`. -/
theorem succ_mul_choose_eq_sub_mul_choose :
    ∀ N a : Nat, (a + 1) * Nat.choose N (a + 1) = (N - a) * Nat.choose N a
  | 0, _ => by simp
  | N + 1, 0 => by simp
  | N + 1, d + 1 => by
      have ih1 := succ_mul_choose_eq_sub_mul_choose N (d + 1)
      have ih0 := succ_mul_choose_eq_sub_mul_choose N d
      rw [Nat.choose_succ_succ N (d + 1), Nat.mul_add, ih1]
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ N d, Nat.mul_add]
      have hsucc : N.choose d.succ = N.choose (d + 1) := rfl
      rw [hsucc, ← ih0]
      by_cases hle : d + 1 ≤ N
      · rw [← Nat.add_mul, ← Nat.add_mul]
        congr 1; omega
      · rw [Nat.choose_eq_zero_of_lt (by omega : N < d + 1)]
        simp

/-- **Core Generating-Set Bound for Left-Compressed Optimal Families (`ak97_prefix_bound_of_min_support`):**
Suppose `2 ≤ t`, `t ≤ k`, `2 * k + 2 ≤ n + t`, and `F` is a maximum-cardinality `t`-intersecting
`k`-uniform family on `Fin n` that is left-compressed with support `l` (`IsPrefixUpward n k l F`
and `∀ l' < l, ¬ (∃ F', F'.card = F.card ∧ IsUniformTIntersecting n k t F'`
`∧ IsLeftCompressed F' ∧ IsPrefixUpward n k l' F')`,
or simply `l` minimal for `F` itself when testing weak bound, and minimal over all optimal
left-compressed families when testing strict bound).

To reuse the **exact same theorem** for BOTH `F` (strict bound via minimal optimal `l`) and `Fᶜ`
(weak bound via minimal `l'` of the fixed family `Fᶜ`), we separate the conclusion cleanly:
1. For ANY left-compressed maximum-cardinality `t`-intersecting `k`-uniform family `F`, letting `l`
   be the smallest `m ≤ n` with `IsPrefixUpward n k m F`: there exists `r ≤ k - t` such that
   `l = t + 2 * r ≤ n - 2`, `(∃ E₀ ⊆ prefixFinset n l, E₀.card = t + r ∧ kUpset n k E₀ ⊆ F)`, and:
   - **Weak Star-Averaging Bound:** `r * n ≤ (k - t + 1) * (2 * r + t - 1)` (always!).
   - **Tie-Breaking Reduction:** if `1 ≤ r` and `r * n = (k - t + 1) * (2 * r + t - 1)`, then there
     exists a left-compressed maximum-cardinality `t`-intersecting `k`-uniform family `F''` with
     `F''.card = F.card` and `IsPrefixUpward n k (l - 1) F''`. -/
theorem ak97_generating_set_structure {n k t : Nat} (ht2 : 2 ≤ t) (htk : t ≤ k)
    (hn : 2 * k + 2 ≤ n + t) (F : Finset (Finset (Fin n)))
    (hF : IsUniformTIntersecting n k t F) (hlc : IsLeftCompressed F)
    (hmax : ∀ F' : Finset (Finset (Fin n)), IsUniformTIntersecting n k t F' → F'.card ≤ F.card)
    {l : Nat} (hl_le : l ≤ n) (hup_l : IsPrefixUpward n k l F)
    (hl_min_self : ∀ m < l, ¬ IsPrefixUpward n k m F) :
    ∃ r : Nat,
      r ≤ k - t ∧
      l = t + 2 * r ∧
      l + 2 ≤ n ∧
      (∃ E₀ : Finset (Fin n), E₀ ⊆ prefixFinset n l ∧ E₀.card = t + r ∧ kUpset n k E₀ ⊆ F) ∧
      r * n ≤ (k - t + 1) * (2 * r + t - 1) ∧
      (1 ≤ r → r * n = (k - t + 1) * (2 * r + t - 1) →
        ∃ F'' : Finset (Finset (Fin n)),
          F''.card = F.card ∧ IsUniformTIntersecting n k t F'' ∧
          IsLeftCompressed F'' ∧ IsPrefixUpward n k (l - 1) F'') := by
  classical
  have hkn : k ≤ n := by omega
  have h2k_lt : 2 * k < n + t := by omega
  -- First show `F` is nonempty (since `akFamily n k t 0` is nonempty of size `C(n - t, k - t) ≥ 1`).
  have hF_nonempty : F.Nonempty := by
    have hak0_int := akFamily_isUniformTIntersecting n k t 0
    have hak0_card := card_akFamily_eq_akSize (n := n) (k := k) (t := t) (r := 0) (by omega)
    have hpos : 0 < (akFamily n k t 0).card := by
      rw [hak0_card]
      dsimp only [akSize]
      have hmem : t ∈ (Finset.Icc (t + 0) (t + 2 * 0)).filter (fun i => i ≤ k) := by
        simp [htk]
      have hsingle := Finset.single_le_sum
        (f := fun i => Nat.choose (t + 2 * 0) i * Nat.choose (n - (t + 2 * 0)) (k - i))
        (fun _ _ => Nat.zero_le _) hmem
      have hcpos : 0 < Nat.choose (t + 2 * 0) t * Nat.choose (n - (t + 2 * 0)) (k - t) :=
        Nat.mul_pos (by simp) (Nat.choose_pos (by omega))
      omega
    have hle := hmax _ hak0_int
    exact Finset.card_pos.mp (lt_of_lt_of_le hpos hle)
  -- Show `1 ≤ l` (if `l = 0`, `IsPrefixUpward n k 0 F` and `F.Nonempty` would force `F = powersetCard k univ`,
  -- contradicting `2 * k < n + t`!).
  have hl_pos : 1 ≤ l := by
    by_contra hl0
    have hl_eq0 : l = 0 := by omega
    subst hl_eq0
    have hP0 : prefixFinset n 0 = ∅ := by ext x; simp [prefixFinset]
    obtain ⟨A₀, hA₀⟩ := hF_nonempty
    have hall : ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard k, B ∈ F := by
      intro B hB
      refine hup_l A₀ hA₀ B (Finset.mem_powersetCard.mp hB).2 ?_
      simp [hP0]
    have hcross : ∀ A ∈ kUpset n k ∅, ∀ B ∈ kUpset n k ∅, t ≤ (A ∩ B).card :=
      fun A hA B hB => hF.2 A (hall A (Finset.mem_filter.mp hA).1)
        B (hall B (Finset.mem_filter.mp hB).1)
    have ht0 := (kUpset_cross_t_intersect_iff hkn h2k_lt (by simp) (by simp)).mp hcross
    simp at ht0; omega
  set P := prefixFinset n l
  set Pprev := prefixFinset n (l - 1)
  let lastP : Fin n := ⟨l - 1, by omega⟩
  have hlastP_mem : lastP ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [lastP]; omega⟩
  have hPprev_eq : Pprev = P.erase lastP := by
    ext x
    simp only [P, Pprev, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · intro hlt
      exact ⟨fun h => by rw [h] at hlt; dsimp [lastP] at hlt; omega, by omega⟩
    · rintro ⟨hne, hlt⟩
      have hne_val : x.val ≠ l - 1 := fun h => hne (Fin.ext h)
      omega
  -- Define candidate generators `Cand := {E ⊆ P : E.card ≤ k ∧ kUpset n k E ⊆ F}` and
  -- inclusion-minimal generators `G := {E ∈ Cand : ∀ H ∈ Cand, H ⊆ E → H = E}`.
  let Cand : Finset (Finset (Fin n)) :=
    P.powerset.filter fun E => E.card ≤ k ∧ kUpset n k E ⊆ F
  let G : Finset (Finset (Fin n)) :=
    Cand.filter fun E => ∀ H ∈ Cand, H ⊆ E → H = E
  -- Every `E ∈ Cand` contains some minimal `H ∈ G` (`H ⊆ E`).
  have hexists_min : ∀ E ∈ Cand, ∃ H ∈ G, H ⊆ E := by
    suffices ∀ c : Nat, ∀ E ∈ Cand, E.card ≤ c → ∃ H ∈ G, H ⊆ E by
      intro E hE; exact this E.card E hE (le_refl _)
    intro c
    induction c with
    | zero =>
        intro E hE hc0
        have hE0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hE0
        exact ⟨∅, Finset.mem_filter.mpr ⟨hE, fun H _ hsub => Finset.subset_empty.mp hsub⟩,
          Finset.Subset.refl _⟩
    | succ c ih =>
        intro E hE hEc
        by_cases hmin : ∀ H ∈ Cand, H ⊆ E → H = E
        · exact ⟨E, Finset.mem_filter.mpr ⟨hE, hmin⟩, Finset.Subset.refl E⟩
        · push Not at hmin
          obtain ⟨H₁, hH₁, hsub, hne⟩ := hmin
          have hlt : H₁.card < E.card := Finset.card_lt_card (lt_of_le_of_ne hsub hne)
          obtain ⟨H, hHG, hHH₁⟩ := ih H₁ hH₁ (by omega)
          exact ⟨H, hHG, Finset.Subset.trans hHH₁ hsub⟩
  -- Every `A ∈ F` satisfies `A ∩ P ∈ Cand` and hence contains some `H ∈ G`, so `F = G.biUnion (kUpset n k)`.
  have hAP_cand : ∀ A ∈ F, A ∩ P ∈ Cand := by
    intro A hA
    have hAc : A.card = k := hF.1 A hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hAc), ?_⟩
    intro B hB
    obtain ⟨hBk, hsub⟩ := Finset.mem_filter.mp hB
    have hsubP : A ∩ P ⊆ B ∩ P := Finset.subset_inter hsub Finset.inter_subset_right
    exact hup_l A hA B (Finset.mem_powersetCard.mp hBk).2 hsubP
  have hF_eq_biUnion : F = G.biUnion (kUpset n k) := by
    ext A
    simp only [Finset.mem_biUnion]
    constructor
    · intro hA
      obtain ⟨H, hHG, hsub⟩ := hexists_min (A ∩ P) (hAP_cand A hA)
      exact ⟨H, hHG, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hF.1 A hA⟩,
         Finset.Subset.trans hsub Finset.inter_subset_left⟩⟩
    · rintro ⟨H, hHG, hA⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hHG).1).2.2 hA
  -- Pairwise generator `t`-intersection: for all `E₁, E₂ ∈ G`, `t ≤ (E₁ ∩ E₂).card`.
  have hG_inter : ∀ E₁ ∈ G, ∀ E₂ ∈ G, t ≤ (E₁ ∩ E₂).card := by
    intro E₁ h1 E₂ h2
    have hC1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hC2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    refine (kUpset_cross_t_intersect_iff hkn h2k_lt hC1.1 hC2.1).mp ?_
    intro A hA B hB
    exact hF.2 A (hC1.2 hA) B (hC2.2 hB)
  -- Split `G` into `G₁` (`lastP ∈ E`) and `G₀` (`lastP ∉ E`).
  let G₁ := G.filter fun E => lastP ∈ E
  let G₀ := G.filter fun E => lastP ∉ E
  -- `G₁` is nonempty by minimality of `l` (`hl_min_self (l - 1)`).
  have hG₁_nonempty : G₁.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hup_prev : IsPrefixUpward n k (l - 1) F := by
      intro A hA B hBc hsub_prev
      rw [hF_eq_biUnion] at hA ⊢
      obtain ⟨E, hEG, hAE⟩ := Finset.mem_biUnion.mp hA
      have hlast_not : lastP ∉ E := by
        intro hlE
        have : E ∈ G₁ := Finset.mem_filter.mpr ⟨hEG, hlE⟩
        rw [hempty] at this; exact Finset.notMem_empty E this
      have hEP : E ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hEG).1).1
      have hEPprev : E ⊆ Pprev := by
        rw [hPprev_eq]
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hlast_not (h ▸ hx), hEP hx⟩
      have hEA : E ⊆ A := (Finset.mem_filter.mp hAE).2
      have hEB : E ⊆ B :=
        Finset.Subset.trans (Finset.subset_inter hEA hEPprev)
          (Finset.Subset.trans hsub_prev Finset.inter_subset_left)
      exact Finset.mem_biUnion.mpr ⟨E, hEG,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBc⟩, hEB⟩⟩
    exact hl_min_self (l - 1) (by omega) hup_prev
  -- Shifting helper on generators: if `E ∈ Cand`, `lastP ∈ E`, `x ∈ Pprev`, and `x ∉ E`,
  -- then `insert x (E.erase lastP) ∈ Cand` (by left-compression `x.val < l - 1 = lastP.val`).
  have hshift_cand : ∀ E ∈ Cand, lastP ∈ E → ∀ x ∈ Pprev, x ∉ E →
      insert x (E.erase lastP) ∈ Cand := by
    intro E hEC hlE x hxPprev hxE
    obtain ⟨hEP_pow, hEc, hEup⟩ := Finset.mem_filter.mp hEC
    have hEP : E ⊆ P := Finset.mem_powerset.mp hEP_pow
    have hxlt : x.val < lastP.val := by
      have := (Finset.mem_filter.mp hxPprev).2
      dsimp [lastP]; omega
    have hxP : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by dsimp [lastP] at hxlt; omega⟩
    let E' := insert x (E.erase lastP)
    have hE'P : E' ⊆ P := Finset.insert_subset hxP (Finset.Subset.trans (Finset.erase_subset _ _) hEP)
    have hnot_x : x ∉ E.erase lastP := fun hm => hxE (Finset.mem_of_mem_erase hm)
    have hE'c : E'.card = E.card := by
      dsimp only [E']
      rw [Finset.card_insert_of_notMem hnot_x, Finset.card_erase_of_mem hlE]
      have hpos : 1 ≤ E.card := Finset.card_pos.mpr ⟨lastP, hlE⟩
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE'P, hE'c ▸ hEc, ?_⟩
    intro B hB
    obtain ⟨hBk, hE'B⟩ := Finset.mem_filter.mp hB
    have hBc : B.card = k := (Finset.mem_powersetCard.mp hBk).2
    by_cases hlB : lastP ∈ B
    · refine hEup (Finset.mem_filter.mpr ⟨hBk, fun y hy => ?_⟩)
      by_cases hyl : y = lastP
      · subst hyl; exact hlB
      · exact hE'B (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyl, hy⟩))
    · have hxB : x ∈ B := hE'B (Finset.mem_insert_self x _)
      let A := insert lastP (B.erase x)
      have hnot_l : lastP ∉ B.erase x := fun hm => hlB (Finset.mem_of_mem_erase hm)
      have hAc : A.card = k := by
        dsimp only [A]
        rw [Finset.card_insert_of_notMem hnot_l, Finset.card_erase_of_mem hxB]
        have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, hxB⟩
        omega
      have hEA : E ⊆ A := by
        intro y hy
        by_cases hyl : y = lastP
        · subst hyl; exact Finset.mem_insert_self _ _
        · have hyx : y ≠ x := fun h => hxE (h ▸ hy)
          have hyB : y ∈ B := hE'B (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyl, hy⟩))
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hyB⟩)
      have hAF : A ∈ F := hEup (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAc⟩, hEA⟩)
      have hlA : lastP ∈ A := Finset.mem_insert_self _ _
      have hxA : x ∉ A := by
        simp only [A, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨Fin.ne_of_val_ne (Nat.ne_of_lt hxlt), fun h => absurd rfl h⟩
      have hsh : insert x (A.erase lastP) = B := by
        ext y
        by_cases hyx : y = x
        · subst y; simp [hxB]
        · by_cases hyl : y = lastP
          · subst y; simp [hyx, hlB]
          · simp [A, hyx, hyl]
      rw [← hsh]
      exact hlc A hAF x lastP hxlt hlA hxA
  -- **Claim A:** Every `E₁ ∈ G₁` has a partner `E₂ ∈ G₁` with `(E₁ ∩ E₂).card = t`.
  have hclaimA : ∀ E₁ ∈ G₁, ∃ E₂ ∈ G₁, (E₁ ∩ E₂).card = t := by
    intro E₁ hE₁
    by_contra hno
    push Not at hno
    have hE₁G : E₁ ∈ G := (Finset.mem_filter.mp hE₁).1
    have hlE₁ : lastP ∈ E₁ := (Finset.mem_filter.mp hE₁).2
    have hE₁C : E₁ ∈ Cand := (Finset.mem_filter.mp hE₁G).1
    have hE₁_gt_t : t + 1 ≤ E₁.card := by
      have hself_ge : t ≤ (E₁ ∩ E₁).card := hG_inter E₁ hE₁G E₁ hE₁G
      have hself_ne : (E₁ ∩ E₁).card ≠ t := hno E₁ hE₁
      rw [Finset.inter_self] at hself_ge hself_ne
      omega
    let E₁' := E₁.erase lastP
    have hE₁'c : E₁'.card ≤ k :=
      le_trans (Finset.card_le_card (Finset.erase_subset _ _)) (Finset.mem_filter.mp hE₁C).2.1
    -- Show `F ∪ kUpset n k E₁'` is still `k`-uniform and `t`-intersecting!
    have hinter_all : ∀ H ∈ G, t ≤ (E₁' ∩ H).card := by
      intro H hHG
      by_cases hlH : lastP ∈ H
      · have hHG₁ : H ∈ G₁ := Finset.mem_filter.mpr ⟨hHG, hlH⟩
        have hge : t ≤ (E₁ ∩ H).card := hG_inter E₁ hE₁G H hHG
        have hne : (E₁ ∩ H).card ≠ t := hno H hHG₁
        have heq : E₁' ∩ H = (E₁ ∩ H).erase lastP := by
          ext x; by_cases hxl : x = lastP <;> simp [E₁', hxl]
        have hmem : lastP ∈ E₁ ∩ H := Finset.mem_inter.mpr ⟨hlE₁, hlH⟩
        rw [heq, Finset.card_erase_of_mem hmem]
        omega
      · have heq : E₁' ∩ H = E₁ ∩ H := by
          ext x; by_cases hxl : x = lastP
          · subst hxl; simp [E₁', hlH]
          · simp [E₁', hxl]
        rw [heq]
        exact hG_inter E₁ hE₁G H hHG
    have hself' : t ≤ (E₁' ∩ E₁').card := by
      rw [Finset.inter_self, Finset.card_erase_of_mem hlE₁]
      omega
    have hfunion_int : IsUniformTIntersecting n k t (F ∪ kUpset n k E₁') := by
      refine ⟨?_, ?_⟩
      · intro A hA
        rcases Finset.mem_union.mp hA with h1 | h2
        · exact hF.1 A h1
        · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
      · intro A hA B hB
        rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
          rcases Finset.mem_union.mp hB with hB1 | hB2
        · exact hF.2 A hA1 B hB1
        · rw [hF_eq_biUnion] at hA1
          obtain ⟨H, hHG, hAH⟩ := Finset.mem_biUnion.mp hA1
          have hHc := (Finset.mem_filter.mp (Finset.mem_filter.mp hHG).1).2.1
          rw [Finset.inter_comm]
          exact (kUpset_cross_t_intersect_iff hkn h2k_lt hE₁'c hHc).mpr (hinter_all H hHG) B hB2 A hAH
        · rw [hF_eq_biUnion] at hB1
          obtain ⟨H, hHG, hBH⟩ := Finset.mem_biUnion.mp hB1
          have hHc := (Finset.mem_filter.mp (Finset.mem_filter.mp hHG).1).2.1
          exact (kUpset_cross_t_intersect_iff hkn h2k_lt hE₁'c hHc).mpr (hinter_all H hHG) A hA2 B hBH
        · exact (kUpset_cross_t_intersect_iff hkn h2k_lt hE₁'c hE₁'c).mpr hself' A hA2 B hB2
    have hle_max := hmax _ hfunion_int
    have hsub_F : F ⊆ F ∪ kUpset n k E₁' := Finset.subset_union_left
    have heq_union : F ∪ kUpset n k E₁' = F :=
      (Finset.eq_of_subset_of_card_le hsub_F hle_max).symm
    have hup_sub : kUpset n k E₁' ⊆ F := by
      rw [← heq_union]; exact Finset.subset_union_right
    have hE₁'P : E₁' ⊆ P :=
      Finset.Subset.trans (Finset.erase_subset _ _)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hE₁C).1)
    have hE₁'_cand : E₁' ∈ Cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE₁'P, hE₁'c, hup_sub⟩
    have hmin_eq := (Finset.mem_filter.mp hE₁G).2 E₁' hE₁'_cand (Finset.erase_subset _ _)
    have : lastP ∈ E₁' := hmin_eq.symm ▸ hlE₁
    exact (Finset.notMem_erase lastP E₁) this
  -- **Claim B:** Whenever `E₁, E₂ ∈ G₁` satisfy `(E₁ ∩ E₂).card = t`, we have `E₁ ∪ E₂ = P` and
  -- `E₁.card + E₂.card = l + t`.
  have hclaimB : ∀ E₁ ∈ G₁, ∀ E₂ ∈ G₁, (E₁ ∩ E₂).card = t →
      E₁ ∪ E₂ = P ∧ E₁.card + E₂.card = l + t := by
    intro E₁ hE₁ E₂ hE₂ hinter_t
    have hE₁G := (Finset.mem_filter.mp hE₁).1
    have hlE₁ := (Finset.mem_filter.mp hE₁).2
    have hE₂G := (Finset.mem_filter.mp hE₂).1
    have hlE₂ := (Finset.mem_filter.mp hE₂).2
    have hE₁C := (Finset.mem_filter.mp hE₁G).1
    have hE₂C := (Finset.mem_filter.mp hE₂G).1
    have hE₁P : E₁ ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hE₁C).1
    have hE₂P : E₂ ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hE₂C).1
    have hunion_eq : E₁ ∪ E₂ = P := by
      apply Finset.Subset.antisymm (Finset.union_subset hE₁P hE₂P)
      intro x hxP
      by_contra hx_not
      have hxl : x ≠ lastP := fun h => hx_not (Finset.mem_union_left _ (h ▸ hlE₁))
      have hxPprev : x ∈ Pprev := by
        rw [hPprev_eq]; exact Finset.mem_erase.mpr ⟨hxl, hxP⟩
      have hxE₁ : x ∉ E₁ := fun h => hx_not (Finset.mem_union_left _ h)
      have hxE₂ : x ∉ E₂ := fun h => hx_not (Finset.mem_union_right _ h)
      have hshC := hshift_cand E₁ hE₁C hlE₁ x hxPprev hxE₁
      obtain ⟨_, hsh_c, hsh_up⟩ := Finset.mem_filter.mp hshC
      have hE₂c := (Finset.mem_filter.mp hE₂C).2.1
      have hE₂up := (Finset.mem_filter.mp hE₂C).2.2
      have hcross : ∀ A ∈ kUpset n k (insert x (E₁.erase lastP)),
          ∀ B ∈ kUpset n k E₂, t ≤ (A ∩ B).card :=
        fun A hA B hB => hF.2 A (hsh_up hA) B (hE₂up hB)
      have hge := (kUpset_cross_t_intersect_iff hkn h2k_lt hsh_c hE₂c).mp hcross
      have hinter_sh : insert x (E₁.erase lastP) ∩ E₂ = (E₁ ∩ E₂).erase lastP := by
        ext y
        by_cases hyx : y = x
        · subst hyx; simp [hxE₂]
        · by_cases hyl : y = lastP
          · subst hyl; simp [hxl.symm]
          · simp [hyx, hyl]
      have hl12 : lastP ∈ E₁ ∩ E₂ := Finset.mem_inter.mpr ⟨hlE₁, hlE₂⟩
      rw [hinter_sh, Finset.card_erase_of_mem hl12, hinter_t] at hge
      omega
    refine ⟨hunion_eq, ?_⟩
    have hadd := Finset.card_union_add_card_inter E₁ E₂
    rw [hunion_eq, card_prefixFinset hl_le, hinter_t] at hadd
    exact hadd.symm
  -- From Claim A + Claim B, for every `E ∈ G₁`, `l + 2 ≤ n` and `k - E.card + 2 ≤ n - l`!
  obtain ⟨E_any, hE_any⟩ := hG₁_nonempty
  obtain ⟨E_part, hE_part, hE_part_t⟩ := hclaimA E_any hE_any
  have hl_plus_t := (hclaimB E_any hE_any E_part hE_part hE_part_t).2
  have hE_any_c : E_any.card ≤ k :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE_any).1).1).2.1
  have hE_part_c : E_part.card ≤ k :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE_part).1).1).2.1
  have hl_plus_2_le_n : l + 2 ≤ n := by omega
  have hroom : ∀ E ∈ G₁, k - E.card + 2 ≤ n - l := by
    intro E hE
    obtain ⟨E₂, hE₂, ht12⟩ := hclaimA E hE
    have hsum := (hclaimB E hE E₂ hE₂ ht12).2
    have hE₂c : E₂.card ≤ k :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE₂).1).1).2.1
    omega
  -- Define exact disjoint fibers `D(E)` and `D'(E)` for `E ∈ G₁`:
  let D (E : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A => A ∩ P = E
  let D' (E : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A => A ∩ P = E.erase lastP
  have hD_card : ∀ E ∈ G₁, (D E).card = Nat.choose (n - l) (k - E.card) := by
    intro E hE
    have hEP : E ⊆ P :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1).1
    have hEc : E.card ≤ k :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1).2.1
    have hbij : (D E).card = (Pᶜ.powersetCard (k - E.card)).card := by
      refine Finset.card_bij (fun A _ => A ∩ Pᶜ) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAk, hAP⟩ := Finset.mem_filter.mp hA
        have hAc : A.card = k := (Finset.mem_powersetCard.mp hAk).2
        have hpart : A = (A ∩ P) ∪ (A ∩ Pᶜ) := by ext x; by_cases hx : x ∈ P <;> simp [hx]
        have hd : Disjoint (A ∩ P) (A ∩ Pᶜ) :=
          Finset.disjoint_left.mpr fun x h1 h2 =>
            (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        have hc : (A ∩ Pᶜ).card = k - E.card := by
          have hsum : A.card = (A ∩ P).card + (A ∩ Pᶜ).card := by
            conv_lhs => rw [hpart]; exact Finset.card_union_of_disjoint hd
          rw [hAP] at hsum; omega
        exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc⟩
      · intro A₁ h1 A₂ h2 hEq
        have hAP1 := (Finset.mem_filter.mp h1).2
        have hAP2 := (Finset.mem_filter.mp h2).2
        ext x; by_cases hx : x ∈ P
        · have : x ∈ A₁ ∩ P ↔ x ∈ A₂ ∩ P := by rw [hAP1, hAP2]
          simpa [hx] using this
        · have : x ∈ A₁ ∩ Pᶜ ↔ x ∈ A₂ ∩ Pᶜ := by rw [hEq]
          simpa [hx] using this
      · intro Y hY
        obtain ⟨hYPc, hYc⟩ := Finset.mem_powersetCard.mp hY
        have hd : Disjoint E Y :=
          Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_compl.mp (hYPc hy)) (hEP hx)
        have hcard : (E ∪ Y).card = k := by
          rw [Finset.card_union_of_disjoint hd, hYc]; omega
        have hinterP : (E ∪ Y) ∩ P = E := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun hy => absurd h2 (Finset.mem_compl.mp (hYPc hy))),
            fun hx => ⟨Or.inl hx, hEP hx⟩⟩
        have hinterPc : (E ∪ Y) ∩ Pᶜ = Y := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hx => absurd (hEP hx) (Finset.mem_compl.mp h2)) id,
            fun hy => ⟨Or.inr hy, hYPc hy⟩⟩
        exact ⟨E ∪ Y, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hinterP⟩, hinterPc⟩
    rw [hbij, Finset.card_powersetCard, card_compl_prefixFinset hl_le]
  have hD'_card : ∀ E ∈ G₁, (D' E).card = Nat.choose (n - l) (k - E.card + 1) := by
    intro E hE
    have hEP : E ⊆ P :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1).1
    have hlE : lastP ∈ E := (Finset.mem_filter.mp hE).2
    have hEc : E.card ≤ k :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1).2.1
    have hEpos : 1 ≤ E.card := Finset.card_pos.mpr ⟨lastP, hlE⟩
    let E' := E.erase lastP
    have hE'P : E' ⊆ P := Finset.Subset.trans (Finset.erase_subset _ _) hEP
    have hE'c : E'.card = E.card - 1 := Finset.card_erase_of_mem hlE
    have hbij : (D' E).card = (Pᶜ.powersetCard (k - E.card + 1)).card := by
      refine Finset.card_bij (fun A _ => A ∩ Pᶜ) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAk, hAP⟩ := Finset.mem_filter.mp hA
        have hAc : A.card = k := (Finset.mem_powersetCard.mp hAk).2
        have hpart : A = (A ∩ P) ∪ (A ∩ Pᶜ) := by ext x; by_cases hx : x ∈ P <;> simp [hx]
        have hd : Disjoint (A ∩ P) (A ∩ Pᶜ) :=
          Finset.disjoint_left.mpr fun x h1 h2 =>
            (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        have hc : (A ∩ Pᶜ).card = k - E.card + 1 := by
          have hsum : A.card = (A ∩ P).card + (A ∩ Pᶜ).card := by
            conv_lhs => rw [hpart]; exact Finset.card_union_of_disjoint hd
          rw [hAP, hE'c] at hsum; omega
        exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc⟩
      · intro A₁ h1 A₂ h2 hEq
        have hAP1 := (Finset.mem_filter.mp h1).2
        have hAP2 := (Finset.mem_filter.mp h2).2
        ext x; by_cases hx : x ∈ P
        · have : x ∈ A₁ ∩ P ↔ x ∈ A₂ ∩ P := by rw [hAP1, hAP2]
          simpa [hx] using this
        · have : x ∈ A₁ ∩ Pᶜ ↔ x ∈ A₂ ∩ Pᶜ := by rw [hEq]
          simpa [hx] using this
      · intro Y hY
        obtain ⟨hYPc, hYc⟩ := Finset.mem_powersetCard.mp hY
        have hd : Disjoint E' Y :=
          Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_compl.mp (hYPc hy)) (hE'P hx)
        have hcard : (E' ∪ Y).card = k := by
          rw [Finset.card_union_of_disjoint hd, hE'c, hYc]; omega
        have hinterP : (E' ∪ Y) ∩ P = E' := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun hy => absurd h2 (Finset.mem_compl.mp (hYPc hy))),
            fun hx => ⟨Or.inl hx, hE'P hx⟩⟩
        have hinterPc : (E' ∪ Y) ∩ Pᶜ = Y := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hx => absurd (hE'P hx) (Finset.mem_compl.mp h2)) id,
            fun hy => ⟨Or.inr hy, hYPc hy⟩⟩
        exact ⟨E' ∪ Y, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hinterP⟩, hinterPc⟩
    rw [hbij, Finset.card_powersetCard, card_compl_prefixFinset hl_le]
  have hD_sub_F : ∀ E ∈ G₁, D E ⊆ F := by
    intro E hE A hA
    obtain ⟨hAk, hAP⟩ := Finset.mem_filter.mp hA
    have hEup := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1).2.2
    exact hEup (Finset.mem_filter.mpr ⟨hAk, hAP ▸ Finset.inter_subset_left⟩)
  have hD'_disj_F : ∀ E ∈ G₁, Disjoint (D' E) F := by
    intro E hE
    rw [Finset.disjoint_left]
    intro A hAD' hAF
    rw [hF_eq_biUnion] at hAF
    obtain ⟨H, hHG, hAH⟩ := Finset.mem_biUnion.mp hAF
    have hHP : H ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hHG).1).1
    have hHA : H ⊆ A := (Finset.mem_filter.mp hAH).2
    have hHAP : H ⊆ E.erase lastP := by
      rw [← (Finset.mem_filter.mp hAD').2]; exact Finset.subset_inter hHA hHP
    have hHE : H ⊆ E := Finset.Subset.trans hHAP (Finset.erase_subset _ _)
    have hEG := (Finset.mem_filter.mp hE).1
    have hEq : H = E := (Finset.mem_filter.mp hEG).2 H (Finset.mem_filter.mp hHG).1 hHE
    rw [hEq] at hHAP
    exact (Finset.notMem_erase lastP E) (hHAP (Finset.mem_filter.mp hE).2)
  have hD_pw_disj : ∀ E₁ ∈ G₁, ∀ E₂ ∈ G₁, E₁ ≠ E₂ → Disjoint (D E₁) (D E₂) := by
    intro E₁ _ E₂ _ hne
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hD'_pw_disj : ∀ E₁ ∈ G₁, ∀ E₂ ∈ G₁, E₁ ≠ E₂ → Disjoint (D' E₁) (D' E₂) := by
    intro E₁ h1 E₂ h2 hne
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    have hl1 := (Finset.mem_filter.mp h1).2
    have hl2 := (Finset.mem_filter.mp h2).2
    have hEq_er : E₁.erase lastP = E₂.erase lastP :=
      (Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2
    have hEq : E₁ = E₂ := by
      rw [← Finset.insert_erase hl1, ← Finset.insert_erase hl2, hEq_er]
    exact hne hEq
  -- Removal decomposition: for any `T ⊆ G₁`, `F \ T.biUnion D ⊆ (G₀ ∪ (G₁ \ T)).biUnion (kUpset n k)`.
  have hrem_sub : ∀ T ⊆ G₁,
      F \ T.biUnion D ⊆ (G₀ ∪ (G₁ \ T)).biUnion (kUpset n k) := by
    intro T hTG₁ A hA
    obtain ⟨hAF, hnotD⟩ := Finset.mem_sdiff.mp hA
    have hAk : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hF.1 A hAF⟩
    rw [hF_eq_biUnion] at hAF
    obtain ⟨E, hEG, hAE⟩ := Finset.mem_biUnion.mp hAF
    by_cases hlE : lastP ∈ E
    · have hEG₁ : E ∈ G₁ := Finset.mem_filter.mpr ⟨hEG, hlE⟩
      by_cases hET : E ∈ T
      · -- `E ⊆ A ∩ P` and `A ∩ P ≠ E`, so pick `x ∈ (A ∩ P) \ E` (`x ∈ Pprev`) and shift `E` to `G₀`!
        have hEP : E ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hEG).1).1
        have hEA : E ⊆ A := (Finset.mem_filter.mp hAE).2
        have hEAP : E ⊆ A ∩ P := Finset.subset_inter hEA hEP
        have hne_AP : A ∩ P ≠ E := fun hEq =>
          hnotD (Finset.mem_biUnion.mpr ⟨E, hET, Finset.mem_filter.mpr ⟨hAk, hEq⟩⟩)
        obtain ⟨x, hxAP, hxE⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hEAP hne_AP.symm)
        have hxl : x ≠ lastP := fun h => hxE (h ▸ hlE)
        have hxPprev : x ∈ Pprev := by
          rw [hPprev_eq]; exact Finset.mem_erase.mpr ⟨hxl, (Finset.mem_inter.mp hxAP).2⟩
        have hshC := hshift_cand E (Finset.mem_filter.mp hEG).1 hlE x hxPprev hxE
        obtain ⟨H₀, hH₀G, hH₀_sub⟩ := hexists_min _ hshC
        have hl_not_sh : lastP ∉ insert x (E.erase lastP) := by
          simp [hxl.symm]
        have hH₀_G₀ : H₀ ∈ G₀ :=
          Finset.mem_filter.mpr ⟨hH₀G, fun h => hl_not_sh (hH₀_sub h)⟩
        have hsh_sub_A : insert x (E.erase lastP) ⊆ A :=
          Finset.insert_subset (Finset.mem_inter.mp hxAP).1
            (Finset.Subset.trans (Finset.erase_subset _ _) hEA)
        exact Finset.mem_biUnion.mpr ⟨H₀, Finset.mem_union_left _ hH₀_G₀,
          Finset.mem_filter.mpr ⟨hAk, Finset.Subset.trans hH₀_sub hsh_sub_A⟩⟩
      · exact Finset.mem_biUnion.mpr
          ⟨E, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hEG₁, hET⟩), hAE⟩
    · exact Finset.mem_biUnion.mpr
        ⟨E, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hEG, hlE⟩), hAE⟩
  -- Swap validity & cardinality lemma: for any `S, T ⊆ G₁`, if
  -- `(∀ E₁ ∈ S, ∀ E₂ ∈ G₁ \ T, t + 1 ≤ (E₁ ∩ E₂).card)` and
  -- `(∀ E₁ ∈ S, ∀ E₂ ∈ S, t + 1 ≤ (E₁ ∩ E₂).card)`, then
  -- `F_swap := (F \ T.biUnion D) ∪ S.biUnion D'` is `t`-intersecting `k`-uniform of size
  -- `F.card - ∑_{E ∈ T} (D E).card + ∑_{E ∈ S} (D' E).card`.
  have hswap_valid : ∀ S T : Finset (Finset (Fin n)), S ⊆ G₁ → T ⊆ G₁ →
      (∀ E₁ ∈ S, ∀ E₂ ∈ G₁ \ T, t + 1 ≤ (E₁ ∩ E₂).card) →
      (∀ E₁ ∈ S, ∀ E₂ ∈ S, t + 1 ≤ (E₁ ∩ E₂).card) →
      let F_gen := (G₀ ∪ (G₁ \ T) ∪ S.image (fun E => E.erase lastP)).biUnion (kUpset n k)
      let F_swap := (F \ T.biUnion D) ∪ S.biUnion D'
      F_swap ⊆ F_gen ∧
      IsUniformTIntersecting n k t F_gen ∧
      IsUniformTIntersecting n k t F_swap ∧
      (T.biUnion D).card ≤ F.card ∧
      F_swap.card + (T.biUnion D).card = F.card + (S.biUnion D').card ∧
      (T.biUnion D).card = ∑ E ∈ T, Nat.choose (n - l) (k - E.card) ∧
      (S.biUnion D').card = ∑ E ∈ S, Nat.choose (n - l) (k - E.card + 1) := by
    intro S T hSG₁ hTG₁ hcond1 hcond2 F_gen F_swap
    let Gens := G₀ ∪ (G₁ \ T) ∪ S.image (fun E => E.erase lastP)
    have hsub_gen : F_swap ⊆ F_gen := by
      intro A hA
      rcases Finset.mem_union.mp hA with h1 | h2
      · obtain ⟨H, hH, hAH⟩ := Finset.mem_biUnion.mp (hrem_sub T hTG₁ h1)
        exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_union_left _ hH, hAH⟩
      · obtain ⟨E, hES, hAD'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨hAk, hAP⟩ := Finset.mem_filter.mp hAD'
        exact Finset.mem_biUnion.mpr ⟨E.erase lastP,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨E, hES, rfl⟩),
          Finset.mem_filter.mpr ⟨hAk, hAP ▸ Finset.inter_subset_left⟩⟩
    have hgen_card : ∀ H ∈ Gens, H.card ≤ k := by
      intro H hH
      rcases Finset.mem_union.mp hH with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2.1
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1).1).2.1
      · obtain ⟨E, hES, rfl⟩ := Finset.mem_image.mp h3
        exact le_trans (Finset.card_le_card (Finset.erase_subset _ _))
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hSG₁ hES)).1).1).2.1
    have hgen_inter : ∀ H₁ ∈ Gens, ∀ H₂ ∈ Gens, t ≤ (H₁ ∩ H₂).card := by
      intro H₁ h1 H₂ h2
      rcases Finset.mem_union.mp h1 with h1_ab | h1_c <;>
        rcases Finset.mem_union.mp h2 with h2_ab | h2_c
      · have h1G : H₁ ∈ G := by
          rcases Finset.mem_union.mp h1_ab with ha | hb
          · exact (Finset.mem_filter.mp ha).1
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
        have h2G : H₂ ∈ G := by
          rcases Finset.mem_union.mp h2_ab with ha | hb
          · exact (Finset.mem_filter.mp ha).1
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
        exact hG_inter H₁ h1G H₂ h2G
      · obtain ⟨E₂, hE₂S, rfl⟩ := Finset.mem_image.mp h2_c
        have hE₂G : E₂ ∈ G := (Finset.mem_filter.mp (hSG₁ hE₂S)).1
        have hlE₂ : lastP ∈ E₂ := (Finset.mem_filter.mp (hSG₁ hE₂S)).2
        rcases Finset.mem_union.mp h1_ab with h1_0 | h1_1
        · have hl1 : lastP ∉ H₁ := (Finset.mem_filter.mp h1_0).2
          have heq : H₁ ∩ E₂.erase lastP = H₁ ∩ E₂ := by
            ext x; by_cases hxl : x = lastP
            · subst hxl; simp [hl1]
            · simp [hxl]
          rw [heq]; exact hG_inter H₁ (Finset.mem_filter.mp h1_0).1 E₂ hE₂G
        · have hl1 : lastP ∈ H₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1_1).1).2
          have heq : H₁ ∩ E₂.erase lastP = (H₁ ∩ E₂).erase lastP := by
            ext x; by_cases hxl : x = lastP <;> simp [hxl]
          have hge1 := hcond1 E₂ hE₂S H₁ h1_1
          rw [Finset.inter_comm] at hge1
          rw [heq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hl1, hlE₂⟩)]
          omega
      · obtain ⟨E₁, hE₁S, rfl⟩ := Finset.mem_image.mp h1_c
        have hE₁G : E₁ ∈ G := (Finset.mem_filter.mp (hSG₁ hE₁S)).1
        have hlE₁ : lastP ∈ E₁ := (Finset.mem_filter.mp (hSG₁ hE₁S)).2
        rcases Finset.mem_union.mp h2_ab with h2_0 | h2_1
        · have hl2 : lastP ∉ H₂ := (Finset.mem_filter.mp h2_0).2
          have heq : E₁.erase lastP ∩ H₂ = E₁ ∩ H₂ := by
            ext x; by_cases hxl : x = lastP
            · subst hxl; simp [hl2]
            · simp [hxl]
          rw [heq]; exact hG_inter E₁ hE₁G H₂ (Finset.mem_filter.mp h2_0).1
        · have hl2 : lastP ∈ H₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2_1).1).2
          have heq : E₁.erase lastP ∩ H₂ = (E₁ ∩ H₂).erase lastP := by
            ext x; by_cases hxl : x = lastP <;> simp [hxl]
          have hge1 := hcond1 E₁ hE₁S H₂ h2_1
          rw [heq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hlE₁, hl2⟩)]
          omega
      · obtain ⟨E₁, hE₁S, rfl⟩ := Finset.mem_image.mp h1_c
        obtain ⟨E₂, hE₂S, rfl⟩ := Finset.mem_image.mp h2_c
        have hl1 : lastP ∈ E₁ := (Finset.mem_filter.mp (hSG₁ hE₁S)).2
        have hl2 : lastP ∈ E₂ := (Finset.mem_filter.mp (hSG₁ hE₂S)).2
        have heq : E₁.erase lastP ∩ E₂.erase lastP = (E₁ ∩ E₂).erase lastP := by
          ext x; by_cases hxl : x = lastP <;> simp [hxl]
        have hge2 := hcond2 E₁ hE₁S E₂ hE₂S
        rw [heq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hl1, hl2⟩)]
        omega
    have hF_gen_int : IsUniformTIntersecting n k t F_gen := by
      refine ⟨?_, ?_⟩
      · intro A hA
        obtain ⟨H, _, hAH⟩ := Finset.mem_biUnion.mp hA
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAH).1).2
      · intro A hA B hB
        obtain ⟨H₁, hH₁, hAH₁⟩ := Finset.mem_biUnion.mp hA
        obtain ⟨H₂, hH₂, hBH₂⟩ := Finset.mem_biUnion.mp hB
        exact (kUpset_cross_t_intersect_iff hkn h2k_lt (hgen_card H₁ hH₁) (hgen_card H₂ hH₂)).mpr
          (hgen_inter H₁ hH₁ H₂ hH₂) A hAH₁ B hBH₂
    have hF_swap_int : IsUniformTIntersecting n k t F_swap :=
      ⟨fun A hA => hF_gen_int.1 A (hsub_gen hA),
       fun A hA B hB => hF_gen_int.2 A (hsub_gen hA) B (hsub_gen hB)⟩
    have hTD_sub : T.biUnion D ⊆ F :=
      Finset.biUnion_subset.mpr fun E hE => hD_sub_F E (hTG₁ hE)
    have hSD'_disj : Disjoint (F \ T.biUnion D) (S.biUnion D') := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      obtain ⟨E, hES, hAD'⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (hD'_disj_F E (hSG₁ hES)) hAD' (Finset.mem_sdiff.mp h1).1
    have hcard_eq : F_swap.card + (T.biUnion D).card = F.card + (S.biUnion D').card := by
      dsimp only [F_swap]
      rw [Finset.card_union_of_disjoint hSD'_disj]
      have hsdiff := Finset.card_sdiff_add_card_eq_card hTD_sub
      omega
    have hTD_sum : (T.biUnion D).card = ∑ E ∈ T, Nat.choose (n - l) (k - E.card) := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun E hE => hD_card E (hTG₁ hE)
      · intro E₁ h1 E₂ h2 hne
        exact hD_pw_disj E₁ (hTG₁ h1) E₂ (hTG₁ h2) hne
    have hSD'_sum : (S.biUnion D').card = ∑ E ∈ S, Nat.choose (n - l) (k - E.card + 1) := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun E hE => hD'_card E (hSG₁ hE)
      · intro E₁ h1 E₂ h2 hne
        exact hD'_pw_disj E₁ (hSG₁ h1) E₂ (hSG₁ h2) hne
    exact ⟨hsub_gen, hF_gen_int, hF_swap_int, Finset.card_le_card hTD_sub,
      hcard_eq, hTD_sum, hSD'_sum⟩
  -- **Step 3 (Pushing-Pulling):** Every `E ∈ G₁` has the SAME cardinality, and `l = t + 2 * r`!
  -- Specifically, if `E₁, E₂ ∈ G₁` have `(E₁ ∩ E₂).card = t`, then `E₁.card = E₂.card`!
  have hsame_partner_card : ∀ E₁ ∈ G₁, ∀ E₂ ∈ G₁, (E₁ ∩ E₂).card = t → E₁.card = E₂.card := by
    intro E₁ hE₁ E₂ hE₂ ht12
    by_contra hne_c
    set i := E₁.card
    set j := E₂.card
    have hij_sum : i + j = l + t := (hclaimB E₁ hE₁ E₂ hE₂ ht12).2
    let Gi := G₁.filter fun E => E.card = i
    let Gj := G₁.filter fun E => E.card = j
    have hu_pos : 0 < Gi.card := Finset.card_pos.mpr ⟨E₁, Finset.mem_filter.mpr ⟨hE₁, rfl⟩⟩
    have hv_pos : 0 < Gj.card := Finset.card_pos.mpr ⟨E₂, Finset.mem_filter.mpr ⟨hE₂, rfl⟩⟩
    -- Check swap 1 (`S = Gi`, `T = Gj`):
    have hc1_1 : ∀ A₁ ∈ Gi, ∀ A₂ ∈ G₁ \ Gj, t + 1 ≤ (A₁ ∩ A₂).card := by
      intro A₁ hA₁ A₂ hA₂
      have hA₁G₁ := (Finset.mem_filter.mp hA₁).1
      have hA₁c := (Finset.mem_filter.mp hA₁).2
      obtain ⟨hA₂G₁, hA₂not⟩ := Finset.mem_sdiff.mp hA₂
      have hge := hG_inter A₁ (Finset.mem_filter.mp hA₁G₁).1 A₂ (Finset.mem_filter.mp hA₂G₁).1
      by_contra hlt
      have heq_t : (A₁ ∩ A₂).card = t := by omega
      have hsum := (hclaimB A₁ hA₁G₁ A₂ hA₂G₁ heq_t).2
      have hA₂c : A₂.card = j := by omega
      exact hA₂not (Finset.mem_filter.mpr ⟨hA₂G₁, hA₂c⟩)
    have hc1_2 : ∀ A₁ ∈ Gi, ∀ A₂ ∈ Gi, t + 1 ≤ (A₁ ∩ A₂).card := by
      intro A₁ hA₁ A₂ hA₂
      have hA₁G₁ := (Finset.mem_filter.mp hA₁).1
      have hA₁c := (Finset.mem_filter.mp hA₁).2
      have hA₂G₁ := (Finset.mem_filter.mp hA₂).1
      have hA₂c := (Finset.mem_filter.mp hA₂).2
      have hge := hG_inter A₁ (Finset.mem_filter.mp hA₁G₁).1 A₂ (Finset.mem_filter.mp hA₂G₁).1
      by_contra hlt
      have heq_t : (A₁ ∩ A₂).card = t := by omega
      have hsum := (hclaimB A₁ hA₁G₁ A₂ hA₂G₁ heq_t).2
      omega
    have hc2_1 : ∀ A₁ ∈ Gj, ∀ A₂ ∈ G₁ \ Gi, t + 1 ≤ (A₁ ∩ A₂).card := by
      intro A₁ hA₁ A₂ hA₂
      have hA₁G₁ := (Finset.mem_filter.mp hA₁).1
      have hA₁c := (Finset.mem_filter.mp hA₁).2
      obtain ⟨hA₂G₁, hA₂not⟩ := Finset.mem_sdiff.mp hA₂
      have hge := hG_inter A₁ (Finset.mem_filter.mp hA₁G₁).1 A₂ (Finset.mem_filter.mp hA₂G₁).1
      by_contra hlt
      have heq_t : (A₁ ∩ A₂).card = t := by omega
      have hsum := (hclaimB A₁ hA₁G₁ A₂ hA₂G₁ heq_t).2
      have hA₂c : A₂.card = i := by omega
      exact hA₂not (Finset.mem_filter.mpr ⟨hA₂G₁, hA₂c⟩)
    have hc2_2 : ∀ A₁ ∈ Gj, ∀ A₂ ∈ Gj, t + 1 ≤ (A₁ ∩ A₂).card := by
      intro A₁ hA₁ A₂ hA₂
      have hA₁G₁ := (Finset.mem_filter.mp hA₁).1
      have hA₁c := (Finset.mem_filter.mp hA₁).2
      have hA₂G₁ := (Finset.mem_filter.mp hA₂).1
      have hA₂c := (Finset.mem_filter.mp hA₂).2
      have hge := hG_inter A₁ (Finset.mem_filter.mp hA₁G₁).1 A₂ (Finset.mem_filter.mp hA₂G₁).1
      by_contra hlt
      have heq_t : (A₁ ∩ A₂).card = t := by omega
      have hsum := (hclaimB A₁ hA₁G₁ A₂ hA₂G₁ heq_t).2
      omega
    obtain ⟨_, _, hsw1_int, _, hsw1_card, hTD1, hSD'1⟩ :=
      hswap_valid Gi Gj (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc1_1 hc1_2
    obtain ⟨_, _, hsw2_int, _, hsw2_card, hTD2, hSD'2⟩ :=
      hswap_valid Gj Gi (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc2_1 hc2_2
    have hmax1 := hmax _ hsw1_int
    have hmax2 := hmax _ hsw2_int
    set N := n - l
    set a := k - i
    set b := k - j
    have hsum_Gi : ∑ E ∈ Gi, Nat.choose N (k - E.card + 1) = Gi.card * Nat.choose N (a + 1) := by
      have hc : ∀ E ∈ Gi, Nat.choose N (k - E.card + 1) = Nat.choose N (a + 1) := by
        intro E hE; rw [(Finset.mem_filter.mp hE).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hsum_Gj0 : ∑ E ∈ Gj, Nat.choose N (k - E.card) = Gj.card * Nat.choose N b := by
      have hc : ∀ E ∈ Gj, Nat.choose N (k - E.card) = Nat.choose N b := by
        intro E hE; rw [(Finset.mem_filter.mp hE).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hsum_Gj1 : ∑ E ∈ Gj, Nat.choose N (k - E.card + 1) = Gj.card * Nat.choose N (b + 1) := by
      have hc : ∀ E ∈ Gj, Nat.choose N (k - E.card + 1) = Nat.choose N (b + 1) := by
        intro E hE; rw [(Finset.mem_filter.mp hE).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hsum_Gi0 : ∑ E ∈ Gi, Nat.choose N (k - E.card) = Gi.card * Nat.choose N a := by
      have hc : ∀ E ∈ Gi, Nat.choose N (k - E.card) = Nat.choose N a := by
        intro E hE; rw [(Finset.mem_filter.mp hE).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hineq1 : Gi.card * Nat.choose N (a + 1) ≤ Gj.card * Nat.choose N b := by
      rw [hTD1, hSD'1, hsum_Gi, hsum_Gj0] at hsw1_card
      omega
    have hineq2 : Gj.card * Nat.choose N (b + 1) ≤ Gi.card * Nat.choose N a := by
      rw [hTD2, hSD'2, hsum_Gj1, hsum_Gi0] at hsw2_card
      omega
    have hik : i ≤ k :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE₁).1).1).2.1
    have hjk : j ≤ k :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE₂).1).1).2.1
    have habN : a + b + 2 ≤ N := by omega
    have hCa_pos : 0 < Nat.choose N a := Nat.choose_pos (by omega)
    have hCb_pos : 0 < Nat.choose N b := Nat.choose_pos (by omega)
    have hm1 : Gi.card * ((N - a) * Nat.choose N a) ≤ (a + 1) * (Gj.card * Nat.choose N b) := by
      rw [← succ_mul_choose_eq_sub_mul_choose N a]
      calc Gi.card * ((a + 1) * Nat.choose N (a + 1))
          = (a + 1) * (Gi.card * Nat.choose N (a + 1)) := by ring
        _ ≤ (a + 1) * (Gj.card * Nat.choose N b) := Nat.mul_le_mul_left _ hineq1
    have hm2 : Gj.card * ((N - b) * Nat.choose N b) ≤ (b + 1) * (Gi.card * Nat.choose N a) := by
      rw [← succ_mul_choose_eq_sub_mul_choose N b]
      calc Gj.card * ((b + 1) * Nat.choose N (b + 1))
          = (b + 1) * (Gj.card * Nat.choose N (b + 1)) := by ring
        _ ≤ (b + 1) * (Gi.card * Nat.choose N a) := Nat.mul_le_mul_left _ hineq2
    have hprod_le : ((N - a) * (N - b)) * (Gi.card * Gj.card * Nat.choose N a * Nat.choose N b) ≤
        ((a + 1) * (b + 1)) * (Gi.card * Gj.card * Nat.choose N a * Nat.choose N b) := by
      calc ((N - a) * (N - b)) * (Gi.card * Gj.card * Nat.choose N a * Nat.choose N b)
          = (Gi.card * ((N - a) * Nat.choose N a)) * (Gj.card * ((N - b) * Nat.choose N b)) := by ring
        _ ≤ ((a + 1) * (Gj.card * Nat.choose N b)) * ((b + 1) * (Gi.card * Nat.choose N a)) :=
            Nat.mul_le_mul hm1 hm2
        _ = ((a + 1) * (b + 1)) * (Gi.card * Gj.card * Nat.choose N a * Nat.choose N b) := by ring
    have hpos_fac : 0 < Gi.card * Gj.card * Nat.choose N a * Nat.choose N b :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu_pos hv_pos) hCa_pos) hCb_pos
    have hle_ab : (N - a) * (N - b) ≤ (a + 1) * (b + 1) :=
      Nat.le_of_mul_le_mul_right hprod_le hpos_fac
    have hlt_ab : (a + 1) * (b + 1) < (N - a) * (N - b) := by
      have h1 : a + 1 < N - b := by omega
      have h2 : b + 1 < N - a := by omega
      calc (a + 1) * (b + 1) < (N - b) * (N - a) := Nat.mul_lt_mul'' h1 h2
        _ = (N - a) * (N - b) := Nat.mul_comm _ _
    omega
  -- Consequently, `2 * E_any.card = l + t`, every `E ∈ G₁` has `E.card = E_any.card ≥ t`,
  -- so putting `r := E_any.card - t`, we have `l = t + 2 * r`, `r ≤ k - t`, and `∀ E ∈ G₁, E.card = t + r`!
  have hE_any_ge_t : t ≤ E_any.card := by
    have := hG_inter E_any (Finset.mem_filter.mp hE_any).1 E_any (Finset.mem_filter.mp hE_any).1
    rwa [Finset.inter_self] at this
  let r : Nat := E_any.card - t
  have hE_any_eq : E_any.card = t + r := by omega
  have hr_le : r ≤ k - t := by omega
  have hl_eq : l = t + 2 * r := by
    have hsame := hsame_partner_card E_any hE_any E_part hE_part hE_part_t
    omega
  have hall_G₁_card : ∀ E ∈ G₁, E.card = t + r := by
    intro E hE
    obtain ⟨E₂, hE₂, ht12⟩ := hclaimA E hE
    have hsame := hsame_partner_card E hE E₂ hE₂ ht12
    have hsum := (hclaimB E hE E₂ hE₂ ht12).2
    omega
  have hE₀_witness : ∃ E₀ : Finset (Fin n), E₀ ⊆ P ∧ E₀.card = t + r ∧ kUpset n k E₀ ⊆ F := by
    have hC := (Finset.mem_filter.mp (Finset.mem_filter.mp hE_any).1).1
    exact ⟨E_any, Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1, hE_any_eq,
      (Finset.mem_filter.mp hC).2.2⟩
  -- **Step 4 (Star-Averaging over `x ∈ Pprev` when `1 ≤ r`):**
  let Sx (x : Fin n) : Finset (Finset (Fin n)) := G₁.filter fun E => x ∉ E
  let Tx (x : Fin n) : Finset (Finset (Fin n)) := G₁.filter fun E => x ∈ E
  have hSx_Tx_eq : ∀ x : Fin n, G₁ \ Tx x = Sx x := by
    intro x; ext E; by_cases hx : x ∈ E <;> simp [Sx, Tx, hx]
  have hSx_cond : ∀ x ∈ Pprev, ∀ E₁ ∈ Sx x, ∀ E₂ ∈ Sx x, t + 1 ≤ (E₁ ∩ E₂).card := by
    intro x hxPprev E₁ h1 E₂ h2
    obtain ⟨hE₁G₁, hxE₁⟩ := Finset.mem_filter.mp h1
    obtain ⟨hE₂G₁, hxE₂⟩ := Finset.mem_filter.mp h2
    have hge := hG_inter E₁ (Finset.mem_filter.mp hE₁G₁).1 E₂ (Finset.mem_filter.mp hE₂G₁).1
    by_contra hlt
    have heq_t : (E₁ ∩ E₂).card = t := by omega
    have hunion := (hclaimB E₁ hE₁G₁ E₂ hE₂G₁ heq_t).1
    have hxP : x ∈ P := by rw [hPprev_eq] at hxPprev; exact Finset.mem_of_mem_erase hxPprev
    rw [← hunion] at hxP
    rcases Finset.mem_union.mp hxP with h | h
    · exact hxE₁ h
    · exact hxE₂ h
  -- Double-counting `∑_{x ∈ Pprev} (Sx x).card = r * G₁.card`:
  have hsum_Sx : ∑ x ∈ Pprev, (Sx x).card = r * G₁.card := by
    have hrew : ∑ x ∈ Pprev, (Sx x).card =
        ∑ x ∈ Pprev, ∑ E ∈ G₁, if x ∉ E then (1 : Nat) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [Sx]
      rw [Finset.card_filter]
    rw [hrew, Finset.sum_comm]
    have hinner : ∀ E ∈ G₁, (∑ x ∈ Pprev, if x ∉ E then (1 : Nat) else 0) = r := by
      intro E hE
      have hEP : E ⊆ P :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1).1
      have hlE : lastP ∈ E := (Finset.mem_filter.mp hE).2
      have hEc : E.card = t + r := hall_G₁_card E hE
      have heq_sdiff : (Pprev.filter fun x => x ∉ E) = Pprev \ (E.erase lastP) := by
        ext x
        rw [hPprev_eq]
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]
        tauto
      have hsub_prev : E.erase lastP ⊆ Pprev := by
        rw [hPprev_eq]
        intro x hx
        obtain ⟨hne, hxE⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hne, hEP hxE⟩
      have hPprev_c : Pprev.card = l - 1 := card_prefixFinset (by omega)
      rw [← Finset.card_filter, heq_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hsub_prev, hPprev_c, Finset.card_erase_of_mem hlE, hEc]
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_Tx : ∑ x ∈ Pprev, (Tx x).card = (r + t - 1) * G₁.card := by
    have hadd : (∑ x ∈ Pprev, (Sx x).card) + (∑ x ∈ Pprev, (Tx x).card) =
        (l - 1) * G₁.card := by
      rw [← Finset.sum_add_distrib]
      have heach : ∀ x ∈ Pprev, (Sx x).card + (Tx x).card = G₁.card := by
        intro x _
        have hunion : G₁ = Sx x ∪ Tx x := by
          ext E; by_cases hx : x ∈ E <;> simp [Sx, Tx, hx]
        have hd : Disjoint (Sx x) (Tx x) :=
          Finset.disjoint_left.mpr fun E h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        conv_rhs => rw [hunion]
        exact (Finset.card_union_of_disjoint hd).symm
      rw [Finset.sum_congr rfl heach, Finset.sum_const, card_prefixFinset (by omega), smul_eq_mul]
    rw [hsum_Sx] at hadd
    have hcoeff : l - 1 = r + (r + t - 1) := by omega
    rw [hcoeff, Nat.add_mul] at hadd
    omega
  -- Prove both the weak bound `r * n ≤ (k - t + 1) * (2 * r + t - 1)` AND the tie-breaking witness!
  set N := n - l
  set a := k - (t + r)
  have haN : a + 2 ≤ N := by
    have := hroom E_any hE_any
    omega
  have hCa_pos : 0 < Nat.choose N a := Nat.choose_pos (by omega)
  have hG₁_pos : 0 < G₁.card := Finset.card_pos.mpr ⟨E_any, hE_any⟩
  -- For any `x ∈ Pprev`, `F_star x := (G₀ ∪ (Sx x).image (·.erase lastP)).biUnion (kUpset n k)`
  -- equals `F_gen x`, is `t`-intersecting `k`-uniform, prefix-upward-closed at `l - 1`, and satisfies
  -- `F.card + (Sx x).card * C(N, a + 1) ≤ (F_star x).card + (Tx x).card * C(N, a)`.
  have hstar_x : ∀ x ∈ Pprev,
      ∃ F_star : Finset (Finset (Fin n)),
        IsUniformTIntersecting n k t F_star ∧
        IsPrefixUpward n k (l - 1) F_star ∧
        F.card + (Sx x).card * Nat.choose N (a + 1) ≤
          F_star.card + (Tx x).card * Nat.choose N a := by
    intro x hxPprev
    have hc1 : ∀ E₁ ∈ Sx x, ∀ E₂ ∈ G₁ \ Tx x, t + 1 ≤ (E₁ ∩ E₂).card := by
      rw [hSx_Tx_eq x]; exact hSx_cond x hxPprev
    have hc2 := hSx_cond x hxPprev
    obtain ⟨hsub_gen, hF_gen_int, _, _, hcard_eq, hTD_sum, hSD'_sum⟩ :=
      hswap_valid (Sx x) (Tx x) (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc1 hc2
    let Gens_star := G₀ ∪ (Sx x).image (fun E => E.erase lastP)
    let F_star := Gens_star.biUnion (kUpset n k)
    let F_gen := (G₀ ∪ (G₁ \ Tx x) ∪ (Sx x).image (fun E => E.erase lastP)).biUnion (kUpset n k)
    have hF_star_eq : F_star = F_gen := by
      ext A
      simp only [F_star, F_gen, Gens_star, Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨H, hH0 | hH3, hAH⟩
        · exact ⟨H, Or.inl (Or.inl hH0), hAH⟩
        · exact ⟨H, Or.inr hH3, hAH⟩
      · rintro ⟨H, (hH0 | hH1) | hH3, hAH⟩
        · exact ⟨H, Or.inl hH0, hAH⟩
        · rw [hSx_Tx_eq x] at hH1
          have hAH' : A ∈ kUpset n k (H.erase lastP) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAH).1,
              Finset.Subset.trans (Finset.erase_subset _ _) (Finset.mem_filter.mp hAH).2⟩
          exact ⟨H.erase lastP, Or.inr (Finset.mem_image.mpr ⟨H, hH1, rfl⟩), hAH'⟩
        · exact ⟨H, Or.inr hH3, hAH⟩
    have hF_star_int : IsUniformTIntersecting n k t F_star := by rwa [hF_star_eq]
    have hup_prev : IsPrefixUpward n k (l - 1) F_star := by
      intro A hA B hBc hsub_prev
      obtain ⟨H, hHGens, hAH⟩ := Finset.mem_biUnion.mp hA
      have hHPprev : H ⊆ Pprev := by
        rw [hPprev_eq]
        rcases Finset.mem_union.mp hHGens with h0 | h3
        · have hHP : H ⊆ P :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).1).1
          have hlH : lastP ∉ H := (Finset.mem_filter.mp h0).2
          exact fun y hy => Finset.mem_erase.mpr ⟨fun h => hlH (h ▸ hy), hHP hy⟩
        · obtain ⟨E, hESx, rfl⟩ := Finset.mem_image.mp h3
          have hEG₁ : E ∈ G₁ := (Finset.mem_filter.mp hESx).1
          have hEP : E ⊆ P :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hEG₁).1).1).1
          intro y hy
          obtain ⟨hne, hyE⟩ := Finset.mem_erase.mp hy
          exact Finset.mem_erase.mpr ⟨hne, hEP hyE⟩
      exact Finset.mem_biUnion.mpr ⟨H, hHGens,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBc⟩,
          Finset.Subset.trans (Finset.subset_inter (Finset.mem_filter.mp hAH).2 hHPprev)
            (Finset.Subset.trans hsub_prev Finset.inter_subset_left)⟩⟩
    have hTD_eq : (Tx x).biUnion D = (Tx x).biUnion D := rfl
    have hsumT : ∑ E ∈ Tx x, Nat.choose N (k - E.card) = (Tx x).card * Nat.choose N a := by
      have hc : ∀ E ∈ Tx x, Nat.choose N (k - E.card) = Nat.choose N a := by
        intro E hE
        rw [hall_G₁_card E (Finset.mem_filter.mp hE).1]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hsumS : ∑ E ∈ Sx x, Nat.choose N (k - E.card + 1) =
        (Sx x).card * Nat.choose N (a + 1) := by
      have hc : ∀ E ∈ Sx x, Nat.choose N (k - E.card + 1) = Nat.choose N (a + 1) := by
        intro E hE
        rw [hall_G₁_card E (Finset.mem_filter.mp hE).1]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hle_gen : ((F \ (Tx x).biUnion D) ∪ (Sx x).biUnion D').card ≤ F_star.card := by
      rw [hF_star_eq]; exact Finset.card_le_card hsub_gen
    rw [hTD_sum, hSD'_sum, hsumT, hsumS] at hcard_eq
    exact ⟨F_star, hF_star_int, hup_prev, by omega⟩
  have hpointwise_le : ∀ x ∈ Pprev,
      (Sx x).card * Nat.choose N (a + 1) ≤ (Tx x).card * Nat.choose N a := by
    intro x hx
    obtain ⟨F_star, hFs_int, _, hineq⟩ := hstar_x x hx
    have hle_max := hmax F_star hFs_int
    omega
  have hsum_ineq : r * G₁.card * Nat.choose N (a + 1) ≤
      (r + t - 1) * G₁.card * Nat.choose N a := by
    have hs := Finset.sum_le_sum hpointwise_le
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_Sx, hsum_Tx] at hs
    exact hs
  -- Convert `C(N, a + 1)` vs `C(N, a)` via `(a + 1) * C(N, a + 1) = (N - a) * C(N, a)`:
  have hNa_sub : N - a = n - k - r := by omega
  have ha1_eq : a + 1 = k - t - r + 1 := by omega
  have hlin_identity :
      r * (n - k - r) + r * (k + r) = r * n ∧
      (r + t - 1) * (k - t - r + 1) + r * (k + r) = (k - t + 1) * (2 * r + t - 1) := by
    have hkr_le_n : k + r ≤ n := by omega
    have hr_le_kt : r ≤ k - t := hr_le
    constructor
    · calc r * (n - k - r) + r * (k + r)
          = r * ((n - k - r) + (k + r)) := (Nat.mul_add r _ _).symm
        _ = r * n := by congr 1; omega
    · have hkt_split : k - t + 1 = (k - t - r + 1) + r := by omega
      have h2r_split : 2 * r + t - 1 = r + (r + t - 1) := by omega
      rw [hkt_split, h2r_split]
      have hkr_split : k + r = (k - t - r + 1) + (2 * r + t - 1) := by omega
      rw [hkr_split, h2r_split]
      ring
  have hrn_weak : r * n ≤ (k - t + 1) * (2 * r + t - 1) := by
    have hm : (r * (N - a)) * (G₁.card * Nat.choose N a) ≤
        ((r + t - 1) * (a + 1)) * (G₁.card * Nat.choose N a) := by
      calc (r * (N - a)) * (G₁.card * Nat.choose N a)
          = r * G₁.card * ((N - a) * Nat.choose N a) := by ring
        _ = r * G₁.card * ((a + 1) * Nat.choose N (a + 1)) := by
            rw [← succ_mul_choose_eq_sub_mul_choose N a]
        _ = (a + 1) * (r * G₁.card * Nat.choose N (a + 1)) := by ring
        _ ≤ (a + 1) * ((r + t - 1) * G₁.card * Nat.choose N a) :=
            Nat.mul_le_mul_left (a + 1) hsum_ineq
        _ = ((r + t - 1) * (a + 1)) * (G₁.card * Nat.choose N a) := by ring
    have hcancel := Nat.le_of_mul_le_mul_right hm (Nat.mul_pos hG₁_pos hCa_pos)
    rw [hNa_sub, ha1_eq] at hcancel
    have hadd := Nat.add_le_add_right hcancel (r * (k + r))
    rwa [hlin_identity.1, hlin_identity.2] at hadd
  refine ⟨r, hr_le, hl_eq, hl_plus_2_le_n, hE₀_witness, hrn_weak, fun hr1 hrn_eq => ?_⟩
  -- Tie-breaking case (`1 ≤ r` and `r * n = (k - t + 1) * (2 * r + t - 1)`):
  have hPprev_pos : 0 < Pprev.card := by
    rw [card_prefixFinset (by omega)]
    omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hPprev_pos
  have hlin_eq : r * (N - a) = (r + t - 1) * (a + 1) := by
    rw [hNa_sub, ha1_eq]
    have h1 := hlin_identity.1
    have h2 := hlin_identity.2
    omega
  have hsum_eq : ∑ x ∈ Pprev, (Sx x).card * Nat.choose N (a + 1) =
      ∑ x ∈ Pprev, (Tx x).card * Nat.choose N a := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_Sx, hsum_Tx]
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
    calc (a + 1) * (r * G₁.card * Nat.choose N (a + 1))
        = r * G₁.card * ((a + 1) * Nat.choose N (a + 1)) := by ring
      _ = r * G₁.card * ((N - a) * Nat.choose N a) := by
          rw [succ_mul_choose_eq_sub_mul_choose N a]
      _ = (r * (N - a)) * (G₁.card * Nat.choose N a) := by ring
      _ = ((r + t - 1) * (a + 1)) * (G₁.card * Nat.choose N a) := by rw [hlin_eq]
      _ = (a + 1) * ((r + t - 1) * G₁.card * Nat.choose N a) := by ring
  have hx₀_eq : (Sx x₀).card * Nat.choose N (a + 1) = (Tx x₀).card * Nat.choose N a := by
    by_contra hne
    have hlt_x₀ : (Sx x₀).card * Nat.choose N (a + 1) < (Tx x₀).card * Nat.choose N a :=
      lt_of_le_of_ne (hpointwise_le x₀ hx₀) hne
    have hsum_lt := Finset.sum_lt_sum hpointwise_le ⟨x₀, hx₀, hlt_x₀⟩
    omega
  obtain ⟨F_star, hFs_int, hFs_up, hineq⟩ := hstar_x x₀ hx₀
  have hFs_le : F_star.card ≤ F.card := hmax F_star hFs_int
  have hFs_card : F_star.card = F.card := by omega
  obtain ⟨F'', hF''c, hF''_int, hF''_lc, hF''_up⟩ :=
    exists_leftCompressed_preserving F_star hFs_int hFs_up
  exact ⟨F'', hF''c.trans hFs_card, hF''_int, hF''_lc, hF''_up⟩


/-! ## Section 4: Complement-Duality Collapse, Step-2 `akSize` Comparison & Complete AK Theorem -/

/-- Order-reversing involution `x ↦ ⟨n - 1 - x.val, _⟩` on `Fin n` (for `1 ≤ n`). -/
def revFin {n : Nat} (_hn : 1 ≤ n) : Fin n ≃ Fin n where
  toFun x := ⟨n - 1 - x.val, by have := x.isLt; omega⟩
  invFun x := ⟨n - 1 - x.val, by have := x.isLt; omega⟩
  left_inv x := Fin.ext (by dsimp; have := x.isLt; omega)
  right_inv x := Fin.ext (by dsimp; have := x.isLt; omega)

/-- Order-reversed complement family `{ (Aᶜ).map (revFin hn).toEmbedding : A ∈ F }`. -/
def dualRevFamily {n : Nat} (hn : 1 ≤ n) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  F.image fun A => Aᶜ.map (revFin hn).toEmbedding

/-- `dualRevFamily hn` is involutive: `dualRevFamily hn (dualRevFamily hn F) = F`. -/
theorem dualRevFamily_involutive {n : Nat} (hn : 1 ≤ n) (F : Finset (Finset (Fin n))) :
    dualRevFamily hn (dualRevFamily hn F) = F := by
  classical
  dsimp only [dualRevFamily]
  rw [Finset.image_image]
  have hid : ((fun A : Finset (Fin n) => Aᶜ.map (revFin hn).toEmbedding) ∘
      (fun A : Finset (Fin n) => Aᶜ.map (revFin hn).toEmbedding)) = id := by
    funext A
    dsimp only [Function.comp_apply, id_eq]
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_compl]
    have hinv : (revFin hn).symm ((revFin hn).symm x) = x := (revFin hn).left_inv x
    rw [hinv, not_not]
  rw [hid, Finset.image_id]

/-- `dualRevFamily hn F` has the same cardinality as `F`. -/
theorem card_dualRevFamily {n : Nat} (hn : 1 ≤ n) (F : Finset (Finset (Fin n))) :
    (dualRevFamily hn F).card = F.card := by
  have h1 : (dualRevFamily hn F).card ≤ F.card := Finset.card_image_le
  have h2 : F.card ≤ (dualRevFamily hn F).card := by
    conv_lhs => rw [← dualRevFamily_involutive hn F]
    exact Finset.card_image_le
  omega

/-- When `2 ≤ t`, `t ≤ k`, and `2 * k + 2 ≤ n + t`, `dualRevFamily hn F` is `(n - k)`-uniform,
`(n + t - 2 * k)`-intersecting, and **left-compressed** whenever `F` is `k`-uniform,
`t`-intersecting, and left-compressed. -/
theorem dualRevFamily_properties {n k t : Nat} (ht2 : 2 ≤ t) (htk : t ≤ k)
    (hn2 : 2 * k + 2 ≤ n + t) {F : Finset (Finset (Fin n))}
    (hF : IsUniformTIntersecting n k t F) (hlc : IsLeftCompressed F) :
    let hn1 : 1 ≤ n := by omega
    IsUniformTIntersecting n (n - k) (n + t - 2 * k) (dualRevFamily hn1 F) ∧
    IsLeftCompressed (dualRevFamily hn1 F) := by
  intro hn1
  have hkn : k ≤ n := by omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hF.1 A hA]
  · intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
    rw [← Finset.map_inter, Finset.card_map, ← Finset.compl_union, Finset.card_compl,
      Fintype.card_fin]
    have hAc := hF.1 A hA
    have hBc := hF.1 B hB
    have hinter := hF.2 A hA B hB
    have hadd := Finset.card_union_add_card_inter A B
    omega
  · intro A' hA' i' j' hij' hj'A' hi'A'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    let e := revFin hn1
    let i : Fin n := e.symm i'
    let j : Fin n := e.symm j'
    have hji : j.val < i.val := by
      dsimp only [i, j, e, revFin, Equiv.coe_fn_symm_mk]
      have := i'.isLt; have := j'.isLt
      omega
    have hj_not_A : j ∉ A := by
      have : j' ∈ Aᶜ.map e.toEmbedding := hj'A'
      simpa [j, e, Finset.mem_map_equiv] using this
    have hi_in_A : i ∈ A := by
      have : i' ∉ Aᶜ.map e.toEmbedding := hi'A'
      simpa [i, e, Finset.mem_map_equiv] using this
    have hB_in : insert j (A.erase i) ∈ F := hlc A hA j i hji hi_in_A hj_not_A
    have hmap_eq : (insert j (A.erase i))ᶜ.map e.toEmbedding =
        insert i' ((Aᶜ.map e.toEmbedding).erase j') := by
      ext x'
      simp only [Finset.mem_map_equiv, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
      by_cases hxi' : x' = i'
      · subst x'
        have hne_ij : i ≠ j := fun h => by rw [h] at hji; omega
        simp [i, hne_ij]
      · by_cases hxj' : x' = j'
        · subst x'
          simp [j, hxi']
        · have hne_j : e.symm x' ≠ j := fun h => hxj' (by
            have := congrArg e h; simpa [j, e] using this)
          have hne_i : e.symm x' ≠ i := fun h => hxi' (by
            have := congrArg e h; simpa [i, e] using this)
          simp [hxi', hxj', hne_j, hne_i]
    rw [← hmap_eq]
    exact Finset.mem_image.mpr ⟨insert j (A.erase i), hB_in, rfl⟩

/-- **Complement-Duality Collapse Theorem (`ak97_complement_duality_collapse`):**
For every `2 ≤ t`, `t ≤ k`, and `2 * k + 2 ≤ n + t`, there exists `r₀ ≤ k - t` with
`t + 2 * r₀ + 2 ≤ n` and `(r₀ = 0 ∨ r₀ * n < (k - t + 1) * (2 * r₀ + t - 1))` such that every
`t`-intersecting `k`-uniform family `F` on `Fin n` satisfies `F.card ≤ akSize n k t r₀`. -/
theorem ak97_complement_duality_collapse {n k t : Nat} (ht2 : 2 ≤ t) (htk : t ≤ k)
    (hn : 2 * k + 2 ≤ n + t) :
    ∃ r₀ : Nat,
      r₀ ≤ k - t ∧
      t + 2 * r₀ + 2 ≤ n ∧
      (r₀ = 0 ∨ r₀ * n < (k - t + 1) * (2 * r₀ + t - 1)) ∧
      ∀ F : Finset (Finset (Fin n)), IsUniformTIntersecting n k t F →
        F.card ≤ akSize n k t r₀ := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  -- Finite set of all `t`-intersecting `k`-uniform families on `Fin n`:
  let AllFam : Finset (Finset (Finset (Fin n))) :=
    (((Finset.univ : Finset (Fin n)).powersetCard k).powerset).filter fun F =>
      IsUniformTIntersecting n k t F
  have hak0_mem : akFamily n k t 0 ∈ AllFam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, akFamily_isUniformTIntersecting n k t 0⟩
    intro A hA; exact (Finset.mem_filter.mp hA).1
  obtain ⟨F_raw, hF_raw_mem, hF_raw_max⟩ :=
    AllFam.exists_max_image Finset.card ⟨akFamily n k t 0, hak0_mem⟩
  have hF_raw_int : IsUniformTIntersecting n k t F_raw := (Finset.mem_filter.mp hF_raw_mem).2
  have hmax_all : ∀ G : Finset (Finset (Fin n)), IsUniformTIntersecting n k t G →
      G.card ≤ F_raw.card := by
    intro G hG
    have hG_mem : G ∈ AllFam := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hG⟩
      intro A hA; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hG.1 A hA⟩
    exact hF_raw_max G hG_mem
  -- Left-compress `F_raw`, then pick a left-compressed maximum-size family `F` minimizing `l ≤ n`.
  obtain ⟨F_lc0, hF_lc0_c, hF_lc0_int, hF_lc0_lc, hF_lc0_up⟩ :=
    exists_leftCompressed_preserving F_raw hF_raw_int (isPrefixUpward_self hF_raw_int.1)
  let GoodL : Finset Nat :=
    (Finset.range (n + 1)).filter fun m =>
      ∃ G : Finset (Finset (Fin n)),
        G.card = F_raw.card ∧ IsUniformTIntersecting n k t G ∧
        IsLeftCompressed G ∧ IsPrefixUpward n k m G
  have hn_good : n ∈ GoodL :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
      ⟨F_lc0, hF_lc0_c, hF_lc0_int, hF_lc0_lc, hF_lc0_up⟩⟩
  obtain ⟨l, hl_mem, hl_min⟩ := GoodL.exists_min_image id ⟨n, hn_good⟩
  have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1)
  obtain ⟨F, hFc_eq, hF_int, hF_lc, hF_up⟩ := (Finset.mem_filter.mp hl_mem).2
  have hF_max : ∀ G : Finset (Finset (Fin n)), IsUniformTIntersecting n k t G →
      G.card ≤ F.card := fun G hG => hFc_eq ▸ hmax_all G hG
  have hl_min_all : ∀ m < l, ¬ (∃ G : Finset (Finset (Fin n)),
      G.card = F.card ∧ IsUniformTIntersecting n k t G ∧
      IsLeftCompressed G ∧ IsPrefixUpward n k m G) := by
    intro m hml ⟨G, hGc, hGint, hGlc, hGup⟩
    have hm_mem : m ∈ GoodL :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨G, hGc.trans hFc_eq, hGint, hGlc, hGup⟩⟩
    have hle := hl_min m hm_mem
    dsimp only [id] at hle
    omega
  have hl_min_self : ∀ m < l, ¬ IsPrefixUpward n k m F :=
    fun m hml hup => hl_min_all m hml ⟨F, rfl, hF_int, hF_lc, hup⟩
  -- Apply `ak97_generating_set_structure` to `(F, l)`:
  obtain ⟨r₀, hr₀_le, hl_eq, hl_plus2, ⟨E₀, hE₀P, hE₀c, hE₀up⟩, hr₀_weak, hr₀_tie⟩ :=
    ak97_generating_set_structure ht2 htk hn F hF_int hF_lc hF_max hl_le hF_up hl_min_self
  have hr₀_strict : r₀ = 0 ∨ r₀ * n < (k - t + 1) * (2 * r₀ + t - 1) := by
    by_cases hr0 : r₀ = 0
    · exact Or.inl hr0
    · refine Or.inr (lt_of_le_of_ne hr₀_weak fun heq => ?_)
      obtain ⟨F'', hF''c, hF''int, hF''lc, hF''up⟩ := hr₀_tie (by omega) heq
      exact hl_min_all (l - 1) (by omega) ⟨F'', hF''c, hF''int, hF''lc, hF''up⟩
  -- Apply `ak97_generating_set_structure` (weak bound) to `Fd := dualRevFamily hn1 F`!
  let k' := n - k
  let t' := n + t - 2 * k
  have ht'2 : 2 ≤ t' := by omega
  have ht'k' : t' ≤ k' := by omega
  have hn' : 2 * k' + 2 ≤ n + t' := by omega
  let Fd := dualRevFamily hn1 F
  obtain ⟨hFd_int, hFd_lc⟩ := dualRevFamily_properties ht2 htk hn hF_int hF_lc
  have hFd_card : Fd.card = F.card := card_dualRevFamily hn1 F
  have hFd_max : ∀ G' : Finset (Finset (Fin n)), IsUniformTIntersecting n k' t' G' →
      G'.card ≤ Fd.card := by
    intro G' hG'
    -- `dualRevFamily hn1 G'` is `(n - k') = k`-uniform and `(n + t' - 2 * k') = t`-intersecting!
    let G_back := dualRevFamily hn1 G'
    have hback_unif_t : IsUniformTIntersecting n (n - k') (n + t' - 2 * k') G_back := by
      refine ⟨?_, ?_⟩
      · intro A hA
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
        rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hG'.1 A' hA']
      · intro A hA B hB
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
        rw [← Finset.map_inter, Finset.card_map, ← Finset.compl_union, Finset.card_compl,
          Fintype.card_fin]
        have h1 := hG'.1 A' hA'
        have h2 := hG'.1 B' hB'
        have h3 := hG'.2 A' hA' B' hB'
        have hadd := Finset.card_union_add_card_inter A' B'
        omega
    have hk_eq : n - k' = k := by omega
    have ht_eq : n + t' - 2 * k' = t := by omega
    rw [hk_eq, ht_eq] at hback_unif_t
    have hle := hF_max G_back hback_unif_t
    rwa [card_dualRevFamily hn1 G', ← hFd_card] at hle
  -- Choose minimal `l' ≤ n` with `IsPrefixUpward n k' l' Fd`:
  let GoodL' : Finset Nat :=
    (Finset.range (n + 1)).filter fun m => IsPrefixUpward n k' m Fd
  have hn_good' : n ∈ GoodL' :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), isPrefixUpward_self hFd_int.1⟩
  obtain ⟨l', hl'_mem, hl'_min⟩ := GoodL'.exists_min_image id ⟨n, hn_good'⟩
  have hl'_le : l' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl'_mem).1)
  have hFd_up : IsPrefixUpward n k' l' Fd := (Finset.mem_filter.mp hl'_mem).2
  have hl'_min_self : ∀ m < l', ¬ IsPrefixUpward n k' m Fd := by
    intro m hml' hup'
    have hm_mem : m ∈ GoodL' :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hup'⟩
    have hle := hl'_min m hm_mem
    dsimp only [id] at hle
    omega
  obtain ⟨r', hr'_le, hl'_eq, hl'_plus2, hE₀'_unused, hr'_weak, htie'_unused⟩ :=
    ak97_generating_set_structure ht'2 ht'k' hn' Fd hFd_int hFd_lc hFd_max hl'_le hFd_up hl'_min_self
  clear hl'_plus2 hE₀'_unused htie'_unused hl'_min_self hl'_min hl'_mem hn_good' GoodL'
  clear hr₀_tie hl_min_self hl_min_all hl_min hl_mem hn_good GoodL
  clear hF_lc0_up hF_lc0_lc hF_lc0_int hF_lc0_c F_lc0 hF_raw_max hF_raw_mem hak0_mem AllFam
  -- **Disjointness `l + l' ≤ n` (`r₀ + r' ≤ k - t`):**
  have hkt_eq : k' - t' = k - t := by dsimp only [k', t']; omega
  rw [hkt_eq] at hr'_le hr'_weak
  have hr_sum_le : r₀ + r' ≤ k - t := by
    by_contra hgt
    let s : Nat := k - t - r'
    have hrs : r' + s = k - t := by dsimp only [s]; omega
    have hs1_le_r0 : s + 1 ≤ r₀ := by omega
    have hr0_pos : 1 ≤ r₀ := by omega
    have hr0_lt : r₀ * n < (k - t + 1) * (2 * r₀ + t - 1) :=
      hr₀_strict.resolve_left (by omega)
    -- From `r' * n ≤ (k - t + 1) * (2 * r' + t' - 1)` and `(2 * r' + t' - 1) + (2 * (s + 1) + t - 1) = n`:
    have hsum_n : (2 * r' + t' - 1) + (2 * (s + 1) + t - 1) = n := by
      dsimp only [t']; omega
    have hmul_n : (k - t + 1) * (2 * r' + t' - 1) + (k - t + 1) * (2 * (s + 1) + t - 1) =
        r' * n + (s + 1) * n := by
      rw [← Nat.mul_add, hsum_n]
      have : k - t + 1 = r' + (s + 1) := by omega
      rw [this, Nat.add_mul]
    have hs1_ge : (k - t + 1) * (2 * (s + 1) + t - 1) ≤ (s + 1) * n := by omega
    -- Meanwhile `2 * (k - t + 1) < n` (since `2 ≤ t` and `2 * k + 2 ≤ n + t`), so advancing
    -- `s + 1` to `r₀ = (s + 1) + (r₀ - (s + 1))` preserves `≤`:
    let d := r₀ - (s + 1)
    have hr0_decomp : r₀ = (s + 1) + d := by dsimp only [d]; omega
    have h2kt_lt_n : 2 * (k - t + 1) < n := by omega
    have hd_step : (k - t + 1) * (2 * d) ≤ d * n := by
      calc (k - t + 1) * (2 * d) = d * (2 * (k - t + 1)) := by ring
        _ ≤ d * n := Nat.mul_le_mul_left d (le_of_lt h2kt_lt_n)
    have hsplit_2r0 : 2 * r₀ + t - 1 = (2 * (s + 1) + t - 1) + 2 * d := by omega
    have hcomb : (k - t + 1) * (2 * r₀ + t - 1) ≤ r₀ * n := by
      rw [hsplit_2r0, Nat.mul_add, hr0_decomp, Nat.add_mul (s + 1) d n]
      exact Nat.add_le_add hs1_ge hd_step
    omega
  have hll'_le_n : l + l' ≤ n := by dsimp only [t'] at hl'_eq; omega
  -- Let `P := prefixFinset n l` and `Q := Finset.univ.filter (fun x : Fin n => n - l' ≤ x.val)`:
  set P := prefixFinset n l
  let Q : Finset (Fin n) := Finset.univ.filter fun x : Fin n => n - l' ≤ x.val
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    have h1 := (Finset.mem_filter.mp hxP).2
    have h2 := (Finset.mem_filter.mp hxQ).2
    omega
  -- `P`-invariance of `F`:
  have hP_inv : ∀ A₁ A₂ : Finset (Fin n), A₁.card = k → A₂.card = k →
      A₁ ∩ P = A₂ ∩ P → (A₁ ∈ F ↔ A₂ ∈ F) := by
    intro A₁ A₂ hc1 hc2 hEq
    exact ⟨fun h1 => hF_up A₁ h1 A₂ hc2 (le_of_eq hEq),
           fun h2 => hF_up A₂ h2 A₁ hc1 (le_of_eq hEq.symm)⟩
  -- `Q`-invariance of `F` (from `IsPrefixUpward n k' l' Fd`):
  have hQ_inv : ∀ A₁ A₂ : Finset (Fin n), A₁.card = k → A₂.card = k →
      A₁ ∩ Q = A₂ ∩ Q → (A₁ ∈ F ↔ A₂ ∈ F) := by
    let e := revFin hn1
    have hmem_Fd_iff : ∀ A : Finset (Fin n), Aᶜ.map e.toEmbedding ∈ Fd ↔ A ∈ F := by
      intro A
      dsimp only [Fd, dualRevFamily]
      constructor
      · intro hm
        obtain ⟨B, hBF, hEq⟩ := Finset.mem_image.mp hm
        have hEq_c : Bᶜ = Aᶜ := Finset.map_injective e.toEmbedding hEq
        have hEq_BA : B = A := compl_inj_iff.mp hEq_c
        rwa [← hEq_BA]
      · intro hAF
        exact Finset.mem_image.mpr ⟨A, hAF, rfl⟩
    have hdual_inter : ∀ A₁ A₂ : Finset (Fin n), A₁ ∩ Q = A₂ ∩ Q →
        (A₁ᶜ.map e.toEmbedding) ∩ prefixFinset n l' =
        (A₂ᶜ.map e.toEmbedding) ∩ prefixFinset n l' := by
      intro A₁ A₂ hAQ
      ext y
      simp only [Finset.mem_inter, Finset.mem_map_equiv, Finset.mem_compl,
        prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hyl : y.val < l'
      · have heyQ : e.symm y ∈ Q := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [e, revFin, Equiv.coe_fn_symm_mk]
          have := y.isLt
          omega
        have hiff : e.symm y ∈ A₁ ∩ Q ↔ e.symm y ∈ A₂ ∩ Q := by rw [hAQ]
        simp only [Finset.mem_inter, heyQ, and_true] at hiff
        simp [hyl, hiff]
      · simp [hyl]
    intro A₁ A₂ hc1 hc2 hAQ
    have h1c : (A₁ᶜ.map e.toEmbedding).card = k' := by
      rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hc1]
    have h2c : (A₂ᶜ.map e.toEmbedding).card = k' := by
      rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hc2]
    have hdEq := hdual_inter A₁ A₂ hAQ
    rw [← hmem_Fd_iff A₁, ← hmem_Fd_iff A₂]
    exact ⟨fun h1 => hFd_up _ h1 _ h2c (le_of_eq hdEq),
           fun h2 => hFd_up _ h2 _ h1c (le_of_eq hdEq.symm)⟩
  -- Combine `P`-invariance and `Q`-invariance (`Disjoint P Q`) to obtain **prefix-cardinality invariance**:
  have hcardP_inv : ∀ A₁ A₂ : Finset (Fin n), A₁.card = k → A₂.card = k →
      (A₁ ∩ P).card = (A₂ ∩ P).card → (A₁ ∈ F ↔ A₂ ∈ F) := by
    intro A₁ A₂ hc1 hc2 hcardEq
    let Y := A₁ \ P
    let C := (A₂ ∩ P) ∪ Y
    have hdisj_CY : Disjoint (A₂ ∩ P) Y :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hYc : Y.card = k - (A₁ ∩ P).card := by
      dsimp only [Y]
      have h1 := Finset.card_sdiff_add_card_inter A₁ P
      omega
    have hAP_le : (A₂ ∩ P).card ≤ k :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hc2)
    have hCc : C.card = k := by
      dsimp only [C]
      rw [Finset.card_union_of_disjoint hdisj_CY, hYc, hcardEq]
      omega
    have hCQ : A₁ ∩ Q = C ∩ Q := by
      ext x
      have hx_notP : x ∈ Q → x ∉ P := fun hxQ hxP =>
        Finset.disjoint_left.mp hPQ_disj hxP hxQ
      by_cases hxQ : x ∈ Q
      · have hnotP := hx_notP hxQ
        simp [C, Y, hxQ, hnotP]
      · simp [hxQ]
    have hCP : C ∩ P = A₂ ∩ P := by
      ext x
      by_cases hxP : x ∈ P
      · simp [C, Y, hxP]
      · simp [hxP]
    exact (hQ_inv A₁ C hc1 hCc hCQ).trans (hP_inv C A₂ hCc hc2 hCP)
  -- Show `F = akFamily n k t r₀`:
  have hF_eq_ak : F = akFamily n k t r₀ := by
    have hsub1 : akFamily n k t r₀ ⊆ F := by
      intro A hA
      obtain ⟨hAk, hge⟩ := Finset.mem_filter.mp hA
      have hAc : A.card = k := (Finset.mem_powersetCard.mp hAk).2
      rw [← hl_eq] at hge
      change t + r₀ ≤ (A ∩ P).card at hge
      -- Build `A₀ ∈ kUpset n k E₀ ⊆ F` with `(A₀ ∩ P).card = (A ∩ P).card`:
      set i := (A ∩ P).card
      have hi_le_l : i ≤ (P \ E₀).card + E₀.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE₀P]
        have hPc : P.card = l := card_prefixFinset hl_le
        have hleP : i ≤ P.card := Finset.card_le_card Finset.inter_subset_right
        have hE₀_le : E₀.card ≤ P.card := Finset.card_le_card hE₀P
        omega
      obtain ⟨Z, hZsub, hZc⟩ := Finset.exists_subset_card_eq
        (show i - (t + r₀) ≤ (P \ E₀).card by rw [hE₀c] at hi_le_l; omega)
      let X₀ := E₀ ∪ Z
      have hd_EZ : Disjoint E₀ Z :=
        Finset.disjoint_left.mpr fun x hx hz => (Finset.mem_sdiff.mp (hZsub hz)).2 hx
      have hX₀P : X₀ ⊆ P := Finset.union_subset hE₀P (Finset.Subset.trans hZsub Finset.sdiff_subset)
      have hX₀c : X₀.card = i := by
        rw [Finset.card_union_of_disjoint hd_EZ, hE₀c, hZc]; omega
      have hki_le : k - i ≤ Pᶜ.card := by
        rw [card_compl_prefixFinset hl_le]
        have hAPc : (A ∩ Pᶜ).card ≤ Pᶜ.card := Finset.card_le_card Finset.inter_subset_right
        have hpart : A.card = (A ∩ P).card + (A ∩ Pᶜ).card := by
          have hu : A = (A ∩ P) ∪ (A ∩ Pᶜ) := by ext x; by_cases hx : x ∈ P <;> simp [hx]
          have hd : Disjoint (A ∩ P) (A ∩ Pᶜ) :=
            Finset.disjoint_left.mpr fun x h1 h2 =>
              (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
          conv_lhs => rw [hu]
          exact Finset.card_union_of_disjoint hd
        rw [card_compl_prefixFinset hl_le] at hAPc
        omega
      obtain ⟨Y₀, hY₀sub, hY₀c⟩ := Finset.exists_subset_card_eq hki_le
      let A₀ := X₀ ∪ Y₀
      have hd_XY : Disjoint X₀ Y₀ :=
        Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_compl.mp (hY₀sub hy)) (hX₀P hx)
      have hik : i ≤ k := le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hAc)
      have hA₀c : A₀.card = k := by
        rw [Finset.card_union_of_disjoint hd_XY, hX₀c, hY₀c]; omega
      have hA₀P : A₀ ∩ P = X₀ := by
        ext x; simp only [A₀, Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun hy => absurd h2 (Finset.mem_compl.mp (hY₀sub hy))),
          fun hx => ⟨Or.inl hx, hX₀P hx⟩⟩
      have hA₀_in_F : A₀ ∈ F := hE₀up (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A₀, hA₀c⟩,
         Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left⟩)
      exact (hcardP_inv A₀ A hA₀c hAc (by rw [hA₀P, hX₀c])).mp hA₀_in_F
    apply (Finset.Subset.antisymm ?_ hsub1)
    intro A hAF
    have hAc : A.card = k := hF_int.1 A hAF
    have hAk : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAc⟩
    refine Finset.mem_filter.mpr ⟨hAk, ?_⟩
    rw [← hl_eq]
    change t + r₀ ≤ (A ∩ P).card
    by_contra hlt
    set i := (A ∩ P).card
    have hik : i ≤ k := le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hAc)
    have hAPc_c : (A ∩ Pᶜ).card = k - i := by
      have hu : A = (A ∩ P) ∪ (A ∩ Pᶜ) := by ext x; by_cases hx : x ∈ P <;> simp [hx]
      have hd : Disjoint (A ∩ P) (A ∩ Pᶜ) :=
        Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      have hsum : A.card = (A ∩ P).card + (A ∩ Pᶜ).card := by
        conv_lhs => rw [hu]; exact Finset.card_union_of_disjoint hd
      omega
    have hki_le_nl : k - i ≤ n - l := by
      have hle : (A ∩ Pᶜ).card ≤ Pᶜ.card := Finset.card_le_card Finset.inter_subset_right
      rw [hAPc_c, card_compl_prefixFinset hl_le] at hle
      exact hle
    -- Verified killer cardinality `j := min k (max (t + r₀) (l - i))`:
    let j : Nat := min k (max (t + r₀) (l - i))
    have hj_ge : t + r₀ ≤ j := by dsimp only [j]; omega
    have hj_le_l : j ≤ l := by dsimp only [j]; omega
    have hj_le_k : j ≤ k := Nat.min_le_left _ _
    have hkj_le_nl : k - j ≤ n - l := by dsimp only [j]; omega
    have hPc : P.card = l := card_prefixFinset hl_le
    have hPcc : Pᶜ.card = n - l := card_compl_prefixFinset hl_le
    obtain ⟨X₂, hX₂P, hX₂c, hX₂i⟩ :=
      exists_subset_card_min_inter P (A ∩ P) Finset.inter_subset_right (hPc ▸ hj_le_l)
    obtain ⟨Y₂, hY₂Pc, hY₂c, hY₂i⟩ :=
      exists_subset_card_min_inter Pᶜ (A ∩ Pᶜ) Finset.inter_subset_right (hPcc ▸ hkj_le_nl)
    let B := X₂ ∪ Y₂
    have hd_XY2 : Disjoint X₂ Y₂ :=
      Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_compl.mp (hY₂Pc hy)) (hX₂P hx)
    have hBc : B.card = k := by
      rw [Finset.card_union_of_disjoint hd_XY2, hX₂c, hY₂c]; omega
    have hBP : B ∩ P = X₂ := by
      ext x; simp only [B, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun hy => absurd h2 (Finset.mem_compl.mp (hY₂Pc hy))),
        fun hx => ⟨Or.inl hx, hX₂P hx⟩⟩
    have hB_in_ak : B ∈ akFamily n k t r₀ := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBc⟩, ?_⟩
      rw [← hl_eq]
      change t + r₀ ≤ (B ∩ P).card
      rw [hBP, hX₂c]; exact hj_ge
    have hBF : B ∈ F := hsub1 hB_in_ak
    have hAB_card : (A ∩ B).card = ((A ∩ P) ∩ X₂).card + ((A ∩ Pᶜ) ∩ Y₂).card := by
      have heq : A ∩ B = ((A ∩ P) ∩ X₂) ∪ ((A ∩ Pᶜ) ∩ Y₂) := by
        ext x
        by_cases hxP : x ∈ P
        · have hxY : x ∉ Y₂ := fun hy => (Finset.mem_compl.mp (hY₂Pc hy)) hxP
          simp [B, hxP, hxY]
        · have hxX : x ∉ X₂ := fun hx => hxP (hX₂P hx)
          simp [B, hxP, hxX]
      have hd : Disjoint ((A ∩ P) ∩ X₂) ((A ∩ Pᶜ) ∩ Y₂) :=
        Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).2)
            (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
      rw [heq, Finset.card_union_of_disjoint hd]
    have hge_t := hF_int.2 A hAF B hBF
    rw [hAB_card, hX₂i, hY₂i, hPc, hPcc, hAPc_c] at hge_t
    dsimp only [j] at hge_t
    omega
  refine ⟨r₀, hr₀_le, by omega, hr₀_strict, fun G hG => ?_⟩
  have hle := hF_max G hG
  rw [hF_eq_ak, card_akFamily_eq_akSize (by omega)] at hle
  exact hle

/-- **Exact Step-2 Comparison of `akSize n k t r` vs. `akSize n k t (r + 1)`
(`akSize_step_comparison`):**
Whenever `1 ≤ t`, `2 * k < n + t`, `r + 1 ≤ k - t`, and `t + 2 * (r + 1) ≤ n`:
1. `akSize n k t r ≤ akSize n k t (r + 1) ↔ n * (r + 1) ≤ (k - t + 1) * (2 * (r + 1) + t - 1)`.
2. `akSize n k t (r + 1) ≤ akSize n k t r ↔ (k - t + 1) * (2 * (r + 1) + t - 1) ≤ n * (r + 1)`.
3. `akSize n k t r = akSize n k t (r + 1) ↔ n * (r + 1) = (k - t + 1) * (2 * (r + 1) + t - 1)`. -/
theorem akSize_step_comparison {n k t r : Nat} (ht : 1 ≤ t) (hn : 2 * k < n + t)
    (hr : r + 1 ≤ k - t) (hlen : t + 2 * (r + 1) ≤ n) :
    (akSize n k t r ≤ akSize n k t (r + 1) ↔
      n * (r + 1) ≤ (k - t + 1) * (2 * (r + 1) + t - 1)) ∧
    (akSize n k t (r + 1) ≤ akSize n k t r ↔
      (k - t + 1) * (2 * (r + 1) + t - 1) ≤ n * (r + 1)) ∧
    (akSize n k t r = akSize n k t (r + 1) ↔
      n * (r + 1) = (k - t + 1) * (2 * (r + 1) + t - 1)) := by
  classical
  rw [← card_akFamily_eq_akSize (by omega : t + 2 * r ≤ n),
      ← card_akFamily_eq_akSize hlen]
  set Fr := akFamily n k t r
  set Fr1 := akFamily n k t (r + 1)
  set P := prefixFinset n (t + 2 * r)
  set Q := prefixFinset n (t + 2 * (r + 1))
  let u₁ : Fin n := ⟨t + 2 * r, by omega⟩
  let u₂ : Fin n := ⟨t + 2 * r + 1, by omega⟩
  have hu₁2 : u₁ ≠ u₂ := Fin.ne_of_val_ne (by dsimp [u₁, u₂]; omega)
  have hu₁_notP : u₁ ∉ P := by simp [P, prefixFinset, u₁]
  have hu₂_notP : u₂ ∉ P := by simp [P, prefixFinset, u₂]
  have hQ_eq : Q = insert u₂ (insert u₁ P) := by
    ext x
    simp only [Q, P, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff, u₁, u₂]
    omega
  -- Relate `(A ∩ Q).card` to `(A ∩ P).card` + membership of `u₁, u₂` in `A`:
  have hinter_Q_card : ∀ A : Finset (Fin n),
      (A ∩ Q).card = (A ∩ P).card + (if u₁ ∈ A then 1 else 0) + (if u₂ ∈ A then 1 else 0) := by
    intro A
    rw [hQ_eq]
    by_cases h1 : u₁ ∈ A <;> by_cases h2 : u₂ ∈ A
    · have heq : A ∩ insert u₂ (insert u₁ P) = insert u₂ (insert u₁ (A ∩ P)) := by
        ext x; by_cases hx2 : x = u₂
        · subst x; simp [h2]
        · by_cases hx1 : x = u₁
          · subst x; simp [h1, hx2]
          · simp [hx1, hx2]
      have hn1 : u₁ ∉ A ∩ P := fun hm => hu₁_notP (Finset.mem_inter.mp hm).2
      have hn2 : u₂ ∉ insert u₁ (A ∩ P) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hu₁2.symm, fun hm => hu₂_notP (Finset.mem_inter.mp hm).2⟩
      rw [heq, Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn1]
      simp [h1, h2]
    · have heq : A ∩ insert u₂ (insert u₁ P) = insert u₁ (A ∩ P) := by
        ext x; by_cases hx2 : x = u₂
        · subst x; simp [h2, hu₁2.symm, hu₂_notP]
        · by_cases hx1 : x = u₁
          · subst x; simp [h1]
          · simp [hx1, hx2]
      have hn1 : u₁ ∉ A ∩ P := fun hm => hu₁_notP (Finset.mem_inter.mp hm).2
      rw [heq, Finset.card_insert_of_notMem hn1]
      simp [h1, h2]
    · have heq : A ∩ insert u₂ (insert u₁ P) = insert u₂ (A ∩ P) := by
        ext x; by_cases hx2 : x = u₂
        · subst x; simp [h2]
        · by_cases hx1 : x = u₁
          · subst x; simp [h1, hu₁2, hu₁_notP]
          · simp [hx1, hx2]
      have hn2 : u₂ ∉ A ∩ P := fun hm => hu₂_notP (Finset.mem_inter.mp hm).2
      rw [heq, Finset.card_insert_of_notMem hn2]
      simp [h1, h2]
    · have heq : A ∩ insert u₂ (insert u₁ P) = A ∩ P := by
        ext x; by_cases hx2 : x = u₂
        · subst x; simp [h2]
        · by_cases hx1 : x = u₁
          · subst x; simp [h1]
          · simp [hx1, hx2]
      rw [heq]; simp [h1, h2]
  -- Characterize `Fr \ Fr1` and `Fr1 \ Fr`:
  have hsdiff_r : Fr \ Fr1 =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A =>
        (A ∩ P).card = t + r ∧ u₁ ∉ A ∧ u₂ ∉ A := by
    ext A
    simp only [Fr, Fr1, akFamily, Finset.mem_sdiff, Finset.mem_filter]
    change (A ∈ _ ∧ t + r ≤ (A ∩ P).card) ∧ ¬ (A ∈ _ ∧ t + (r + 1) ≤ (A ∩ Q).card) ↔ _
    rw [hinter_Q_card A]
    by_cases hAk : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k
    · by_cases h1 : u₁ ∈ A <;> by_cases h2 : u₂ ∈ A <;> simp [hAk, h1, h2] <;> omega
    · simp [hAk]
  have hsdiff_r1 : Fr1 \ Fr =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A =>
        (A ∩ P).card = t + r - 1 ∧ u₁ ∈ A ∧ u₂ ∈ A := by
    ext A
    simp only [Fr, Fr1, akFamily, Finset.mem_sdiff, Finset.mem_filter]
    change (A ∈ _ ∧ t + (r + 1) ≤ (A ∩ Q).card) ∧ ¬ (A ∈ _ ∧ t + r ≤ (A ∩ P).card) ↔ _
    rw [hinter_Q_card A]
    by_cases hAk : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k
    · by_cases h1 : u₁ ∈ A <;> by_cases h2 : u₂ ∈ A <;> simp [hAk, h1, h2] <;> omega
    · simp [hAk]
  -- Count `Fr \ Fr1` and `Fr1 \ Fr` via bijection with `P.powersetCard _ ×ˢ Qᶜ.powersetCard _`:
  set N₂ := n - (t + 2 * (r + 1))
  set a := k - (t + r)
  have hPc : P.card = t + 2 * r := card_prefixFinset (by omega)
  have hQcc : Qᶜ.card = N₂ := card_compl_prefixFinset hlen
  have hPQc_part : ∀ A : Finset (Fin n),
      A = (A ∩ P) ∪ (A ∩ {u₁, u₂}) ∪ (A ∩ Qᶜ) := by
    intro A; ext x
    by_cases hxA : x ∈ A
    · by_cases hxQ : x ∈ Q
      · rw [hQ_eq] at hxQ
        rcases Finset.mem_insert.mp hxQ with rfl | hx1P
        · simp [hxA]
        · rcases Finset.mem_insert.mp hx1P with rfl | hxP
          · simp [hxA]
          · simp [hxA, hxP]
      · have hxQc : x ∈ Qᶜ := Finset.mem_compl.mpr hxQ
        simp [hxA, hxQc]
    · simp [hxA]
  have hcard_r_sub_r1 : (Fr \ Fr1).card = Nat.choose (t + 2 * r) (t + r) * Nat.choose N₂ a := by
    rw [hsdiff_r, ← hPc, ← hQcc]
    have hbij : (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A =>
        (A ∩ P).card = t + r ∧ u₁ ∉ A ∧ u₂ ∉ A).card =
        (P.powersetCard (t + r) ×ˢ Qᶜ.powersetCard a).card := by
      refine Finset.card_bij (fun A _ => (A ∩ P, A ∩ Qᶜ)) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAk, hAPc, hn1, hn2⟩ := Finset.mem_filter.mp hA
        have hAc : A.card = k := (Finset.mem_powersetCard.mp hAk).2
        have hAu : A ∩ {u₁, u₂} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro hxA (rfl | rfl)
          · exact hn1 hxA
          · exact hn2 hxA
        have hpart := hPQc_part A
        rw [hAu, Finset.union_empty] at hpart
        have hd : Disjoint (A ∩ P) (A ∩ Qᶜ) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).2)
              (by rw [hQ_eq]; simp [(Finset.mem_inter.mp hx1).2])
        have hAQcc : (A ∩ Qᶜ).card = a := by
          have hsum : A.card = (A ∩ P).card + (A ∩ Qᶜ).card := by
            conv_lhs => rw [hpart]; exact Finset.card_union_of_disjoint hd
          omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hAPc⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hAQcc⟩⟩
      · intro A₁ h1 A₂ h2 hEq
        obtain ⟨_, _, hn1_1, hn2_1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, _, hn1_2, hn2_2⟩ := Finset.mem_filter.mp h2
        have hAu1 : A₁ ∩ {u₁, u₂} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro hx (rfl | rfl); exact hn1_1 hx; exact hn2_1 hx
        have hAu2 : A₂ ∩ {u₁, u₂} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro hx (rfl | rfl); exact hn1_2 hx; exact hn2_2 hx
        have hp1 := hPQc_part A₁; rw [hAu1, Finset.union_empty] at hp1
        have hp2 := hPQc_part A₂; rw [hAu2, Finset.union_empty] at hp2
        rw [hp1, hp2, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2]
      · rintro ⟨X, Y⟩ hXY
        obtain ⟨hX, hY⟩ := Finset.mem_product.mp hXY
        obtain ⟨hXP, hXc⟩ := Finset.mem_powersetCard.mp hX
        obtain ⟨hYQc, hYc⟩ := Finset.mem_powersetCard.mp hY
        have hd : Disjoint X Y :=
          Finset.disjoint_left.mpr fun x hx hy =>
            (Finset.mem_compl.mp (hYQc hy)) (by rw [hQ_eq]; simp [hXP hx])
        have hc : (X ∪ Y).card = k := by
          rw [Finset.card_union_of_disjoint hd, hXc, hYc]; omega
        have hn1 : u₁ ∉ X ∪ Y := by
          simp only [Finset.mem_union, not_or]
          exact ⟨fun hx => hu₁_notP (hXP hx),
            fun hy => (Finset.mem_compl.mp (hYQc hy)) (by rw [hQ_eq]; simp)⟩
        have hn2 : u₂ ∉ X ∪ Y := by
          simp only [Finset.mem_union, not_or]
          exact ⟨fun hx => hu₂_notP (hXP hx),
            fun hy => (Finset.mem_compl.mp (hYQc hy)) (by rw [hQ_eq]; simp)⟩
        have hinterP : (X ∪ Y) ∩ P = X := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun hy =>
            absurd (by rw [hQ_eq]; simp [h2] : x ∈ Q) (Finset.mem_compl.mp (hYQc hy))),
            fun hx => ⟨Or.inl hx, hXP hx⟩⟩
        have hinterQc : (X ∪ Y) ∩ Qᶜ = Y := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hx =>
            absurd (by rw [hQ_eq]; simp [hXP hx] : x ∈ Q) (Finset.mem_compl.mp h2)) id,
            fun hy => ⟨Or.inr hy, hYQc hy⟩⟩
        refine ⟨X ∪ Y, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩,
           by rw [hinterP, hXc], hn1, hn2⟩, ?_⟩
        simp [hinterP, hinterQc]
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  have hcard_r1_sub_r :
      (Fr1 \ Fr).card = Nat.choose (t + 2 * r) (t + r - 1) * Nat.choose N₂ (a - 1) := by
    rw [hsdiff_r1, ← hPc, ← hQcc]
    have hbij : (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A =>
        (A ∩ P).card = t + r - 1 ∧ u₁ ∈ A ∧ u₂ ∈ A).card =
        (P.powersetCard (t + r - 1) ×ˢ Qᶜ.powersetCard (a - 1)).card := by
      refine Finset.card_bij (fun A _ => (A ∩ P, A ∩ Qᶜ)) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAk, hAPc, hy1, hy2⟩ := Finset.mem_filter.mp hA
        have hAc : A.card = k := (Finset.mem_powersetCard.mp hAk).2
        have hAu : A ∩ {u₁, u₂} = {u₁, u₂} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl); exact ⟨hy1, Or.inl rfl⟩; exact ⟨hy2, Or.inr rfl⟩
        have hpart := hPQc_part A
        rw [hAu] at hpart
        have hd1 : Disjoint (A ∩ P) ({u₁, u₂} : Finset (Fin n)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hxP := (Finset.mem_inter.mp hx1).2
          rcases Finset.mem_insert.mp hx2 with rfl | hx2'
          · exact hu₁_notP hxP
          · rw [Finset.mem_singleton.mp hx2'] at hxP; exact hu₂_notP hxP
        have hd2 : Disjoint ((A ∩ P) ∪ {u₁, u₂}) (A ∩ Qᶜ) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hnotQ := Finset.mem_compl.mp (Finset.mem_inter.mp hx2).2
          rcases Finset.mem_union.mp hx1 with hxp | hxu
          · exact hnotQ (by rw [hQ_eq]; simp [(Finset.mem_inter.mp hxp).2])
          · rcases Finset.mem_insert.mp hxu with rfl | hxu2
            · exact hnotQ (by rw [hQ_eq]; simp)
            · rw [Finset.mem_singleton.mp hxu2] at hnotQ; exact hnotQ (by rw [hQ_eq]; simp)
        have hu12_c : ({u₁, u₂} : Finset (Fin n)).card = 2 := Finset.card_pair hu₁2
        have hAQcc : (A ∩ Qᶜ).card = a - 1 := by
          have hsum : A.card = (A ∩ P).card + 2 + (A ∩ Qᶜ).card := by
            conv_lhs => rw [hpart]
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hu12_c]
          omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hAPc⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hAQcc⟩⟩
      · intro A₁ h1 A₂ h2 hEq
        obtain ⟨_, _, hy1_1, hy2_1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, _, hy1_2, hy2_2⟩ := Finset.mem_filter.mp h2
        have hAu1 : A₁ ∩ {u₁, u₂} = {u₁, u₂} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl); exact ⟨hy1_1, Or.inl rfl⟩; exact ⟨hy2_1, Or.inr rfl⟩
        have hAu2 : A₂ ∩ {u₁, u₂} = {u₁, u₂} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl); exact ⟨hy1_2, Or.inl rfl⟩; exact ⟨hy2_2, Or.inr rfl⟩
        have hp1 := hPQc_part A₁; rw [hAu1] at hp1
        have hp2 := hPQc_part A₂; rw [hAu2] at hp2
        rw [hp1, hp2, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2]
      · rintro ⟨X, Y⟩ hXY
        obtain ⟨hX, hY⟩ := Finset.mem_product.mp hXY
        obtain ⟨hXP, hXc⟩ := Finset.mem_powersetCard.mp hX
        obtain ⟨hYQc, hYc⟩ := Finset.mem_powersetCard.mp hY
        let A := X ∪ {u₁, u₂} ∪ Y
        have hd1 : Disjoint X ({u₁, u₂} : Finset (Fin n)) := by
          rw [Finset.disjoint_left]
          intro x hx hxu
          rcases Finset.mem_insert.mp hxu with rfl | hxu2
          · exact hu₁_notP (hXP hx)
          · rw [Finset.mem_singleton.mp hxu2] at hx; exact hu₂_notP (hXP hx)
        have hd2 : Disjoint (X ∪ {u₁, u₂}) Y := by
          rw [Finset.disjoint_left]
          intro x hx hy
          have hnotQ := Finset.mem_compl.mp (hYQc hy)
          rcases Finset.mem_union.mp hx with hxX | hxu
          · exact hnotQ (by rw [hQ_eq]; simp [hXP hxX])
          · rcases Finset.mem_insert.mp hxu with rfl | hxu2
            · exact hnotQ (by rw [hQ_eq]; simp)
            · rw [Finset.mem_singleton.mp hxu2] at hnotQ; exact hnotQ (by rw [hQ_eq]; simp)
        have hc : A.card = k := by
          dsimp only [A]
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.card_pair hu₁2, hXc, hYc]
          omega
        have hinterP : A ∩ P = X := by
          ext x; simp only [A, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨(hxX | (rfl | rfl)) | hxY, hxP⟩
            · exact hxX
            · exact absurd hxP hu₁_notP
            · exact absurd hxP hu₂_notP
            · exact absurd (by rw [hQ_eq]; simp [hxP] : x ∈ Q) (Finset.mem_compl.mp (hYQc hxY))
          · intro hxX; exact ⟨Or.inl (Or.inl hxX), hXP hxX⟩
        have hinterQc : A ∩ Qᶜ = Y := by
          ext x; simp only [A, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨(hxX | (rfl | rfl)) | hxY, hxQc⟩
            · exact absurd (by rw [hQ_eq]; simp [hXP hxX] : x ∈ Q) (Finset.mem_compl.mp hxQc)
            · exact absurd (by rw [hQ_eq]; simp : u₁ ∈ Q) (Finset.mem_compl.mp hxQc)
            · exact absurd (by rw [hQ_eq]; simp : u₂ ∈ Q) (Finset.mem_compl.mp hxQc)
            · exact hxY
          · intro hxY; exact ⟨Or.inr hxY, hYQc hxY⟩
        have hy1 : u₁ ∈ A := by simp [A]
        have hy2 : u₂ ∈ A := by simp [A]
        refine ⟨A, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hc⟩,
           by rw [hinterP, hXc], hy1, hy2⟩, ?_⟩
        simp [hinterP, hinterQc]
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  -- Exact balance `Fr.card + (Fr1 \ Fr).card = Fr1.card + (Fr \ Fr1).card`:
  have hbalance : Fr.card + (Fr1 \ Fr).card = Fr1.card + (Fr \ Fr1).card := by
    have h1 := Finset.card_sdiff_add_card_inter Fr Fr1
    have h2 := Finset.card_sdiff_add_card_inter Fr1 Fr
    rw [Finset.inter_comm] at h2
    omega
  rw [hcard_r_sub_r1, hcard_r1_sub_r] at hbalance
  -- Compare `C1 := C(t + 2r, t + r - 1) * C(N₂, a - 1)` vs `C0 := C(t + 2r, t + r) * C(N₂, a)`:
  set C1 := Nat.choose (t + 2 * r) (t + r - 1) * Nat.choose N₂ (a - 1)
  set C0 := Nat.choose (t + 2 * r) (t + r) * Nat.choose N₂ a
  change Fr.card + C1 = Fr1.card + C0 at hbalance
  have ha_pos : 1 ≤ a := by omega
  have ha1_le_N2 : a - 1 ≤ N₂ := by omega
  have hC1_pos : 0 < C1 :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos ha1_le_N2)
  have htr_pos : 0 < (t + r) * a := Nat.mul_pos (by omega) ha_pos
  have hratio_C0 : (t + r) * a * C0 = (r + 1) * (n - k - r - 1) * C1 := by
    have hr1 : (t + r) * Nat.choose (t + 2 * r) (t + r) =
        (r + 1) * Nat.choose (t + 2 * r) (t + r - 1) := by
      have h := succ_mul_choose_eq_sub_mul_choose (t + 2 * r) (t + r - 1)
      have hs1 : t + r - 1 + 1 = t + r := by omega
      have hs2 : t + 2 * r - (t + r - 1) = r + 1 := by omega
      rwa [hs1, hs2] at h
    have hr2 : a * Nat.choose N₂ a = (n - k - r - 1) * Nat.choose N₂ (a - 1) := by
      have h := succ_mul_choose_eq_sub_mul_choose N₂ (a - 1)
      have hs1 : a - 1 + 1 = a := by omega
      have hs2 : N₂ - (a - 1) = n - k - r - 1 := by omega
      rwa [hs1, hs2] at h
    dsimp only [C0, C1]
    calc (t + r) * a * (Nat.choose (t + 2 * r) (t + r) * Nat.choose N₂ a)
        = ((t + r) * Nat.choose (t + 2 * r) (t + r)) * (a * Nat.choose N₂ a) := by ring
      _ = ((r + 1) * Nat.choose (t + 2 * r) (t + r - 1)) *
            ((n - k - r - 1) * Nat.choose N₂ (a - 1)) := by rw [hr1, hr2]
      _ = (r + 1) * (n - k - r - 1) *
            (Nat.choose (t + 2 * r) (t + r - 1) * Nat.choose N₂ (a - 1)) := by ring
  have hlin_shift :
      (r + 1) * (n - k - r - 1) + (r + 1) * (k + r + 1) = n * (r + 1) ∧
      (t + r) * a + (r + 1) * (k + r + 1) = (k - t + 1) * (2 * (r + 1) + t - 1) := by
    have hk_le_n : k + r + 1 ≤ n := by omega
    constructor
    · calc (r + 1) * (n - k - r - 1) + (r + 1) * (k + r + 1)
          = (r + 1) * ((n - k - r - 1) + (k + r + 1)) := (Nat.mul_add _ _ _).symm
        _ = (r + 1) * n := by congr 1; omega
        _ = n * (r + 1) := Nat.mul_comm _ _
    · have hkt_split : k - t + 1 = a + (r + 1) := by omega
      have hkr_split : k + r + 1 = a + (t + 2 * r + 1) := by omega
      have h2r_eq : 2 * (r + 1) + t - 1 = t + 2 * r + 1 := by omega
      rw [hkt_split, hkr_split, h2r_eq]
      ring
  have hC0_le_C1 : C0 ≤ C1 ↔ n * (r + 1) ≤ (k - t + 1) * (2 * (r + 1) + t - 1) := by
    constructor
    · intro hle
      have hm := Nat.mul_le_mul_left ((t + r) * a) hle
      rw [hratio_C0] at hm
      have hc := Nat.le_of_mul_le_mul_right hm hC1_pos
      have hadd := Nat.add_le_add_right hc ((r + 1) * (k + r + 1))
      rwa [hlin_shift.1, hlin_shift.2] at hadd
    · intro hle
      rw [← hlin_shift.1, ← hlin_shift.2] at hle
      have hc : (r + 1) * (n - k - r - 1) ≤ (t + r) * a := by omega
      have hm : (t + r) * a * C0 ≤ (t + r) * a * C1 := by
        rw [hratio_C0]; exact Nat.mul_le_mul_right C1 hc
      exact Nat.le_of_mul_le_mul_left hm htr_pos
  have hC1_le_C0 : C1 ≤ C0 ↔ (k - t + 1) * (2 * (r + 1) + t - 1) ≤ n * (r + 1) := by
    constructor
    · intro hle
      have hm := Nat.mul_le_mul_left ((t + r) * a) hle
      rw [hratio_C0] at hm
      have hc := Nat.le_of_mul_le_mul_right hm hC1_pos
      have hadd := Nat.add_le_add_right hc ((r + 1) * (k + r + 1))
      rwa [hlin_shift.1, hlin_shift.2] at hadd
    · intro hle
      rw [← hlin_shift.1, ← hlin_shift.2] at hle
      have hc : (t + r) * a ≤ (r + 1) * (n - k - r - 1) := by omega
      have hm : (t + r) * a * C1 ≤ (t + r) * a * C0 := by
        rw [hratio_C0]; exact Nat.mul_le_mul_right C1 hc
      exact Nat.le_of_mul_le_mul_left hm htr_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [← hC0_le_C1]; omega
  · rw [← hC1_le_C0]; omega
  · constructor
    · intro hEq
      have h1 : C0 ≤ C1 := by omega
      have h2 : C1 ≤ C0 := by omega
      have := hC0_le_C1.mp h1; have := hC1_le_C0.mp h2; omega
    · intro hEq
      have h1 := hC0_le_C1.mpr (le_of_eq hEq)
      have h2 := hC1_le_C0.mpr (le_of_eq hEq.symm)
      omega

/-- **Global `akFamily` Upper Bound Theorem (`ak97_exists_optimal_r`):**
For every `1 ≤ t ≤ k` and `2 * k < n + t` (i.e. `n ≥ 2 * k - t + 1`), there exists a valid
parameter `r₀ ≤ k - t` with `t + 2 * r₀ ≤ n` such that every `t`-intersecting `k`-uniform family
`F` on `Fin n` satisfies `F.card ≤ akSize n k t r₀ = (akFamily n k t r₀).card`. -/
theorem ak97_exists_optimal_r {n k t : Nat} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t) :
    ∃ r₀ : Nat,
      r₀ ≤ k - t ∧
      t + 2 * r₀ ≤ n ∧
      ∀ F : Finset (Finset (Fin n)), IsUniformTIntersecting n k t F →
        F.card ≤ akSize n k t r₀ := by
  by_cases hbound : n + t = 2 * k + 1
  · have hn_eq : n = 2 * k - t + 1 := by omega
    refine ⟨k - t, le_refl _, by omega, fun F hF => ?_⟩
    obtain ⟨hle, hak_eq⟩ := ak97_boundary_two_k_sub_t_add_one ht htk hn_eq F hF
    rwa [hak_eq]
  · by_cases ht1 : t = 1
    · subst ht1
      refine ⟨0, Nat.zero_le _, by omega, fun F hF => ?_⟩
      have hekr := erdos_ko_rado_uniform_t1 htk (by omega) F hF
      have hak0 : akSize n k 1 0 = Nat.choose (n - 1) (k - 1) := by
        dsimp only [akSize]
        have hfilt : ((Finset.Icc (1 + 0) (1 + 2 * 0)).filter fun i => i ≤ k) = {1} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hfilt, Finset.sum_singleton]
        simp
      rwa [hak0]
    · obtain ⟨r₀, hr₀_le, hlen2, _, hbound_all⟩ :=
        ak97_complement_duality_collapse (n := n) (by omega) htk (by omega)
      exact ⟨r₀, hr₀_le, by omega, hbound_all⟩

/-- **Ahlswede–Khachatrian (`1997`) Complete Uniform `t`-Intersection Theorem
(`ak97_complete_intersect`):**
Covers the entire `(n, k, t)` parameter space (`1 ≤ t ≤ k ≤ n`):
1. **Mandatory Trivial Small-`n` Guard (`n + t ≤ 2 * k`, including `n < 2 * k - t`):**
   Every `k`-uniform `t`-intersecting family `F` on `Fin n` satisfies `F.card ≤ Nat.choose n k`,
   attained by `(Finset.univ : Finset (Fin n)).powersetCard k`.
2. **Non-Trivial Regimes (`2 * k < n + t`, i.e. `n ≥ 2 * k - t + 1`) Across All `r ≥ 0`:**
   For EVERY `r ≤ k - t` with `t + 2 * r ≤ n` satisfying the Ahlswede–Khachatrian interval bounds
   `n * r ≤ (k - t + 1) * (2 * r + t - 1)` and
   `(r = k - t ∨ (k - t + 1) * (2 * (r + 1) + t - 1) ≤ n * (r + 1))`,
   `akFamily n k t r` is `k`-uniform `t`-intersecting of exact size `akSize n k t r`, and **every**
   `k`-uniform `t`-intersecting family `F` on `Fin n` satisfies `F.card ≤ akSize n k t r`.
3. **Exact Boundary Ties:**
   Whenever `r + 1 ≤ k - t`, `t + 2 * (r + 1) ≤ n`, and
   `n * (r + 1) = (k - t + 1) * (2 * (r + 1) + t - 1)`, both `akFamily n k t r` and
   `akFamily n k t (r + 1)` attain the exact maximum `akSize n k t r = akSize n k t (r + 1)`. -/
theorem ak97_complete_intersect {n k t : Nat} (ht : 1 ≤ t) (htk : t ≤ k) :
    -- (1) Trivial regime `n + t ≤ 2 * k` (`n ≤ 2k - t`, including `n < 2k - t`):
    (n + t ≤ 2 * k →
      IsUniformTIntersecting n k t ((Finset.univ : Finset (Fin n)).powersetCard k) ∧
      ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k ∧
      ∀ F : Finset (Finset (Fin n)), IsUniformTIntersecting n k t F → F.card ≤ Nat.choose n k) ∧
    -- (2) Non-trivial regimes `2 * k < n + t` (`n ≥ 2k - t + 1`) for every `r ≥ 0`:
    (2 * k < n + t →
      ∀ r : Nat, r ≤ k - t → t + 2 * r ≤ n →
        n * r ≤ (k - t + 1) * (2 * r + t - 1) →
        (r = k - t ∨ (k - t + 1) * (2 * (r + 1) + t - 1) ≤ n * (r + 1)) →
          IsUniformTIntersecting n k t (akFamily n k t r) ∧
          (akFamily n k t r).card = akSize n k t r ∧
          ∀ F : Finset (Finset (Fin n)), IsUniformTIntersecting n k t F →
            F.card ≤ akSize n k t r) ∧
    -- (3) Exact boundary ties `n * (r + 1) = (k - t + 1) * (2 * (r + 1) + t - 1)`:
    (2 * k < n + t →
      ∀ r : Nat, r + 1 ≤ k - t → t + 2 * (r + 1) ≤ n →
        n * (r + 1) = (k - t + 1) * (2 * (r + 1) + t - 1) →
          akSize n k t r = akSize n k t (r + 1)) := by
  refine ⟨fun htriv => ak97_trivial_small_n_max htriv, ?_, ?_⟩
  · intro hn r hr_le hlen hlo hhi
    refine ⟨akFamily_isUniformTIntersecting n k t r, card_akFamily_eq_akSize hlen, fun F hF => ?_⟩
    obtain ⟨r₀, hr₀_le, hlen0, hF_le⟩ := ak97_exists_optimal_r ht htk hn
    -- Show `akSize n k t r₀ ≤ akSize n k t r` by unimodality across `s < r` and `s > r`!
    have hclimb_up : ∀ d : Nat, d ≤ r → akSize n k t (r - d) ≤ akSize n k t r := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hdr
          have hd_le : d ≤ r := by omega
          have hprev := ih hd_le
          set s := r - (d + 1)
          have hs_succ : s + 1 = r - d := by omega
          have hs_le_r : s + 1 ≤ r := by omega
          -- Since `s + 1 ≤ r` and `n * r ≤ (k - t + 1) * (2 * r + t - 1)`,
          -- cross-multiplying `(t - 1) * (s + 1) ≤ (t - 1) * r` yields
          -- `n * (s + 1) ≤ (k - t + 1) * (2 * (s + 1) + t - 1)`!
          have hstep_ineq : n * (s + 1) ≤ (k - t + 1) * (2 * (s + 1) + t - 1) := by
            have hr_pos : 1 ≤ r := by omega
            have hm : (n * (s + 1)) * r ≤ ((k - t + 1) * (2 * (s + 1) + t - 1)) * r := by
              calc (n * (s + 1)) * r = (n * r) * (s + 1) := by ring
                _ ≤ ((k - t + 1) * (2 * r + t - 1)) * (s + 1) :=
                    Nat.mul_le_mul_right (s + 1) hlo
                _ = (k - t + 1) * (2 * r * (s + 1) + (t - 1) * (s + 1)) := by
                    have hsplit : 2 * r + t - 1 = 2 * r + (t - 1) := by omega
                    rw [hsplit]; ring
                _ ≤ (k - t + 1) * (2 * r * (s + 1) + (t - 1) * r) :=
                    Nat.mul_le_mul_left _ (Nat.add_le_add_left
                      (Nat.mul_le_mul_left (t - 1) hs_le_r) _)
                _ = ((k - t + 1) * (2 * (s + 1) + t - 1)) * r := by
                    have hsplit : 2 * (s + 1) + t - 1 = 2 * (s + 1) + (t - 1) := by omega
                    rw [hsplit]; ring
            exact Nat.le_of_mul_le_mul_right hm hr_pos
          have hcmp := (akSize_step_comparison ht hn (by omega : s + 1 ≤ k - t)
            (by omega : t + 2 * (s + 1) ≤ n)).1.mpr hstep_ineq
          rw [hs_succ] at hcmp
          exact le_trans hcmp hprev
    have hclimb_down : ∀ d : Nat, r + d ≤ k - t → t + 2 * (r + d) ≤ n →
        akSize n k t (r + d) ≤ akSize n k t r := by
      intro d
      induction d with
      | zero => intro _ _; simp
      | succ d ih =>
          intro hrd_le hlen_rd
          have hprev := ih (by omega) (by omega)
          set u := r + d
          have hu_ge : r + 1 ≤ u + 1 := by omega
          have hr_lt_kt : r < k - t := by omega
          have hhi' : (k - t + 1) * (2 * (r + 1) + t - 1) ≤ n * (r + 1) :=
            hhi.resolve_left (Nat.ne_of_lt hr_lt_kt)
          have hstep_ineq : (k - t + 1) * (2 * (u + 1) + t - 1) ≤ n * (u + 1) := by
            have hm : ((k - t + 1) * (2 * (u + 1) + t - 1)) * (r + 1) ≤
                (n * (u + 1)) * (r + 1) := by
              calc ((k - t + 1) * (2 * (u + 1) + t - 1)) * (r + 1)
                  = (k - t + 1) * (2 * (u + 1) * (r + 1) + (t - 1) * (r + 1)) := by
                    have hsplit : 2 * (u + 1) + t - 1 = 2 * (u + 1) + (t - 1) := by omega
                    rw [hsplit]; ring
                _ ≤ (k - t + 1) * (2 * (u + 1) * (r + 1) + (t - 1) * (u + 1)) :=
                    Nat.mul_le_mul_left _ (Nat.add_le_add_left
                      (Nat.mul_le_mul_left (t - 1) hu_ge) _)
                _ = ((k - t + 1) * (2 * (r + 1) + t - 1)) * (u + 1) := by
                    have hsplit : 2 * (r + 1) + t - 1 = 2 * (r + 1) + (t - 1) := by omega
                    rw [hsplit]; ring
                _ ≤ (n * (r + 1)) * (u + 1) := Nat.mul_le_mul_right (u + 1) hhi'
                _ = (n * (u + 1)) * (r + 1) := by ring
            exact Nat.le_of_mul_le_mul_right hm (Nat.succ_pos r)
          have hcmp := (akSize_step_comparison ht hn (by omega : u + 1 ≤ k - t)
            (by omega : t + 2 * (u + 1) ≤ n)).2.1.mpr hstep_ineq
          have hu_succ : u + 1 = r + (d + 1) := by omega
          rw [← hu_succ]
          exact le_trans hcmp hprev
    have hr₀_le_r : akSize n k t r₀ ≤ akSize n k t r := by
      by_cases hle : r₀ ≤ r
      · have h := hclimb_up (r - r₀) (Nat.sub_le r r₀)
        rwa [show r - (r - r₀) = r₀ by omega] at h
      · have h := hclimb_down (r₀ - r) (by omega) (by omega)
        rwa [show r + (r₀ - r) = r₀ by omega] at h
    exact le_trans (hF_le F hF) hr₀_le_r
  · intro hn r hr hlen hEq
    exact (akSize_step_comparison ht hn hr hlen).2.2.mpr hEq

end PNP.AhlswedeKhachatrian97CompleteIntersect
