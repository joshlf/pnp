/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore
import PNP.DCM20DDNNFRectangleCoverCore

/-!
# Linear-Order Boolean Functions & Self-Contained General `DNNF` Balanced Rectangle Covers

This module provides the combinatorial and knowledge-compilation foundation for formalizing
Ronald de Haan, *"Expressing Linear Orders Requires Exponential-Size DNNFs"* (`arXiv:1807.06397v3`,
May 2019, `CC-BY`) directly over the concrete arbitrary-arity `NNF` DAGs of
`PNP.DM02KnowledgeCompilationMapCore` and combinatorial rectangles of
`PNP.DCM20DDNNFRectangleCoverCore`:

1. **Unordered Pair Indexing, Oriented Variables, `lin_n`, and `3CNF` Encoding (`Def 1`, `Obs 2`):**
   - Exact triangular-number bijection (`pairIdx` / `unpairIdx`) between unordered distinct pairs
     `i < j` in `Fin n` and `Fin (numPairs n)` (`numPairs n = n * (n - 1) / 2`), together with the
     canonical orientation helper `orientedVar` / `evalOriented` (`x_{j,i} := ¬x_{i,j}` for
     `j < i`).
   - Exact Boolean function `linRel n` expressing strict linear orders over `Fin n`, proved
     equivalent both to permutations `Equiv.Perm (Fin n)` and to strict linear order relations
     (`linRel_iff_exists_perm`, `linRel_iff_exists_strictLinearOrder`), with exact model count
     `modelCount (linRel n) = n!` (`linRel_modelCount_eq_factorial`) and an explicit `O(n^3)`
     `3CNF` representation (`lin3CNF`, `evalCNF_lin3CNF`, `lin3CNF_size_le`).
2. **Deduplication & Linear-Size Binarization of Arbitrary-Arity `DM02.IsDNNF`:**
   - `dedupDNNF` eliminates duplicate wires while preserving `IsDNNF`, evaluation, and vertex count
     with `(dedupDNNF G).edgeSize ≤ G.size * G.size`.
   - `binarizeDNNF` binarizes any arbitrary-arity non-deterministic `DM02.IsDNNF` into an
     arity-`≤ 2` `IsDNNF` of vertex count `≤ G.edgeSize` with identical semantics.
3. **Self-Contained General `IsDNNF` Balanced Rectangle Cover (`0` Black Boxes):**
   - Replaces the external citation to Bova, Capelli, Mengel, and Slivovsky (`IJCAI 2016`,
     Proposition 2) internally via the upward `orNode`-pruned context circuit `filterTo u G`,
     which sets heavy vertex `u` to `const true` and prunes `orNode` children not reaching `u`.
   - Even in the presence of overlapping non-deterministic `orNode` branches, multi-path diamond
     DAGs, unsatisfiable branches, and empty `orNode []`, `varsAt (filterTo u G).nodes w` is
     strictly disjoint from `varsAt G.nodes u`, yielding a balanced rectangle cover of size
     `≤ (binarizeDNNF G).size ≤ G.edgeSize` (`dnnf_balanced_rect_cover`) and also `≤ G.size ^ 2`
     (`dnnf_balanced_rect_cover_of_size`) with zero determinism assumption.
4. **Concrete Overlapping Non-Deterministic `orNode` & Diamond Witness (`n = 3`):**
   - `overlapWitnessDNNF3` exhibits a non-deterministic `IsDNNF` (`¬IsDeterministic`) with
     overlapping `orNode` siblings sharing variables, diamond reuse, and an empty `orNode []`,
     verifying `filterTo` disjointness and balanced cover extraction.
-/

set_option autoImplicit false

namespace PNP.DeHaan18DNNFRectCoverCore

open PNP.DM02KnowledgeCompilationMapCore
open PNP.DCM20DDNNFRectangleCoverCore

/-! ## Section 1: Unordered Pair Indexing, `orientedVar`, `linRel` (`Def 1`), & `lin3CNF` (`Obs 2`) -/

/-- Local elementwise congruence for `List.all`. -/
private theorem listAllCongr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Local elementwise congruence for `List.any`. -/
private theorem listAnyCongr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Number of unordered distinct pairs `n * (n - 1) / 2` in an `n`-element set. -/
def numPairs (n : Nat) : Nat :=
  n * (n - 1) / 2

/-- Twice `numPairs n` equals `n * (n - 1)` because one of `n`, `n - 1` is even. -/
theorem two_mul_numPairs (n : Nat) : 2 * numPairs n = n * (n - 1) := by
  unfold numPairs
  cases n with
  | zero => rfl
  | succ m =>
    have heven : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    simpa [Nat.succ_sub_one] using Nat.mul_div_cancel' heven

/-- Triangular recurrence `numPairs (n + 1) = numPairs n + n`. -/
theorem numPairs_succ (n : Nat) : numPairs (n + 1) = numPairs n + n := by
  have h1 := two_mul_numPairs (n + 1)
  have h2 := two_mul_numPairs n
  cases n with
  | zero => rfl
  | succ m =>
    simp only [Nat.succ_sub_one] at h1 h2
    have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    omega

/-- Monotonicity of `numPairs`. -/
theorem numPairs_mono {a b : Nat} (h : a ≤ b) : numPairs a ≤ numPairs b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => rw [numPairs_succ]; omega

/-- Canonical triangular-number index `numPairs j + i` for an ordered pair `i < j < n`. -/
def pairIdx {n : Nat} (i j : Fin n) (h : i.val < j.val) : Fin (numPairs n) :=
  ⟨numPairs j.val + i.val, by
    have h1 : numPairs j.val + i.val < numPairs (j.val + 1) := by rw [numPairs_succ]; omega
    exact Nat.lt_of_lt_of_le h1 (numPairs_mono j.isLt)⟩

/-- Computable inverse decoding a pair index `k : Fin (numPairs n)` back to `i < j < n`. -/
def unpairIdx : (n : Nat) → Fin (numPairs n) → {p : Fin n × Fin n // p.1.val < p.2.val}
  | 0, k => absurd k.isLt (by simp [numPairs])
  | n + 1, k =>
    if hlt : k.val < numPairs n then
      let res := unpairIdx n ⟨k.val, hlt⟩
      ⟨(⟨res.1.1.val, Nat.lt_succ_of_lt res.1.1.isLt⟩,
        ⟨res.1.2.val, Nat.lt_succ_of_lt res.1.2.isLt⟩), res.2⟩
    else
      ⟨(⟨k.val - numPairs n, by have hk : k.val < numPairs n + n := numPairs_succ n ▸ k.isLt; omega⟩,
        ⟨n, Nat.lt_succ_self n⟩),
        by dsimp only; have hk : k.val < numPairs n + n := numPairs_succ n ▸ k.isLt; omega⟩

/-- Left inverse: `unpairIdx` recovers `(i, j)` from `pairIdx i j h`. -/
theorem unpairIdx_pairIdx {n : Nat} (i j : Fin n) (h : i.val < j.val) :
    (unpairIdx n (pairIdx i j h)).1 = (i, j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold unpairIdx
    by_cases hjm : j.val < m
    · have hlt : (pairIdx i j h).val < numPairs m := by
        dsimp only [pairIdx]
        have h1 : numPairs j.val + i.val < numPairs (j.val + 1) := by rw [numPairs_succ]; omega
        exact Nat.lt_of_lt_of_le h1 (numPairs_mono hjm)
      simp only [hlt, ↓reduceDIte]
      have hrec' : (unpairIdx m ⟨(pairIdx i j h).val, hlt⟩).1 =
          (⟨i.val, Nat.lt_trans h hjm⟩, ⟨j.val, hjm⟩) :=
        ih ⟨i.val, Nat.lt_trans h hjm⟩ ⟨j.val, hjm⟩ h
      apply Prod.ext <;> apply Fin.ext
      · exact congrArg (fun p => p.1.val) hrec'
      · exact congrArg (fun p => p.2.val) hrec'
    · have hjeq : j.val = m := by omega
      have hnotlt : ¬((pairIdx i j h).val < numPairs m) := by
        dsimp only [pairIdx]; rw [hjeq]; omega
      simp only [hnotlt, ↓reduceDIte]
      apply Prod.ext <;> apply Fin.ext
      · dsimp only [pairIdx]; rw [hjeq]; omega
      · exact hjeq.symm

/-- Right inverse: `pairIdx` applied to `unpairIdx n k` returns `k`. -/
theorem pairIdx_unpairIdx (n : Nat) (k : Fin (numPairs n)) :
    let res := unpairIdx n k
    pairIdx res.1.1 res.1.2 res.2 = k := by
  induction n with
  | zero => exact absurd k.isLt (by simp [numPairs])
  | succ m ih =>
    dsimp only
    unfold unpairIdx
    by_cases hlt : k.val < numPairs m
    · simp only [hlt, ↓reduceDIte]
      have hrec := ih ⟨k.val, hlt⟩
      apply Fin.ext
      simpa [pairIdx] using congrArg Fin.val hrec
    · simp only [hlt, ↓reduceDIte]
      apply Fin.ext
      dsimp only [pairIdx]
      omega

/-- Injectivity of `pairIdx`. -/
theorem pairIdx_inj {n : Nat} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁.val < j₁.val) (h₂ : i₂.val < j₂.val)
    (heq : pairIdx i₁ j₁ h₁ = pairIdx i₂ j₂ h₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h := congrArg (fun k => (unpairIdx n k).1) heq
  rw [unpairIdx_pairIdx i₁ j₁ h₁, unpairIdx_pairIdx i₂ j₂ h₂] at h
  exact Prod.mk.inj h

/-- Unordered edge index for any distinct pair `i ≠ j` in `Fin n`. -/
def edgeIdx {n : Nat} (i j : Fin n) (h : i ≠ j) : Fin (numPairs n) :=
  if hlt : i.val < j.val then pairIdx i j hlt
  else pairIdx j i (by have := Fin.val_ne_of_ne h; omega)

/-- `edgeIdx` is symmetric in `i` and `j`. -/
theorem edgeIdx_symm {n : Nat} (i j : Fin n) (h : i ≠ j) :
    edgeIdx i j h = edgeIdx j i h.symm := by
  unfold edgeIdx
  by_cases hlt : i.val < j.val
  · have hnot : ¬(j.val < i.val) := by omega
    simp [hlt, hnot]
  · have hgt : j.val < i.val := by have := Fin.val_ne_of_ne h; omega
    simp [hlt, hgt]

/-- `edgeIdx` equals `pairIdx` when `i < j`. -/
theorem edgeIdx_of_lt {n : Nat} {i j : Fin n} (h : i ≠ j) (hlt : i.val < j.val) :
    edgeIdx i j h = pairIdx i j hlt := by
  simp [edgeIdx, hlt]

/-- `edgeIdx` equals `pairIdx j i` when `j < i`. -/
theorem edgeIdx_of_gt {n : Nat} {i j : Fin n} (h : i ≠ j) (hgt : j.val < i.val) :
    edgeIdx i j h = pairIdx j i hgt := by
  have hnot : ¬(i.val < j.val) := by omega
  simp [edgeIdx, hnot]

/-- Two unordered edges `edgeIdx i₁ j₁` and `edgeIdx i₂ j₂` coincide iff their endpoint pairs
agree up to swapping. -/
theorem edgeIdx_eq_iff {n : Nat} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    edgeIdx i₁ j₁ h₁ = edgeIdx i₂ j₂ h₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  constructor
  · intro heq
    unfold edgeIdx at heq
    split_ifs at heq with hlt1 hlt2 hlt2
    · exact Or.inl (pairIdx_inj hlt1 hlt2 heq)
    · rcases pairIdx_inj hlt1 _ heq with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rcases pairIdx_inj _ hlt2 heq with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rcases pairIdx_inj _ _ heq with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact edgeIdx_symm i₁ j₁ h₁

/-- Canonical oriented literal for `i ≺ j`: positive literal `x_{i,j}` when `i < j` and negated
literal `¬x_{j,i}` when `j < i`. Fixes the `x_{j,i}` orientation convention uniformly. -/
def orientedVar {n : Nat} (i j : Fin n) (h : i ≠ j) : Lit (numPairs n) :=
  (edgeIdx i j h, decide (i.val < j.val))

/-- Evaluates the oriented relation `i ≺_x j` under assignment `x : Fin (numPairs n) → Bool`. -/
def evalOriented {n : Nat} (x : Fin (numPairs n) → Bool) (i j : Fin n) (h : i ≠ j) : Bool :=
  evalLit (orientedVar i j h) x

/-- Evaluating `orientedVar` when `i < j` reads `x (pairIdx i j hlt)`. -/
theorem evalOriented_of_lt {n : Nat} (x : Fin (numPairs n) → Bool) {i j : Fin n}
    (h : i ≠ j) (hlt : i.val < j.val) :
    evalOriented x i j h = x (pairIdx i j hlt) := by
  simp [evalOriented, orientedVar, evalLit, hlt, edgeIdx_of_lt h hlt]

/-- Evaluating `orientedVar` when `j < i` reads `!(x (pairIdx j i hgt))`. -/
theorem evalOriented_of_gt {n : Nat} (x : Fin (numPairs n) → Bool) {i j : Fin n}
    (h : i ≠ j) (hgt : j.val < i.val) :
    evalOriented x i j h = !(x (pairIdx j i hgt)) := by
  have hnot : ¬(i.val < j.val) := by omega
  simp [evalOriented, orientedVar, evalLit, hnot, edgeIdx_of_gt h hgt]

/-- Antisymmetry / totality of `evalOriented`: reversing `(i, j)` negates the truth value. -/
theorem evalOriented_symm {n : Nat} (x : Fin (numPairs n) → Bool) (i j : Fin n) (h : i ≠ j) :
    evalOriented x j i h.symm = !(evalOriented x i j h) := by
  by_cases hlt : i.val < j.val
  · rw [evalOriented_of_lt x h hlt, evalOriented_of_gt x h.symm hlt]
  · have hgt : j.val < i.val := by have := Fin.val_ne_of_ne h; omega
    rw [evalOriented_of_gt x h hgt, evalOriented_of_lt x h.symm hgt, Bool.not_not]

/-- **`Definition 1` (`DeHaan18` — `lin_n`):** computable Boolean function on `numPairs n`
variables that accepts an assignment `x` iff its oriented tournament relation `evalOriented x`
is transitive (hence a strict linear order on `Fin n`). -/
def linRel (n : Nat) (x : Fin (numPairs n) → Bool) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      (List.finRange n).all fun k =>
        if hij : i ≠ j then
          if hjk : j ≠ k then
            if hik : i ≠ k then
              !(evalOriented x i j hij) || !(evalOriented x j k hjk) || evalOriented x i k hik
            else true
          else true
        else true

/-- Characterization of `linRel n x = true` as transitivity of `evalOriented x`. -/
theorem linRel_eq_true_iff {n : Nat} (x : Fin (numPairs n) → Bool) :
    linRel n x = true ↔
      ∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        evalOriented x i j hij = true → evalOriented x j k hjk = true →
          evalOriented x i k hik = true := by
  unfold linRel
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i j k hij hjk hik h1 h2
    have hijk := h i j k
    split_ifs at hijk
    rw [h1, h2] at hijk
    simpa using hijk
  · intro h i j k
    split_ifs with hij hjk hik
    · cases h1 : evalOriented x i j hij
      · simp
      · cases h2 : evalOriented x j k hjk
        · simp
        · simp [h i j k hij hjk hik h1 h2]
    · rfl
    · rfl
    · rfl

/-- Encodes a permutation `σ : Equiv.Perm (Fin n)` (interpreting `σ i` as the rank of `i`) as the
truth assignment `x_{i,j} = decide (σ i < σ j)` on `Fin (numPairs n)`. -/
def permToAssign {n : Nat} (σ : Equiv.Perm (Fin n)) : Fin (numPairs n) → Bool :=
  fun k =>
    let p := (unpairIdx n k).1
    decide ((σ p.1).val < (σ p.2).val)

/-- Evaluating `evalOriented (permToAssign σ) i j h` tests `(σ i).val < (σ j).val`. -/
theorem evalOriented_permToAssign {n : Nat} (σ : Equiv.Perm (Fin n)) (i j : Fin n) (h : i ≠ j) :
    evalOriented (permToAssign σ) i j h = decide ((σ i).val < (σ j).val) := by
  have hne : (σ i).val ≠ (σ j).val := Fin.val_ne_of_ne (σ.injective.ne h)
  by_cases hlt : i.val < j.val
  · rw [evalOriented_of_lt _ h hlt]
    unfold permToAssign
    rw [unpairIdx_pairIdx i j hlt]
  · have hgt : j.val < i.val := by have := Fin.val_ne_of_ne h; omega
    rw [evalOriented_of_gt _ h hgt]
    unfold permToAssign
    rw [unpairIdx_pairIdx j i hgt]
    apply Bool.eq_iff_iff.2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

/-- Every permutation produces a model of `linRel n`. -/
theorem linRel_permToAssign {n : Nat} (σ : Equiv.Perm (Fin n)) :
    linRel n (permToAssign σ) = true := by
  rw [linRel_eq_true_iff]
  intro i j k hij hjk hik h1 h2
  rw [evalOriented_permToAssign] at h1 h2 ⊢
  simp only [decide_eq_true_eq] at h1 h2 ⊢
  exact Nat.lt_trans h1 h2

/-- In-degree (number of elements strictly preceding `i`) under `evalOriented x`. -/
def rankAt {n : Nat} (x : Fin (numPairs n) → Bool) (i : Fin n) : Nat :=
  (Finset.univ.filter fun j : Fin n =>
    if h : j ≠ i then evalOriented x j i h = true else False).card

/-- `rankAt x i` is always strictly less than `n` because `i` does not precede itself. -/
theorem rankAt_lt {n : Nat} (x : Fin (numPairs n) → Bool) (i : Fin n) : rankAt x i < n := by
  unfold rankAt
  have hsub : (Finset.univ.filter fun j : Fin n =>
      if h : j ≠ i then evalOriented x j i h = true else False) ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ j⟩
    intro hji; subst hji; simp at hj
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  omega

/-- For any model `x` of `linRel n`, `i ≺_x j` strictly increases `rankAt x`. -/
theorem rankAt_lt_of_evalOriented {n : Nat} {x : Fin (numPairs n) → Bool}
    (hx : linRel n x = true) {i j : Fin n} (hij : i ≠ j)
    (hprec : evalOriented x i j hij = true) :
    rankAt x i < rankAt x j := by
  have htrans := (linRel_eq_true_iff x).1 hx
  unfold rankAt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    split_ifs at hk with hki
    split_ifs with hkj
    · exact htrans k i j hki hij hkj hk hprec
    · exfalso
      have hkeq : k = j := not_ne_iff.1 hkj
      subst hkeq
      rw [evalOriented_symm x i k hij, hprec] at hk
      simp at hk
  · intro heq
    have hiMem : i ∈ Finset.univ.filter (fun k : Fin n =>
        if h : k ≠ j then evalOriented x k j h = true else False) := by
      simp [hij, hprec]
    rw [← heq] at hiMem
    simp at hiMem

/-- `permToAssign` is injective: distinct permutations induce distinct pairwise-order assignments. -/
theorem permToAssign_injective (n : Nat) : Function.Injective (@permToAssign n) := by
  intro σ₁ σ₂ hEq
  have hord : ∀ i j : Fin n, (σ₁ i).val < (σ₁ j).val ↔ (σ₂ i).val < (σ₂ j).val := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have h1 := evalOriented_permToAssign σ₁ i j hij
      have h2 := evalOriented_permToAssign σ₂ i j hij
      rw [hEq] at h1
      have hdec := h1.symm.trans h2
      simpa using congrArg (· = true) hdec
  ext i
  have hcard : ∀ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter fun j : Fin n => (σ j).val < (σ i).val).card = (σ i).val := by
    intro σ
    have hbij : (Finset.univ.filter fun j : Fin n => (σ j).val < (σ i).val).card =
        (Finset.univ.filter fun k : Fin n => k.val < (σ i).val).card := by
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · intro j₁ _ j₂ _ h; exact σ.injective h
      · intro k hk
        refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa using hk
    rw [hbij]
    have hbij2 : (Finset.univ.filter fun k : Fin n => k.val < (σ i).val).card =
        (Finset.range (σ i).val).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.2 hk
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro m hm
        have hmLt : m < (σ i).val := Finset.mem_range.1 hm
        exact ⟨⟨m, Nat.lt_trans hmLt (σ i).isLt⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmLt, rfl⟩
    rw [hbij2, Finset.card_range]
  have hfilt : (Finset.univ.filter fun j : Fin n => (σ₁ j).val < (σ₁ i).val) =
      (Finset.univ.filter fun j : Fin n => (σ₂ j).val < (σ₂ i).val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hord j i
  have hv := (hcard σ₁).symm.trans ((congrArg Finset.card hfilt).trans (hcard σ₂))
  exact hv

/-- **`Definition 1` Equivalence (Permutations):** `linRel n x = true` iff `x` is the pairwise
comparison vector of some permutation `σ : Equiv.Perm (Fin n)`. -/
theorem linRel_iff_exists_perm {n : Nat} (x : Fin (numPairs n) → Bool) :
    linRel n x = true ↔ ∃ σ : Equiv.Perm (Fin n), permToAssign σ = x := by
  constructor
  · intro hx
    let f : Fin n → Fin n := fun i => ⟨rankAt x i, rankAt_lt x i⟩
    have hf_mono : ∀ i j (hij : i ≠ j), evalOriented x i j hij = true → (f i).val < (f j).val :=
      fun i j hij h => rankAt_lt_of_evalOriented hx hij h
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      cases hval : evalOriented x i j hne
      · have hrev : evalOriented x j i (Ne.symm hne) = true := by
          rw [evalOriented_symm x i j hne, hval]; rfl
        have hlt := hf_mono j i (Ne.symm hne) hrev
        rw [hij] at hlt; exact Nat.lt_irrefl _ hlt
      · have hlt := hf_mono i j hne hval
        rw [hij] at hlt; exact Nat.lt_irrefl _ hlt
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
    refine ⟨σ, ?_⟩
    funext k
    rcases hk : unpairIdx n k with ⟨⟨i, j⟩, hij⟩
    have hkEq : k = pairIdx i j hij := by
      have hpu := pairIdx_unpairIdx n k
      dsimp only at hpu
      rw [hk] at hpu
      exact hpu.symm
    have hne : i ≠ j := fun heq => by subst heq; exact Nat.lt_irrefl _ hij
    rw [hkEq]
    have h1 := evalOriented_permToAssign σ i j hne
    rw [evalOriented_of_lt _ hne hij] at h1
    rw [h1]
    have h2 : evalOriented x i j hne = x (pairIdx i j hij) := evalOriented_of_lt x hne hij
    rw [← h2]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    constructor
    · intro hlt
      cases hev : evalOriented x i j hne
      · exfalso
        have hrev : evalOriented x j i hne.symm = true := by
          rw [evalOriented_symm x i j hne, hev]; rfl
        have hlt2 : (σ j).val < (σ i).val := hf_mono j i hne.symm hrev
        omega
      · rfl
    · intro hev; exact hf_mono i j hne hev
  · rintro ⟨σ, rfl⟩
    exact linRel_permToAssign σ

/-- **`Definition 1` Equivalence (Strict Linear Orders):** `linRel n x = true` iff there exists an
irreflexive, transitive, total binary relation `r` on `Fin n` matching `x` on every `i < j`. -/
theorem linRel_iff_exists_strictLinearOrder {n : Nat} (x : Fin (numPairs n) → Bool) :
    linRel n x = true ↔
      ∃ r : Fin n → Fin n → Prop,
        (∀ a, ¬r a a) ∧
        (∀ a b c, r a b → r b c → r a c) ∧
        (∀ a b, a ≠ b → r a b ∨ r b a) ∧
        ∀ (i j : Fin n) (h : i.val < j.val), x (pairIdx i j h) = true ↔ r i j := by
  constructor
  · intro hx
    rcases (linRel_iff_exists_perm x).1 hx with ⟨σ, rfl⟩
    refine ⟨fun a b => (σ a).val < (σ b).val, fun a => Nat.lt_irrefl _,
      fun a b c => Nat.lt_trans, ?_, ?_⟩
    · intro a b hab
      have hne : (σ a).val ≠ (σ b).val := Fin.val_ne_of_ne (σ.injective.ne hab)
      omega
    · intro i j hij
      unfold permToAssign
      rw [unpairIdx_pairIdx i j hij]
      simp
  · rintro ⟨r, hirr, htrans, htot, hmatch⟩
    have hasym : ∀ a b, r a b → ¬r b a := fun a b hab hba => hirr a (htrans a b a hab hba)
    have hev : ∀ (i j : Fin n) (hij : i ≠ j), evalOriented x i j hij = true ↔ r i j := by
      intro i j hij
      by_cases hlt : i.val < j.val
      · rw [evalOriented_of_lt x hij hlt]; exact hmatch i j hlt
      · have hgt : j.val < i.val := by have := Fin.val_ne_of_ne hij; omega
        rw [evalOriented_of_gt x hij hgt]
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        have hm := hmatch j i hgt
        constructor
        · intro hn
          rcases htot i j hij with h | h
          · exact h
          · exact absurd (hm.2 h) hn
        · intro h heq; exact hasym i j h (hm.1 heq)
    rw [linRel_eq_true_iff]
    intro i j k hij hjk hik h1 h2
    exact (hev i k hik).2 (htrans i j k ((hev i j hij).1 h1) ((hev j k hjk).1 h2))

/-- Exact model count of `linRel n`: `|Mod(lin_n)| = n!`. -/
theorem linRel_modelCount_eq_factorial (n : Nat) :
    modelCount (linRel n) = Nat.factorial n := by
  unfold modelCount modelSet
  have himg : (Finset.univ.filter fun x : Fin (numPairs n) → Bool => linRel n x = true) =
      Finset.univ.image (@permToAssign n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [linRel_iff_exists_perm]
  rw [himg, Finset.card_image_of_injective _ (permToAssign_injective n), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- Negates a signed propositional literal. -/
def flipLit {n : Nat} (l : Lit n) : Lit n :=
  (l.1, !l.2)

/-- Evaluating `flipLit l` negates `evalLit l`. -/
@[simp] theorem evalLit_flipLit {n : Nat} (l : Lit n) (x : Fin n → Bool) :
    evalLit (flipLit l) x = !(evalLit l x) := by
  cases l with | mk v pos => cases pos <;> simp [flipLit, evalLit]

/-- **`Observation 2` (`DeHaan18` — `O(n^3)` `3CNF` for `lin_n`):**
the explicit conjunction of transitivity 3-clauses `(¬x_{i,j} ∨ ¬x_{j,k} ∨ x_{i,k})` over all
pairwise distinct triples `(i, j, k)` in `Fin n`. -/
def lin3CNF (n : Nat) : CNF (numPairs n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).flatMap fun k =>
        if hij : i ≠ j then
          if hjk : j ≠ k then
            if hik : i ≠ k then
              [[flipLit (orientedVar i j hij), flipLit (orientedVar j k hjk),
                orientedVar i k hik]]
            else []
          else []
        else []

/-- Every clause of `lin3CNF n` has length exactly `3`. -/
theorem lin3CNF_is_3cnf (n : Nat) : ∀ c ∈ lin3CNF n, c.length = 3 := by
  intro c hc
  unfold lin3CNF at hc
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with ⟨i, j, k, hmem⟩
  split_ifs at hmem with hij hjk hik
  · simp only [List.mem_singleton] at hmem; subst hmem; rfl
  · simp at hmem
  · simp at hmem
  · simp at hmem

/-- `lin3CNF n` evaluates identically to `linRel n` on every assignment. -/
theorem evalCNF_lin3CNF (n : Nat) (x : Fin (numPairs n) → Bool) :
    evalCNF (lin3CNF n) x = linRel n x := by
  apply Bool.eq_iff_iff.2
  rw [linRel_eq_true_iff]
  unfold evalCNF lin3CNF
  simp only [List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro h i j k hij hjk hik h1 h2
    have hcl := h [flipLit (orientedVar i j hij), flipLit (orientedVar j k hjk),
      orientedVar i k hik] ⟨i, j, k, by simp [hij, hjk, hik]⟩
    simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_flipLit] at hcl
    change (!(evalOriented x i j hij) || (!(evalOriented x j k hjk) ||
      evalOriented x i k hik)) = true at hcl
    rw [h1, h2] at hcl
    simpa using hcl
  · intro h c ⟨i, j, k, hmem⟩
    split_ifs at hmem with hij hjk hik
    · simp only [List.mem_singleton] at hmem; subst hmem
      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_flipLit]
      change (!(evalOriented x i j hij) || (!(evalOriented x j k hjk) ||
        evalOriented x i k hik)) = true
      cases h1 : evalOriented x i j hij
      · simp
      · cases h2 : evalOriented x j k hjk
        · simp
        · simp [h i j k hij hjk hik h1 h2]
    · simp at hmem
    · simp at hmem
    · simp at hmem

/-- Helper: length of `l.flatMap f` is at most `l.length * B` when every `f a` has length `≤ B`. -/
private theorem flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hB a (List.mem_cons_self ..)
    have h2 := ih fun b hb => hB b (List.mem_cons_of_mem _ hb)
    have hmul : (t.length + 1) * B = t.length * B + B := by ring
    omega

/-- Explicit `O(n^3)` size bound for `lin3CNF n`: `(lin3CNF n).size ≤ 1 + 4 * n^3`. -/
theorem lin3CNF_size_le (n : Nat) : (lin3CNF n).size ≤ 1 + 4 * n ^ 3 := by
  have hlen : (lin3CNF n).length ≤ n ^ 3 := by
    unfold lin3CNF
    have hpow : n * (n * n) = n ^ 3 := by ring
    rw [← hpow]
    refine (flatMap_length_le (List.finRange n) _ (n * n) fun i _ => ?_).trans
      (by simp [List.length_finRange])
    refine (flatMap_length_le (List.finRange n) _ n fun j _ => ?_).trans
      (by simp [List.length_finRange])
    refine (flatMap_length_le (List.finRange n) _ 1 fun k _ => ?_).trans
      (by simp [List.length_finRange])
    split_ifs <;> simp
  have hsum : ((lin3CNF n).map List.length).sum = 3 * (lin3CNF n).length := by
    have haux : ∀ L : List (Clause (numPairs n)), (∀ c ∈ L, c.length = 3) →
        (L.map List.length).sum = 3 * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons,
          hL a (List.mem_cons_self ..), ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))]
        omega
    exact haux (lin3CNF n) (lin3CNF_is_3cnf n)
  unfold CNF.size
  rw [hsum]
  omega

/-! ## Section 2: Non-Disjoint Balanced Covers, Deduplication, & General `IsDNNF` Binarization -/

/-- A list `R` of combinatorial rectangles is a (possibly overlapping) **rectangle cover** of `f`
if `f(x) = ⋁_{r ∈ R} r(x)` for all `x : Fin n → Bool`. -/
def IsRectCover {n : Nat} (f : (Fin n → Bool) → Bool) (R : List (CombRect n)) : Prop :=
  ∀ x : Fin n → Bool, f x = R.any fun r => r.eval x

/-- A (possibly overlapping) **balanced rectangle cover** of `f`. -/
def IsBalancedCover {n : Nat} (f : (Fin n → Bool) → Bool) (R : List (CombRect n)) : Prop :=
  IsRectCover f R ∧ ∀ r ∈ R, r.IsBalanced

/-- An arity-`≤ 2` general (non-deterministic) `DNNF` DAG over `n` Boolean variables. -/
def IsArityLeTwoDNNF {n : Nat} (G : NNF n) : Prop :=
  IsDNNF G ∧ IsArityLeTwo G

/-- Swaps the two blocks `(X1, X2)` and factors `(rho1, rho2)` of a `CombRect`. -/
def swapRect {n : Nat} (r : CombRect n) : CombRect n where
  X1 := r.X2
  X2 := r.X1
  disj := r.disj.symm
  union_eq := by rw [Finset.union_comm, r.union_eq]
  rho1 := r.rho2
  rho2 := r.rho1
  dep1 := r.dep2
  dep2 := r.dep1

/-- Swapping a rectangle preserves its Boolean evaluation identically. -/
@[simp] theorem swapRect_eval {n : Nat} (r : CombRect n) (x : Fin n → Bool) :
    (swapRect r).eval x = r.eval x := by
  simp [swapRect, CombRect.eval, Bool.and_comm]

/-- Swapping a balanced rectangle produces a balanced rectangle. -/
theorem swapRect_isBalanced {n : Nat} {r : CombRect n} (h : r.IsBalanced) :
    (swapRect r).IsBalanced :=
  r.isBalanced_X2 h

/-- Deduplicates the child wire list of a single `NNFNode`. -/
def dedupNode {n : Nat} : NNFNode n → NNFNode n
  | .const b => .const b
  | .lit v pos => .lit v pos
  | .andNode kids => .andNode kids.dedup
  | .orNode kids => .orNode kids.dedup

/-- Eliminates duplicate outgoing wires from every internal vertex of an `NNF` DAG without changing
its vertex count or indices. -/
def dedupDNNF {n : Nat} (G : NNF n) : NNF n :=
  ⟨G.nodes.map dedupNode, G.root⟩

/-- Helper: `(l.map (fun nd => nd.arity)).sum` bounded by `∑ i < l.length, i` when node `i` has
arity at most `i`. -/
private theorem sum_arity_le_triangular {n : Nat} (nodes : List (NNFNode n))
    (har : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → nd.arity ≤ i) :
    (nodes.map NNFNode.arity).sum ≤ numPairs nodes.length := by
  have haux : ∀ k ≤ nodes.length, ((nodes.take k).map NNFNode.arity).sum ≤ numPairs k := by
    intro k hk
    induction k with
    | zero => simp [numPairs]
    | succ m ih =>
      have hmLt : m < nodes.length := by omega
      have hget : nodes[m]? = some (nodes[m]'hmLt) := List.getElem?_eq_getElem hmLt
      have htake : nodes.take (m + 1) = nodes.take m ++ [nodes[m]'hmLt] := by
        rw [List.take_add_one, hget, Option.toList_some]
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        numPairs_succ]
      have h1 := ih (by omega)
      have h2 := har m (nodes[m]'hmLt) hget
      omega
  simpa [List.take_length] using haux nodes.length (Nat.le_refl _)

/-- **Deduplication Specification:** `dedupDNNF G` preserves `IsDNNF`, evaluation, variable sets,
and vertex count `G.size`, while guaranteeing `(dedupDNNF G).edgeSize ≤ G.size * G.size`. -/
theorem dedupDNNF_spec {n : Nat} {G : NNF n} (hG : IsDNNF G) :
    IsDNNF (dedupDNNF G) ∧
    (dedupDNNF G).size = G.size ∧
    (dedupDNNF G).edgeSize ≤ G.size * G.size ∧
    (∀ x : Fin n → Bool, evalNNF (dedupDNNF G) x = evalNNF G x) := by
  have hwf : WellFormed (dedupDNNF G) := by
    refine ⟨by simpa [dedupDNNF] using hG.1.1, fun i nd hnd c hc => ?_⟩
    simp only [dedupDNNF, List.getElem?_map] at hnd
    cases horig : G.nodes[i]? with
    | none => simp [horig] at hnd
    | some orig =>
      simp only [horig, Option.map_some, Option.some.injEq] at hnd; subst hnd
      cases orig with
      | const _ | lit _ _ => simp [dedupNode, NNFNode.children] at hc
      | andNode kids =>
        simp only [dedupNode, NNFNode.children, List.mem_dedup] at hc
        exact hG.1.2 i (.andNode kids) horig c hc
      | orNode kids =>
        simp only [dedupNode, NNFNode.children, List.mem_dedup] at hc
        exact hG.1.2 i (.orNode kids) horig c hc
  have hvars : ∀ w, varsAt (G.nodes.map dedupNode) w = varsAt G.nodes w := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      rw [varsAt, varsAt]
      simp only [List.getElem?_map]
      cases hnd : G.nodes[w]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode kids | orNode kids =>
          simp only [Option.map_some, dedupNode]
          ext v; simp only [mem_unionFinsets, List.mem_dedup]
          constructor <;> rintro ⟨c, hc, hv⟩
          · refine ⟨c, hc, ?_⟩
            by_cases hcw : c < w
            · simp only [hcw, ↓reduceDIte] at hv ⊢; rwa [ih c hcw] at hv
            · simp [hcw] at hv
          · refine ⟨c, hc, ?_⟩
            by_cases hcw : c < w
            · simp only [hcw, ↓reduceDIte] at hv ⊢; rwa [ih c hcw]
            · simp [hcw] at hv
  have heval : ∀ w x, evalAt (G.nodes.map dedupNode) x w = evalAt G.nodes x w := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro x
      rw [evalAt, evalAt]
      simp only [List.getElem?_map]
      cases hnd : G.nodes[w]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode kids =>
          simp only [Option.map_some, dedupNode]
          apply Bool.eq_iff_iff.2
          simp only [List.all_eq_true, List.mem_dedup]
          constructor <;> intro hall c hc
          · by_cases hcw : c < w
            · simp only [hcw, ↓reduceDIte]; rw [← ih c hcw x]; simpa [hcw] using hall c hc
            · have := hall c hc; simp [hcw] at this
          · by_cases hcw : c < w
            · simp only [hcw, ↓reduceDIte]; rw [ih c hcw x]; simpa [hcw] using hall c hc
            · have := hall c hc; simp [hcw] at this
        | orNode kids =>
          simp only [Option.map_some, dedupNode]
          apply Bool.eq_iff_iff.2
          simp only [List.any_eq_true, List.mem_dedup]
          constructor <;> rintro ⟨c, hc, hce⟩
          · refine ⟨c, hc, ?_⟩
            by_cases hcw : c < w
            · simp only [hcw, ↓reduceDIte] at hce ⊢; rwa [ih c hcw x] at hce
            · simp [hcw] at hce
          · refine ⟨c, hc, ?_⟩
            by_cases hcw : c < w
            · simp only [hcw, ↓reduceDIte] at hce ⊢; rwa [ih c hcw x]
            · simp [hcw] at hce
  have hdec : IsDecomposable (dedupDNNF G) := by
    intro i ks hnd p q hpq
    simp only [dedupDNNF, List.getElem?_map] at hnd
    cases horig : G.nodes[i]? with
    | none => simp [horig] at hnd
    | some orig =>
      simp only [horig, Option.map_some, Option.some.injEq] at hnd
      cases orig with
      | const _ | lit _ _ | orNode _ => simp [dedupNode] at hnd
      | andNode kids =>
        simp only [dedupNode, NNFNode.andNode.injEq] at hnd
        subst hnd
        simp only [dedupDNNF, hvars]
        have hnodup : kids.dedup.Nodup := List.nodup_dedup kids
        have hne : kids.dedup[p] ≠ kids.dedup[q] := by
          intro heq
          have hpqEq := (List.Nodup.getElem_inj_iff hnodup).1 heq
          omega
        have hpMem : kids.dedup[p] ∈ kids := (List.mem_dedup).1 (List.getElem_mem p.isLt)
        have hqMem : kids.dedup[q] ∈ kids := (List.mem_dedup).1 (List.getElem_mem q.isLt)
        rcases List.getElem_of_mem hpMem with ⟨p', hp', hpEq⟩
        rcases List.getElem_of_mem hqMem with ⟨q', hq', hqEq⟩
        rw [← hpEq, ← hqEq]
        have hpq' : p' ≠ q' := by
          intro h; subst h; exact hne (hpEq.symm.trans hqEq)
        rcases Nat.lt_or_gt_of_ne hpq' with hlt | hgt
        · exact hG.2 i kids horig ⟨p', hp'⟩ ⟨q', hq'⟩ hlt
        · exact (hG.2 i kids horig ⟨q', hq'⟩ ⟨p', hp'⟩ hgt).symm
  have harLe : ∀ (i : Nat) (nd : NNFNode n), (dedupDNNF G).nodes[i]? = some nd → nd.arity ≤ i := by
    intro i nd hnd
    have hch : ∀ c ∈ nd.children, c < i := hwf.2 i nd hnd
    simp only [dedupDNNF, List.getElem?_map] at hnd
    cases horig : G.nodes[i]? with
    | none => simp [horig] at hnd
    | some orig =>
      simp only [horig, Option.map_some, Option.some.injEq] at hnd; subst hnd
      cases orig with
      | const _ | lit _ _ => simp [dedupNode, NNFNode.arity]
      | andNode kids | orNode kids =>
        dsimp only [dedupNode, NNFNode.arity]
        have hnodup : kids.dedup.Nodup := List.nodup_dedup kids
        have hsub : kids.dedup.toFinset ⊆ Finset.range i := by
          intro c hc
          rw [List.mem_toFinset] at hc
          exact Finset.mem_range.2 (hch c hc)
        have hcard : kids.dedup.length = kids.dedup.toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
        rw [hcard]
        exact (Finset.card_le_card hsub).trans (by simp)
  have hedge : (dedupDNNF G).edgeSize ≤ G.size * G.size := by
    unfold NNF.edgeSize NNF.size
    have hlen : (dedupDNNF G).nodes.length = G.nodes.length := List.length_map ..
    have hsum := sum_arity_le_triangular (dedupDNNF G).nodes harLe
    rw [hlen] at hsum ⊢
    have h2 := two_mul_numPairs G.nodes.length
    have hpos : 1 ≤ G.nodes.length := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hG.1.1)
    have hsq : G.nodes.length + numPairs G.nodes.length ≤ G.nodes.length * G.nodes.length := by
      have hmul : G.nodes.length * (G.nodes.length - 1) + 2 * G.nodes.length ≤
          2 * (G.nodes.length * G.nodes.length) := by
        cases hV : G.nodes.length with
        | zero => omega
        | succ m =>
          simp only [Nat.succ_sub_one]
          nlinarith
      omega
    omega
  refine ⟨⟨hwf, hdec⟩, by simp [dedupDNNF, NNF.size], hedge, fun x => heval G.root x⟩

/-- Table-level invariant for append-only binarization of general (non-deterministic) `DM02.IsDNNF`
DAGs: well-formedness, decomposability, and arity `≤ 2`. -/
private structure DNNFBinInv {n : Nat} (nodes : List (NNFNode n)) : Prop where
  wf : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i
  dec : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.andNode ks) →
    ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q])
  ar : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → nd.arity ≤ 2

/-- Appending one arity-`≤ 2` decomposable node preserves `DNNFBinInv`. -/
private theorem DNNFBinInv.push {n : Nat} {nodes : List (NNFNode n)}
    (h : DNNFBinInv nodes) (nd : NNFNode n)
    (hchild : ∀ c ∈ nd.children, c < nodes.length)
    (har : nd.arity ≤ 2)
    (hdecNew : ∀ ks, nd = .andNode ks →
      ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q])) :
    DNNFBinInv (nodes ++ [nd]) := by
  have hgetEnd : (nodes ++ [nd])[nodes.length]? = some nd := by simp
  have hlt_or_eq : ∀ {i} {m}, (nodes ++ [nd])[i]? = some m →
      (i < nodes.length ∧ nodes[i]? = some m) ∨ (i = nodes.length ∧ m = nd) := by
    intro i m hm
    by_cases hi : i < nodes.length
    · left; rw [List.getElem?_append_left hi] at hm; exact ⟨hi, hm⟩
    · have hieq : i = nodes.length := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hm; cases hm
      subst hieq; rw [hgetEnd, Option.some.injEq] at hm
      exact Or.inr ⟨rfl, hm.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i m hm c hc
    rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.wf i m hm' c hc
    · exact hchild c hc
  · intro i ks hm p q hpq
    rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hpLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem q.isLt)) hi
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact h.dec i ks hm' p q hpq
    · have hpLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem p.isLt)
      have hqLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem q.isLt)
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact hdecNew ks hndEq.symm p q hpq
  · intro i m hm
    rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.ar i m hm'
    · exact har

/-- Specification of `foldBinAnd` under `DNNFBinInv`. -/
private theorem foldBinAnd_dnnf_spec {n : Nat} (nodes : List (NNFNode n)) (cur : Nat)
    (ks : List Nat) (hinv : DNNFBinInv nodes) (hcur : cur < nodes.length)
    (hks : ∀ c ∈ ks, c < nodes.length)
    (hdisjCur : ∀ c ∈ ks, Disjoint (varsAt nodes cur) (varsAt nodes c))
    (hdisjKs : ∀ p q : Fin ks.length, p.val < q.val →
      Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q])) :
    let res := foldBinAnd nodes cur ks
    (∃ ext, res.1 = nodes ++ ext ∧ ext.length = ks.length) ∧
    DNNFBinInv res.1 ∧
    res.2 < res.1.length ∧
    (∀ x, evalAt res.1 x res.2 = (evalAt nodes x cur && ks.all (evalAt nodes x))) ∧
    varsAt res.1 res.2 = varsAt nodes cur ∪ unionFinsets ks (varsAt nodes) := by
  induction ks generalizing nodes cur with
  | nil =>
    refine ⟨⟨[], by simp [foldBinAnd], rfl⟩, hinv, hcur, fun _ => by simp [foldBinAnd], ?_⟩
    simp [foldBinAnd, unionFinsets]
  | cons c rest ih =>
    let nd : NNFNode n := .andNode [cur, c]
    let nodes1 := nodes ++ [nd]
    let idx := nodes.length
    have hcLt : c < nodes.length := hks c (List.mem_cons_self ..)
    have hchild : ∀ d ∈ nd.children, d < nodes.length := by
      intro d hd; simp only [nd, NNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> assumption
    have hdecNew : ∀ l, nd = .andNode l →
        ∀ p q : Fin l.length, p.val < q.val → Disjoint (varsAt nodes l[p]) (varsAt nodes l[q]) := by
      intro l hl p q hpq
      dsimp only [nd] at hl; injection hl with hl'; subst hl'
      have hp0 : p = ⟨0, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      have hq1 : q = ⟨1, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      subst hp0; subst hq1; exact hdisjCur c (List.mem_cons_self ..)
    have hinv1 : DNNFBinInv nodes1 :=
      hinv.push nd hchild (by simp [nd, NNFNode.arity]) hdecNew
    have hgetIdx : nodes1[idx]? = some (.andNode [cur, c]) := by simp [nodes1, idx, nd]
    have hidxLt : idx < nodes1.length := by simp [nodes1, idx]
    have hevalIdx : ∀ x, evalAt nodes1 x idx = (evalAt nodes x cur && evalAt nodes x c) := by
      intro x; rw [evalAt_andNode hgetIdx hchild]; simp only [List.all_cons, List.all_nil, Bool.and_true]
      dsimp only [nodes1]
      rw [evalAt_append_prefix nodes [nd] x cur hcur, evalAt_append_prefix nodes [nd] x c hcLt]
    have hvarsIdx : varsAt nodes1 idx = varsAt nodes cur ∪ varsAt nodes c := by
      rw [varsAt_andNode hgetIdx hchild]
      simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      dsimp only [nodes1]
      rw [varsAt_append_prefix nodes [nd] cur hcur, varsAt_append_prefix nodes [nd] c hcLt]
    have hrestLt : ∀ d ∈ rest, d < nodes1.length := fun d hd => by
      have := hks d (List.mem_cons_of_mem _ hd); simp [nodes1]; omega
    have hdisjIdx : ∀ d ∈ rest, Disjoint (varsAt nodes1 idx) (varsAt nodes1 d) := by
      intro d hd
      have hdLt := hks d (List.mem_cons_of_mem _ hd)
      rw [hvarsIdx]
      change Disjoint (varsAt nodes cur ∪ varsAt nodes c) (varsAt (nodes ++ [nd]) d)
      rw [varsAt_append_prefix nodes [nd] d hdLt, Finset.disjoint_union_left]
      refine ⟨hdisjCur d (List.mem_cons_of_mem _ hd), ?_⟩
      rcases List.getElem_of_mem hd with ⟨k, hk, rfl⟩
      exact hdisjKs ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp)
    have hdisjRest : ∀ p q : Fin rest.length, p.val < q.val →
        Disjoint (varsAt nodes1 rest[p]) (varsAt nodes1 rest[q]) := by
      intro p q hpq
      have hpLt := hks _ (List.mem_cons_of_mem _ (List.getElem_mem p.isLt))
      have hqLt := hks _ (List.mem_cons_of_mem _ (List.getElem_mem q.isLt))
      change Disjoint (varsAt (nodes ++ [nd]) rest[p]) (varsAt (nodes ++ [nd]) rest[q])
      rw [varsAt_append_prefix nodes [nd] rest[p] hpLt, varsAt_append_prefix nodes [nd] rest[q] hqLt]
      exact hdisjKs ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩
        (by simpa using hpq)
    rcases ih nodes1 idx hinv1 hidxLt hrestLt hdisjIdx hdisjRest with
      ⟨⟨ext, hextEq, hextLen⟩, hinvRes, hresLt, hevRes, hvarsRes⟩
    refine ⟨⟨nd :: ext, ?_, by simp [hextLen]⟩, hinvRes, hresLt, ?_, ?_⟩
    · simp only [foldBinAnd]; rw [hextEq]; simp [nodes1]
    · intro x
      change evalAt (foldBinAnd nodes1 idx rest).1 x (foldBinAnd nodes1 idx rest).2 = _
      rw [hevRes x, hevalIdx x, List.all_cons, Bool.and_assoc]
      congr 2
      exact listAllCongr fun d hd =>
        evalAt_append_prefix nodes [nd] x d (hks d (List.mem_cons_of_mem _ hd))
    · change varsAt (foldBinAnd nodes1 idx rest).1 (foldBinAnd nodes1 idx rest).2 = _
      rw [hvarsRes, hvarsIdx]
      have hcongr : unionFinsets rest (varsAt nodes1) = unionFinsets rest (varsAt nodes) :=
        unionFinsets_congr fun d hd =>
          varsAt_append_prefix nodes [nd] d (hks d (List.mem_cons_of_mem _ hd))
      rw [hcongr]
      change (varsAt nodes cur ∪ varsAt nodes c) ∪ unionFinsets rest (varsAt nodes) =
        varsAt nodes cur ∪ (varsAt nodes c ∪ unionFinsets rest (varsAt nodes))
      exact Finset.union_assoc _ _ _

/-- Specification of `foldBinOr` under `DNNFBinInv` (no determinism hypothesis required). -/
private theorem foldBinOr_dnnf_spec {n : Nat} (nodes : List (NNFNode n)) (cur : Nat)
    (ks : List Nat) (hinv : DNNFBinInv nodes) (hcur : cur < nodes.length)
    (hks : ∀ c ∈ ks, c < nodes.length) :
    let res := foldBinOr nodes cur ks
    (∃ ext, res.1 = nodes ++ ext ∧ ext.length = ks.length) ∧
    DNNFBinInv res.1 ∧
    res.2 < res.1.length ∧
    (∀ x, evalAt res.1 x res.2 = (evalAt nodes x cur || ks.any (evalAt nodes x))) ∧
    varsAt res.1 res.2 = varsAt nodes cur ∪ unionFinsets ks (varsAt nodes) := by
  induction ks generalizing nodes cur with
  | nil =>
    refine ⟨⟨[], by simp [foldBinOr], rfl⟩, hinv, hcur, fun _ => by simp [foldBinOr], ?_⟩
    simp [foldBinOr, unionFinsets]
  | cons c rest ih =>
    let nd : NNFNode n := .orNode [cur, c]
    let nodes1 := nodes ++ [nd]
    let idx := nodes.length
    have hcLt : c < nodes.length := hks c (List.mem_cons_self ..)
    have hchild : ∀ d ∈ nd.children, d < nodes.length := by
      intro d hd; simp only [nd, NNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> assumption
    have hinv1 : DNNFBinInv nodes1 :=
      hinv.push nd hchild (by simp [nd, NNFNode.arity]) (fun _ h => by simp [nd] at h)
    have hgetIdx : nodes1[idx]? = some (.orNode [cur, c]) := by simp [nodes1, idx, nd]
    have hidxLt : idx < nodes1.length := by simp [nodes1, idx]
    have hevalIdx : ∀ x, evalAt nodes1 x idx = (evalAt nodes x cur || evalAt nodes x c) := by
      intro x; rw [evalAt_orNode hgetIdx hchild]; simp only [List.any_cons, List.any_nil, Bool.or_false]
      dsimp only [nodes1]
      rw [evalAt_append_prefix nodes [nd] x cur hcur, evalAt_append_prefix nodes [nd] x c hcLt]
    have hvarsIdx : varsAt nodes1 idx = varsAt nodes cur ∪ varsAt nodes c := by
      rw [varsAt_orNode hgetIdx hchild]
      simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      dsimp only [nodes1]
      rw [varsAt_append_prefix nodes [nd] cur hcur, varsAt_append_prefix nodes [nd] c hcLt]
    have hrestLt : ∀ d ∈ rest, d < nodes1.length := fun d hd => by
      have := hks d (List.mem_cons_of_mem _ hd); simp [nodes1]; omega
    rcases ih nodes1 idx hinv1 hidxLt hrestLt with
      ⟨⟨ext, hextEq, hextLen⟩, hinvRes, hresLt, hevRes, hvarsRes⟩
    refine ⟨⟨nd :: ext, ?_, by simp [hextLen]⟩, hinvRes, hresLt, ?_, ?_⟩
    · simp only [foldBinOr]; rw [hextEq]; simp [nodes1]
    · intro x
      change evalAt (foldBinOr nodes1 idx rest).1 x (foldBinOr nodes1 idx rest).2 = _
      rw [hevRes x, hevalIdx x, List.any_cons, Bool.or_assoc]
      congr 2
      exact listAnyCongr fun d hd =>
        evalAt_append_prefix nodes [nd] x d (hks d (List.mem_cons_of_mem _ hd))
    · change varsAt (foldBinOr nodes1 idx rest).1 (foldBinOr nodes1 idx rest).2 = _
      rw [hvarsRes, hvarsIdx]
      have hcongr : unionFinsets rest (varsAt nodes1) = unionFinsets rest (varsAt nodes) :=
        unionFinsets_congr fun d hd =>
          varsAt_append_prefix nodes [nd] d (hks d (List.mem_cons_of_mem _ hd))
      rw [hcongr]
      change (varsAt nodes cur ∪ varsAt nodes c) ∪ unionFinsets rest (varsAt nodes) =
        varsAt nodes cur ∪ (varsAt nodes c ∪ unionFinsets rest (varsAt nodes))
      exact Finset.union_assoc _ _ _

/-- Linear-size binarization of an arbitrary-arity `DM02.IsDNNF` DAG into an arity-`≤ 2` `NNF`. -/
def binarizeDNNF {n : Nat} (G : NNF n) : NNF n :=
  binarizeDDNNF G

/-- Prefix invariant for `binarizePrefix` on general (non-deterministic) `IsDNNF`. -/
private theorem binarizePrefix_dnnf_spec {n : Nat} {G : NNF n} (hG : IsDNNF G) :
    ∀ k ≤ G.nodes.length,
      let st := binarizePrefix G.nodes k
      DNNFBinInv st.1 ∧
      st.2.length = k ∧
      st.1.length ≤ k + ((G.nodes.take k).map NNFNode.arity).sum ∧
      ∀ i < k,
        st.2.getD i 0 < st.1.length ∧
        (∀ x, evalAt st.1 x (st.2.getD i 0) = evalAt G.nodes x i) ∧
        varsAt st.1 (st.2.getD i 0) = varsAt G.nodes i := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨⟨fun i _ h => by simp [binarizePrefix] at h,
      fun i _ h => by simp [binarizePrefix] at h,
      fun i _ h => by simp [binarizePrefix] at h⟩,
      rfl, by simp [binarizePrefix], fun i hi => by omega⟩
  | succ k ih =>
    have hkLt : k < G.nodes.length := by omega
    rcases ih (by omega) with ⟨hinv, hmapLen, hsz, hmapSpec⟩
    set st := binarizePrefix G.nodes k
    have hndSome : G.nodes[k]? = some (G.nodes[k]'hkLt) := List.getElem?_eq_getElem hkLt
    set nd := G.nodes[k]'hkLt
    have hwfK : ∀ c ∈ nd.children, c < k := hG.1.2 k nd hndSome
    have htake : G.nodes.take (k + 1) = G.nodes.take k ++ [nd] := by
      rw [List.take_add_one, hndSome, Option.toList_some]
    have hsumTake : ((G.nodes.take (k + 1)).map NNFNode.arity).sum =
        ((G.nodes.take k).map NNFNode.arity).sum + nd.arity := by
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hstep : binarizePrefix G.nodes (k + 1) =
        let p := binarizeOneNode st.1 st.2 nd
        (p.1, st.2 ++ [p.2]) := by
      simp [binarizePrefix, st, hndSome]
    have hcore :
        let p := binarizeOneNode st.1 st.2 nd
        (∃ ext, p.1 = st.1 ++ ext ∧ ext.length ≤ 1 + nd.arity) ∧
        DNNFBinInv p.1 ∧
        p.2 < p.1.length ∧
        (∀ x, evalAt p.1 x p.2 = evalAt G.nodes x k) ∧
        varsAt p.1 p.2 = varsAt G.nodes k := by
      cases hndEq : nd with
      | const b =>
        have hndK : G.nodes[k]? = some (.const b) := by rwa [hndEq] at hndSome
        have hinv' : DNNFBinInv (st.1 ++ [.const b]) :=
          hinv.push (.const b) (fun _ h => by simp [NNFNode.children] at h)
            (by simp [NNFNode.arity]) (fun _ h => by cases h)
        have hgetEnd : (st.1 ++ [.const b])[st.1.length]? = some (.const b) := by simp
        refine ⟨⟨[.const b], rfl, by simp [NNFNode.arity]⟩, hinv', by simp [binarizeOneNode], ?_, ?_⟩
        · intro x; dsimp only [binarizeOneNode]
          rw [evalAt_const _ _ hgetEnd, evalAt_const _ _ hndK]
        · dsimp only [binarizeOneNode]
          rw [varsAt_const _ hgetEnd, varsAt_const _ hndK]
      | lit v pos =>
        have hndK : G.nodes[k]? = some (.lit v pos) := by rwa [hndEq] at hndSome
        have hinv' : DNNFBinInv (st.1 ++ [.lit v pos]) :=
          hinv.push (.lit v pos) (fun _ h => by simp [NNFNode.children] at h)
            (by simp [NNFNode.arity]) (fun _ h => by cases h)
        have hgetEnd : (st.1 ++ [.lit v pos])[st.1.length]? = some (.lit v pos) := by simp
        refine ⟨⟨[.lit v pos], rfl, by simp [NNFNode.arity]⟩, hinv', by simp [binarizeOneNode], ?_, ?_⟩
        · intro x; dsimp only [binarizeOneNode]
          rw [evalAt_lit _ _ hgetEnd, evalAt_lit _ _ hndK]
        · dsimp only [binarizeOneNode]
          rw [varsAt_lit _ hgetEnd, varsAt_lit _ hndK]
      | andNode kids =>
        have hndK : G.nodes[k]? = some (.andNode kids) := by rwa [hndEq] at hndSome
        have hkidsLt : ∀ c ∈ kids, c < k := by rw [hndEq] at hwfK; exact hwfK
        have hdecK := hG.2 k kids hndK
        cases kids with
        | nil =>
          have hinv' : DNNFBinInv (st.1 ++ [.const true]) :=
            hinv.push (.const true) (fun _ h => by simp [NNFNode.children] at h)
              (by simp [NNFNode.arity]) (fun _ h => by cases h)
          have hgetEnd : (st.1 ++ [.const true])[st.1.length]? = some (.const true) := by simp
          refine ⟨⟨[.const true], rfl, by simp [NNFNode.arity]⟩, hinv', by simp [binarizeOneNode],
            ?_, ?_⟩
          · intro x; simp only [binarizeOneNode, List.map_nil]
            rw [evalAt_const _ _ hgetEnd, evalAt_andNode hndK hkidsLt]; rfl
          · simp only [binarizeOneNode, List.map_nil]
            rw [varsAt_const _ hgetEnd, varsAt_andNode hndK hkidsLt]; rfl
        | cons c0 rest =>
          have hc0Lt : c0 < k := hkidsLt c0 (List.mem_cons_self ..)
          have hsp0 := hmapSpec c0 hc0Lt
          cases rest with
          | nil =>
            refine ⟨⟨[], by simp [binarizeOneNode], by simp [NNFNode.arity]⟩, hinv, ?_, ?_, ?_⟩
            · simp only [binarizeOneNode, List.map_cons, List.map_nil]; exact hsp0.1
            · intro x; simp only [binarizeOneNode, List.map_cons, List.map_nil]
              rw [hsp0.2.1 x, evalAt_andNode hndK hkidsLt]; simp
            · simp only [binarizeOneNode, List.map_cons, List.map_nil]
              rw [hsp0.2.2, varsAt_andNode hndK hkidsLt]; simp [unionFinsets]
          | cons c1 tail =>
            set mrest := (c1 :: tail).map fun c => st.2.getD c 0
            have hmrestLt : ∀ d ∈ mrest, d < st.1.length := by
              intro d hd; rcases List.mem_map.1 hd with ⟨c, hcMem, rfl⟩
              exact (hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hcMem))).1
            have hdisj0 : ∀ d ∈ mrest, Disjoint (varsAt st.1 (st.2.getD c0 0)) (varsAt st.1 d) := by
              intro d hd; rcases List.mem_map.1 hd with ⟨c, hcMem, rfl⟩
              rcases List.getElem_of_mem hcMem with ⟨j, hj, rfl⟩
              have hcK := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hj))
              rw [hsp0.2.2, (hmapSpec _ hcK).2.2]
              exact hdecK ⟨0, by simp⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩ (by simp)
            have hdisjRest : ∀ p q : Fin mrest.length, p.val < q.val →
                Disjoint (varsAt st.1 mrest[p]) (varsAt st.1 mrest[q]) := by
              intro p q hpq
              have hpLen : p.val < (c1 :: tail).length := by simpa [mrest] using p.isLt
              have hqLen : q.val < (c1 :: tail).length := by simpa [mrest] using q.isLt
              have hpK := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hpLen))
              have hqK := hkidsLt _ (List.mem_cons_of_mem _ (List.getElem_mem hqLen))
              have hmp : mrest[p] = st.2.getD ((c1 :: tail)[p.val]'hpLen) 0 := List.getElem_map _
              have hmq : mrest[q] = st.2.getD ((c1 :: tail)[q.val]'hqLen) 0 := List.getElem_map _
              rw [hmp, hmq, (hmapSpec _ hpK).2.2, (hmapSpec _ hqK).2.2]
              exact hdecK ⟨p.val + 1, Nat.succ_lt_succ hpLen⟩ ⟨q.val + 1, Nat.succ_lt_succ hqLen⟩
                (by simpa using hpq)
            rcases foldBinAnd_dnnf_spec st.1 (st.2.getD c0 0) mrest hinv hsp0.1 hmrestLt hdisj0
                hdisjRest with ⟨⟨ext, hextEq, hextLen⟩, hinvF, hresLt, hevF, hvarsF⟩
            refine ⟨⟨ext, ?_, by simp [hextLen, mrest, NNFNode.arity]; omega⟩, hinvF, hresLt, ?_, ?_⟩
            · simp only [binarizeOneNode, List.map_cons]; exact hextEq
            · intro x
              change evalAt (foldBinAnd st.1 (st.2.getD c0 0) mrest).1 x
                (foldBinAnd st.1 (st.2.getD c0 0) mrest).2 = _
              rw [hevF x, hsp0.2.1 x, evalAt_andNode hndK hkidsLt, List.all_cons]
              congr 1; simp only [mrest, List.all_map]
              exact listAllCongr fun c hc =>
                (hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.1 x
            · change varsAt (foldBinAnd st.1 (st.2.getD c0 0) mrest).1
                (foldBinAnd st.1 (st.2.getD c0 0) mrest).2 = _
              rw [hvarsF, hsp0.2.2, varsAt_andNode hndK hkidsLt]
              change varsAt G.nodes c0 ∪ unionFinsets mrest (varsAt st.1) =
                varsAt G.nodes c0 ∪ unionFinsets (c1 :: tail) (varsAt G.nodes)
              congr 1; ext v; simp only [mem_unionFinsets, mrest, List.mem_map]
              constructor
              · rintro ⟨d, ⟨c, hc, rfl⟩, hv⟩
                rw [(hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.2] at hv
                exact ⟨c, hc, hv⟩
              · rintro ⟨c, hc, hv⟩
                refine ⟨st.2.getD c 0, ⟨c, hc, rfl⟩, ?_⟩
                rw [(hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.2]; exact hv
      | orNode kids =>
        have hndK : G.nodes[k]? = some (.orNode kids) := by rwa [hndEq] at hndSome
        have hkidsLt : ∀ c ∈ kids, c < k := by rw [hndEq] at hwfK; exact hwfK
        cases kids with
        | nil =>
          have hinv' : DNNFBinInv (st.1 ++ [.const false]) :=
            hinv.push (.const false) (fun _ h => by simp [NNFNode.children] at h)
              (by simp [NNFNode.arity]) (fun _ h => by cases h)
          have hgetEnd : (st.1 ++ [.const false])[st.1.length]? = some (.const false) := by simp
          refine ⟨⟨[.const false], rfl, by simp [NNFNode.arity]⟩, hinv', by simp [binarizeOneNode],
            ?_, ?_⟩
          · intro x; simp only [binarizeOneNode, List.map_nil]
            rw [evalAt_const _ _ hgetEnd, evalAt_orNode hndK hkidsLt]; rfl
          · simp only [binarizeOneNode, List.map_nil]
            rw [varsAt_const _ hgetEnd, varsAt_orNode hndK hkidsLt]; rfl
        | cons c0 rest =>
          have hc0Lt : c0 < k := hkidsLt c0 (List.mem_cons_self ..)
          have hsp0 := hmapSpec c0 hc0Lt
          cases rest with
          | nil =>
            refine ⟨⟨[], by simp [binarizeOneNode], by simp [NNFNode.arity]⟩, hinv, ?_, ?_, ?_⟩
            · simp only [binarizeOneNode, List.map_cons, List.map_nil]; exact hsp0.1
            · intro x; simp only [binarizeOneNode, List.map_cons, List.map_nil]
              rw [hsp0.2.1 x, evalAt_orNode hndK hkidsLt]; simp
            · simp only [binarizeOneNode, List.map_cons, List.map_nil]
              rw [hsp0.2.2, varsAt_orNode hndK hkidsLt]; simp [unionFinsets]
          | cons c1 tail =>
            set mrest := (c1 :: tail).map fun c => st.2.getD c 0
            have hmrestLt : ∀ d ∈ mrest, d < st.1.length := by
              intro d hd; rcases List.mem_map.1 hd with ⟨c, hcMem, rfl⟩
              exact (hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hcMem))).1
            rcases foldBinOr_dnnf_spec st.1 (st.2.getD c0 0) mrest hinv hsp0.1 hmrestLt with
              ⟨⟨ext, hextEq, hextLen⟩, hinvF, hresLt, hevF, hvarsF⟩
            refine ⟨⟨ext, ?_, by simp [hextLen, mrest, NNFNode.arity]; omega⟩, hinvF, hresLt, ?_, ?_⟩
            · simp only [binarizeOneNode, List.map_cons]; exact hextEq
            · intro x
              change evalAt (foldBinOr st.1 (st.2.getD c0 0) mrest).1 x
                (foldBinOr st.1 (st.2.getD c0 0) mrest).2 = _
              rw [hevF x, hsp0.2.1 x, evalAt_orNode hndK hkidsLt, List.any_cons]
              congr 1; simp only [mrest, List.any_map]
              exact listAnyCongr fun c hc =>
                (hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.1 x
            · change varsAt (foldBinOr st.1 (st.2.getD c0 0) mrest).1
                (foldBinOr st.1 (st.2.getD c0 0) mrest).2 = _
              rw [hvarsF, hsp0.2.2, varsAt_orNode hndK hkidsLt]
              change varsAt G.nodes c0 ∪ unionFinsets mrest (varsAt st.1) =
                varsAt G.nodes c0 ∪ unionFinsets (c1 :: tail) (varsAt G.nodes)
              congr 1; ext v; simp only [mem_unionFinsets, mrest, List.mem_map]
              constructor
              · rintro ⟨d, ⟨c, hc, rfl⟩, hv⟩
                rw [(hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.2] at hv
                exact ⟨c, hc, hv⟩
              · rintro ⟨c, hc, hv⟩
                refine ⟨st.2.getD c 0, ⟨c, hc, rfl⟩, ?_⟩
                rw [(hmapSpec c (hkidsLt c (List.mem_cons_of_mem _ hc))).2.2]; exact hv
    rcases hcore with ⟨⟨ext, hextEq, hextLen⟩, hinvP, hidxP, hevP, hvarsP⟩
    rw [hstep]
    refine ⟨hinvP, by simp [hmapLen], ?_, ?_⟩
    · rw [hextEq, List.length_append, hsumTake]; omega
    · intro i hi
      by_cases hik : i < k
      · have hgi : (st.2 ++ [(binarizeOneNode st.1 st.2 nd).2]).getD i 0 = st.2.getD i 0 := by
          simp [List.getD, List.getElem?_append_left (show i < st.2.length by omega)]
        have hsp := hmapSpec i hik
        rw [hgi, hextEq]
        refine ⟨by rw [List.length_append]; omega,
          fun x => by rw [evalAt_append_prefix st.1 ext x _ hsp.1]; exact hsp.2.1 x,
          by rw [varsAt_append_prefix st.1 ext _ hsp.1]; exact hsp.2.2⟩
      · have hieq : i = k := by omega
        subst i
        have hgi : (st.2 ++ [(binarizeOneNode st.1 st.2 nd).2]).getD k 0 =
            (binarizeOneNode st.1 st.2 nd).2 := by
          simp [List.getD, ← hmapLen]
        rw [hgi]
        exact ⟨hidxP, hevP, hvarsP⟩

/-- **General `IsDNNF` Binarization Specification:** every arbitrary-arity `DM02.IsDNNF` DAG `G`
binarizes to a semantically equivalent arity-`≤ 2` `IsDNNF` of vertex count `≤ G.edgeSize`. -/
theorem binarizeDNNF_spec {n : Nat} {G : NNF n} (hG : IsDNNF G) :
    IsArityLeTwoDNNF (binarizeDNNF G) ∧
    (binarizeDNNF G).size ≤ G.edgeSize ∧
    ∀ x : Fin n → Bool, evalNNF (binarizeDNNF G) x = evalNNF G x := by
  rcases binarizePrefix_dnnf_spec hG G.nodes.length (Nat.le_refl _) with ⟨hinv, _, hsz, hmapSpec⟩
  have hspR := hmapSpec G.root hG.1.1
  refine ⟨⟨⟨⟨hspR.1, hinv.wf⟩, hinv.dec⟩, hinv.ar⟩, ?_, hspR.2.1⟩
  change (binarizePrefix G.nodes G.nodes.length).1.length ≤
    G.nodes.length + (G.nodes.map NNFNode.arity).sum
  simpa [List.take_length] using hsz

/-! ## Section 3: Upward `orNode`-Pruned Context Circuit `filterTo u G` -/

/-- Nodewise transformation for `filterTo u G`: replaces `u` by `const true` and, at every
ancestor `orNode` reaching `u`, drops all children that cannot reach `u` (eliminating overlapping
non-deterministic siblings whose variables could intersect `varsAt G.nodes u`). -/
def filterToNode {n : Nat} (nodes : List (NNFNode n)) (u : Nat) (w : Nat) (nd : NNFNode n) :
    NNFNode n :=
  if w = u then .const true
  else if reaches nodes u w then
    match nd with
    | .orNode kids => .orNode (kids.filter fun c => reaches nodes u c)
    | other => other
  else nd

/-- Upward `orNode`-pruned context DAG `filterTo u G` isolating witness trees that pass through
vertex `u`. -/
def filterTo {n : Nat} (u : Nat) (G : NNF n) : NNF n :=
  ⟨G.nodes.mapIdx (filterToNode G.nodes u), G.root⟩

/-- Helper: if `w` reaches `u` in a well-formed `NNF`, then `varsAt G.nodes u ⊆ varsAt G.nodes w`. -/
theorem varsAt_subset_of_reaches {n : Nat} {G : NNF n} (hwf : WellFormed G) {u : Nat} :
    ∀ w, reaches G.nodes u w = true → varsAt G.nodes u ⊆ varsAt G.nodes w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hr
    by_cases hwu : w = u
    · subst hwu; exact Finset.Subset.refl _
    · rw [reaches] at hr; simp only [hwu, ↓reduceIte] at hr
      cases hnd : G.nodes[w]? with
      | none => rw [hnd] at hr; cases hr
      | some nd =>
        rw [hnd] at hr
        cases nd with
        | const _ | lit _ _ => cases hr
        | andNode kids | orNode kids =>
          rcases List.any_eq_true.1 hr with ⟨c, hc, hrc⟩
          have hcw : c < w := hwf.2 w _ hnd c hc
          simp only [hcw, ↓reduceDIte] at hrc
          exact (ih c hcw hrc).trans (varsAt_child_subset hwf hnd hc)

/-- Helper: if `w` cannot reach `u`, then `G` and `G'` agree on `evalAt` and `varsAt` at `w`
whenever `G'` agrees with `G` on all vertices not reaching `u`. -/
private theorem eval_vars_agree_of_reaches_false {n : Nat} {nodes nodes' : List (NNFNode n)}
    (hwf : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i)
    {u : Nat} (hagree : ∀ v, reaches nodes u v = false → nodes'[v]? = nodes[v]?) :
    ∀ w, reaches nodes u w = false →
      (∀ x, evalAt nodes' x w = evalAt nodes x w) ∧ varsAt nodes' w = varsAt nodes w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hnr
    have hwu : w ≠ u := by intro heq; subst heq; rw [reaches] at hnr; simp at hnr
    have hget : nodes'[w]? = nodes[w]? := hagree w hnr
    rw [reaches] at hnr; simp only [hwu, ↓reduceIte] at hnr
    constructor
    · intro x
      rw [evalAt, evalAt, hget]
      cases hnd : nodes[w]? with
      | none => rfl
      | some nd =>
        rw [hnd] at hnr
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode kids =>
          dsimp only at hnr
          have hlt := hwf w (.andNode kids) hnd
          refine listAllCongr fun c hc => ?_
          have hcw := hlt c hc; simp only [hcw, ↓reduceDIte]
          have hnrc : reaches nodes u c = false := by
            cases hrc : reaches nodes u c
            · rfl
            · exfalso
              have : (kids.any fun d => if _ : d < w then reaches nodes u d else false) = true :=
                List.any_eq_true.2 ⟨c, hc, by simp [hcw, hrc]⟩
              rw [this] at hnr; cases hnr
          exact (ih c hcw hnrc).1 x
        | orNode kids =>
          dsimp only at hnr
          have hlt := hwf w (.orNode kids) hnd
          refine listAnyCongr fun c hc => ?_
          have hcw := hlt c hc; simp only [hcw, ↓reduceDIte]
          have hnrc : reaches nodes u c = false := by
            cases hrc : reaches nodes u c
            · rfl
            · exfalso
              have : (kids.any fun d => if _ : d < w then reaches nodes u d else false) = true :=
                List.any_eq_true.2 ⟨c, hc, by simp [hcw, hrc]⟩
              rw [this] at hnr; cases hnr
          exact (ih c hcw hnrc).1 x
    · rw [varsAt, varsAt, hget]
      cases hnd : nodes[w]? with
      | none => rfl
      | some nd =>
        rw [hnd] at hnr
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode kids | orNode kids =>
          dsimp only at hnr
          have hlt := hwf w _ hnd
          refine unionFinsets_congr fun c hc => ?_
          have hcw := hlt c hc; simp only [hcw, ↓reduceDIte]
          have hnrc : reaches nodes u c = false := by
            cases hrc : reaches nodes u c
            · rfl
            · exfalso
              have : (kids.any fun d => if _ : d < w then reaches nodes u d else false) = true :=
                List.any_eq_true.2 ⟨c, hc, by simp [hcw, hrc]⟩
              rw [this] at hnr; cases hnr
          exact (ih c hcw hnrc).2

/-- Indexing lemma for `(filterTo u G).nodes[w]?`. -/
private theorem filterTo_getElem? {n : Nat} (G : NNF n) (u w : Nat) :
    (filterTo u G).nodes[w]? = (G.nodes[w]?).map (filterToNode G.nodes u w) := by
  simp [filterTo]

/-- `filterTo u G` preserves `WellFormed`. -/
theorem filterTo_wellFormed {n : Nat} {G : NNF n} (hwf : WellFormed G) (u : Nat) :
    WellFormed (filterTo u G) := by
  refine ⟨by simpa [filterTo] using hwf.1, fun i nd hnd c hc => ?_⟩
  rw [filterTo_getElem?] at hnd
  cases horig : G.nodes[i]? with
  | none => simp [horig] at hnd
  | some orig =>
    simp only [horig, Option.map_some, Option.some.injEq] at hnd; subst hnd
    unfold filterToNode at hc
    by_cases hiu : i = u
    · simp [hiu, NNFNode.children] at hc
    · simp only [hiu, ↓reduceIte] at hc
      by_cases hr : reaches G.nodes u i = true
      · simp only [hr, ↓reduceIte] at hc
        cases orig with
        | orNode kids =>
          simp only [NNFNode.children, List.mem_filter] at hc
          exact hwf.2 i (.orNode kids) horig c hc.1
        | const _ | lit _ _ | andNode _ => exact hwf.2 i _ horig c hc
      · simp only [hr] at hc
        exact hwf.2 i orig horig c hc

/-- On any vertex `w` that cannot reach `u`, `filterTo u G` agrees with `G` on both `evalAt` and
`varsAt`. -/
theorem filterTo_agree_of_reaches_false {n : Nat} {G : NNF n} (hwf : WellFormed G) {u : Nat} :
    ∀ w, reaches G.nodes u w = false →
      (∀ x, evalAt (filterTo u G).nodes x w = evalAt G.nodes x w) ∧
      varsAt (filterTo u G).nodes w = varsAt G.nodes w := by
  refine eval_vars_agree_of_reaches_false hwf.2 fun v hv => ?_
  have hvu : v ≠ u := by intro heq; subst heq; rw [reaches] at hv; simp at hv
  rw [filterTo_getElem?]
  cases hnd : G.nodes[v]? with
  | none => rfl
  | some nd => simp [filterToNode, hvu, hv]

/-- **Core Disjointness of `filterTo u G`:** in any `DM02.IsDNNF` `G` and any vertex `u` with
nonempty variable support `U = varsAt G.nodes u`, every vertex `w` reaching `u` has
`Disjoint (varsAt (filterTo u G).nodes w) U` — unconditionally across overlapping `orNode`s,
diamonds, and unsat subcircuits. -/
theorem filterTo_varsAt_disjoint {n : Nat} {G : NNF n} (hG : IsDNNF G)
    {u : Nat} (hUne : (varsAt G.nodes u).Nonempty) :
    ∀ w, reaches G.nodes u w = true →
      Disjoint (varsAt (filterTo u G).nodes w) (varsAt G.nodes u) := by
  set U := varsAt G.nodes u
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hreach
    by_cases hwu : w = u
    · subst hwu
      rw [varsAt, filterTo_getElem?]
      cases hnd : G.nodes[w]? with
      | none => simp
      | some nd => simp [filterToNode]
    · have hreach' := hreach
      rw [reaches] at hreach'; simp only [hwu, ↓reduceIte] at hreach'
      cases hnd : G.nodes[w]? with
      | none => rw [hnd] at hreach'; cases hreach'
      | some nd =>
        rw [hnd] at hreach'
        cases nd with
        | const _ | lit _ _ => cases hreach'
        | orNode kids =>
          have hlt : ∀ c ∈ kids, c < w := hG.1.2 w (.orNode kids) hnd
          have hndF : (filterTo u G).nodes[w]? =
              some (.orNode (kids.filter fun c => reaches G.nodes u c)) := by
            rw [filterTo_getElem?, hnd]; simp [filterToNode, hwu, hreach]
          have hltF : ∀ c ∈ kids.filter (fun c => reaches G.nodes u c), c < w :=
            fun c hc => hlt c (List.mem_filter.1 hc).1
          rw [varsAt_orNode hndF hltF, Finset.disjoint_left]
          intro v hv hvU
          rw [mem_unionFinsets] at hv
          rcases hv with ⟨c, hc, hvc⟩
          rcases List.mem_filter.1 hc with ⟨hcMem, hcReach⟩
          exact Finset.disjoint_left.1 (ih c (hlt c hcMem) hcReach) hvc hvU
        | andNode kids =>
          have hlt : ∀ c ∈ kids, c < w := hG.1.2 w (.andNode kids) hnd
          have hndF : (filterTo u G).nodes[w]? = some (.andNode kids) := by
            rw [filterTo_getElem?, hnd]; simp [filterToNode, hwu, hreach]
          rcases List.any_eq_true.1 hreach' with ⟨c0, hc0Mem, hc0Reach⟩
          have hc0Lt : c0 < w := hlt c0 hc0Mem
          simp only [hc0Lt, ↓reduceDIte] at hc0Reach
          rcases List.getElem_of_mem hc0Mem with ⟨p0, hp0, rfl⟩
          have hUsub0 : U ⊆ varsAt G.nodes kids[p0] :=
            varsAt_subset_of_reaches hG.1 kids[p0] hc0Reach
          rw [varsAt_andNode hndF hlt, Finset.disjoint_left]
          intro v hv hvU
          rw [mem_unionFinsets] at hv
          rcases hv with ⟨c, hcMem, hvc⟩
          by_cases hrc : reaches G.nodes u c = true
          · exact Finset.disjoint_left.1 (ih c (hlt c hcMem) hrc) hvc hvU
          · have hrcF : reaches G.nodes u c = false := Bool.eq_false_iff.2 hrc
            rw [(filterTo_agree_of_reaches_false hG.1 c hrcF).2] at hvc
            rcases List.getElem_of_mem hcMem with ⟨q, hq, rfl⟩
            have hqne : q ≠ p0 := by
              intro hEq; subst hEq; rw [hc0Reach] at hrcF; cases hrcF
            have hdisj : Disjoint (varsAt G.nodes kids[q]) U := by
              rcases Nat.lt_or_gt_of_ne hqne with hltq | hgtq
              · exact (hG.2 w kids hnd ⟨q, hq⟩ ⟨p0, hp0⟩ hltq).mono_right hUsub0
              · exact (hG.2 w kids hnd ⟨p0, hp0⟩ ⟨q, hq⟩ hgtq).symm.mono_right hUsub0
            exact Finset.disjoint_left.1 hdisj hvc hvU

/-- **Soundness of `filterTo u G`:** whenever `u` and `(filterTo u G)` both evaluate to `true` at
vertex `w` (reaching `u`), `G` evaluates to `true` at `w`. -/
theorem filterTo_sound {n : Nat} {G : NNF n} (hwf : WellFormed G) {u : Nat} :
    ∀ w, reaches G.nodes u w = true →
      ∀ x, evalAt G.nodes x u = true → evalAt (filterTo u G).nodes x w = true →
        evalAt G.nodes x w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hreach x huT hwF
    by_cases hwu : w = u
    · subst hwu; exact huT
    · have hreach' := hreach
      rw [reaches] at hreach'; simp only [hwu, ↓reduceIte] at hreach'
      cases hnd : G.nodes[w]? with
      | none => rw [hnd] at hreach'; cases hreach'
      | some nd =>
        rw [hnd] at hreach'
        cases nd with
        | const _ | lit _ _ => cases hreach'
        | orNode kids =>
          have hlt := hwf.2 w (.orNode kids) hnd
          have hndF : (filterTo u G).nodes[w]? =
              some (.orNode (kids.filter fun c => reaches G.nodes u c)) := by
            rw [filterTo_getElem?, hnd]; simp [filterToNode, hwu, hreach]
          have hltF : ∀ c ∈ kids.filter (fun c => reaches G.nodes u c), c < w :=
            fun c hc => hlt c (List.mem_filter.1 hc).1
          rw [evalAt_orNode hndF hltF, List.any_eq_true] at hwF
          rcases hwF with ⟨c, hcF, hcEvalF⟩
          rcases List.mem_filter.1 hcF with ⟨hcMem, hcReach⟩
          rw [evalAt_orNode hnd hlt, List.any_eq_true]
          exact ⟨c, hcMem, ih c (hlt c hcMem) hcReach x huT hcEvalF⟩
        | andNode kids =>
          have hlt := hwf.2 w (.andNode kids) hnd
          have hndF : (filterTo u G).nodes[w]? = some (.andNode kids) := by
            rw [filterTo_getElem?, hnd]; simp [filterToNode, hwu, hreach]
          rw [evalAt_andNode hndF hlt, List.all_eq_true] at hwF
          rw [evalAt_andNode hnd hlt, List.all_eq_true]
          intro c hcMem
          have hcEvalF := hwF c hcMem
          by_cases hrc : reaches G.nodes u c = true
          · exact ih c (hlt c hcMem) hrc x huT hcEvalF
          · have hrcF : reaches G.nodes u c = false := Bool.eq_false_iff.2 hrc
            rwa [(filterTo_agree_of_reaches_false hwf c hrcF).1 x] at hcEvalF

/-- **Completeness of `filterTo u G`:** if `G` evaluates to `true` at vertex `w` (reaching `u`)
while `G0 = replaceNode G u (.const false)` evaluates to `false` at `w`, then BOTH `u` in `G` and
`w` in `filterTo u G` evaluate to `true`. -/
theorem filterTo_complete {n : Nat} {G : NNF n} (hG : IsDNNF G)
    {u : Nat} (hu : u < G.nodes.length) (hUne : (varsAt G.nodes u).Nonempty) :
    let G0 := replaceNode G u (.const false)
    ∀ w, reaches G.nodes u w = true →
      ∀ x, evalAt G.nodes x w = true → evalAt G0.nodes x w = false →
        evalAt G.nodes x u = true ∧ evalAt (filterTo u G).nodes x w = true := by
  set G0 := replaceNode G u (.const false)
  have hG0_agree : ∀ v, reaches G.nodes u v = false → G0.nodes[v]? = G.nodes[v]? := by
    intro v hv
    have hvu : v ≠ u := by intro heq; subst heq; rw [reaches] at hv; simp at hv
    exact List.getElem?_set_ne hvu.symm
  have hG0_nr := eval_vars_agree_of_reaches_false hG.1.2 hG0_agree
  dsimp only
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hreach x hwG hwG0
    by_cases hwu : w = u
    · subst hwu
      have hndF : (filterTo w G).nodes[w]? = some (.const true) := by
        rw [filterTo_getElem?, List.getElem?_eq_getElem hu]; simp [filterToNode]
      exact ⟨hwG, evalAt_const _ _ hndF⟩
    · have hreach' := hreach
      rw [reaches] at hreach'; simp only [hwu, ↓reduceIte] at hreach'
      cases hnd : G.nodes[w]? with
      | none => rw [hnd] at hreach'; cases hreach'
      | some nd =>
        rw [hnd] at hreach'
        have hnd0 : G0.nodes[w]? = some nd := (List.getElem?_set_ne (Ne.symm hwu)).trans hnd
        cases nd with
        | const _ | lit _ _ => cases hreach'
        | orNode kids =>
          have hlt := hG.1.2 w (.orNode kids) hnd
          rw [evalAt_orNode hnd hlt, List.any_eq_true] at hwG
          rw [evalAt_orNode hnd0 hlt, List.any_eq_false] at hwG0
          rcases hwG with ⟨c, hcMem, hcG⟩
          have hcG0 : evalAt G0.nodes x c = false := Bool.eq_false_iff.2 (hwG0 c hcMem)
          have hrc : reaches G.nodes u c = true := by
            cases hr : reaches G.nodes u c
            · exfalso
              rw [(hG0_nr c hr).1 x, hcG] at hcG0; cases hcG0
            · rfl
          rcases ih c (hlt c hcMem) hrc x hcG hcG0 with ⟨huT, hcF⟩
          have hndF : (filterTo u G).nodes[w]? =
              some (.orNode (kids.filter fun d => reaches G.nodes u d)) := by
            rw [filterTo_getElem?, hnd]; simp [filterToNode, hwu, hreach]
          have hltF : ∀ d ∈ kids.filter (fun d => reaches G.nodes u d), d < w :=
            fun d hd => hlt d (List.mem_filter.1 hd).1
          refine ⟨huT, ?_⟩
          rw [evalAt_orNode hndF hltF, List.any_eq_true]
          exact ⟨c, List.mem_filter.2 ⟨hcMem, hrc⟩, hcF⟩
        | andNode kids =>
          have hlt := hG.1.2 w (.andNode kids) hnd
          rw [evalAt_andNode hnd hlt, List.all_eq_true] at hwG
          rw [evalAt_andNode hnd0 hlt] at hwG0
          have hexF : ∃ c ∈ kids, evalAt G0.nodes x c = false := by
            by_contra hnone
            push Not at hnone
            have hall : kids.all (evalAt G0.nodes x) = true :=
              List.all_eq_true.2 fun c hc => Bool.eq_true_of_not_eq_false (hnone c hc)
            rw [hall] at hwG0; cases hwG0
          rcases hexF with ⟨c0, hc0Mem, hc0G0⟩
          have hc0G : evalAt G.nodes x c0 = true := hwG c0 hc0Mem
          have hrc0 : reaches G.nodes u c0 = true := by
            cases hr : reaches G.nodes u c0
            · exfalso
              rw [(hG0_nr c0 hr).1 x, hc0G] at hc0G0; cases hc0G0
            · rfl
          rcases ih c0 (hlt c0 hc0Mem) hrc0 x hc0G hc0G0 with ⟨huT, hc0F⟩
          rcases List.getElem_of_mem hc0Mem with ⟨p0, hp0, rfl⟩
          have hUsub0 := varsAt_subset_of_reaches hG.1 kids[p0] hrc0
          have hndF : (filterTo u G).nodes[w]? = some (.andNode kids) := by
            rw [filterTo_getElem?, hnd]; simp [filterToNode, hwu, hreach]
          refine ⟨huT, ?_⟩
          rw [evalAt_andNode hndF hlt, List.all_eq_true]
          intro c hcMem
          rcases List.getElem_of_mem hcMem with ⟨q, hq, rfl⟩
          by_cases hqp : q = p0
          · subst hqp; exact hc0F
          · have hnrq : reaches G.nodes u kids[q] = false := by
              cases hrq : reaches G.nodes u kids[q]
              · rfl
              · exfalso
                have hUsubQ := varsAt_subset_of_reaches hG.1 kids[q] hrq
                have hdisj : Disjoint (varsAt G.nodes kids[p0]) (varsAt G.nodes kids[q]) := by
                  rcases Nat.lt_or_gt_of_ne hqp with hltq | hgtq
                  · exact (hG.2 w kids hnd ⟨q, hq⟩ ⟨p0, hp0⟩ hltq).symm
                  · exact hG.2 w kids hnd ⟨p0, hp0⟩ ⟨q, hq⟩ hgtq
                rcases hUne with ⟨v, hv⟩
                exact Finset.disjoint_left.1 hdisj (hUsub0 hv) (hUsubQ hv)
            rw [(filterTo_agree_of_reaches_false hG.1 kids[q] hnrq).1 x]
            exact hwG kids[q] (List.getElem_mem hq)

/-! ## Section 4: Self-Contained General `DM02.IsDNNF` Balanced Rectangle Cover Theorem -/

/-- Helper: replacing vertex `u` leaves `evalAt` and `varsAt` unchanged at all `v < u`. -/
private theorem replaceNode_agree_lt_dnnf {n : Nat} (G : NNF n) (u : Nat) (nd' : NNFNode n) :
    ∀ v < u, (∀ x, evalAt (replaceNode G u nd').nodes x v = evalAt G.nodes x v) ∧
      varsAt (replaceNode G u nd').nodes v = varsAt G.nodes v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hvu
    have hgv : (replaceNode G u nd').nodes[v]? = G.nodes[v]? := List.getElem?_set_ne (by omega)
    constructor
    · intro x; rw [evalAt, evalAt, hgv]
      cases G.nodes[v]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode kids =>
          refine listAllCongr fun c _ => ?_
          by_cases hcv : c < v
          · simp only [hcv, ↓reduceDIte]; exact (ih c hcv (Nat.lt_trans hcv hvu)).1 x
          · simp [hcv]
        | orNode kids =>
          refine listAnyCongr fun c _ => ?_
          by_cases hcv : c < v
          · simp only [hcv, ↓reduceDIte]; exact (ih c hcv (Nat.lt_trans hcv hvu)).1 x
          · simp [hcv]
    · rw [varsAt, varsAt, hgv]
      cases G.nodes[v]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode kids | orNode kids =>
          refine unionFinsets_congr fun c _ => ?_
          by_cases hcv : c < v
          · simp only [hcv, ↓reduceDIte]; exact (ih c hcv (Nat.lt_trans hcv hvu)).2
          · simp [hcv]

/-- Monotonicity of `evalAt` and `varsAt` under replacing vertex `u` in an arity-`≤ 2` `IsDNNF`. -/
private theorem replaceNode_dnnf_monotone {n : Nat} {G : NNF n} (hG : IsArityLeTwoDNNF G)
    {u : Nat} (hu : u < G.nodes.length) {nd' : NNFNode n}
    (hchild' : ∀ c ∈ nd'.children, c < u)
    (har' : nd'.arity ≤ 2)
    (hdec' : ∀ ks, nd' = .andNode ks →
      ∀ p q : Fin ks.length, p.val < q.val →
        Disjoint (varsAt G.nodes ks[p]) (varsAt G.nodes ks[q]))
    (hevalU : ∀ x, evalAt (replaceNode G u nd').nodes x u = true → evalAt G.nodes x u = true)
    (hvarsU : varsAt (replaceNode G u nd').nodes u ⊆ varsAt G.nodes u) :
    let G' := replaceNode G u nd'
    (∀ w x, evalAt G'.nodes x w = true → evalAt G.nodes x w = true) ∧
    (∀ w, varsAt G'.nodes w ⊆ varsAt G.nodes w) ∧
    IsArityLeTwoDNNF G' := by
  set G' := replaceNode G u nd'
  have hlen : G'.nodes.length = G.nodes.length := List.length_set ..
  have hgetNe : ∀ v, v ≠ u → G'.nodes[v]? = G.nodes[v]? := fun v hv =>
    List.getElem?_set_ne hv.symm
  have hgetEq : G'.nodes[u]? = some nd' := List.getElem?_set_self hu
  have hltU := replaceNode_agree_lt_dnnf G u nd'
  have hwf' : WellFormed G' := by
    refine ⟨by rw [hlen]; exact hG.1.1.1, fun i nd hnd c hc => ?_⟩
    by_cases hiu : i = u
    · rcases hiu with rfl; rw [hgetEq, Option.some.injEq] at hnd; subst hnd; exact hchild' c hc
    · rw [hgetNe i hiu] at hnd; exact hG.1.1.2 i nd hnd c hc
  have hmonoEval : ∀ w x, evalAt G'.nodes x w = true → evalAt G.nodes x w = true := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro x hw'
      by_cases hwu : w = u
      · rcases hwu with rfl; exact hevalU x hw'
      · rw [evalAt, hgetNe w hwu] at hw'
        rw [evalAt]
        cases hnd : G.nodes[w]? with
        | none => rw [hnd] at hw'; cases hw'
        | some nd =>
          rw [hnd] at hw'
          cases nd with
          | const _ | lit _ _ => exact hw'
          | andNode kids =>
            rw [List.all_eq_true] at hw' ⊢
            intro c hc
            have hcw := hG.1.1.2 w (.andNode kids) hnd c hc
            have hc' := hw' c hc
            simp only [hcw, ↓reduceDIte] at hc' ⊢
            exact ih c hcw x hc'
          | orNode kids =>
            rw [List.any_eq_true] at hw' ⊢
            rcases hw' with ⟨c, hc, hc'⟩
            have hcw := hG.1.1.2 w (.orNode kids) hnd c hc
            simp only [hcw, ↓reduceDIte] at hc'
            exact ⟨c, hc, by simp only [hcw, ↓reduceDIte]; exact ih c hcw x hc'⟩
  have hmonoVars : ∀ w, varsAt G'.nodes w ⊆ varsAt G.nodes w := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      by_cases hwu : w = u
      · rcases hwu with rfl; exact hvarsU
      · rw [varsAt, varsAt, hgetNe w hwu]
        cases hnd : G.nodes[w]? with
        | none => exact Finset.Subset.refl _
        | some nd =>
          cases nd with
          | const _ | lit _ _ => exact Finset.Subset.refl _
          | andNode kids | orNode kids =>
            intro v hv
            rw [mem_unionFinsets] at hv ⊢
            rcases hv with ⟨c, hc, hvc⟩
            refine ⟨c, hc, ?_⟩
            by_cases hcw : c < w
            · simp only [hcw, ↓reduceDIte] at hvc ⊢; exact ih c hcw hvc
            · simp [hcw] at hvc
  have hdecG' : IsDecomposable G' := by
    intro i ks hnd p q hpq
    by_cases hiu : i = u
    · subst i; rw [hgetEq, Option.some.injEq] at hnd
      have hpLt : ks[p] < u := hchild' _ (by rw [hnd]; exact List.getElem_mem p.isLt)
      have hqLt : ks[q] < u := hchild' _ (by rw [hnd]; exact List.getElem_mem q.isLt)
      rw [(hltU _ hpLt).2, (hltU _ hqLt).2]
      exact hdec' ks hnd p q hpq
    · rw [hgetNe i hiu] at hnd
      exact (hG.1.2 i ks hnd p q hpq).mono (hmonoVars _) (hmonoVars _)
  have harG' : IsArityLeTwo G' := by
    intro i nd hnd
    by_cases hiu : i = u
    · rcases hiu with rfl; rw [hgetEq, Option.some.injEq] at hnd; subst hnd; exact har'
    · rw [hgetNe i hiu] at hnd; exact hG.2 i nd hnd
  exact ⟨hmonoEval, hmonoVars, ⟨⟨hwf', hdecG'⟩, harG'⟩⟩

/-- If `G₁` and `G₂` agree at every vertex `v ≠ u` and have the same evaluation at `u` on a fixed
assignment `x`, then they have the same evaluation at every vertex `w` on `x`. -/
private theorem evalAt_eq_of_eq_at_u {n : Nat} {G₁ G₂ : NNF n} (hwf : WellFormed G₁) {u : Nat}
    (hagree : ∀ v, v ≠ u → G₂.nodes[v]? = G₁.nodes[v]?) (x : Fin n → Bool)
    (heqU : evalAt G₂.nodes x u = evalAt G₁.nodes x u) :
    ∀ w, evalAt G₂.nodes x w = evalAt G₁.nodes x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases hwu : w = u
    · subst hwu; exact heqU
    · rw [evalAt, evalAt, hagree w hwu]
      cases hnd : G₁.nodes[w]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode kids =>
          refine listAllCongr fun c hc => ?_
          have hcw := hwf.2 w (.andNode kids) hnd c hc
          simp only [hcw, ↓reduceDIte]; exact ih c hcw
        | orNode kids =>
          refine listAnyCongr fun c hc => ?_
          have hcw := hwf.2 w (.orNode kids) hnd c hc
          simp only [hcw, ↓reduceDIte]; exact ih c hcw

/-- **Monotonicity comparing `G0 = replaceNode G u (.const false)` with `G1 = replaceNode G u nd'`:**
at every vertex `w`, `evalAt G0.nodes x w = true → evalAt G1.nodes x w = true`. -/
private theorem replaceNode_constFalse_le {n : Nat} {G : NNF n} (hwf : WellFormed G)
    {u : Nat} (hu : u < G.nodes.length) (nd' : NNFNode n) :
    ∀ w x, evalAt (replaceNode G u (.const false)).nodes x w = true →
      evalAt (replaceNode G u nd').nodes x w = true := by
  set G0 := replaceNode G u (.const false)
  set G1 := replaceNode G u nd'
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro x hw0
    by_cases hwu : w = u
    · subst hwu
      have hget0 : G0.nodes[w]? = some (.const false) := List.getElem?_set_self hu
      rw [evalAt_const _ _ hget0] at hw0; cases hw0
    · have hget0 : G0.nodes[w]? = G.nodes[w]? := List.getElem?_set_ne (Ne.symm hwu)
      have hget1 : G1.nodes[w]? = G.nodes[w]? := List.getElem?_set_ne (Ne.symm hwu)
      rw [evalAt, hget0] at hw0
      rw [evalAt, hget1]
      cases hnd : G.nodes[w]? with
      | none => rw [hnd] at hw0; cases hw0
      | some nd =>
        rw [hnd] at hw0
        cases nd with
        | const _ | lit _ _ => exact hw0
        | andNode kids =>
          rw [List.all_eq_true] at hw0 ⊢
          intro c hc
          have hcw := hwf.2 w (.andNode kids) hnd c hc
          have hc0 := hw0 c hc
          simp only [hcw, ↓reduceDIte] at hc0 ⊢
          exact ih c hcw x hc0
        | orNode kids =>
          rw [List.any_eq_true] at hw0 ⊢
          rcases hw0 with ⟨c, hc, hc0⟩
          have hcw := hwf.2 w (.orNode kids) hnd c hc
          simp only [hcw, ↓reduceDIte] at hc0
          exact ⟨c, hc, by simp only [hcw, ↓reduceDIte]; exact ih c hcw x hc0⟩

/-- **General `IsDNNF` Heavy-Vertex Peeling Induction (BCMS16 Proposition 2, `0`-BB):**
for every `n ≥ 2` and every arity-`≤ 2` `DM02.IsDNNF` `G`, `evalNNF G` admits a balanced
rectangle cover `R` with `R.length ≤ 1 + (heavySet G).card`. -/
theorem arityLeTwo_dnnf_balanced_rect_cover_aux {n : Nat} (hn : 2 ≤ n) :
    ∀ k : Nat, ∀ G : NNF n, IsArityLeTwoDNNF G → (heavySet G).card ≤ k →
      ∃ R : List (CombRect n), IsBalancedCover (evalNNF G) R ∧
        R.length ≤ 1 + (heavySet G).card := by
  intro k
  induction k with
  | zero =>
    intro G hG hcard0
    have hempty : heavySet G = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard0)
    have hrootLight : 3 * (varsAt G.nodes G.root).card ≤ 2 * n := by
      by_contra hgt
      have hmem : G.root ∈ heavySet G :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hG.1.1.1, by omega⟩
      rw [hempty] at hmem; simp at hmem
    have hdep : DependsOnlyOn (evalNNF G) (varsAt G.nodes G.root) :=
      fun x y hxy => evalAt_eq_of_agree_on_varsAt G.nodes G.root x y hxy
    rcases light_fn_is_balanced_rect hn (evalNNF G) hrootLight hdep with ⟨r, hbal, hev⟩
    exact ⟨[r], ⟨fun x => by simp [hev x], fun r' hr' => by simp at hr'; rwa [hr']⟩, by simp⟩
  | succ k ih =>
    intro G hG hcard
    by_cases hHempty : (heavySet G).Nonempty
    · let u := (heavySet G).min' hHempty
      have huMem : u ∈ heavySet G := Finset.min'_mem (heavySet G) hHempty
      have huLt : u < G.nodes.length := Finset.mem_range.1 (Finset.mem_filter.1 huMem).1
      have huHeavy : 2 * n < 3 * (varsAt G.nodes u).card := (Finset.mem_filter.1 huMem).2
      have hUne : (varsAt G.nodes u).Nonempty := Finset.card_pos.1 (by omega)
      have hltLight : ∀ c < u, 3 * (varsAt G.nodes c).card ≤ 2 * n := by
        intro c hcu
        by_contra hgt
        have hcMem : c ∈ heavySet G :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_trans hcu huLt), by omega⟩
        have hle := Finset.min'_le (heavySet G) c hcMem
        omega
      by_cases hreachRoot : reaches G.nodes u G.root = false
      · -- `u` is unreachable from `G.root`: replace `u` by `const false` with zero new rectangles.
        set G0 := replaceNode G u (.const false)
        have hget0 : G0.nodes[u]? = some (.const false) := List.getElem?_set_self huLt
        have hmono := replaceNode_dnnf_monotone hG huLt (nd' := .const false)
          (fun _ h => by simp [NNFNode.children] at h) (by simp [NNFNode.arity])
          (fun _ h => by cases h)
          (fun x hx => by rw [evalAt_const _ _ hget0] at hx; cases hx)
          (by rw [varsAt_const _ hget0]; exact Finset.empty_subset _)
        have hHsub : heavySet G0 ⊆ (heavySet G).erase u := by
          intro i hi
          simp only [heavySet, Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hi ⊢
          have hlen' : G0.nodes.length = G.nodes.length := List.length_set ..
          refine ⟨?_, by omega,
            lt_of_lt_of_le hi.2 (Nat.mul_le_mul_left 3 (Finset.card_le_card (hmono.2.1 i)))⟩
          intro hiu; subst hiu; rw [varsAt_const _ hget0] at hi; simp at hi
        have hHcardLt : (heavySet G0).card + 1 ≤ (heavySet G).card := by
          have h1 := Finset.card_le_card hHsub
          rw [Finset.card_erase_of_mem huMem] at h1
          have hposH : 0 < (heavySet G).card := Finset.card_pos.2 hHempty
          omega
        rcases ih G0 hmono.2.2 (by omega) with ⟨R', hR'cov, hR'len⟩
        have heqRoot : ∀ x, evalNNF G0 x = evalNNF G x := fun x =>
          (eval_vars_agree_of_reaches_false hG.1.1.2 (u := u) (fun v hv =>
            List.getElem?_set_ne (by intro hEq; subst hEq; rw [reaches] at hv; simp at hv))
            G.root hreachRoot).1 x
        exact ⟨R', ⟨fun x => (heqRoot x).symm.trans (hR'cov.1 x), hR'cov.2⟩, by omega⟩
      · have hreachT : reaches G.nodes u G.root = true := Bool.eq_true_of_not_eq_false hreachRoot
        set C : (Fin n → Bool) → Bool := fun x => evalNNF (filterTo u G) x
        have hCdisj : Disjoint (varsAt (filterTo u G).nodes G.root) (varsAt G.nodes u) :=
          filterTo_varsAt_disjoint hG.1 hUne G.root hreachT
        have hCdep : DependsOnlyOn C (Finset.univ \ varsAt G.nodes u) :=
          DependsOnlyOn.mono
            (fun x y hxy => evalAt_eq_of_agree_on_varsAt (filterTo u G).nodes G.root x y hxy)
            (Finset.subset_sdiff.2 ⟨Finset.subset_univ _, hCdisj⟩)
        have hCsound : ∀ x, evalAt G.nodes x u = true → C x = true → evalNNF G x = true :=
          filterTo_sound hG.1.1 G.root hreachT
        have hCcomp : ∀ x, evalNNF G x = true →
            evalNNF (replaceNode G u (.const false)) x = false →
            evalAt G.nodes x u = true ∧ C x = true :=
          filterTo_complete hG.1 huLt hUne G.root hreachT
        have hndSome : G.nodes[u]? = some (G.nodes[u]'huLt) := List.getElem?_eq_getElem huLt
        set nd := G.nodes[u]'huLt
        have harU : nd.arity ≤ 2 := hG.2 u nd hndSome
        have hstep : ∃ (nd' : NNFNode n) (r : CombRect n),
            (∀ c ∈ nd'.children, c < u) ∧
            nd'.arity ≤ 2 ∧
            (∀ ks, nd' = .andNode ks →
              ∀ p q : Fin ks.length, p.val < q.val →
                Disjoint (varsAt G.nodes ks[p]) (varsAt G.nodes ks[q])) ∧
            (∀ x, evalAt (replaceNode G u nd').nodes x u = true → evalAt G.nodes x u = true) ∧
            varsAt (replaceNode G u nd').nodes u ⊆ varsAt G.nodes u ∧
            3 * (varsAt (replaceNode G u nd').nodes u).card ≤ 2 * n ∧
            r.IsBalanced ∧
            (∀ x, r.eval x = true → evalNNF G x = true) ∧
            (∀ x, evalNNF G x = true → evalNNF (replaceNode G u nd') x = false →
              r.eval x = true) := by
          cases hndEq : nd with
          | const b =>
            have hndU : G.nodes[u]? = some (.const b) := by rwa [hndEq] at hndSome
            rw [varsAt_const G.nodes hndU] at huHeavy; simp at huHeavy
          | lit v pos =>
            have hndU : G.nodes[u]? = some (.lit v pos) := by rwa [hndEq] at hndSome
            rw [varsAt_lit G.nodes hndU] at huHeavy; simp at huHeavy; omega
          | andNode kids =>
            have hndU : G.nodes[u]? = some (.andNode kids) := by rwa [hndEq] at hndSome
            have hkidsLt : ∀ c ∈ kids, c < u := hG.1.1.2 u (.andNode kids) hndU
            have hlenLe : kids.length ≤ 2 := by simpa [hndEq, NNFNode.arity] using harU
            cases kids with
            | nil =>
              rw [varsAt_andNode hndU hkidsLt] at huHeavy; simp [unionFinsets] at huHeavy
            | cons a rest =>
              cases rest with
              | nil =>
                have haLt : a < u := hkidsLt a (List.mem_cons_self ..)
                have hvarsU : varsAt G.nodes u = varsAt G.nodes a := by
                  rw [varsAt_andNode hndU hkidsLt]; simp [unionFinsets]
                have haLight := hltLight a haLt; rw [hvarsU] at huHeavy; omega
              | cons b tail =>
                have htail : tail = [] := by
                  cases tail with | nil => rfl | cons _ _ => simp at hlenLe
                subst htail
                have haLt : a < u := hkidsLt a (by simp)
                have hbLt : b < u := hkidsLt b (by simp)
                have hdisjAB : Disjoint (varsAt G.nodes a) (varsAt G.nodes b) :=
                  hG.1.2 u [a, b] hndU ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)
                have hvarsU : varsAt G.nodes u = varsAt G.nodes a ∪ varsAt G.nodes b := by
                  rw [varsAt_andNode hndU hkidsLt]; simp [unionFinsets]
                have hcardU : (varsAt G.nodes u).card =
                    (varsAt G.nodes a).card + (varsAt G.nodes b).card := by
                  rw [hvarsU, Finset.card_union_of_disjoint hdisjAB]
                have haLight := hltLight a haLt
                have hbLight := hltLight b hbLt
                have hget0 : (replaceNode G u (.const false)).nodes[u]? = some (.const false) :=
                  List.getElem?_set_self huLt
                have hevU : ∀ x, evalAt G.nodes x u =
                    (evalAt G.nodes x a && evalAt G.nodes x b) := fun x => by
                  rw [evalAt_andNode hndU hkidsLt]; simp
                by_cases haGe : n ≤ 3 * (varsAt G.nodes a).card
                · let r : CombRect n :=
                    { X1 := varsAt G.nodes a
                      X2 := Finset.univ \ varsAt G.nodes a
                      disj := Finset.disjoint_sdiff
                      union_eq := Finset.union_sdiff_of_subset (Finset.subset_univ _)
                      rho1 := fun x => evalAt G.nodes x a
                      rho2 := fun x => evalAt G.nodes x b && C x
                      dep1 := fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes a x y h
                      dep2 := DependsOnlyOn.and
                        (DependsOnlyOn.mono
                          (fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes b x y h)
                          (Finset.subset_sdiff.2 ⟨Finset.subset_univ _, hdisjAB.symm⟩))
                        (hCdep.mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
                          (by rw [hvarsU]; exact Finset.subset_union_left))) }
                  refine ⟨.const false, r, (fun _ h => by simp [NNFNode.children] at h),
                    (by simp [NNFNode.arity]), (fun _ h => by cases h),
                    (fun x hx => by rw [evalAt_const _ _ hget0] at hx; cases hx),
                    (by rw [varsAt_const _ hget0]; exact Finset.empty_subset _),
                    (by rw [varsAt_const _ hget0]; simp), ⟨haGe, haLight⟩, ?_, ?_⟩
                  · intro x hrx
                    simp only [r, CombRect.eval, Bool.and_eq_true] at hrx
                    exact hCsound x (by rw [hevU x]; simp [hrx.1, hrx.2.1]) hrx.2.2
                  · intro x hxG hx0
                    rcases hCcomp x hxG hx0 with ⟨huT, hCT⟩
                    rw [hevU x, Bool.and_eq_true] at huT
                    simp [r, CombRect.eval, huT.1, huT.2, hCT]
                · have hbGe : n ≤ 3 * (varsAt G.nodes b).card := by omega
                  let r : CombRect n :=
                    { X1 := varsAt G.nodes b
                      X2 := Finset.univ \ varsAt G.nodes b
                      disj := Finset.disjoint_sdiff
                      union_eq := Finset.union_sdiff_of_subset (Finset.subset_univ _)
                      rho1 := fun x => evalAt G.nodes x b
                      rho2 := fun x => evalAt G.nodes x a && C x
                      dep1 := fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes b x y h
                      dep2 := DependsOnlyOn.and
                        (DependsOnlyOn.mono
                          (fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes a x y h)
                          (Finset.subset_sdiff.2 ⟨Finset.subset_univ _, hdisjAB⟩))
                        (hCdep.mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
                          (by rw [hvarsU]; exact Finset.subset_union_right))) }
                  refine ⟨.const false, r, (fun _ h => by simp [NNFNode.children] at h),
                    (by simp [NNFNode.arity]), (fun _ h => by cases h),
                    (fun x hx => by rw [evalAt_const _ _ hget0] at hx; cases hx),
                    (by rw [varsAt_const _ hget0]; exact Finset.empty_subset _),
                    (by rw [varsAt_const _ hget0]; simp), ⟨hbGe, hbLight⟩, ?_, ?_⟩
                  · intro x hrx
                    simp only [r, CombRect.eval, Bool.and_eq_true] at hrx
                    exact hCsound x (by rw [hevU x]; simp [hrx.1, hrx.2.1]) hrx.2.2
                  · intro x hxG hx0
                    rcases hCcomp x hxG hx0 with ⟨huT, hCT⟩
                    rw [hevU x, Bool.and_eq_true] at huT
                    simp [r, CombRect.eval, huT.1, huT.2, hCT]
          | orNode kids =>
            have hndU : G.nodes[u]? = some (.orNode kids) := by rwa [hndEq] at hndSome
            have hkidsLt : ∀ c ∈ kids, c < u := hG.1.1.2 u (.orNode kids) hndU
            have hlenLe : kids.length ≤ 2 := by simpa [hndEq, NNFNode.arity] using harU
            cases kids with
            | nil =>
              rw [varsAt_orNode hndU hkidsLt] at huHeavy; simp [unionFinsets] at huHeavy
            | cons a rest =>
              cases rest with
              | nil =>
                have haLt : a < u := hkidsLt a (List.mem_cons_self ..)
                have hvarsU : varsAt G.nodes u = varsAt G.nodes a := by
                  rw [varsAt_orNode hndU hkidsLt]; simp [unionFinsets]
                have haLight := hltLight a haLt; rw [hvarsU] at huHeavy; omega
              | cons b tail =>
                have htail : tail = [] := by
                  cases tail with | nil => rfl | cons _ _ => simp at hlenLe
                subst htail
                have haLt : a < u := hkidsLt a (by simp)
                have hbLt : b < u := hkidsLt b (by simp)
                have hvarsU : varsAt G.nodes u = varsAt G.nodes a ∪ varsAt G.nodes b := by
                  rw [varsAt_orNode hndU hkidsLt]; simp [unionFinsets]
                have haLight := hltLight a haLt
                have hbLight := hltLight b hbLt
                let nd' : NNFNode n := .orNode [b]
                set G1 := replaceNode G u nd'
                have hgetU1 : G1.nodes[u]? = some (.orNode [b]) := List.getElem?_set_self huLt
                have hchild' : ∀ c ∈ nd'.children, c < u := by
                  intro c hc; simp [nd', NNFNode.children] at hc; subst hc; exact hbLt
                have hagreeB := replaceNode_agree_lt_dnnf G u nd' b hbLt
                have hevU1 : ∀ x, evalAt G1.nodes x u = evalAt G.nodes x b := by
                  intro x
                  rw [evalAt_orNode hgetU1 (fun c hc => by simp at hc; subst hc; exact hbLt)]
                  simp only [List.any_cons, List.any_nil, Bool.or_false]; exact hagreeB.1 x
                have hvarsU1 : varsAt G1.nodes u = varsAt G.nodes b := by
                  rw [varsAt_orNode hgetU1 (fun c hc => by simp at hc; subst hc; exact hbLt)]
                  simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
                  exact hagreeB.2
                have hUk : (n + 2) / 3 ≤ (varsAt G.nodes u).card := by omega
                rcases exists_balanced_superset hn
                  (by rw [hvarsU]; exact Finset.subset_union_left) haLight hUk
                  with ⟨X1, haX1, hX1U, hb1, hb2⟩
                let r : CombRect n :=
                  { X1 := X1
                    X2 := Finset.univ \ X1
                    disj := Finset.disjoint_sdiff
                    union_eq := Finset.union_sdiff_of_subset (Finset.subset_univ X1)
                    rho1 := fun x => evalAt G.nodes x a
                    rho2 := C
                    dep1 := DependsOnlyOn.mono
                      (fun x y h => evalAt_eq_of_agree_on_varsAt G.nodes a x y h) haX1
                    dep2 := hCdep.mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hX1U) }
                refine ⟨nd', r, hchild', (by simp [nd', NNFNode.arity]),
                  (fun _ h => by simp [nd'] at h),
                  (fun x hx => by rw [hevU1 x] at hx; rw [evalAt_orNode hndU hkidsLt]; simp [hx]),
                  (by rw [hvarsU1, hvarsU]; exact Finset.subset_union_right),
                  (by rw [hvarsU1]; exact hbLight), ⟨hb1, hb2⟩, ?_, ?_⟩
                · intro x hrx
                  simp only [r, CombRect.eval, Bool.and_eq_true] at hrx
                  have huT : evalAt G.nodes x u = true := by
                    rw [evalAt_orNode hndU hkidsLt]; simp [hrx.1]
                  exact hCsound x huT hrx.2
                · intro x hxG hx1
                  have hx0 : evalNNF (replaceNode G u (.const false)) x = false := by
                    cases h0 : evalNNF (replaceNode G u (.const false)) x
                    · rfl
                    · exfalso
                      have h1 := replaceNode_constFalse_le hG.1.1 huLt nd' G.root x h0
                      change evalAt G1.nodes x G.root = false at hx1
                      rw [hx1] at h1; cases h1
                  rcases hCcomp x hxG hx0 with ⟨huT, hCT⟩
                  have haT : evalAt G.nodes x a = true := by
                    rw [evalAt_orNode hndU hkidsLt] at huT
                    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at huT
                    rcases huT with ha | hb
                    · exact ha
                    · exfalso
                      have heqU : evalAt G1.nodes x u = evalAt G.nodes x u := by
                        rw [hevU1 x, hb, evalAt_orNode hndU hkidsLt]; simp [hb]
                      have hrootEq := evalAt_eq_of_eq_at_u hG.1.1
                        (fun v hv => List.getElem?_set_ne hv.symm) x heqU G.root
                      change evalAt G1.nodes x G.root = false at hx1
                      change evalAt G.nodes x G.root = true at hxG
                      rw [hx1, hxG] at hrootEq; cases hrootEq
                  simp [r, CombRect.eval, haT, hCT]
        rcases hstep with
          ⟨nd', r, hch', har', hdec', hevU', hvarsU', huLight', hrBal, hrSound, hrComp⟩
        set G' := replaceNode G u nd'
        have hmono := replaceNode_dnnf_monotone hG huLt hch' har' hdec' hevU' hvarsU'
        have hHsub : heavySet G' ⊆ (heavySet G).erase u := by
          intro i hi
          simp only [heavySet, Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hi ⊢
          have hlen' : G'.nodes.length = G.nodes.length := List.length_set ..
          refine ⟨?_, by omega,
            lt_of_lt_of_le hi.2 (Nat.mul_le_mul_left 3 (Finset.card_le_card (hmono.2.1 i)))⟩
          intro hiu; subst hiu; omega
        have hHcardLt : (heavySet G').card + 1 ≤ (heavySet G).card := by
          have h1 := Finset.card_le_card hHsub
          rw [Finset.card_erase_of_mem huMem] at h1
          have hposH : 0 < (heavySet G).card := Finset.card_pos.2 hHempty
          omega
        rcases ih G' hmono.2.2 (by omega) with ⟨R', hR'cov, hR'len⟩
        refine ⟨r :: R', ⟨?_, ?_⟩, by simp only [List.length_cons]; omega⟩
        · intro x
          simp only [List.any_cons, ← hR'cov.1 x]
          apply Bool.eq_iff_iff.2
          simp only [Bool.or_eq_true]
          constructor
          · intro hxG
            cases hx' : evalNNF G' x
            · exact Or.inl (hrComp x hxG hx')
            · exact Or.inr rfl
          · rintro (hrx | hx')
            · exact hrSound x hrx
            · exact hmono.1 G.root x hx'
        · intro r0 hr0
          rcases List.mem_cons.1 hr0 with rfl | hr0'
          · exact hrBal
          · exact hR'cov.2 r0 hr0'
    · have hempty : heavySet G = ∅ := Finset.not_nonempty_iff_eq_empty.1 hHempty
      have hrootLight : 3 * (varsAt G.nodes G.root).card ≤ 2 * n := by
        by_contra hgt
        have hmem : G.root ∈ heavySet G :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 hG.1.1.1, by omega⟩
        rw [hempty] at hmem; simp at hmem
      have hdep : DependsOnlyOn (evalNNF G) (varsAt G.nodes G.root) :=
        fun x y hxy => evalAt_eq_of_agree_on_varsAt G.nodes G.root x y hxy
      rcases light_fn_is_balanced_rect hn (evalNNF G) hrootLight hdep with ⟨r, hbal, hev⟩
      exact ⟨[r], ⟨fun x => by simp [hev x], fun r' hr' => by simp at hr'; rwa [hr']⟩, by simp⟩

/-- **Arity-`≤ 2` General `IsDNNF` Balanced Rectangle Cover:** every arity-`≤ 2` `DM02.IsDNNF`
`G` on `n ≥ 2` variables admits a balanced rectangle cover of size `≤ G.size`. -/
theorem arityLeTwo_dnnf_balanced_rect_cover {n : Nat} (hn : 2 ≤ n) {G : NNF n}
    (hG : IsArityLeTwoDNNF G) :
    ∃ R : List (CombRect n), IsBalancedCover (evalNNF G) R ∧ R.length ≤ G.size := by
  rcases arityLeTwo_dnnf_balanced_rect_cover_aux hn (heavySet G).card G hG (Nat.le_refl _) with
    ⟨R, hcov, hlen⟩
  exact ⟨R, hcov, hlen.trans (heavySet_card_add_one_le_size hn hG.1.1)⟩

/-- **General Arbitrary-Arity `DM02.IsDNNF` Balanced Rectangle Cover (`0`-BB BCMS16 Prop 2):**
every arbitrary-arity `DM02.IsDNNF` DAG `G` on `n ≥ 2` variables admits a balanced rectangle cover
of size `≤ (binarizeDNNF G).size ≤ G.edgeSize`. -/
theorem dnnf_balanced_rect_cover {n : Nat} (hn : 2 ≤ n) {G : NNF n} (hG : IsDNNF G) :
    ∃ R : List (CombRect n),
      IsBalancedCover (evalNNF G) R ∧
      R.length ≤ (binarizeDNNF G).size ∧
      R.length ≤ G.edgeSize := by
  rcases binarizeDNNF_spec hG with ⟨hBin, hSz, hEv⟩
  rcases arityLeTwo_dnnf_balanced_rect_cover hn hBin with ⟨R, hcov, hlen⟩
  exact ⟨R, ⟨fun x => (hEv x).symm.trans (hcov.1 x), hcov.2⟩, hlen, hlen.trans hSz⟩

/-- **Vertex-Count General `IsDNNF` Balanced Rectangle Cover:** via wire deduplication and
binarization, every arbitrary-arity `DM02.IsDNNF` DAG `G` on `n ≥ 2` variables admits a balanced
rectangle cover of size `≤ G.size * G.size` (independent of fan-in or duplicate wires). -/
theorem dnnf_balanced_rect_cover_of_size {n : Nat} (hn : 2 ≤ n) {G : NNF n} (hG : IsDNNF G) :
    ∃ R : List (CombRect n), IsBalancedCover (evalNNF G) R ∧ R.length ≤ G.size * G.size := by
  rcases dedupDNNF_spec hG with ⟨hDed, _, hEdge, hEv⟩
  rcases dnnf_balanced_rect_cover hn hDed with ⟨R, hcov, _, hlen⟩
  exact ⟨R, ⟨fun x => (hEv x).symm.trans (hcov.1 x), hcov.2⟩, hlen.trans hEdge⟩

/-! ## Section 5: Concrete Overlapping Non-Deterministic `orNode` & Diamond `filterTo` Witness -/

/-- Concrete `n = 3` **non-deterministic** `DM02.IsDNNF` DAG exhibiting all four adversarial
features simultaneously:
- empty `orNode []` (vertex `3`),
- shared diamond vertex `0` (`x₀`) reused across two branches,
- heavy `andNode` vertex `5` (`x₀ ∧ x₁ ∧ x₂` via `[4, 2]`), and
- overlapping non-deterministic root `orNode [5, 6, 3]` where sibling `6` (`x₀`) shares variable
  `0` with heavy vertex `5` and evaluates to `true` simultaneously with `5` on `(1, 1, 1)`. -/
def overlapWitnessDNNF3 : NNF 3 :=
  ⟨[.lit ⟨0, by omega⟩ true, .lit ⟨1, by omega⟩ true, .lit ⟨2, by omega⟩ true,
    .orNode [], .andNode [0, 1], .andNode [4, 2], .orNode [0, 3], .orNode [5, 6, 3]], 7⟩

/-- Kernel-checked verification that `overlapWitnessDNNF3` is a genuine non-deterministic
`DM02.IsDNNF` (`¬IsDeterministic`), that `filterTo 5 overlapWitnessDNNF3` prunes the overlapping
sibling `6` and empty `orNode []` so its root variables are strictly disjoint from `varsAt _ 5`,
and that `dnnf_balanced_rect_cover` produces a balanced rectangle cover of size `≤ edgeSize`. -/
theorem witness_overlap_nondet_dnnf3 :
    IsDNNF overlapWitnessDNNF3 ∧
    ¬IsDeterministic overlapWitnessDNNF3 ∧
    Disjoint (varsAt (filterTo 5 overlapWitnessDNNF3).nodes 7)
      (varsAt overlapWitnessDNNF3.nodes 5) ∧
    ∃ R : List (CombRect 3),
      IsBalancedCover (evalNNF overlapWitnessDNNF3) R ∧
      R.length ≤ overlapWitnessDNNF3.edgeSize := by
  have hwf : WellFormed overlapWitnessDNNF3 := by
    refine ⟨by decide, fun i nd hnd c hc => ?_⟩
    match i with
    | 0 | 1 | 2 | 3 =>
      simp [overlapWitnessDNNF3] at hnd; subst hnd; simp [NNFNode.children] at hc
    | 4 | 5 | 6 | 7 =>
      simp [overlapWitnessDNNF3] at hnd; subst hnd; simp [NNFNode.children] at hc; omega
    | k + 8 => simp [overlapWitnessDNNF3] at hnd
  have hv0 : varsAt overlapWitnessDNNF3.nodes 0 = {⟨0, by omega⟩} := varsAt_lit _ rfl
  have hv1 : varsAt overlapWitnessDNNF3.nodes 1 = {⟨1, by omega⟩} := varsAt_lit _ rfl
  have hv2 : varsAt overlapWitnessDNNF3.nodes 2 = {⟨2, by omega⟩} := varsAt_lit _ rfl
  have hv4 : varsAt overlapWitnessDNNF3.nodes 4 = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    rw [varsAt_andNode (by rfl) (by decide)]
    simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty, hv0, hv1]
    decide
  have hv5 : varsAt overlapWitnessDNNF3.nodes 5 = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    rw [varsAt_andNode (by rfl) (by decide)]
    simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty, hv4, hv2]
    decide
  have hdec : IsDecomposable overlapWitnessDNNF3 := by
    intro i ks hnd p q hpq
    match i with
    | 0 | 1 | 2 | 3 | 6 | 7 => simp [overlapWitnessDNNF3] at hnd
    | k + 8 => simp [overlapWitnessDNNF3] at hnd
    | 4 =>
      simp [overlapWitnessDNNF3] at hnd; subst hnd
      have hp0 : p = ⟨0, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      have hq1 : q = ⟨1, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      subst hp0; subst hq1
      change Disjoint (varsAt overlapWitnessDNNF3.nodes 0) (varsAt overlapWitnessDNNF3.nodes 1)
      rw [hv0, hv1]; decide
    | 5 =>
      simp [overlapWitnessDNNF3] at hnd; subst hnd
      have hp0 : p = ⟨0, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      have hq1 : q = ⟨1, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
      subst hp0; subst hq1
      change Disjoint (varsAt overlapWitnessDNNF3.nodes 4) (varsAt overlapWitnessDNNF3.nodes 2)
      rw [hv4, hv2]; decide
  have hD : IsDNNF overlapWitnessDNNF3 := ⟨hwf, hdec⟩
  have hnotDet : ¬IsDeterministic overlapWitnessDNNF3 := by
    intro hdet
    have hcontra := hdet 7 [5, 6, 3] rfl ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp) (fun _ => true)
    apply hcontra
    constructor
    · change evalAt overlapWitnessDNNF3.nodes (fun _ => true) 5 = true
      rw [evalAt_andNode (by rfl) (by decide)]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [evalAt_andNode (by rfl) (by decide)]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [evalAt_lit _ _ (by rfl), evalAt_lit _ _ (by rfl), evalAt_lit _ _ (by rfl)]
      rfl
    · change evalAt overlapWitnessDNNF3.nodes (fun _ => true) 6 = true
      rw [evalAt_orNode (by rfl) (by decide)]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [evalAt_lit _ _ (by rfl)]
      rfl
  have hUne5 : (varsAt overlapWitnessDNNF3.nodes 5).Nonempty := by rw [hv5]; simp
  have hreach57 : reaches overlapWitnessDNNF3.nodes 5 7 = true := by
    rw [reaches]; simp only [show (7 : Nat) ≠ 5 by decide, ↓reduceIte]
    change (([5, 6, 3] : List Nat).any fun c =>
      if _ : c < 7 then reaches overlapWitnessDNNF3.nodes 5 c else false) = true
    rw [List.any_eq_true]
    exact ⟨5, by simp, by simp [reaches]⟩
  have hdisjF := filterTo_varsAt_disjoint hD hUne5 7 hreach57
  rcases dnnf_balanced_rect_cover (by omega) hD with ⟨R, hcov, _, hlen⟩
  exact ⟨hD, hnotDet, hdisjF, R, hcov, hlen⟩

end PNP.DeHaan18DNNFRectCoverCore
