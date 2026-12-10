/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CDM '13 Tensor Contraction Core (`*`, `*_{i,j}`, Proposition 2, Observation 3)

This module establishes the multidimensional tensor and contraction-formula foundations for
Florent Capelli, Arnaud Durand, and Stefan Mengel, *The Arithmetic Complexity of Tensor
Contractions*, *STACS 2013*, LIPIcs Vol. 20, pp. 365–376,
`https://doi.org/10.4230/LIPIcs.STACS.2013.365` (journal version: *Theory of Computing Systems*
58(4), pp. 506–527, 2016, `https://doi.org/10.1007/s00224-015-9630-8`), uniformly over every
commutative ring `[CommRing R]`.

## Core Components & Verified Precision Refinements

1. **Multi-Index Combinatorics & Dimension-`0` Scalar Support:**
   Defines `ValidIdx`, computable duplicate-free enumeration `allValidIdxs`, axis insertion
   `insertAt`, and explicit multidimensional tensors `Tensor R` indexed by `dims : List Nat`
   with `zero_outside`. Supporting `dims = []` (`dim = 0`) handles vector-vector scalar
   contractions (`u * v`) natively without conflating scalars with `1`-dimensional vectors.
2. **Generalized (`*_{i,j}`) & Standard (`*`) Contractions:**
   Defines `contractIJ` and `contractStd` (`i = dim T - 1, j = 0`), proves exact shape and
   entry identities, ring-homomorphism naturality, and the four vector-contraction axis-push
   identities driving zero-blowup total tameness for `{*_{i,j}}`-formulas.
3. **Associativity & Non-Associativity Dichotomy (Proposition 2 & Observation 3):**
   Proves `cdm13_prop_2` (`(T * G) * H = T * (G * H)` whenever `2 ≤ G.dim`) and
   `cdm13_obs_3_nonassoc` (explicit `2 × 2` matrix + 1D vector counterexample witnessing
   `(A * v) * B ≠ A * (v * B)` over every nontrivial commutative ring).
4. **Generalized & Standard Tensor Formulas with Repaired Representation Size:**
   Defines atomic entries `TensorAtom R n`, `InputTensor R n`, and `GenTensorFormula R n`
   with both raw size `rawSize` (Definition 5) and repaired representation size
   `repSize = |*-gates| + ∑ (‖T‖ + dim T)` preventing trivial size-`1` axis blowups, together
   with `IsStdFormula`, `IsVectorFree`, `maxdim`, `inputDim`, `maxOrder`, and `eval`.
-/

set_option autoImplicit false

namespace PNP.CDM13TensorContractionCore

open scoped BigOperators

/-! ## Section 1: Multi-Index Combinatorics (`ValidIdx`, `allValidIdxs`, `insertAt`) -/

/-- Predicate checking that `idx : List Nat` is a valid multi-index in `[n₁] × ⋯ × [nₖ]`
for shape `dims = [n₁, …, nₖ]`. For `dims = []` (dimension `0` scalars), the unique valid
multi-index is `[]`. -/
def ValidIdx : List Nat → List Nat → Prop
  | [], [] => True
  | d :: ds, i :: is => i < d ∧ ValidIdx ds is
  | _, _ => False

/-- Decidable instance for `ValidIdx`. -/
instance instDecidableValidIdx : (dims idx : List Nat) → Decidable (ValidIdx dims idx)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | d :: ds, i :: is =>
      letI := instDecidableValidIdx ds is
      inferInstanceAs (Decidable (i < d ∧ ValidIdx ds is))

/-- `ValidIdx [] idx` holds iff `idx = []`. -/
@[simp] theorem validIdx_nil_iff (idx : List Nat) : ValidIdx [] idx ↔ idx = [] := by
  cases idx <;> simp [ValidIdx]

/-- `ValidIdx (d :: ds) idx` holds iff `idx = i :: is` with `i < d` and `ValidIdx ds is`. -/
@[simp] theorem validIdx_cons_cons (d : Nat) (ds : List Nat) (i : Nat) (is : List Nat) :
    ValidIdx (d :: ds) (i :: is) ↔ i < d ∧ ValidIdx ds is := Iff.rfl

/-- Every valid multi-index has the same length as `dims`. -/
theorem ValidIdx.length_eq : ∀ {dims idx : List Nat}, ValidIdx dims idx → idx.length = dims.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [ValidIdx.length_eq h.2]

/-- Characterization of `ValidIdx` via length equality and pointwise strict inequalities. -/
theorem validIdx_iff_getElem :
    ∀ {dims idx : List Nat},
      ValidIdx dims idx ↔
        ∃ hlen : idx.length = dims.length, ∀ (k : Nat) (hk : k < dims.length),
          idx[k]'(hlen.symm ▸ hk) < dims[k]'hk
  | [], [] => ⟨fun _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, fun _ => trivial⟩
  | [], _ :: _ => ⟨False.elim, fun ⟨h, _⟩ => by simp at h⟩
  | _ :: _, [] => ⟨False.elim, fun ⟨h, _⟩ => by simp at h⟩
  | d :: ds, i :: is => by
      constructor
      · rintro ⟨hi, htl⟩
        obtain ⟨hlen, hget⟩ := (validIdx_iff_getElem (dims := ds) (idx := is)).mp htl
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero => exact hi
        | succ k' => exact hget k' (Nat.lt_of_succ_lt_succ hk)
      · rintro ⟨hlen, hget⟩
        have hlen' : is.length = ds.length := by simpa using hlen
        refine ⟨hget 0 (Nat.succ_pos _), (validIdx_iff_getElem (dims := ds) (idx := is)).mpr
          ⟨hlen', fun k hk => hget (k + 1) (Nat.succ_lt_succ hk)⟩⟩

/-- `ValidIdx` distributes over list concatenation `++`. -/
theorem validIdx_append :
    ∀ {d₁ d₂ e₁ e₂ : List Nat},
      ValidIdx d₁ e₁ → ValidIdx d₂ e₂ → ValidIdx (d₁ ++ d₂) (e₁ ++ e₂)
  | [], _, [], _, _, h₂ => h₂
  | _ :: _, _, _ :: _, _, h₁, h₂ => ⟨h₁.1, validIdx_append h₁.2 h₂⟩

/-- Converse splitting of `ValidIdx (d₁ ++ d₂) idx` into `take d₁.length` and `drop d₁.length`. -/
theorem validIdx_append_iff :
    ∀ {d₁ d₂ idx : List Nat},
      ValidIdx (d₁ ++ d₂) idx ↔
        ValidIdx d₁ (idx.take d₁.length) ∧ ValidIdx d₂ (idx.drop d₁.length)
  | [], d₂, idx => by simp
  | d :: ds, d₂, [] => by simp [ValidIdx]
  | d :: ds, d₂, i :: is => by
      simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
        validIdx_cons_cons, validIdx_append_iff (d₁ := ds) (d₂ := d₂) (idx := is), and_assoc]

/-- Computable duplicate-free enumeration of all valid multi-indices for shape `dims`. -/
def allValidIdxs : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap fun i => (allValidIdxs ds).map fun is => i :: is

/-- `idx ∈ allValidIdxs dims` iff `ValidIdx dims idx`. -/
theorem mem_allValidIdxs_iff :
    ∀ {dims idx : List Nat}, idx ∈ allValidIdxs dims ↔ ValidIdx dims idx
  | [], idx => by simp [allValidIdxs]
  | d :: ds, idx => by
      cases idx with
      | nil => simp [allValidIdxs, ValidIdx]
      | cons i is =>
          simp only [allValidIdxs, List.mem_flatMap, List.mem_range, List.mem_map,
            List.cons.injEq, validIdx_cons_cons]
          constructor
          · rintro ⟨a, ha, t, ht, rfl, rfl⟩
            exact ⟨ha, (mem_allValidIdxs_iff (dims := ds) (idx := t)).mp ht⟩
          · rintro ⟨hi, his⟩
            exact ⟨i, hi, is, (mem_allValidIdxs_iff (dims := ds) (idx := is)).mpr his, rfl, rfl⟩

/-- `(allValidIdxs dims).length = dims.prod`. -/
theorem allValidIdxs_length : ∀ dims : List Nat, (allValidIdxs dims).length = dims.prod
  | [] => rfl
  | d :: ds => by
      simp only [allValidIdxs, List.length_flatMap, List.length_map, List.prod_cons,
        allValidIdxs_length ds]
      have hmap : (List.range d).map (fun _ => ds.prod) = List.replicate d ds.prod := by
        rw [List.map_const', List.length_range]
      rw [hmap, List.sum_replicate, smul_eq_mul]

/-- `allValidIdxs dims` has no duplicate multi-indices. -/
theorem allValidIdxs_nodup : ∀ dims : List Nat, (allValidIdxs dims).Nodup
  | [] => List.nodup_singleton []
  | d :: ds => by
      unfold allValidIdxs
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => (allValidIdxs_nodup ds).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨_, _, hcons⟩ := List.mem_map.mp hx₂
      exact hab (List.cons.inj hcons).1.symm

/-- Insert element `x` at `0`-based position `k` in a list `xs`. -/
def insertAt {α : Type} (k : Nat) (x : α) (xs : List α) : List α :=
  xs.take k ++ [x] ++ xs.drop k

/-- Length of `insertAt k x xs` is `xs.length + 1`. -/
@[simp] theorem insertAt_length {α : Type} (k : Nat) (x : α) (xs : List α) :
    (insertAt k x xs).length = xs.length + 1 := by
  simp only [insertAt, List.length_append, List.length_take, List.length_singleton,
    List.length_drop]
  omega

/-- Inserting at `0` prepends `x :: xs`. -/
@[simp] theorem insertAt_zero {α : Type} (x : α) (xs : List α) :
    insertAt 0 x xs = x :: xs := rfl

/-- Inserting at `xs.length` appends `xs ++ [x]`. -/
@[simp] theorem insertAt_length_self {α : Type} (x : α) (xs : List α) :
    insertAt xs.length x xs = xs ++ [x] := by
  simp [insertAt]

/-- Recursive equation for `insertAt (k + 1) x (y :: ys)`. -/
@[simp] theorem insertAt_succ_cons {α : Type} (k : Nat) (x y : α) (ys : List α) :
    insertAt (k + 1) x (y :: ys) = y :: insertAt k x ys := by
  simp [insertAt]

/-- `insertAt` and `List.eraseIdx` cancel when `k ≤ xs.length`. -/
theorem eraseIdx_insertAt {α : Type} :
    ∀ (k : Nat) (x : α) (xs : List α), k ≤ xs.length → (insertAt k x xs).eraseIdx k = xs
  | 0, x, xs, _ => rfl
  | k + 1, x, [], hk => by simp at hk
  | k + 1, x, y :: ys, hk => by
      simp only [insertAt_succ_cons, List.eraseIdx_cons_succ]
      rw [eraseIdx_insertAt k x ys (Nat.le_of_succ_le_succ hk)]

/-- Inserting `xs[k]` back at `k` after `xs.eraseIdx k` recovers `xs`. -/
theorem insertAt_eraseIdx {α : Type} :
    ∀ (k : Nat) (xs : List α) (hk : k < xs.length),
      insertAt k (xs[k]'hk) (xs.eraseIdx k) = xs
  | 0, [], hk => absurd hk (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | k + 1, [], hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, y :: ys, hk => by
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, insertAt_succ_cons]
      rw [insertAt_eraseIdx k ys (Nat.lt_of_succ_lt_succ hk)]

/-- `ValidIdx` under `insertAt` and `eraseIdx`. -/
theorem validIdx_insertAt_iff :
    ∀ {dims e : List Nat} {k r : Nat} (hk : k < dims.length),
      ValidIdx dims (insertAt k r e) ↔ r < dims[k]'hk ∧ ValidIdx (dims.eraseIdx k) e
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | d :: ds, e, 0, r, _ => by
      simp [insertAt]
  | d :: ds, [], k + 1, r, hk => by
      cases ds with
      | nil => simp at hk
      | cons _ _ => simp [insertAt, ValidIdx]
  | d :: ds, a :: as, k + 1, r, hk => by
      simp only [insertAt_succ_cons, List.eraseIdx_cons_succ, List.getElem_cons_succ,
        validIdx_cons_cons, validIdx_insertAt_iff (dims := ds) (e := as) (k := k) (r := r)
          (Nat.lt_of_succ_lt_succ hk)]
      tauto

/-- `eraseIdx` commutes with `insertAt` when inserting at a strictly smaller index (`a < i`). -/
theorem insertAt_insertAt_lt {α : Type} :
    ∀ {a i : Nat} (x y : α) (xs : List α),
      a < i → a ≤ xs.length →
        insertAt i y (insertAt a x xs) = insertAt a x (insertAt (i - 1) y xs)
  | 0, 0, _, _, _, hlt, _ => absurd hlt (Nat.lt_irrefl 0)
  | 0, i + 1, x, y, xs, _, _ => by
      simp only [insertAt_zero, insertAt_succ_cons, Nat.add_sub_cancel]
  | a + 1, 0, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | a + 1, i + 1, x, y, [], _, hlen => by simp at hlen
  | a + 1, i + 1, x, y, z :: zs, hlt, hlen => by
      have hai : a < i := Nat.lt_of_succ_lt_succ hlt
      cases i with
      | zero => omega
      | succ i' =>
          simp only [insertAt_succ_cons, Nat.add_sub_cancel]
          congr 1
          exact insertAt_insertAt_lt x y zs hai (Nat.le_of_succ_le_succ hlen)

/-- `insertAt` commutes with `insertAt` when inserting at a weakly larger index (`i ≤ a`). -/
theorem insertAt_insertAt_ge {α : Type} {a i : Nat} (x y : α) (xs : List α)
    (hle : i ≤ a) (ha : a ≤ xs.length) :
    insertAt i y (insertAt a x xs) = insertAt (a + 1) x (insertAt i y xs) := by
  have hlt : i < a + 1 := Nat.lt_succ_of_le hle
  simpa using (insertAt_insertAt_lt y x xs hlt (le_trans hle ha)).symm

/-- `eraseIdx` commutation for two distinct positions (`c < i`). -/
theorem eraseIdx_eraseIdx_lt {α : Type} :
    ∀ (xs : List α) {c i : Nat}, c < i →
      (xs.eraseIdx i).eraseIdx c = (xs.eraseIdx c).eraseIdx (i - 1)
  | [], _, _, _ => by simp
  | x :: xs, 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | x :: xs, 0, i + 1, _ => by simp
  | x :: xs, c + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, c + 1, i + 1, h => by
      have hci : c < i := Nat.lt_of_succ_lt_succ h
      cases i with
      | zero => omega
      | succ i' =>
          simp only [List.eraseIdx_cons_succ, Nat.add_sub_cancel]
          congr 1
          exact eraseIdx_eraseIdx_lt xs hci

/-- `eraseIdx` commutation for two positions with `i ≤ c`. -/
theorem eraseIdx_eraseIdx_ge {α : Type} (xs : List α) {c i : Nat} (hle : i ≤ c) :
    (xs.eraseIdx i).eraseIdx c = (xs.eraseIdx (c + 1)).eraseIdx i := by
  simpa using (eraseIdx_eraseIdx_lt xs (Nat.lt_succ_of_le hle)).symm

/-- `eraseIdx` on a concatenation `xs ++ ys` when `k < xs.length`. -/
theorem eraseIdx_append_left' {α : Type} :
    ∀ (xs ys : List α) {k : Nat}, k < xs.length →
      (xs ++ ys).eraseIdx k = xs.eraseIdx k ++ ys
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | x :: xs, ys, k + 1, hk => by
      simp only [List.cons_append, List.eraseIdx_cons_succ]
      rw [eraseIdx_append_left' xs ys (Nat.lt_of_succ_lt_succ hk)]

/-- `eraseIdx` on a concatenation `xs ++ ys` when `xs.length ≤ k`. -/
theorem eraseIdx_append_right' {α : Type} :
    ∀ (xs ys : List α) {k : Nat}, xs.length ≤ k →
      (xs ++ ys).eraseIdx k = xs ++ ys.eraseIdx (k - xs.length)
  | [], ys, k, _ => by simp
  | x :: xs, ys, 0, hk => by simp at hk
  | x :: xs, ys, k + 1, hk => by
      simp only [List.cons_append, List.eraseIdx_cons_succ, List.length_cons,
        Nat.succ_sub_succ_eq_sub]
      rw [eraseIdx_append_right' xs ys (Nat.le_of_succ_le_succ hk)]

/-- `getElem` of `xs.eraseIdx i` at `c` equals `xs[if c < i then c else c + 1]`. -/
theorem getElem_eraseIdx_shift {α : Type} :
    ∀ (xs : List α) {i c : Nat} (hi : i < xs.length) (hc : c < (xs.eraseIdx i).length),
      (xs.eraseIdx i)[c]'hc =
        xs[if c < i then c else c + 1]'(by
          rw [List.length_eraseIdx_of_lt hi] at hc
          split_ifs <;> omega)
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, c, _, hc => by simp
  | x :: xs, i + 1, 0, _, _ => by simp
  | x :: xs, i + 1, c + 1, hi, hc => by
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hc' : c < (xs.eraseIdx i).length := by simpa using hc
      have ih := getElem_eraseIdx_shift xs hi' hc'
      by_cases hci : c < i
      · have hci' : c + 1 < i + 1 := Nat.succ_lt_succ hci
        simpa [hci, hci'] using ih
      · have hci' : ¬ c + 1 < i + 1 := fun h => hci (Nat.lt_of_succ_lt_succ h)
        simpa [hci, hci'] using ih

/-- `xs.getD k d = xs[k]` whenever `k < xs.length`. -/
theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {k : Nat} (hk : k < xs.length) :
    xs.getD k d = xs[k]'hk := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- `getD` of `xs.eraseIdx i` at `c < xs.length - 1` equals `xs.getD (if c < i then c else c + 1) 0`. -/
theorem getD_eraseIdx_shift (xs : List Nat) {i c : Nat} (hi : i < xs.length) (hc : c < xs.length - 1) :
    (xs.eraseIdx i).getD c 0 = xs.getD (if c < i then c else c + 1) 0 := by
  have hc' : c < (xs.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
  have hidx : (if c < i then c else c + 1) < xs.length := by split_ifs <;> omega
  rw [list_getD_eq_getElem _ _ hc', list_getD_eq_getElem _ _ hidx]
  exact getElem_eraseIdx_shift xs hi hc'

/-- For `k ≥ 1`, `xs.eraseIdx (xs.length - 1) = xs.dropLast`. -/
theorem eraseIdx_last_eq_dropLast {α : Type} :
    ∀ (xs : List α), 1 ≤ xs.length → xs.eraseIdx (xs.length - 1) = xs.dropLast
  | [], h => by simp at h
  | [_], _ => rfl
  | x :: y :: ys, _ => by
      have hlen : 1 ≤ (y :: ys).length := by simp
      have ih := eraseIdx_last_eq_dropLast (y :: ys) hlen
      simpa [List.dropLast] using ih

/-- `xs.eraseIdx 0 = xs.tail`. -/
@[simp] theorem eraseIdx_zero_eq_tail {α : Type} (xs : List α) :
    xs.eraseIdx 0 = xs.tail := by
  cases xs <;> rfl

/-- `insertAt k r (e₁ ++ e₂)` when `k ≤ e₁.length` inserts into `e₁`. -/
theorem insertAt_append_left {α : Type} (k : Nat) (r : α) (e₁ e₂ : List α) (hk : k ≤ e₁.length) :
    insertAt k r (e₁ ++ e₂) = insertAt k r e₁ ++ e₂ := by
  simp only [insertAt, List.take_append_of_le_length hk, List.drop_append_of_le_length hk,
    List.append_assoc]

/-- `insertAt (e₁.length + k) r (e₁ ++ e₂)` inserts at `k` into `e₂`. -/
theorem insertAt_append_right {α : Type} (k : Nat) (r : α) (e₁ e₂ : List α) :
    insertAt (e₁.length + k) r (e₁ ++ e₂) = e₁ ++ insertAt k r e₂ := by
  simp only [insertAt, List.take_append, List.drop_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    List.append_assoc]

/-- `dims.prod ≥ 1` whenever every axis extent in `dims` is positive. -/
theorem list_prod_pos_of_all_pos :
    ∀ {dims : List Nat}, dims.all (fun d => decide (0 < d)) = true → 0 < dims.prod
  | [], _ => Nat.zero_lt_one
  | d :: ds, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.mul_pos h.1 (list_prod_pos_of_all_pos h.2)

/-- Maximum axis extent of a shape `dims`. -/
def maxOrderDims (dims : List Nat) : Nat :=
  dims.foldr max 0

/-- Every element of `dims` is bounded by `maxOrderDims dims`. -/
theorem le_maxOrderDims_of_mem :
    ∀ {dims : List Nat} {d : Nat}, d ∈ dims → d ≤ maxOrderDims dims
  | [], _, h => nomatch h
  | x :: xs, d, h => by
      simp only [maxOrderDims, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (le_maxOrderDims_of_mem hmem) (le_max_right _ _)

/-- `maxOrderDims (d₁ ++ d₂) = max (maxOrderDims d₁) (maxOrderDims d₂)`. -/
theorem maxOrderDims_append :
    ∀ d₁ d₂ : List Nat, maxOrderDims (d₁ ++ d₂) = max (maxOrderDims d₁) (maxOrderDims d₂)
  | [], d₂ => by simp [maxOrderDims]
  | x :: xs, d₂ => by
      simp only [List.cons_append, maxOrderDims, List.foldr_cons]
      have ih := maxOrderDims_append xs d₂
      dsimp only [maxOrderDims] at ih
      rw [ih, max_assoc]

/-- `maxOrderDims (dims.eraseIdx k) ≤ maxOrderDims dims`. -/
theorem maxOrderDims_eraseIdx_le :
    ∀ (dims : List Nat) (k : Nat), maxOrderDims (dims.eraseIdx k) ≤ maxOrderDims dims
  | [], _ => Nat.le_refl 0
  | _ :: _, 0 => le_max_right _ _
  | x :: xs, k + 1 => by
      simp only [List.eraseIdx_cons_succ, maxOrderDims, List.foldr_cons]
      exact max_le_max_left x (maxOrderDims_eraseIdx_le xs k)

/-- If every axis extent in `dims` is positive, then `maxOrderDims dims ≤ dims.prod`. -/
theorem maxOrderDims_le_prod :
    ∀ {dims : List Nat}, dims.all (fun d => decide (0 < d)) = true → maxOrderDims dims ≤ dims.prod
  | [], _ => Nat.zero_le 1
  | d :: ds, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpos : 0 < ds.prod := list_prod_pos_of_all_pos h.2
      have ih : maxOrderDims ds ≤ ds.prod := maxOrderDims_le_prod h.2
      simp only [maxOrderDims, List.foldr_cons, List.prod_cons]
      refine max_le ?_ ?_
      · exact Nat.le_mul_of_pos_right d hpos
      · exact le_trans ih (Nat.le_mul_of_pos_left ds.prod h.1)

/-- If every axis extent in `dims` is bounded by `B`, then `dims.prod ≤ B ^ dims.length`. -/
theorem prod_le_pow_of_maxOrderDims_le :
    ∀ {dims : List Nat} {B : Nat}, maxOrderDims dims ≤ B → dims.prod ≤ B ^ dims.length
  | [], _, _ => by simp
  | d :: ds, B, h => by
      simp only [maxOrderDims, List.foldr_cons, max_le_iff] at h
      simp only [List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul h.1 (prod_le_pow_of_maxOrderDims_le h.2)

/-- `all (· > 0)` is preserved by `eraseIdx`. -/
theorem all_pos_eraseIdx :
    ∀ {dims : List Nat} (k : Nat),
      dims.all (fun d => decide (0 < d)) = true →
      (dims.eraseIdx k).all (fun d => decide (0 < d)) = true
  | [], _, _ => rfl
  | _ :: ds, 0, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact h.2
  | d :: ds, k + 1, h => by
      simp only [List.eraseIdx_cons_succ, List.all_cons, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, all_pos_eraseIdx k h.2⟩

/-! ## Section 2: Multidimensional Tensors (`Tensor R`) & Contractions (`*_{i,j}`, `*`) -/

/-- An explicit multidimensional tensor over commutative ring `R` of shape `dims = [n₁, …, nₖ]`
(including `dims = []` for `0`-dimensional scalars). Entries outside `ValidIdx dims` are
normalized to `0` so equality `T₁ = T₂` is ordinary propositional equality without casts. -/
structure Tensor (R : Type) [Zero R] where
  dims : List Nat
  entry : List Nat → R
  zero_outside : ∀ idx, ¬ ValidIdx dims idx → entry idx = 0

/-- Construct a normalized `Tensor R` from a shape `dims` and raw entry function `f`. -/
def Tensor.mkNorm {R : Type} [Zero R] (dims : List Nat) (f : List Nat → R) : Tensor R where
  dims := dims
  entry := fun idx => if ValidIdx dims idx then f idx else 0
  zero_outside := fun idx h => by simp [h]

/-- Shape of `Tensor.mkNorm dims f` is `dims`. -/
@[simp] theorem Tensor.mkNorm_dims {R : Type} [Zero R] (dims : List Nat) (f : List Nat → R) :
    (Tensor.mkNorm dims f).dims = dims := rfl

/-- Evaluation of `Tensor.mkNorm` on a valid multi-index. -/
@[simp] theorem Tensor.mkNorm_entry_of_valid {R : Type} [Zero R] (dims : List Nat)
    (f : List Nat → R) {idx : List Nat} (h : ValidIdx dims idx) :
    (Tensor.mkNorm dims f).entry idx = f idx := by
  simp [Tensor.mkNorm, h]

/-- Dimension (order/rank of index tuple) `dim(T) = T.dims.length`. -/
def Tensor.dim {R : Type} [Zero R] (T : Tensor R) : Nat :=
  T.dims.length

/-- Number of entries `‖T‖ = ∏ᵢ nᵢ` of tensor `T`. -/
def Tensor.orderSize {R : Type} [Zero R] (T : Tensor R) : Nat :=
  T.dims.prod

/-- Maximum axis extent `maxorder(T) = maxᵢ nᵢ` of tensor `T`. -/
def Tensor.maxOrder {R : Type} [Zero R] (T : Tensor R) : Nat :=
  maxOrderDims T.dims

/-- Scalar value `T[]` of a `0`-dimensional tensor (`dims = []`). -/
def Tensor.scalarVal {R : Type} [Zero R] (T : Tensor R) : R :=
  T.entry []

/-- Extensionality for `Tensor R`: equal shapes and equal entries on all valid multi-indices. -/
@[ext] theorem Tensor.ext {R : Type} [Zero R] {T₁ T₂ : Tensor R}
    (hdims : T₁.dims = T₂.dims)
    (hentry : ∀ idx, ValidIdx T₁.dims idx → T₁.entry idx = T₂.entry idx) : T₁ = T₂ := by
  cases T₁ with | mk d₁ e₁ z₁ =>
  cases T₂ with | mk d₂ e₂ z₂ =>
  dsimp only at hdims hentry
  subst hdims
  congr 1
  funext idx
  by_cases h : ValidIdx d₁ idx
  · exact hentry idx h
  · rw [z₁ idx h, z₂ idx h]

/-- Apply a ring homomorphism `φ : R →+* S` entrywise to a tensor `T : Tensor R`. -/
def Tensor.map {R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (T : Tensor R) :
    Tensor S where
  dims := T.dims
  entry := fun idx => φ (T.entry idx)
  zero_outside := fun idx h => by rw [T.zero_outside idx h, map_zero]

/-- Shape of `Tensor.map φ T` equals `T.dims`. -/
@[simp] theorem Tensor.map_dims {R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (T : Tensor R) : (T.map φ).dims = T.dims := rfl

/-- Generalized tensor contraction `T *_{i,j} G` (`0`-based axes `i` of `T` and `j` of `G`),
yielding shape `T.dims.eraseIdx i ++ G.dims.eraseIdx j` and entries
`∑ r < nᵢ, T[insertAt i r e₁] * G[insertAt j r e₂]`.
When `T` and `G` are both `1`-dimensional (`dims = [n]`), `T *_{0,0} G` is a `0`-dimensional
scalar tensor (`dims = []`) whose scalar value is the dot product `∑ r < n, T[r] * G[r]`. -/
def contractIJ {R : Type} [CommSemiring R] (i j : Nat) (T G : Tensor R) : Tensor R :=
  let dL := T.dims.eraseIdx i
  let dR := G.dims.eraseIdx j
  let kL := dL.length
  let n := T.dims.getD i 0
  Tensor.mkNorm (dL ++ dR) fun idx =>
    let eL := idx.take kL
    let eR := idx.drop kL
    ∑ r ∈ Finset.range n, T.entry (insertAt i r eL) * G.entry (insertAt j r eR)

/-- Standard CDM '13 contraction `T * G`, contracting the last axis (`dim T - 1`) of `T` with
the first axis (`0`) of `G`. -/
def contractStd {R : Type} [CommSemiring R] (T G : Tensor R) : Tensor R :=
  contractIJ (T.dim - 1) 0 T G

/-- Shape of `contractIJ i j T G`. -/
@[simp] theorem contractIJ_dims {R : Type} [CommSemiring R] (i j : Nat) (T G : Tensor R) :
    (contractIJ i j T G).dims = T.dims.eraseIdx i ++ G.dims.eraseIdx j := rfl

/-- Dimension of `contractIJ i j T G` when `i < T.dim` and `j < G.dim`. -/
theorem contractIJ_dim {R : Type} [CommSemiring R] {i j : Nat} {T G : Tensor R}
    (hi : i < T.dim) (hj : j < G.dim) :
    (contractIJ i j T G).dim = T.dim + G.dim - 2 := by
  unfold Tensor.dim at hi hj ⊢
  simp only [contractIJ_dims, List.length_append, List.length_eraseIdx_of_lt hi,
    List.length_eraseIdx_of_lt hj]
  omega

/-- Entry formula for `contractIJ i j T G` on split valid indices `eL ++ eR`. -/
theorem contractIJ_entry_append {R : Type} [CommSemiring R] {i j : Nat} {T G : Tensor R}
    {eL eR : List Nat} (hL : ValidIdx (T.dims.eraseIdx i) eL)
    (hR : ValidIdx (G.dims.eraseIdx j) eR) :
    (contractIJ i j T G).entry (eL ++ eR) =
      ∑ r ∈ Finset.range (T.dims.getD i 0),
        T.entry (insertAt i r eL) * G.entry (insertAt j r eR) := by
  have hv : ValidIdx (T.dims.eraseIdx i ++ G.dims.eraseIdx j) (eL ++ eR) :=
    validIdx_append hL hR
  have hlen : eL.length = (T.dims.eraseIdx i).length := hL.length_eq
  simp only [contractIJ, Tensor.mkNorm_entry_of_valid _ _ hv]
  rw [← hlen, List.take_left, List.drop_left]

/-- Scalar dot-product formula for contracting two `1`-dimensional tensors of matching length `n`. -/
theorem contractStd_vec_vec {R : Type} [CommSemiring R] {T G : Tensor R} {n : Nat}
    (hT : T.dims = [n]) (hG : G.dims = [n]) :
    (contractStd T G).dims = [] ∧
    (contractStd T G).scalarVal = ∑ r ∈ Finset.range n, T.entry [r] * G.entry [r] := by
  have hd : (contractStd T G).dims = [] := by
    simp [contractStd, contractIJ, Tensor.dim, hT, hG]
  refine ⟨hd, ?_⟩
  have hL : ValidIdx (T.dims.eraseIdx (T.dim - 1)) [] := by simp [Tensor.dim, hT]
  have hR : ValidIdx (G.dims.eraseIdx 0) [] := by simp [hG]
  have he := contractIJ_entry_append (i := T.dim - 1) (j := 0) (T := T) (G := G) hL hR
  simpa [contractStd, Tensor.scalarVal, Tensor.dim, hT] using he

/-- Entry formula for standard contraction `contractStd T G` on split valid indices `eL ++ eR`. -/
theorem contractStd_entry_append {R : Type} [CommSemiring R] {T G : Tensor R}
    (hT : 1 ≤ T.dim) {eL eR : List Nat}
    (hL : ValidIdx T.dims.dropLast eL) (hR : ValidIdx G.dims.tail eR) :
    (contractStd T G).entry (eL ++ eR) =
      ∑ r ∈ Finset.range (T.dims.getD (T.dim - 1) 0),
        T.entry (eL ++ [r]) * G.entry (r :: eR) := by
  have her : T.dims.eraseIdx (T.dim - 1) = T.dims.dropLast := eraseIdx_last_eq_dropLast T.dims hT
  have hL' : ValidIdx (T.dims.eraseIdx (T.dim - 1)) eL := her.symm ▸ hL
  have hR' : ValidIdx (G.dims.eraseIdx 0) eR := by simpa using hR
  have he := contractIJ_entry_append (i := T.dim - 1) (j := 0) (T := T) (G := G) hL' hR'
  have hlen : eL.length = T.dim - 1 := by
    rw [hL'.length_eq, List.length_eraseIdx_of_lt (by unfold Tensor.dim at hT ⊢; omega)]
    rfl
  simpa [contractStd, ← hlen] using he

/-- `Tensor.map φ` commutes with generalized contraction `contractIJ`. -/
theorem map_contractIJ {R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (i j : Nat) (T G : Tensor R) :
    (contractIJ i j T G).map φ = contractIJ i j (T.map φ) (G.map φ) := by
  apply Tensor.ext
  · rfl
  intro idx hidx
  simp only [Tensor.map_dims, contractIJ_dims] at hidx
  simp only [Tensor.map, contractIJ, Tensor.mkNorm_entry_of_valid _ _ hidx, map_sum, map_mul]

/-- Contracting a `1`-dimensional vector `E` on the left (`E *_{0,c} F`) equals contracting it
on the right (`F *_{c,0} E`) over any commutative semiring. -/
theorem contractIJ_vec_comm {R : Type} [CommSemiring R] {c : Nat} {F E : Tensor R}
    (hE : E.dim = 1) (hmatch : E.dims.getD 0 0 = F.dims.getD c 0) :
    contractIJ 0 c E F = contractIJ c 0 F E := by
  have hE0 : E.dims.eraseIdx 0 = [] := by
    cases hd : E.dims with
    | nil => simp [Tensor.dim, hd] at hE
    | cons d ds =>
        cases ds with
        | nil => simp
        | cons _ _ => simp [Tensor.dim, hd] at hE
  have hdims : (contractIJ 0 c E F).dims = (contractIJ c 0 F E).dims := by
    simp [contractIJ_dims, hE0]
  apply Tensor.ext hdims
  intro idx hidx
  have hv : ValidIdx (F.dims.eraseIdx c) idx := by simpa [contractIJ_dims, hE0] using hidx
  have hL := contractIJ_entry_append (i := 0) (j := c) (T := E) (G := F)
    (eL := []) (eR := idx) (by simp [hE0]) hv
  have hR := contractIJ_entry_append (i := c) (j := 0) (T := F) (G := E)
    (eL := idx) (eR := []) hv (by simp [hE0])
  simp only [List.nil_append, List.append_nil, insertAt_zero] at hL hR
  rw [hL, hR, hmatch]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

/-! ## Section 3: Proposition 2 (Associativity) & Observation 3 (Non-Associativity) -/

/-- Shape of `contractStd T G` when `1 ≤ T.dim`. -/
theorem contractStd_dims {R : Type} [CommSemiring R] {T G : Tensor R} (hT : 1 ≤ T.dim) :
    (contractStd T G).dims = T.dims.dropLast ++ G.dims.tail := by
  simp only [contractStd, contractIJ_dims, eraseIdx_zero_eq_tail]
  rw [Tensor.dim, eraseIdx_last_eq_dropLast T.dims hT]

private theorem list_tail_last_eq_getD :
    ∀ (xs : List Nat) (h : 2 ≤ xs.length),
      xs.tail[xs.tail.length - 1]'(by simp; omega) = xs.getD (xs.length - 1) 0
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _, _ => by
      rw [list_getD_eq_getElem _ _ (by simp)]
      simp

/-- **CDM '13 Proposition 2 (Associativity for `dim(G) ≥ 2`):**
Standard tensor contraction satisfies `(T * G) * H = T * (G * H)` over every commutative semiring
whenever `dim(T) ≥ 1`, `dim(G) ≥ 2`, `dim(H) ≥ 1`, and the contracted boundary axes match. -/
theorem cdm13_prop_2 {R : Type} [CommSemiring R] (T G H : Tensor R)
    (hT : 1 ≤ T.dim) (hG : 2 ≤ G.dim)
    (hTG : T.dims.getD (T.dim - 1) 0 = G.dims.getD 0 0) :
    contractStd (contractStd T G) H = contractStd T (contractStd G H) := by
  have hG1 : 1 ≤ G.dim := le_trans (by omega) hG
  have hGt_pos : 1 ≤ G.dims.tail.length := by
    simp only [List.length_tail]; unfold Tensor.dim at hG; omega
  have hGd_pos : 1 ≤ G.dims.dropLast.length := by
    simp only [List.length_dropLast]; unfold Tensor.dim at hG; omega
  have hGmid : G.dims.tail.dropLast = G.dims.dropLast.tail := by
    cases hd : G.dims with
    | nil => simp [Tensor.dim, hd] at hG
    | cons a rest =>
        cases rest with
        | nil => simp [Tensor.dim, hd] at hG
        | cons b bs => simp [List.dropLast]
  have hTG_dims : (contractStd T G).dims = T.dims.dropLast ++ G.dims.tail :=
    contractStd_dims hT
  have hGH_dims : (contractStd G H).dims = G.dims.dropLast ++ H.dims.tail :=
    contractStd_dims hG1
  have hTG_dim : 1 ≤ (contractStd T G).dim := by
    unfold Tensor.dim; rw [hTG_dims, List.length_append]; omega
  have hGH_dim : 1 ≤ (contractStd G H).dim := by
    unfold Tensor.dim; rw [hGH_dims, List.length_append]; omega
  have hL_dims : (contractStd (contractStd T G) H).dims =
      T.dims.dropLast ++ G.dims.tail.dropLast ++ H.dims.tail := by
    rw [contractStd_dims hTG_dim, hTG_dims,
      List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos hGt_pos)]
  have hR_dims : (contractStd T (contractStd G H)).dims =
      T.dims.dropLast ++ G.dims.tail.dropLast ++ H.dims.tail := by
    rw [contractStd_dims hT, hGH_dims,
      List.tail_append_of_ne_nil (List.ne_nil_of_length_pos hGd_pos), ← hGmid,
      List.append_assoc]
  apply Tensor.ext (hL_dims.trans hR_dims.symm)
  intro idx hidx
  rw [hL_dims] at hidx
  have hsplit1 := (validIdx_append_iff (d₁ := T.dims.dropLast ++ G.dims.tail.dropLast)
    (d₂ := H.dims.tail)).mp hidx
  set e12 := idx.take (T.dims.dropLast ++ G.dims.tail.dropLast).length
  set e3 := idx.drop (T.dims.dropLast ++ G.dims.tail.dropLast).length
  have hidx_eq1 : idx = e12 ++ e3 := (List.take_append_drop _ _).symm
  have hsplit2 := (validIdx_append_iff (d₁ := T.dims.dropLast) (d₂ := G.dims.tail.dropLast)).mp hsplit1.1
  set e1 := e12.take T.dims.dropLast.length
  set e2 := e12.drop T.dims.dropLast.length
  have he12_eq : e12 = e1 ++ e2 := (List.take_append_drop _ _).symm
  have hv1 : ValidIdx T.dims.dropLast e1 := hsplit2.1
  have hv2 : ValidIdx G.dims.tail.dropLast e2 := hsplit2.2
  have hv3 : ValidIdx H.dims.tail e3 := hsplit1.2
  have hidx_full : idx = (e1 ++ e2) ++ e3 := by rw [hidx_eq1, he12_eq]
  have hidx_assoc : idx = e1 ++ (e2 ++ e3) := by rw [hidx_full, List.append_assoc]
  have hGt_last_eq : G.dims.tail[G.dims.tail.length - 1]'(by omega) =
      G.dims.getD (G.dim - 1) 0 := list_tail_last_eq_getD G.dims hG
  have hTG_last : (contractStd T G).dims.getD ((contractStd T G).dim - 1) 0 =
      G.dims.getD (G.dim - 1) 0 := by
    have h1 : (contractStd T G).dim - 1 = T.dims.dropLast.length + (G.dims.tail.length - 1) := by
      unfold Tensor.dim; rw [hTG_dims, List.length_append]; omega
    rw [hTG_dims, h1, list_getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simpa only [Nat.add_sub_cancel_left] using hGt_last_eq
  have hv12_drop : ValidIdx (contractStd T G).dims.dropLast (e1 ++ e2) := by
    rw [hTG_dims, List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos hGt_pos)]
    exact validIdx_append hv1 hv2
  have hv23_tail : ValidIdx (contractStd G H).dims.tail (e2 ++ e3) := by
    rw [hGH_dims, List.tail_append_of_ne_nil (List.ne_nil_of_length_pos hGd_pos), ← hGmid]
    exact validIdx_append hv2 hv3
  have hLHS : (contractStd (contractStd T G) H).entry idx =
      ∑ s ∈ Finset.range (G.dims.getD (G.dim - 1) 0),
        (∑ r ∈ Finset.range (T.dims.getD (T.dim - 1) 0),
          T.entry (e1 ++ [r]) * G.entry (r :: (e2 ++ [s]))) * H.entry (s :: e3) := by
    rw [hidx_full, contractStd_entry_append hTG_dim hv12_drop hv3, hTG_last]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_lt : s < G.dims.getD (G.dim - 1) 0 := Finset.mem_range.mp hs
    have hv2s : ValidIdx G.dims.tail (e2 ++ [s]) := by
      have hGt_eq : G.dims.tail = G.dims.tail.dropLast ++ [G.dims.getD (G.dim - 1) 0] := by
        have hne : G.dims.tail ≠ [] := List.ne_nil_of_length_pos hGt_pos
        have hgl : G.dims.tail.getLast hne = G.dims.getD (G.dim - 1) 0 := by
          rw [List.getLast_eq_getElem]; exact hGt_last_eq
        rw [← hgl, List.dropLast_append_getLast hne]
      rw [hGt_eq]
      exact validIdx_append hv2 ⟨hs_lt, trivial⟩
    rw [List.append_assoc, contractStd_entry_append hT hv1 hv2s]
  have hRHS : (contractStd T (contractStd G H)).entry idx =
      ∑ r ∈ Finset.range (T.dims.getD (T.dim - 1) 0),
        T.entry (e1 ++ [r]) *
          ∑ s ∈ Finset.range (G.dims.getD (G.dim - 1) 0),
            G.entry ((r :: e2) ++ [s]) * H.entry (s :: e3) := by
    rw [hidx_assoc, contractStd_entry_append hT hv1 hv23_tail]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < G.dims.getD 0 0 := by rw [← hTG]; exact Finset.mem_range.mp hr
    have hvr2 : ValidIdx G.dims.dropLast (r :: e2) := by
      have hGd_eq : G.dims.dropLast = G.dims.getD 0 0 :: G.dims.tail.dropLast := by
        cases hd : G.dims with
        | nil => simp [Tensor.dim, hd] at hG
        | cons a rest =>
            cases rest with
            | nil => simp [Tensor.dim, hd] at hG
            | cons b bs => simp [List.dropLast]
      rw [hGd_eq]
      exact ⟨hr_lt, hv2⟩
    have hcons_app : r :: (e2 ++ e3) = (r :: e2) ++ e3 := rfl
    rw [hcons_app, contractStd_entry_append hG1 hvr2 hv3]
  rw [hLHS, hRHS]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  rfl

/-- Explicit `2 × 2` matrix `A = [[0, 1], [0, 0]]` used in CDM '13 Observation 3. -/
def obs3MatA (R : Type) [CommRing R] : Tensor R :=
  Tensor.mkNorm [2, 2] fun idx => if idx = [0, 1] then 1 else 0

/-- Explicit 1D vector `v = [0, 1]` used in CDM '13 Observation 3. -/
def obs3VecV (R : Type) [CommRing R] : Tensor R :=
  Tensor.mkNorm [2] fun idx => if idx = [1] then 1 else 0

/-- Explicit `2 × 2` matrix `B = [[1, 0], [0, 0]]` used in CDM '13 Observation 3. -/
def obs3MatB (R : Type) [CommRing R] : Tensor R :=
  Tensor.mkNorm [2, 2] fun idx => if idx = [0, 0] then 1 else 0

/-- **CDM '13 Observation 3 (Non-Associativity at `dim(G) = 1`):**
Over every nontrivial commutative ring `R`, contracting `A = [[0, 1], [0, 0]]`, `v = [0, 1]`,
and `B = [[1, 0], [0, 0]]` yields `((A * v) * B)[0] = 1` whereas `(A * (v * B))[0] = 0`, so
`(A * v) * B ≠ A * (v * B)`. -/
theorem cdm13_obs_3_nonassoc (R : Type) [CommRing R] [Nontrivial R] :
    (contractStd (contractStd (obs3MatA R) (obs3VecV R)) (obs3MatB R)).dims = [2] ∧
    (contractStd (obs3MatA R) (contractStd (obs3VecV R) (obs3MatB R))).dims = [2] ∧
    (contractStd (contractStd (obs3MatA R) (obs3VecV R)) (obs3MatB R)).entry [0] = 1 ∧
    (contractStd (obs3MatA R) (contractStd (obs3VecV R) (obs3MatB R))).entry [0] = 0 ∧
    contractStd (contractStd (obs3MatA R) (obs3VecV R)) (obs3MatB R) ≠
      contractStd (obs3MatA R) (contractStd (obs3VecV R) (obs3MatB R)) := by
  have hdL : (contractStd (contractStd (obs3MatA R) (obs3VecV R)) (obs3MatB R)).dims = [2] := rfl
  have hdR : (contractStd (obs3MatA R) (contractStd (obs3VecV R) (obs3MatB R))).dims = [2] := rfl
  have hL0 : (contractStd (contractStd (obs3MatA R) (obs3VecV R)) (obs3MatB R)).entry [0] = 1 := by
    simp [contractStd, contractIJ, Tensor.dim, obs3MatA, obs3VecV, obs3MatB, Tensor.mkNorm,
      ValidIdx, Finset.sum_range_succ, insertAt]
  have hR0 : (contractStd (obs3MatA R) (contractStd (obs3VecV R) (obs3MatB R))).entry [0] = 0 := by
    simp [contractStd, contractIJ, Tensor.dim, obs3MatA, obs3VecV, obs3MatB, Tensor.mkNorm,
      ValidIdx, Finset.sum_range_succ, insertAt]
  refine ⟨hdL, hdR, hL0, hR0, fun heq => ?_⟩
  have h01 : (1 : R) = 0 := by rw [← hL0, heq, hR0]
  exact one_ne_zero h01

/-! ## Section 4: Vector-Contraction Axis-Push Identities for `*_{i,j}` -/

/-- **Left-Axis Push Identity for `*_{i,j}`:**
When `dim(F₁) ≥ 2` and `c < dim(F₁) - 1` (so axis `c` of `F₁ *_{i,j} F₂` originates from axis
`a = if c < i then c else c + 1` of `F₁`), contracting `F₁ *_{i,j} F₂` with a 1D vector `E`
at axis `c` equals contracting `F₁` with `E` at axis `a` first and then contracting with `F₂`
at shifted axis `i' = if c < i then i - 1 else i`. -/
theorem contractIJ_vec_push_left {R : Type} [CommSemiring R]
    {i j c : Nat} {F₁ F₂ E : Tensor R}
    (hi : i < F₁.dim) (hc : c < F₁.dim - 1)
    (hE : E.dim = 1)
    (hmatchE : (contractIJ i j F₁ F₂).dims.getD c 0 = E.dims.getD 0 0) :
    let a := if c < i then c else c + 1
    let i' := if c < i then i - 1 else i
    contractIJ c 0 (contractIJ i j F₁ F₂) E =
      contractIJ i' j (contractIJ a 0 F₁ E) F₂ := by
  intro a i'
  have hE0 : E.dims.eraseIdx 0 = [] := by
    cases hd : E.dims with
    | nil => simp [Tensor.dim, hd] at hE
    | cons d ds =>
        cases ds with
        | nil => simp
        | cons _ _ => simp [Tensor.dim, hd] at hE
  have hdL_len : (F₁.dims.eraseIdx i).length = F₁.dim - 1 := List.length_eraseIdx_of_lt hi
  have ha_lt : a < F₁.dim := by dsimp only [a]; split_ifs <;> unfold Tensor.dim at hi hc ⊢ <;> omega
  have hE_eq_a : F₁.dims.getD a 0 = E.dims.getD 0 0 := by
    have hc_lt_dL : c < (F₁.dims.eraseIdx i).length := by rw [hdL_len]; exact hc
    have hget : (contractIJ i j F₁ F₂).dims.getD c 0 = (F₁.dims.eraseIdx i).getD c 0 := by
      simp only [contractIJ_dims]
      rw [list_getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left hc_lt_dL, ← list_getD_eq_getElem _ _ hc_lt_dL]
    rw [← hmatchE, hget]
    exact (getD_eraseIdx_shift F₁.dims hi hc).symm
  have herase_eq : (F₁.dims.eraseIdx i).eraseIdx c = (F₁.dims.eraseIdx a).eraseIdx i' := by
    dsimp only [a, i']
    split_ifs with hci
    · exact eraseIdx_eraseIdx_lt F₁.dims hci
    · exact eraseIdx_eraseIdx_ge F₁.dims (Nat.le_of_not_lt hci)
  have hi'_get : (F₁.dims.eraseIdx a).getD i' 0 = F₁.dims.getD i 0 := by
    have hi'_lt : i' < F₁.dims.length - 1 := by
      dsimp only [i']; unfold Tensor.dim at hi hc; split_ifs <;> omega
    rw [getD_eraseIdx_shift F₁.dims ha_lt hi'_lt]
    congr 1
    dsimp only [a, i']
    split_ifs <;> omega
  have hdims : (contractIJ c 0 (contractIJ i j F₁ F₂) E).dims =
      (contractIJ i' j (contractIJ a 0 F₁ E) F₂).dims := by
    simp only [contractIJ_dims, hE0, List.append_nil]
    rw [eraseIdx_append_left' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j) (by rw [hdL_len]; exact hc),
      herase_eq]
  apply Tensor.ext hdims
  intro idx hidx
  simp only [contractIJ_dims, hE0, List.append_nil] at hidx
  rw [eraseIdx_append_left' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j) (by rw [hdL_len]; exact hc)] at hidx
  have hsp := (validIdx_append_iff (d₁ := (F₁.dims.eraseIdx i).eraseIdx c)
    (d₂ := F₂.dims.eraseIdx j)).mp hidx
  set e1 := idx.take ((F₁.dims.eraseIdx i).eraseIdx c).length
  set e2 := idx.drop ((F₁.dims.eraseIdx i).eraseIdx c).length
  have hidx_eq : idx = e1 ++ e2 := (List.take_append_drop _ _).symm
  have hv1 : ValidIdx ((F₁.dims.eraseIdx i).eraseIdx c) e1 := hsp.1
  have hv2 : ValidIdx (F₂.dims.eraseIdx j) e2 := hsp.2
  have hv1' : ValidIdx ((F₁.dims.eraseIdx a).eraseIdx i') e1 := herase_eq ▸ hv1
  have hv_all_L : ValidIdx ((contractIJ i j F₁ F₂).dims.eraseIdx c) (e1 ++ e2) := by
    simp only [contractIJ_dims]
    rw [eraseIdx_append_left' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j) (by rw [hdL_len]; exact hc)]
    exact validIdx_append hv1 hv2
  have hLHS : (contractIJ c 0 (contractIJ i j F₁ F₂) E).entry idx =
      ∑ s ∈ Finset.range (F₁.dims.getD a 0),
        (∑ r ∈ Finset.range (F₁.dims.getD i 0),
          F₁.entry (insertAt i r (insertAt c s e1)) * F₂.entry (insertAt j r e2)) * E.entry [s] := by
    rw [hidx_eq]
    have h1 := contractIJ_entry_append (i := c) (j := 0) (T := contractIJ i j F₁ F₂) (G := E)
      (eL := e1 ++ e2) (eR := []) hv_all_L (by simp [hE0])
    simp only [List.append_nil, insertAt_zero] at h1
    rw [h1, hmatchE, ← hE_eq_a]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_lt : s < (F₁.dims.eraseIdx i)[c]'(by rw [hdL_len]; exact hc) := by
      have hs1 := Finset.mem_range.mp hs
      rw [← list_getD_eq_getElem _ _ (by rw [hdL_len]; exact hc), getD_eraseIdx_shift F₁.dims hi hc]
      exact hs1
    have hc_le : c ≤ e1.length := by
      rw [hv1.length_eq, List.length_eraseIdx_of_lt (by rw [hdL_len]; exact hc), hdL_len]
      unfold Tensor.dim at hc ⊢; omega
    have hvs : ValidIdx (F₁.dims.eraseIdx i) (insertAt c s e1) :=
      (validIdx_insertAt_iff (by rw [hdL_len]; exact hc)).mpr ⟨hs_lt, hv1⟩
    rw [insertAt_append_left c s e1 e2 hc_le,
      contractIJ_entry_append (i := i) (j := j) (T := F₁) (G := F₂) hvs hv2]
  have hRHS : (contractIJ i' j (contractIJ a 0 F₁ E) F₂).entry idx =
      ∑ r ∈ Finset.range (F₁.dims.getD i 0),
        (∑ s ∈ Finset.range (F₁.dims.getD a 0),
          F₁.entry (insertAt a s (insertAt i' r e1)) * E.entry [s]) * F₂.entry (insertAt j r e2) := by
    rw [hidx_eq]
    have h1 := contractIJ_entry_append (i := i') (j := j) (T := contractIJ a 0 F₁ E) (G := F₂)
      (eL := e1) (eR := e2) (by simpa [contractIJ_dims, hE0] using hv1') hv2
    rw [h1]
    simp only [contractIJ_dims, hE0, List.append_nil]
    rw [hi'_get]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < (F₁.dims.eraseIdx a)[i']'(by
        rw [List.length_eraseIdx_of_lt ha_lt]; dsimp only [i']; unfold Tensor.dim at hi hc; split_ifs <;> omega) := by
      have hr1 := Finset.mem_range.mp hr
      rw [← list_getD_eq_getElem, hi'_get]; exact hr1
    have hvr : ValidIdx (F₁.dims.eraseIdx a) (insertAt i' r e1) :=
      (validIdx_insertAt_iff _).mpr ⟨hr_lt, hv1'⟩
    have h2 := contractIJ_entry_append (i := a) (j := 0) (T := F₁) (G := E)
      (eL := insertAt i' r e1) (eR := []) hvr (by simp [hE0])
    simp only [List.append_nil, insertAt_zero] at h2
    rw [h2]
  rw [hLHS, hRHS]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have he1_len : e1.length = F₁.dim - 2 := by
    rw [hv1.length_eq, List.length_eraseIdx_of_lt (by rw [hdL_len]; exact hc), hdL_len]
    unfold Tensor.dim at hc ⊢; omega
  have hins_eq : insertAt i r (insertAt c s e1) = insertAt a s (insertAt i' r e1) := by
    dsimp only [a, i']
    split_ifs with hci
    · exact insertAt_insertAt_lt s r e1 hci (by omega)
    · exact insertAt_insertAt_ge s r e1 (Nat.le_of_not_lt hci) (by omega)
  rw [hins_eq]; ring

/-- **Right-Axis Push Identity for `*_{i,j}`:**
When `dim(F₂) ≥ 2` and `dim(F₁) - 1 ≤ c < dim(F₁) + dim(F₂) - 2` (so axis `c` originates from
axis `b = if c₂ < j then c₂ else c₂ + 1` of `F₂`, where `c₂ = c - (dim(F₁) - 1)`), contracting
`F₁ *_{i,j} F₂` with a 1D vector `E` at axis `c` equals contracting `F₂` with `E` at axis `b`
first and then contracting `F₁` with the result at shifted axis `j' = if c₂ < j then j - 1 else j`. -/
theorem contractIJ_vec_push_right {R : Type} [CommSemiring R]
    {i j c : Nat} {F₁ F₂ E : Tensor R}
    (hi : i < F₁.dim) (hj : j < F₂.dim)
    (hc1 : F₁.dim - 1 ≤ c) (hc2 : c < F₁.dim + F₂.dim - 2)
    (hE : E.dim = 1)
    (hmatch12 : F₁.dims.getD i 0 = F₂.dims.getD j 0)
    (hmatchE : (contractIJ i j F₁ F₂).dims.getD c 0 = E.dims.getD 0 0) :
    let c₂ := c - (F₁.dim - 1)
    let b := if c₂ < j then c₂ else c₂ + 1
    let j' := if c₂ < j then j - 1 else j
    contractIJ c 0 (contractIJ i j F₁ F₂) E =
      contractIJ i j' F₁ (contractIJ b 0 F₂ E) := by
  intro c₂ b j'
  have hE0 : E.dims.eraseIdx 0 = [] := by
    cases hd : E.dims with
    | nil => simp [Tensor.dim, hd] at hE
    | cons d ds =>
        cases ds with
        | nil => simp
        | cons _ _ => simp [Tensor.dim, hd] at hE
  have hdL_len : (F₁.dims.eraseIdx i).length = F₁.dim - 1 := List.length_eraseIdx_of_lt hi
  have hdR_len : (F₂.dims.eraseIdx j).length = F₂.dim - 1 := List.length_eraseIdx_of_lt hj
  have hc₂_lt : c₂ < F₂.dim - 1 := by dsimp only [c₂]; unfold Tensor.dim at hi hj hc1 hc2 ⊢; omega
  have hb_lt : b < F₂.dim := by dsimp only [b]; unfold Tensor.dim at hj hc₂_lt ⊢; split_ifs <;> omega
  have hE_eq_b : F₂.dims.getD b 0 = E.dims.getD 0 0 := by
    have hc_ge_dL : (F₁.dims.eraseIdx i).length ≤ c := by rw [hdL_len]; exact hc1
    have hget : (contractIJ i j F₁ F₂).dims.getD c 0 = (F₂.dims.eraseIdx j).getD c₂ 0 := by
      simp only [contractIJ_dims]
      have htot : c < (F₁.dims.eraseIdx i ++ F₂.dims.eraseIdx j).length := by
        rw [List.length_append, hdL_len, hdR_len]; omega
      have hsub_eq : c - (F₁.dims.eraseIdx i).length = c₂ := by simp [c₂, hdL_len]
      rw [list_getD_eq_getElem _ _ htot, List.getElem_append_right hc_ge_dL,
        list_getD_eq_getElem _ _ (by rw [hdR_len]; exact hc₂_lt)]
      simp only [hsub_eq]
    rw [← hmatchE, hget]
    exact (getD_eraseIdx_shift F₂.dims hj hc₂_lt).symm
  have herase_eq : (F₂.dims.eraseIdx j).eraseIdx c₂ = (F₂.dims.eraseIdx b).eraseIdx j' := by
    dsimp only [b, j']
    split_ifs with hcj
    · exact eraseIdx_eraseIdx_lt F₂.dims hcj
    · exact eraseIdx_eraseIdx_ge F₂.dims (Nat.le_of_not_lt hcj)
  have hdims : (contractIJ c 0 (contractIJ i j F₁ F₂) E).dims =
      (contractIJ i j' F₁ (contractIJ b 0 F₂ E)).dims := by
    simp only [contractIJ_dims, hE0, List.append_nil]
    rw [eraseIdx_append_right' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j) (by rw [hdL_len]; exact hc1),
      hdL_len, herase_eq]
  apply Tensor.ext hdims
  intro idx hidx
  simp only [contractIJ_dims, hE0, List.append_nil] at hidx
  rw [eraseIdx_append_right' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j) (by rw [hdL_len]; exact hc1),
    hdL_len] at hidx
  have hsp := (validIdx_append_iff (d₁ := F₁.dims.eraseIdx i)
    (d₂ := (F₂.dims.eraseIdx j).eraseIdx c₂)).mp hidx
  set e1 := idx.take (F₁.dims.eraseIdx i).length
  set e2 := idx.drop (F₁.dims.eraseIdx i).length
  have hidx_eq : idx = e1 ++ e2 := (List.take_append_drop _ _).symm
  have hv1 : ValidIdx (F₁.dims.eraseIdx i) e1 := hsp.1
  have hv2 : ValidIdx ((F₂.dims.eraseIdx j).eraseIdx c₂) e2 := hsp.2
  have hv2' : ValidIdx ((F₂.dims.eraseIdx b).eraseIdx j') e2 := herase_eq ▸ hv2
  have hv_all_L : ValidIdx ((contractIJ i j F₁ F₂).dims.eraseIdx c) (e1 ++ e2) := by
    simp only [contractIJ_dims]
    rw [eraseIdx_append_right' (F₁.dims.eraseIdx i) (F₂.dims.eraseIdx j) (by rw [hdL_len]; exact hc1),
      hdL_len]
    exact validIdx_append hv1 hv2
  have he1_len : e1.length = F₁.dim - 1 := by rw [hv1.length_eq, hdL_len]
  have hc_split : c = e1.length + c₂ := by dsimp only [c₂]; omega
  have hLHS : (contractIJ c 0 (contractIJ i j F₁ F₂) E).entry idx =
      ∑ s ∈ Finset.range (F₂.dims.getD b 0),
        (∑ r ∈ Finset.range (F₁.dims.getD i 0),
          F₁.entry (insertAt i r e1) * F₂.entry (insertAt j r (insertAt c₂ s e2))) * E.entry [s] := by
    rw [hidx_eq]
    have h1 := contractIJ_entry_append (i := c) (j := 0) (T := contractIJ i j F₁ F₂) (G := E)
      (eL := e1 ++ e2) (eR := []) hv_all_L (by simp [hE0])
    simp only [List.append_nil, insertAt_zero] at h1
    rw [h1, hmatchE, ← hE_eq_b]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_lt : s < (F₂.dims.eraseIdx j)[c₂]'(by rw [hdR_len]; exact hc₂_lt) := by
      have hs1 := Finset.mem_range.mp hs
      rw [← list_getD_eq_getElem _ _ (by rw [hdR_len]; exact hc₂_lt), getD_eraseIdx_shift F₂.dims hj hc₂_lt]
      exact hs1
    have hvs : ValidIdx (F₂.dims.eraseIdx j) (insertAt c₂ s e2) :=
      (validIdx_insertAt_iff (by rw [hdR_len]; exact hc₂_lt)).mpr ⟨hs_lt, hv2⟩
    rw [hc_split, insertAt_append_right c₂ s e1 e2,
      contractIJ_entry_append (i := i) (j := j) (T := F₁) (G := F₂) hv1 hvs]
  have hRHS : (contractIJ i j' F₁ (contractIJ b 0 F₂ E)).entry idx =
      ∑ r ∈ Finset.range (F₁.dims.getD i 0),
        F₁.entry (insertAt i r e1) *
          ∑ s ∈ Finset.range (F₂.dims.getD b 0),
            F₂.entry (insertAt b s (insertAt j' r e2)) * E.entry [s] := by
    rw [hidx_eq]
    have h1 := contractIJ_entry_append (i := i) (j := j') (T := F₁) (G := contractIJ b 0 F₂ E)
      (eL := e1) (eR := e2) hv1 (by simpa [contractIJ_dims, hE0] using hv2')
    rw [h1]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hj'_get : (F₂.dims.eraseIdx b).getD j' 0 = F₂.dims.getD j 0 := by
      have hj'_lt : j' < F₂.dims.length - 1 := by
        dsimp only [j']; unfold Tensor.dim at hj hc₂_lt; split_ifs <;> omega
      rw [getD_eraseIdx_shift F₂.dims hb_lt hj'_lt]
      congr 1; dsimp only [b, j']; split_ifs <;> omega
    have hr_lt : r < (F₂.dims.eraseIdx b)[j']'(by
        rw [List.length_eraseIdx_of_lt hb_lt]; dsimp only [j']
        unfold Tensor.dim at hj hc₂_lt; split_ifs <;> omega) := by
      have hr1 := Finset.mem_range.mp hr
      rw [← list_getD_eq_getElem, hj'_get, ← hmatch12]; exact hr1
    have hvr : ValidIdx (F₂.dims.eraseIdx b) (insertAt j' r e2) :=
      (validIdx_insertAt_iff _).mpr ⟨hr_lt, hv2'⟩
    have h2 := contractIJ_entry_append (i := b) (j := 0) (T := F₂) (G := E)
      (eL := insertAt j' r e2) (eR := []) hvr (by simp [hE0])
    simp only [List.append_nil, insertAt_zero] at h2
    rw [h2]
  rw [hLHS, hRHS]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have he2_len : e2.length = F₂.dim - 2 := by
    rw [hv2.length_eq, List.length_eraseIdx_of_lt (by rw [hdR_len]; exact hc₂_lt), hdR_len]
    unfold Tensor.dim at hc₂_lt ⊢; omega
  have hins_eq : insertAt j r (insertAt c₂ s e2) = insertAt b s (insertAt j' r e2) := by
    dsimp only [b, j']
    split_ifs with hcj
    · exact insertAt_insertAt_lt s r e2 hcj (by omega)
    · exact insertAt_insertAt_ge s r e2 (Nat.le_of_not_lt hcj) (by omega)
  rw [hins_eq]; ring

/-! ## Section 5: Generalized & Standard Tensor-Contraction Formulas -/

/-- Atomic entry of an input tensor in a tensor-contraction formula over ring `R` and `n`
variables: either a constant `c : R` or an indeterminate `X_i` (`i : Fin n`). -/
inductive TensorAtom (R : Type) (n : Nat) where
  | const : R → TensorAtom R n
  | var   : Fin n → TensorAtom R n
  deriving DecidableEq, Repr

/-- Evaluate a `TensorAtom R n` in any commutative semiring `S` via `φ : R →+* S` and `x`. -/
def TensorAtom.eval {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) : TensorAtom R n → S
  | .const c => φ c
  | .var i   => x i

/-- `TensorAtom.eval` commutes with ring homomorphisms. -/
theorem TensorAtom.map_eval {R S T : Type} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    {n : Nat} (φ : R →+* S) (ψ : S →+* T) (x : Fin n → S) (a : TensorAtom R n) :
    ψ (a.eval φ x) = a.eval (ψ.comp φ) (fun i => ψ (x i)) := by
  cases a <;> rfl

/-- Explicit input tensor whose entries are atomic constants or variables over `(R, n)`. -/
structure InputTensor (R : Type) (n : Nat) where
  dims : List Nat
  entry : List Nat → TensorAtom R n

/-- Well-formedness of an `InputTensor`: every axis extent is a positive integer `≥ 1`
(trivially satisfied for `dims = []` scalar inputs). -/
def InputTensor.WellFormed {R : Type} {n : Nat} (T : InputTensor R n) : Bool :=
  T.dims.all fun d => decide (0 < d)

/-- Evaluate an `InputTensor R n` to a `Tensor S` via `φ : R →+* S` and `x : Fin n → S`. -/
def InputTensor.eval {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) (T : InputTensor R n) : Tensor S :=
  Tensor.mkNorm T.dims fun idx => (T.entry idx).eval φ x

/-- Ring-homomorphism naturality of `InputTensor.eval`. -/
theorem InputTensor.map_eval {R S T_ring : Type} [CommSemiring R] [CommSemiring S]
    [CommSemiring T_ring] {n : Nat} (φ : R →+* S) (ψ : S →+* T_ring) (x : Fin n → S)
    (T : InputTensor R n) :
    (T.eval φ x).map ψ = T.eval (ψ.comp φ) (fun i => ψ (x i)) := by
  apply Tensor.ext
  · rfl
  intro idx hidx
  simp only [Tensor.map_dims, InputTensor.eval, Tensor.mkNorm_dims] at hidx
  simp only [Tensor.map, InputTensor.eval, Tensor.mkNorm_entry_of_valid _ _ hidx,
    TensorAtom.map_eval]

/-- Generalized `{*_{i,j}}`-tensor contraction formula over commutative ring `R` and `n`
variables (CDM '13 Definitions 4 & 19). Standard `{*}`-formulas are the exact subclass
where every contraction gate satisfies `i = dim F₁ - 1` and `j = 0`. -/
inductive GenTensorFormula (R : Type) (n : Nat) where
  | leaf : InputTensor R n → GenTensorFormula R n
  | contract : Nat → Nat → GenTensorFormula R n → GenTensorFormula R n → GenTensorFormula R n

namespace GenTensorFormula

/-- Output shape (order list) computed by a tensor formula `F`. -/
def dims {R : Type} {n : Nat} : GenTensorFormula R n → List Nat
  | .leaf T => T.dims
  | .contract i j F₁ F₂ => F₁.dims.eraseIdx i ++ F₂.dims.eraseIdx j

/-- Output dimension `dim(F) = F.dims.length`. -/
def dim {R : Type} {n : Nat} (F : GenTensorFormula R n) : Nat :=
  F.dims.length

/-- Maximum dimension among all input leaves (`inputDim(F)`, CDM '13 Definition 5). -/
def inputDim {R : Type} {n : Nat} : GenTensorFormula R n → Nat
  | .leaf T => T.dims.length
  | .contract _ _ F₁ F₂ => max F₁.inputDim F₂.inputDim

/-- Maximum dimension among all subformulas/gates (`maxdim(F)`, CDM '13 Definition 5). -/
def maxdim {R : Type} {n : Nat} : GenTensorFormula R n → Nat
  | .leaf T => T.dims.length
  | .contract i j F₁ F₂ =>
      max ((F₁.dims.eraseIdx i ++ F₂.dims.eraseIdx j).length) (max F₁.maxdim F₂.maxdim)

/-- Maximum axis extent across all input leaves (`max_T maxorder(T)`). -/
def maxOrder {R : Type} {n : Nat} : GenTensorFormula R n → Nat
  | .leaf T => maxOrderDims T.dims
  | .contract _ _ F₁ F₂ => max F₁.maxOrder F₂.maxOrder

/-- Raw CDM '13 Definition 5 formula size `|F| = |*-gates| + ∑_{T leaf} ‖T‖`. -/
def rawSize {R : Type} {n : Nat} : GenTensorFormula R n → Nat
  | .leaf T => T.dims.prod
  | .contract _ _ F₁ F₂ => F₁.rawSize + F₂.rawSize + 1

/-- Repaired representation size `|F|_rep = |*-gates| + ∑_{T leaf} (‖T‖ + dim(T))`
charging explicit axis-list encoding so trivial size-`1` axes cannot cause superpolynomial
expansion under unbounded-input elimination. -/
def repSize {R : Type} {n : Nat} : GenTensorFormula R n → Nat
  | .leaf T => T.dims.prod + T.dims.length
  | .contract _ _ F₁ F₂ => F₁.repSize + F₂.repSize + 1

/-- Number of contraction gates in `F`. -/
def numContractions {R : Type} {n : Nat} : GenTensorFormula R n → Nat
  | .leaf _ => 0
  | .contract _ _ F₁ F₂ => F₁.numContractions + F₂.numContractions + 1

/-- Well-formedness of a `{*_{i,j}}`-formula: every input leaf has positive axis extents,
and every contraction gate contracts valid in-bounds matching axes `i < dim F₁`, `j < dim F₂`,
`F₁.dims[i] = F₂.dims[j]`. Note outputs may have `dim = 0` (scalars), while operands of
contraction gates necessarily have `dim ≥ 1`. -/
def WellFormed {R : Type} {n : Nat} : GenTensorFormula R n → Bool
  | .leaf T => T.WellFormed
  | .contract i j F₁ F₂ =>
      F₁.WellFormed && F₂.WellFormed &&
      decide (i < F₁.dim) && decide (j < F₂.dim) &&
      decide (F₁.dims.getD i 0 = F₂.dims.getD j 0)

/-- Predicate identifying standard `{*}`-formulas (every contraction uses last axis of left
child and first axis `0` of right child). -/
def IsStdFormula {R : Type} {n : Nat} : GenTensorFormula R n → Bool
  | .leaf _ => true
  | .contract i j F₁ F₂ =>
      F₁.IsStdFormula && F₂.IsStdFormula &&
      decide (i = F₁.dim - 1) && decide (j = 0)

/-- Standard contraction constructor `F₁ * F₂`. -/
def stdContract {R : Type} {n : Nat} (F₁ F₂ : GenTensorFormula R n) : GenTensorFormula R n :=
  .contract (F₁.dim - 1) 0 F₁ F₂

/-- Predicate identifying vector-free `{*}`-formulas (CDM '13 Section 5): standard `{*}`-formulas
whose input leaves all have dimension `≥ 2`. -/
def IsVectorFree {R : Type} {n : Nat} : GenTensorFormula R n → Bool
  | .leaf T => T.WellFormed && decide (2 ≤ T.dims.length)
  | .contract i j F₁ F₂ =>
      F₁.IsVectorFree && F₂.IsVectorFree &&
      decide (i = F₁.dim - 1) && decide (j = 0) &&
      decide (F₁.dims.getD i 0 = F₂.dims.getD j 0)

/-- Evaluate a `GenTensorFormula R n` to a `Tensor S` via `φ : R →+* S` and `x : Fin n → S`. -/
def eval {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) : GenTensorFormula R n → Tensor S
  | .leaf T => T.eval φ x
  | .contract i j F₁ F₂ => contractIJ i j (F₁.eval φ x) (F₂.eval φ x)

/-- Evaluate a scalar (`dim = 0`) tensor formula at its unique scalar entry `[]`. -/
def evalScalar {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) (F : GenTensorFormula R n) : S :=
  (F.eval φ x).scalarVal

/-- Formal `MvPolynomial (Fin n) R` computed by a scalar tensor formula `F`. -/
noncomputable def toMvPoly {R : Type} [CommSemiring R] {n : Nat}
    (F : GenTensorFormula R n) : MvPolynomial (Fin n) R :=
  F.evalScalar MvPolynomial.C MvPolynomial.X

/-- `(F.eval φ x).dims = F.dims` for every formula `F`. -/
@[simp] theorem eval_dims {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) :
    ∀ F : GenTensorFormula R n, (F.eval φ x).dims = F.dims
  | .leaf _ => rfl
  | .contract i j F₁ F₂ => by
      simp only [eval, contractIJ_dims, dims, eval_dims φ x F₁, eval_dims φ x F₂]

/-- `(F.eval φ x).dim = F.dim`. -/
@[simp] theorem eval_dim {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) (F : GenTensorFormula R n) :
    (F.eval φ x).dim = F.dim := by
  simp [Tensor.dim, dim]

/-- Naturality of `GenTensorFormula.eval` under ring homomorphisms `ψ : S →+* T`. -/
theorem map_eval {R S T_ring : Type} [CommSemiring R] [CommSemiring S] [CommSemiring T_ring]
    {n : Nat} (φ : R →+* S) (ψ : S →+* T_ring) (x : Fin n → S) :
    ∀ F : GenTensorFormula R n, (F.eval φ x).map ψ = F.eval (ψ.comp φ) (fun i => ψ (x i))
  | .leaf T => T.map_eval φ ψ x
  | .contract i j F₁ F₂ => by
      simp only [eval, map_contractIJ, map_eval φ ψ x F₁, map_eval φ ψ x F₂]

/-- Naturality of `GenTensorFormula.evalScalar` under ring homomorphisms. -/
theorem map_evalScalar {R S T_ring : Type} [CommSemiring R] [CommSemiring S] [CommSemiring T_ring]
    {n : Nat} (φ : R →+* S) (ψ : S →+* T_ring) (x : Fin n → S) (F : GenTensorFormula R n) :
    ψ (F.evalScalar φ x) = F.evalScalar (ψ.comp φ) (fun i => ψ (x i)) := by
  have h := congrArg Tensor.scalarVal (F.map_eval φ ψ x)
  exact h

/-- Every well-formed formula has all output axis extents strictly positive. -/
theorem dims_all_pos_of_wellFormed {R : Type} {n : Nat} :
    ∀ {F : GenTensorFormula R n}, F.WellFormed = true →
      F.dims.all (fun d => decide (0 < d)) = true
  | .leaf _, h => h
  | .contract i j F₁ F₂, h => by
      simp only [WellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [dims, List.all_append, Bool.and_eq_true]
      exact ⟨all_pos_eraseIdx i (dims_all_pos_of_wellFormed h.1.1.1.1),
             all_pos_eraseIdx j (dims_all_pos_of_wellFormed h.1.1.1.2)⟩

/-- Output axis extents of any well-formed formula are bounded by `F.maxOrder`. -/
theorem maxOrderDims_le_maxOrder {R : Type} {n : Nat} :
    ∀ F : GenTensorFormula R n, maxOrderDims F.dims ≤ F.maxOrder
  | .leaf _ => Nat.le_refl _
  | .contract i j F₁ F₂ => by
      simp only [dims, maxOrder, maxOrderDims_append]
      exact max_le_max
        (le_trans (maxOrderDims_eraseIdx_le F₁.dims i) (maxOrderDims_le_maxOrder F₁))
        (le_trans (maxOrderDims_eraseIdx_le F₂.dims j) (maxOrderDims_le_maxOrder F₂))

/-- `F.dim ≤ F.maxdim` for every formula `F`. -/
theorem dim_le_maxdim {R : Type} {n : Nat} : ∀ F : GenTensorFormula R n, F.dim ≤ F.maxdim
  | .leaf _ => Nat.le_refl _
  | .contract _ _ _ _ => le_max_left _ _

/-- `F.inputDim ≤ F.maxdim` for every formula `F`. -/
theorem inputDim_le_maxdim {R : Type} {n : Nat} :
    ∀ F : GenTensorFormula R n, F.inputDim ≤ F.maxdim
  | .leaf _ => Nat.le_refl _
  | .contract _ _ F₁ F₂ =>
      le_trans (max_le_max (inputDim_le_maxdim F₁) (inputDim_le_maxdim F₂)) (le_max_right _ _)

/-- `F.rawSize ≤ F.repSize` for every formula `F`. -/
theorem rawSize_le_repSize {R : Type} {n : Nat} :
    ∀ F : GenTensorFormula R n, F.rawSize ≤ F.repSize
  | .leaf _ => Nat.le_add_right _ _
  | .contract _ _ F₁ F₂ => by
      simp only [rawSize, repSize]
      have h1 := rawSize_le_repSize F₁
      have h2 := rawSize_le_repSize F₂
      omega

/-- For bounded input dimension `p`, `F.repSize ≤ (p + 1) * F.rawSize` whenever `F.WellFormed`. -/
theorem repSize_le_of_inputDim_le {R : Type} {n p : Nat} :
    ∀ {F : GenTensorFormula R n}, F.WellFormed = true → F.inputDim ≤ p →
      F.repSize ≤ (p + 1) * F.rawSize
  | .leaf T, hwf, hp => by
      have hpos : 1 ≤ T.dims.prod := list_prod_pos_of_all_pos hwf
      simp only [repSize, rawSize, inputDim] at hp ⊢
      have hm : T.dims.length ≤ p * T.dims.prod := le_trans hp (Nat.le_mul_of_pos_right p hpos)
      rw [Nat.add_mul, Nat.one_mul]; omega
  | .contract _ _ F₁ F₂, hwf, hp => by
      simp only [WellFormed, Bool.and_eq_true] at hwf
      simp only [inputDim, max_le_iff] at hp
      have h1 := repSize_le_of_inputDim_le hwf.1.1.1.1 hp.1
      have h2 := repSize_le_of_inputDim_le hwf.1.1.1.2 hp.2
      simp only [repSize, rawSize]
      nlinarith

/-- For every well-formed formula `F`, `1 ≤ F.rawSize`. -/
theorem one_le_rawSize {R : Type} {n : Nat} :
    ∀ {F : GenTensorFormula R n}, F.WellFormed = true → 1 ≤ F.rawSize
  | .leaf _, hwf => list_prod_pos_of_all_pos hwf
  | .contract _ _ _ _, _ => by simp [rawSize]

/-- For every well-formed formula `F`, `F.maxOrder ≤ F.rawSize`. -/
theorem maxOrder_le_rawSize {R : Type} {n : Nat} :
    ∀ {F : GenTensorFormula R n}, F.WellFormed = true → F.maxOrder ≤ F.rawSize
  | .leaf _, hwf => maxOrderDims_le_prod hwf
  | .contract _ _ F₁ F₂, hwf => by
      simp only [WellFormed, Bool.and_eq_true] at hwf
      have h1 := maxOrder_le_rawSize hwf.1.1.1.1
      have h2 := maxOrder_le_rawSize hwf.1.1.1.2
      simp only [maxOrder, rawSize]
      omega

/-- Every well-formed formula with `1 ≤ F.dim` has `1 ≤ F.inputDim`. -/
theorem one_le_inputDim_of_dim_pos {R : Type} {n : Nat} :
    ∀ {F : GenTensorFormula R n}, F.WellFormed = true → 1 ≤ F.dim → 1 ≤ F.inputDim
  | .leaf _, _, hd => hd
  | .contract i _ F₁ _, hwf, _ => by
      simp only [WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have h1 : 1 ≤ F₁.dim := by omega
      exact le_trans (one_le_inputDim_of_dim_pos hwf.1.1.1.1 h1) (le_max_left _ _)

/-- Every vector-free formula is well-formed, standard, has `2 ≤ F.dim`, and `1 ≤ F.maxOrder`. -/
theorem vectorFree_props {R : Type} {n : Nat} :
    ∀ {F : GenTensorFormula R n}, F.IsVectorFree = true →
      F.WellFormed = true ∧ F.IsStdFormula = true ∧ 2 ≤ F.dim ∧ 1 ≤ F.maxOrder
  | .leaf T, h => by
      simp only [IsVectorFree, Bool.and_eq_true, decide_eq_true_eq] at h
      have hne : T.dims ≠ [] := by
        intro hn; rw [hn] at h; simp at h
      have hmo : 1 ≤ maxOrderDims T.dims := by
        cases hd : T.dims with
        | nil => exact absurd hd hne
        | cons d ds =>
            have hwf := h.1
            simp only [InputTensor.WellFormed, hd, List.all_cons, Bool.and_eq_true,
              decide_eq_true_eq] at hwf
            exact le_trans hwf.1 (le_maxOrderDims_of_mem (hd ▸ (List.mem_cons_self : d ∈ d :: ds)))
      exact ⟨h.1, rfl, h.2, hmo⟩
  | .contract i j F₁ F₂, h => by
      simp only [IsVectorFree, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hw1, hs1, hd1, hm1⟩ := vectorFree_props h.1.1.1.1
      obtain ⟨hw2, hs2, hd2, _⟩ := vectorFree_props h.1.1.1.2
      have hi : i < F₁.dim := by omega
      have hj : j < F₂.dim := by omega
      have hw : (GenTensorFormula.contract i j F₁ F₂).WellFormed = true := by
        simp only [WellFormed, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hw1, hw2⟩, hi⟩, hj⟩, h.2⟩
      have hs : (GenTensorFormula.contract i j F₁ F₂).IsStdFormula = true := by
        simp [IsStdFormula, hs1, hs2, h.1.1.2, h.1.2]
      have hdim : 2 ≤ (GenTensorFormula.contract i j F₁ F₂).dim := by
        simp only [dim, dims, List.length_append, List.length_eraseIdx_of_lt hi,
          List.length_eraseIdx_of_lt hj]
        unfold dim at hd1 hd2; omega
      exact ⟨hw, hs, hdim, le_trans hm1 (le_max_left _ _)⟩

end GenTensorFormula

end PNP.CDM13TensorContractionCore
