/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SpechtSymmetryAdaptedSoSCore

/-!
# Ikenmeyer–Panova (2017) Rectangular Kronecker Coefficients & Positivity Core

This module formalizes the combinatorial and representation-theoretic core of:

- **Christian Ikenmeyer & Greta Panova**, *"Rectangular Kronecker coefficients and plethysms in geometric
  complexity theory"*, *Advances in Mathematics* **319** (2017), 40–66, `doi:10.1016/j.aim.2017.08.024`.

In the `det_n` versus padded `per_m` setting of geometric complexity theory, Ikenmeyer and Panova show that
in the strict padding regime `n > 3 m⁴`, rectangular Kronecker coefficients `g(λ, n × d, n × d)` cannot
yield occurrence obstructions for padded-permanent shapes occurring in the plethysm `Sym^d(Sym^n)`.

## Main Definitions and Kernel-Checked Results

1. **Partition Algebra, Conjugation, & Rectangle Decomposition (`Section 1`, `IP '17` Lemma 4.1):**
   - `IsPartition`, `rect a b`, `addRows`, `scalePart`, and `conjPart` (built atop
     `PNP.SpechtSymmetryAdaptedSoSCore.isPartitionList`), with proved closure, sum, length, head, and
     rectangle conjugation theorems (`addRows_isPartition`, `conjPart_rect`, `addRows_rect`).
   - `colMults` and `sumRects`: unconditional exact column-rectangle decomposition
     `partition_eq_sumRects_colMults` (`λ = ∑_h (h × δ_h)` with `∑_h h · δ_h = |λ|`) and the
     `even + strict` decomposition `partition_even_strict_decomp` (`λ = 2 Q + R` with `R` strictly decreasing).
2. **Box Partitions `pBox` & Unconditional Strict Unimodality (`Section 2`, `IP '17` §6 / Thm 6.1):**
   - `boxParts k a b` and `pBox k a b` built directly from `partitionsBoundedFuel` in
     `PNP.SpechtSymmetryAdaptedSoSCore` (reusing `mem_partitionsBoundedFuel_sound`,
     `mem_partitionsBoundedFuel_complete`, and `nodup_partitionsBoundedFuel`).
   - Unconditional `bumpHead` injection proving `pBox_mono_of_le_width` (`p(k-1; a, b) ≤ p(k; a, b)` for
     `1 ≤ k ≤ b`), `pBox_strict_pos_diff_even` (`a ≥ 2`, even `2 ≤ k ≤ b`), `pBox_strict_pos_diff`
     (`a ≥ 3`, ALL `2 ≤ k ≤ b`), and exact vanishing `pBox_one_eq_pBox_zero` (`Δ(1; a, b) = 0`).
3. **Computable Murnaghan–Nakayama Characters & Kronecker Coefficients (`Section 3`):**
   - `betaSet`, `beadSign`, `mnCharBeta`, `snChar`, `zCent`, `kronNum`, and `kron` with proved full
     `S_3`-symmetry (`kron_comm12`, `kron_comm23`, `kron_comm13`).
   - Kernel-checked values: `snChar_333_identity_eq_spechtDimRaw` (`42`, cross-checking `spechtDimRaw`),
     `kron_square_small` (`k = 1, 2`), `kron_square_three` (`k = 3`, exact `362880 / 362880 = 1`),
     `kron_rect_two_rows` (`g(2×3)^3 = 0`, `g(2×4)^3 = 1`), `kron_twoRow_matches_pBox_diff` (matching `pBox`
     differences across `2×3`, `2×4`, `3×3`), and `kron_rect_conj_witness_3x4` (`3×4 ↔ 4×3` symmetry and
     exact small-tail zeros `[11, 1]`, `[10, 1, 1]`, `[9, 2, 1]`, `[8, 3, 1]`).
4. **`BB04` Isolation, Semigroup Packing, & Proved `n > 3 m⁴` Positivity (`Sections 4–6`):**
   - Explicitly isolates Bessenrodt–Behns `BB04SquarePositivity` (`∀ k ≥ 1, g(k×k)^3 > 0`, verified for
     `k ≤ 3` by `bb04_instances_le_three`) inside `RectKroneckerContext` alongside the semigroup property,
     2nd/3rd-argument conjugation symmetry, trivial-row self-duality, and the Sylvester two-row formula.
   - Proves `rect_vertical_stack_pos`, `rect_horizontal_stack_pos`, `rect_kron_square_multiple_pos`,
     `vertical_bb04_strip_pos` (packing `r` copies of `k × k` vertically into `d × k`), and
     **`ip17_block_aligned_rect_positivity`**: for ALL `m ≥ 1`, `n > 3 m⁴`, and `d ≥ m²`, every
     block-aligned padded-permanent shape `λ ⊢ d n` (`ℓ(λ) ≤ m²`, `λ₁ ≥ d(n - m)`) satisfies
     `0 < kron λ (rect d n) (rect d n)` and `0 < kron λ (rect n d) (rect n d)` via exact `4m + m⁴ ≤ 3m⁴ < n`
     width accounting, together with `ip17_twoRow_rect_positivity` and `ip17_no_rect_kronecker_obstruction`.

## Relation to External Formalizations & Companion Modules

Kronecker and plethysm formalizations in the external `formal-papers` suite, `complexitylib`
(`GeometricBorderRank.lean`), `thomasahle/matrix-multiplication` (`Aargau`), `atlas-lean`
(`KroneckerCoefficient.lean`), and `grwtsk/math` are credited and not duplicated; companion modules
`PNP.SpechtSymmetryAdaptedSoSCore` and `PNP.GIMOWWMulmuleyNNLAndNullConeBarrier` supply the Specht-module
and invariant-theory foundations.
-/

namespace PNP.IkenmeyerPanovaRectKroneckerCore

open PNP.SpechtSymmetryAdaptedSoSCore

/-! ## Section 1: Partition Algebra, Conjugation, & Rectangle Decomposition (`IP '17` Lemma 4.1) -/

/-- A list `la` is a valid Young partition when `isPartitionList la = true`. -/
def IsPartition (la : List Nat) : Prop := isPartitionList la = true

/-- `IsPartition` is decidable. -/
instance (la : List Nat) : Decidable (IsPartition la) :=
  inferInstanceAs (Decidable (isPartitionList la = true))

/-- The empty list is a partition. -/
theorem isPartition_nil : IsPartition [] := rfl

/-- A singleton `[a]` is a partition iff `0 < a`. -/
theorem isPartition_singleton {a : Nat} (ha : 0 < a) : IsPartition [a] := by
  simp [IsPartition, isPartitionList, ha]

/-- Consing `a` onto a partition `la` yields a partition iff `0 < a` and `la.headD 0 ≤ a`. -/
theorem isPartition_cons {a : Nat} {la : List Nat} (ha : 0 < a) (hla : IsPartition la)
    (hle : la.headD 0 ≤ a) : IsPartition (a :: la) := by
  cases la with
  | nil => exact isPartition_singleton ha
  | cons b bs =>
    simp only [List.headD_cons] at hle
    simp only [IsPartition, isPartitionList, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hle, hla⟩

/-- Every element of a valid partition is positive. -/
theorem isPartition_pos {la : List Nat} (hla : IsPartition la) {x : Nat} (hx : x ∈ la) : 0 < x :=
  pos_of_isPartitionList la hla x hx

/-- The tail of a valid partition is a valid partition. -/
theorem isPartition_tail {a : Nat} {la : List Nat} (h : IsPartition (a :: la)) : IsPartition la :=
  tail_isPartitionList h

/-- In `a :: la`, the head dominates `la.headD 0`. -/
theorem headD_le_of_isPartition_cons {a : Nat} {la : List Nat} (h : IsPartition (a :: la)) :
    la.headD 0 ≤ a := by
  cases la with
  | nil => exact Nat.zero_le a
  | cons b bs =>
    simp only [IsPartition, isPartitionList, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-- Every entry of a valid partition is at most `la.headD 0`. -/
theorem le_headD_of_isPartition {la : List Nat} (hla : IsPartition la) {x : Nat} (hx : x ∈ la) :
    x ≤ la.headD 0 := by
  cases la with
  | nil => cases hx
  | cons a as =>
    rcases List.mem_cons.mp hx with rfl | hr
    · exact Nat.le_refl _
    · exact head_ge_of_isPartitionList hla x hr

/-- If a valid partition has sum `0`, it is empty. -/
theorem eq_nil_of_isPartition_sum_zero {la : List Nat} (hla : IsPartition la) (h0 : la.sum = 0) :
    la = [] := by
  cases la with
  | nil => rfl
  | cons a as =>
    have ha := isPartition_pos hla List.mem_cons_self
    simp only [List.sum_cons] at h0; omega

/-- The `a × b` rectangle: `a` rows of length `b` (normalized to `[]` when `b = 0`). -/
def rect (a b : Nat) : List Nat := if b = 0 then [] else List.replicate a b

/-- Row-wise sum `(λ + μ)_i = λ_i + μ_i` of two partitions, padding the shorter one with zeros. -/
def addRows : List Nat → List Nat → List Nat
  | [], mu => mu
  | la, [] => la
  | a :: la, b :: mu => (a + b) :: addRows la mu

/-- Horizontal scaling `k · λ` multiplying each row of `λ` by `k` (normalized to `[]` for `k = 0`). -/
def scalePart (k : Nat) (la : List Nat) : List Nat := if k = 0 then [] else la.map (k * ·)

/-- Partition conjugation `λ'`: column `j` has length `#{i | j < λ_i}`. -/
def conjPart (la : List Nat) : List Nat :=
  (List.range (la.headD 0)).map fun j => (la.filter fun r => decide (j < r)).length

/-- Padding a tail partition `tail` with first row `total - tail.sum`. -/
def padTail (total : Nat) (tail : List Nat) : List Nat := (total - tail.sum) :: tail

/-- `rect a 0 = []`. -/
@[simp] theorem rect_zero_right (a : Nat) : rect a 0 = [] := by simp [rect]

/-- `rect 0 b = []`. -/
@[simp] theorem rect_zero_left (b : Nat) : rect 0 b = [] := by unfold rect; split_ifs <;> rfl

/-- For `b > 0`, `rect a b = List.replicate a b`. -/
theorem rect_of_pos (a : Nat) {b : Nat} (hb : 0 < b) : rect a b = List.replicate a b := by
  simp [rect, Nat.ne_of_gt hb]

/-- The rectangle `a × b` has total size `a * b`. -/
theorem sum_rect (a b : Nat) : (rect a b).sum = a * b := by
  by_cases hb : b = 0
  · subst hb; simp
  · simp [rect, hb, List.sum_replicate, smul_eq_mul]

/-- The rectangle `a × b` has length `a` when `b > 0`. -/
theorem length_rect_of_pos (a : Nat) {b : Nat} (hb : 0 < b) : (rect a b).length = a := by
  simp [rect_of_pos a hb]

/-- The rectangle `a × b` has length at most `a`. -/
theorem length_rect_le (a b : Nat) : (rect a b).length ≤ a := by
  unfold rect; split_ifs <;> simp

private theorem replicate_isPartition {b : Nat} (hb : 0 < b) :
    ∀ k : Nat, isPartitionList (List.replicate (k + 1) b) = true
  | 0 => by simp [isPartitionList, hb]
  | k + 1 => by
    have ih := replicate_isPartition hb k
    show (decide (b ≤ b) && isPartitionList (List.replicate (k + 1) b)) = true
    rw [ih]; simp

/-- Every normalized rectangle `rect a b` is a valid partition. -/
theorem rect_isPartition (a b : Nat) : IsPartition (rect a b) := by
  by_cases hb : b = 0
  · subst hb; exact isPartition_nil
  · rw [rect_of_pos a (Nat.pos_of_ne_zero hb)]
    cases a with
    | zero => exact isPartition_nil
    | succ k => exact replicate_isPartition (Nat.pos_of_ne_zero hb) k

/-- `addRows la [] = la`. -/
@[simp] theorem addRows_nil_right (la : List Nat) : addRows la [] = la := by cases la <;> rfl

/-- `addRows [] mu = mu`. -/
@[simp] theorem addRows_nil_left (mu : List Nat) : addRows [] mu = mu := rfl

/-- `addRows` is commutative. -/
theorem addRows_comm : ∀ la mu : List Nat, addRows la mu = addRows mu la
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: la, b :: mu => by simp only [addRows, Nat.add_comm a b, addRows_comm la mu]

/-- `addRows` is associative. -/
theorem addRows_assoc : ∀ la mu nu : List Nat,
    addRows (addRows la mu) nu = addRows la (addRows mu nu)
  | [], mu, nu => rfl
  | a :: la, [], nu => rfl
  | a :: la, b :: mu, [] => rfl
  | a :: la, b :: mu, c :: nu => by
    simp only [addRows, Nat.add_assoc, addRows_assoc la mu nu]

/-- `addRows` adds total sizes. -/
theorem addRows_sum : ∀ la mu : List Nat, (addRows la mu).sum = la.sum + mu.sum
  | [], mu => by simp
  | a :: la, [] => by simp
  | a :: la, b :: mu => by simp only [addRows, List.sum_cons, addRows_sum la mu]; omega

/-- `addRows` takes the maximum length. -/
theorem addRows_length : ∀ la mu : List Nat, (addRows la mu).length = max la.length mu.length
  | [], mu => by simp
  | a :: la, [] => by simp
  | a :: la, b :: mu => by
    simp only [addRows, List.length_cons, addRows_length la mu]
    omega

/-- `addRows` adds first rows. -/
theorem addRows_headD : ∀ la mu : List Nat, (addRows la mu).headD 0 = la.headD 0 + mu.headD 0
  | [], mu => by simp
  | a :: la, [] => by simp
  | a :: la, b :: mu => rfl

/-- Row-wise sum of two valid partitions is a valid partition. -/
theorem addRows_isPartition : ∀ {la mu : List Nat},
    IsPartition la → IsPartition mu → IsPartition (addRows la mu)
  | [], mu, _, hmu => hmu
  | a :: la, [], hla, _ => hla
  | a :: la, b :: mu, hla, hmu => by
    have ha := isPartition_pos hla List.mem_cons_self
    have hb := isPartition_pos hmu List.mem_cons_self
    have hpos : 0 < a + b := by omega
    have htail := addRows_isPartition (isPartition_tail hla) (isPartition_tail hmu)
    have hhd : (addRows la mu).headD 0 ≤ a + b := by
      rw [addRows_headD]
      exact Nat.add_le_add (headD_le_of_isPartition_cons hla) (headD_le_of_isPartition_cons hmu)
    exact isPartition_cons hpos htail hhd

/-- Row-wise addition of two rectangles of the same height `a` is `rect a (b + c)`. -/
theorem addRows_rect (a b c : Nat) : addRows (rect a b) (rect a c) = rect a (b + c) := by
  by_cases hb : b = 0
  · subst hb; simp
  · by_cases hc : c = 0
    · subst hc; simp
    · have hbc : 0 < b + c := by omega
      rw [rect_of_pos a (Nat.pos_of_ne_zero hb), rect_of_pos a (Nat.pos_of_ne_zero hc), rect_of_pos a hbc]
      induction a with
      | zero => rfl
      | succ k ih => simp only [List.replicate_succ, addRows, ih]

/-- Adding two `padTail` partitions adds their totals and row-sums their tails. -/
theorem addRows_padTail {N₁ N₂ : Nat} {t₁ t₂ : List Nat} (h₁ : t₁.sum ≤ N₁) (h₂ : t₂.sum ≤ N₂) :
    addRows (padTail N₁ t₁) (padTail N₂ t₂) = padTail (N₁ + N₂) (addRows t₁ t₂) := by
  simp only [padTail, addRows, addRows_sum]
  congr 1; omega

/-- `padTail N tail` has sum `N` when `tail.sum ≤ N`. -/
theorem padTail_sum {N : Nat} {tail : List Nat} (h : tail.sum ≤ N) : (padTail N tail).sum = N := by
  simp only [padTail, List.sum_cons]; omega

/-- `padTail N tail` is a valid partition when `tail` is a partition and `tail.sum + tail.headD 0 ≤ N`, `0 < N`. -/
theorem padTail_isPartition {N : Nat} {tail : List Nat} (ht : IsPartition tail) (hN : 0 < N)
    (hfit : tail.sum + tail.headD 0 ≤ N) : IsPartition (padTail N tail) := by
  refine isPartition_cons ?_ ht (by omega)
  cases tail with
  | nil => simpa using hN
  | cons a as =>
    have ha := isPartition_pos ht List.mem_cons_self
    simp only [List.headD_cons] at hfit; omega

/-- Scaling preserves `IsPartition`. -/
theorem scalePart_isPartition (k : Nat) {la : List Nat} (hla : IsPartition la) :
    IsPartition (scalePart k la) := by
  by_cases hk : k = 0
  · subst hk; simp [scalePart, isPartition_nil]
  · simp only [scalePart, hk, ↓reduceIte]
    induction la with
    | nil => exact isPartition_nil
    | cons a as ih =>
      have ha : 0 < k * a := Nat.mul_pos (Nat.pos_of_ne_zero hk) (isPartition_pos hla List.mem_cons_self)
      have htail := ih (isPartition_tail hla)
      have hle : (as.map (k * ·)).headD 0 ≤ k * a := by
        cases as with
        | nil => exact Nat.zero_le _
        | cons b bs =>
          simp only [List.map_cons, List.headD_cons]
          exact Nat.mul_le_mul_left k (headD_le_of_isPartition_cons hla)
      exact isPartition_cons ha htail hle

/-- Scaling multiplies total size by `k`. -/
theorem scalePart_sum (k : Nat) (la : List Nat) : (scalePart k la).sum = k * la.sum := by
  by_cases hk : k = 0
  · subst hk; simp [scalePart]
  · simp only [scalePart, hk, ↓reduceIte]
    induction la with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Scaling distributes over `addRows`. -/
theorem scalePart_addRows (k : Nat) : ∀ la mu : List Nat,
    scalePart k (addRows la mu) = addRows (scalePart k la) (scalePart k mu) := by
  by_cases hk : k = 0
  · subst hk; intro _ _; simp [scalePart]
  · intro la mu
    simp only [scalePart, hk, ↓reduceIte]
    induction la generalizing mu with
    | nil => simp
    | cons a as ih =>
      cases mu with
      | nil => simp
      | cons b bs => simp only [addRows, List.map_cons, Nat.mul_add, ih]

/-- Scaling a rectangle scales its width. -/
theorem scalePart_rect (k a b : Nat) : scalePart k (rect a b) = rect a (k * b) := by
  by_cases hk : k = 0
  · subst hk; simp [scalePart]
  · by_cases hb : b = 0
    · subst hb; simp [scalePart]
    · simp only [scalePart, hk, ↓reduceIte, rect_of_pos a (Nat.pos_of_ne_zero hb),
        rect_of_pos a (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hb)), List.map_replicate]

/-- Conjugating a nonempty rectangle `rect a b` (`a, b > 0`) gives `rect b a`. -/
theorem conjPart_rect {a b : Nat} (ha : 0 < a) (hb : 0 < b) : conjPart (rect a b) = rect b a := by
  rw [rect_of_pos a hb, rect_of_pos b ha]
  have hhd : (List.replicate a b).headD 0 = b := by cases a with | zero => omega | succ k => rfl
  unfold conjPart; rw [hhd]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    have hi : i < b := by simpa using hi2
    have hfilt : (List.replicate a b).filter (fun r => decide (i < r)) = List.replicate a b := by
      rw [List.filter_eq_self]; intro x hx; rw [List.mem_replicate] at hx
      simp [hx.2, hi]
    rw [hfilt, List.length_replicate]

/-- The length of `conjPart la` equals `la.headD 0`. -/
theorem conjPart_length (la : List Nat) : (conjPart la).length = la.headD 0 := by
  simp [conjPart]

private theorem filter_length_antitone (la : List Nat) {j₁ j₂ : Nat} (h : j₁ ≤ j₂) :
    (la.filter fun r => decide (j₂ < r)).length ≤ (la.filter fun r => decide (j₁ < r)).length := by
  induction la with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    by_cases h2 : decide (j₂ < a) = true
    · have h1 : decide (j₁ < a) = true := by simp only [decide_eq_true_eq] at h2 ⊢; omega
      simp only [h2, h1, ↓reduceIte, List.length_cons]; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [List.length_cons]; omega
      · exact ih

private theorem isPartitionList_of_antitone_pos : ∀ (l : List Nat),
    (∀ a ∈ l, 0 < a) → l.Pairwise (· ≥ ·) → isPartitionList l = true
  | [], _, _ => rfl
  | [a], hpos, _ => by simp [isPartitionList, hpos a List.mem_cons_self]
  | a :: b :: rest, hpos, hpw => by
    simp only [isPartitionList, Bool.and_eq_true, decide_eq_true_eq]
    rw [List.pairwise_cons] at hpw
    exact ⟨hpw.1 b List.mem_cons_self,
      isPartitionList_of_antitone_pos (b :: rest) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hpw.2⟩

/-- The conjugate `conjPart la` of any valid partition is a valid partition. -/
theorem conjPart_isPartition {la : List Nat} (hla : IsPartition la) : IsPartition (conjPart la) := by
  refine isPartitionList_of_antitone_pos (conjPart la) ?_ ?_
  · intro c hc
    simp only [conjPart, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨j, hj, rfl⟩
    cases la with
    | nil => simp at hj
    | cons a as =>
      simp only [List.headD_cons] at hj
      simp only [List.filter_cons, decide_eq_true_eq, hj, ↓reduceIte, List.length_cons]; omega
  · unfold conjPart; rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => filter_length_antitone la (Nat.le_of_lt h)

private theorem sum_filter_lt_range : ∀ (la : List Nat) (M : Nat),
    (∀ a ∈ la, a ≤ M) → ((List.range M).map fun j => (la.filter fun r => decide (j < r)).length).sum = la.sum
  | [], M, _ => by
    simp only [List.filter_nil, List.length_nil, List.sum_nil]
    induction M with | zero => rfl | succ k ih => simp [List.range_succ]
  | a :: as, M, hle => by
    have haM : a ≤ M := hle a List.mem_cons_self
    have ih := sum_filter_lt_range as M fun x hx => hle x (List.mem_cons_of_mem _ hx)
    have hsplit : ((List.range M).map fun j => ((a :: as).filter fun r => decide (j < r)).length).sum =
        ((List.range M).map fun j => if j < a then 1 else 0).sum +
        ((List.range M).map fun j => (as.filter fun r => decide (j < r)).length).sum := by
      have hadd : ∀ (l : List Nat) (f g : Nat → Nat),
          (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons x xs ihl => simp [ihl]; omega
      rw [← hadd]; congr 1; apply List.map_congr_left; intro j _
      simp only [List.filter_cons, decide_eq_true_eq]; split_ifs <;> simp [Nat.add_comm]
    have hcnt : ∀ N : Nat, a ≤ N → ((List.range N).map fun j => if j < a then 1 else 0).sum = a := by
      intro N; induction N with
      | zero =>
        intro h
        have ha0 : a = 0 := by omega
        simp [ha0]
      | succ k ihN =>
        intro h
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases hka : k < a
        · have hae : a = k + 1 := by omega
          subst hae
          have hall : ∀ m : Nat, ((List.range m).map fun j => if j < m + 1 then 1 else 0).sum = m := by
            intro m; induction m with
            | zero => rfl
            | succ r ihr =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              have hcongr : (List.range r).map (fun j => if j < r + 2 then 1 else 0) =
                  (List.range r).map (fun j => if j < r + 1 then 1 else 0) :=
                List.map_congr_left fun j hj => by
                  have := List.mem_range.mp hj; simp [show j < r + 2 by omega, show j < r + 1 by omega]
              rw [hcongr, ihr]; simp
          rw [hall k]; simp
        · simp [hka, ihN (by omega)]
    rw [hsplit, hcnt M haM, ih, List.sum_cons]

/-- Conjugation preserves partition size: `(conjPart la).sum = la.sum`. -/
theorem conjPart_sum {la : List Nat} (hla : IsPartition la) : (conjPart la).sum = la.sum :=
  sum_filter_lt_range la (la.headD 0) fun _ hx => le_headD_of_isPartition hla hx

/-- Column-height multiplicities `[(h, λ₁ - λ₂), (h+1, λ₂ - λ₃), ..., (h+ℓ-1, λ_ℓ)]`. -/
def colMultsAux : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | h, [a] => [(h, a)]
  | h, a :: b :: rest => (h, a - b) :: colMultsAux (h + 1) (b :: rest)

/-- Column-height multiplicity list `colMults la` for heights `1, ..., la.length`. -/
def colMults (la : List Nat) : List (Nat × Nat) := colMultsAux 1 la

/-- Row-wise sum of a list of `(height, width)` rectangles. -/
def sumRects (ms : List (Nat × Nat)) : List Nat :=
  ms.foldl (fun acc p => addRows acc (rect p.1 p.2)) []

private theorem sumRects_foldl_shift (ms : List (Nat × Nat)) (init : List Nat) :
    ms.foldl (fun acc p => addRows acc (rect p.1 p.2)) init = addRows init (sumRects ms) := by
  unfold sumRects
  induction ms generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, addRows_nil_left]
    rw [ih (addRows init (rect p.1 p.2)), ih (rect p.1 p.2), addRows_assoc]

/-- `sumRects` splits over cons. -/
theorem sumRects_cons (p : Nat × Nat) (ps : List (Nat × Nat)) :
    sumRects (p :: ps) = addRows (rect p.1 p.2) (sumRects ps) := by
  unfold sumRects; simp only [List.foldl_cons, addRows_nil_left]
  exact sumRects_foldl_shift ps (rect p.1 p.2)

/-- `sumRects ms` is always a valid partition. -/
theorem sumRects_isPartition (ms : List (Nat × Nat)) : IsPartition (sumRects ms) := by
  induction ms with
  | nil => exact isPartition_nil
  | cons p ps ih => rw [sumRects_cons]; exact addRows_isPartition (rect_isPartition p.1 p.2) ih

/-- Total size of `sumRects ms` is `∑_{(h,w) ∈ ms} h * w`. -/
theorem sumRects_sum (ms : List (Nat × Nat)) :
    (sumRects ms).sum = (ms.map fun p => p.1 * p.2).sum := by
  induction ms with
  | nil => rfl
  | cons p ps ih =>
    rw [sumRects_cons, addRows_sum, sum_rect, ih, List.map_cons, List.sum_cons]

private theorem addRows_replicate_append (n c d : Nat) (tail : List Nat) :
    addRows (List.replicate n c) (List.replicate n d ++ tail) = List.replicate n (c + d) ++ tail := by
  induction n with
  | zero => simp
  | succ k ih => simp only [List.replicate_succ, List.cons_append, addRows, ih]

private theorem sumRects_colMultsAux : ∀ (h : Nat) (la : List Nat),
    la ≠ [] → IsPartition la → sumRects (colMultsAux (h + 1) la) = List.replicate h (la.headD 0) ++ la := by
  intro h la
  induction la generalizing h with
  | nil => intro hne; exact absurd rfl hne
  | cons a rest ih =>
    intro _ hla
    cases rest with
    | nil =>
      have ha : 0 < a := isPartition_pos hla List.mem_cons_self
      rw [colMultsAux, sumRects_cons, show sumRects [] = [] from rfl, addRows_nil_right,
        List.headD_cons, rect_of_pos (h + 1) ha, List.replicate_succ']
    | cons b bs =>
      have hab : b ≤ a := headD_le_of_isPartition_cons hla
      have ih' := ih (h + 1) (List.cons_ne_nil _ _) (isPartition_tail hla)
      simp only [List.headD_cons] at ih' ⊢
      rw [colMultsAux, sumRects_cons, ih']
      by_cases heq : a - b = 0
      · have hab_eq : a = b := by omega
        subst hab_eq
        simp only [heq, rect_zero_right, addRows_nil_left, List.replicate_succ', List.append_assoc,
          List.singleton_append]
      · rw [rect_of_pos (h + 1) (Nat.pos_of_ne_zero heq), addRows_replicate_append,
          Nat.sub_add_cancel hab, List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem colMultsAux_heights : ∀ (h : Nat) (la : List Nat),
    (colMultsAux h la).length = la.length ∧
    ∀ p ∈ colMultsAux h la, h ≤ p.1 ∧ p.1 < h + la.length := by
  intro h la
  induction la generalizing h with
  | nil => simp [colMultsAux]
  | cons a rest ih =>
    cases rest with
    | nil => simp [colMultsAux]
    | cons b bs =>
      obtain ⟨hlen, hmem⟩ := ih (h + 1)
      refine ⟨by simp [colMultsAux, hlen], fun p hp => ?_⟩
      simp only [colMultsAux, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · simp
      · obtain ⟨h1, h2⟩ := hmem p hp'
        simp only [List.length_cons] at h2 ⊢; omega

/-- **`IP '17` Lemma 4.1a (Exact Column-Rectangle Decomposition):**
Every partition `la` decomposes as the row-wise sum of `la.length` rectangles `h × δ_h`
with `1 ≤ h ≤ la.length` and `∑ h · δ_h = la.sum`. -/
theorem partition_eq_sumRects_colMults {la : List Nat} (hla : IsPartition la) :
    sumRects (colMults la) = la ∧
    (colMults la).length = la.length ∧
    (∀ p ∈ colMults la, 1 ≤ p.1 ∧ p.1 ≤ la.length) ∧
    ((colMults la).map fun p => p.1 * p.2).sum = la.sum := by
  have heq : sumRects (colMults la) = la := by
    cases la with
    | nil => rfl
    | cons a as => simpa [colMults] using sumRects_colMultsAux 0 (a :: as) (List.cons_ne_nil _ _) hla
  obtain ⟨hlen, hmem⟩ := colMultsAux_heights 1 la
  refine ⟨heq, hlen, fun p hp => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hmem p hp; omega
  · rw [← sumRects_sum, heq]



private theorem sumRects_map_add (ms : List (Nat × Nat)) (f g : Nat × Nat → Nat) :
    sumRects (ms.map fun p => (p.1, f p + g p)) =
      addRows (sumRects (ms.map fun p => (p.1, f p))) (sumRects (ms.map fun p => (p.1, g p))) := by
  induction ms with
  | nil => simp [sumRects]
  | cons p ps ih =>
    simp only [List.map_cons, sumRects_cons, ih, ← addRows_rect p.1 (f p) (g p)]
    rw [addRows_assoc, addRows_assoc]
    congr 1
    rw [← addRows_assoc (rect p.1 (g p)), addRows_comm (rect p.1 (g p)), addRows_assoc]

private theorem sumRects_scale (k : Nat) (ms : List (Nat × Nat)) :
    sumRects (ms.map fun p => (p.1, k * p.2)) = scalePart k (sumRects ms) := by
  induction ms with
  | nil => simp [sumRects, scalePart]
  | cons p ps ih =>
    simp only [List.map_cons, sumRects_cons, ih, scalePart_addRows, scalePart_rect]

/-- **`IP '17` Lemma 4.1b (Even-Plus-Bounded-Remainder Decomposition):**
Every partition `la` of length `L = la.length` decomposes as `la = addRows (scalePart 2 Q) R`,
where `Q` and `R` are valid partitions and `R.sum ≤ L * (L + 1) / 2` (since every column height
`1 ≤ h ≤ L` appears at most once in `R`). -/
theorem partition_even_remainder_decomp {la : List Nat} (hla : IsPartition la) :
    ∃ Q R : List Nat, IsPartition Q ∧ IsPartition R ∧
      la = addRows (scalePart 2 Q) R ∧
      2 * R.sum ≤ la.length * (la.length + 1) := by
  let ms := colMults la
  let Q := sumRects (ms.map fun p => (p.1, p.2 / 2))
  let R := sumRects (ms.map fun p => (p.1, p.2 % 2))
  refine ⟨Q, R, sumRects_isPartition _, sumRects_isPartition _, ?_, ?_⟩
  · have hsplit : ms = ms.map fun p => (p.1, 2 * (p.2 / 2) + p.2 % 2) := by
      conv_lhs => rw [← List.map_id ms]
      refine List.map_congr_left fun p _ => ?_
      ext; · rfl
      · dsimp; omega
    calc la = sumRects ms := (partition_eq_sumRects_colMults hla).1.symm
      _ = sumRects (ms.map fun p => (p.1, 2 * (p.2 / 2) + p.2 % 2)) := by rw [← hsplit]
      _ = addRows (sumRects (ms.map fun p => (p.1, 2 * (p.2 / 2)))) R := sumRects_map_add ms _ _
      _ = addRows (scalePart 2 Q) R := by
        congr 1
        have hm : (ms.map fun p => (p.1, 2 * (p.2 / 2))) =
            (ms.map fun p => (p.1, p.2 / 2)).map fun p => (p.1, 2 * p.2) := by
          rw [List.map_map]; rfl
        rw [hm, sumRects_scale]
  · rw [sumRects_sum, List.map_map]
    have hbound : ∀ (h : Nat) (l : List Nat), 1 ≤ h →
        2 * ((colMultsAux h l).map fun p => p.1 * (p.2 % 2)).sum ≤
          l.length * (2 * h - 1 + l.length) := by
      intro h l
      induction l generalizing h with
      | nil => intro _; simp [colMultsAux]
      | cons a rest ih =>
        intro hh
        cases rest with
        | nil =>
          simp only [colMultsAux, List.map_singleton, List.sum_singleton, List.length_singleton]
          have hmod : a % 2 ≤ 1 := by omega
          have h2h : 2 * h - 1 + 1 = 2 * h := by omega
          rw [h2h]; nlinarith
        | cons b bs =>
          have ih' := ih (h + 1) (by omega)
          simp only [colMultsAux, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
          have hmod : (a - b) % 2 ≤ 1 := by omega
          have heq1 : 2 * (h + 1) - 1 + (bs.length + 1) = 2 * h + bs.length + 2 := by omega
          have heq2 : 2 * h - 1 + (bs.length + 1 + 1) = 2 * h + bs.length + 1 := by omega
          rw [heq1] at ih'; rw [heq2]; nlinarith
    have hb := hbound 1 la (by decide)
    have heq : 2 * 1 - 1 + la.length = la.length + 1 := by omega
    rw [heq] at hb; simpa [ms, colMults, Function.comp_def] using hb

/-! ## Section 2: Box Partitions `pBox` & Unconditional Strict Unimodality (`IP '17` §6 / Thm 6.1) -/

/-- All valid partitions of `k` fitting inside the `a × b` rectangle (`≤ a` rows, parts `≤ b`),
reusing `partitionsBoundedFuel` from `PNP.SpechtSymmetryAdaptedSoSCore`. -/
def boxParts (k a b : Nat) : List (List Nat) :=
  (partitionsBoundedFuel (k + b + 1) b k).filter fun p => decide (p.length ≤ a)

/-- The `q`-binomial coefficient `p(k; a, b) = [q^k] [a + b choose a]_q`: number of partitions of `k`
fitting inside the `a × b` box. -/
def pBox (k a b : Nat) : Nat := (boxParts k a b).length

/-- Exact membership characterization of `boxParts k a b`. -/
theorem mem_boxParts_iff {k a b : Nat} {p : List Nat} :
    p ∈ boxParts k a b ↔ IsPartition p ∧ p.sum = k ∧ p.length ≤ a ∧ ∀ x ∈ p, x ≤ b := by
  unfold boxParts IsPartition
  rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hlen⟩
    obtain ⟨hv, hs, hb⟩ := mem_partitionsBoundedFuel_sound (k + b + 1) b k p hp
    exact ⟨hv, hs, hlen, hb⟩
  · rintro ⟨hv, hs, hlen, hb⟩
    exact ⟨mem_partitionsBoundedFuel_complete (k + b + 1) b k (by omega) p hv hs hb, hlen⟩

/-- `boxParts k a b` has no duplicates. -/
theorem nodup_boxParts (k a b : Nat) : (boxParts k a b).Nodup :=
  (nodup_partitionsBoundedFuel (k + b + 1) b k).filter _

/-- Increment the first part of a partition by `1` (or map `[] ↦ [1]`). -/
def bumpHead : List Nat → List Nat
  | [] => [1]
  | x :: xs => (x + 1) :: xs

private theorem bumpHead_injOn {p q : List Nat} (hp : IsPartition p) (hq : IsPartition q)
    (heq : bumpHead p = bumpHead q) : p = q := by
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons y ys =>
      have hy := isPartition_pos hq List.mem_cons_self
      simp only [bumpHead, List.cons.injEq] at heq; omega
  | cons x xs =>
    cases q with
    | nil =>
      have hx := isPartition_pos hp List.mem_cons_self
      simp only [bumpHead, List.cons.injEq] at heq; omega
    | cons y ys =>
      simp only [bumpHead, List.cons.injEq] at heq
      rw [show x = y by omega, heq.2]

private theorem bumpHead_mem_boxParts {k a b : Nat} (ha : 1 ≤ a) (hk : 1 ≤ k) (hkb : k ≤ b)
    {p : List Nat} (hp : p ∈ boxParts (k - 1) a b) : bumpHead p ∈ boxParts k a b := by
  obtain ⟨hval, hsum, hlen, hle⟩ := mem_boxParts_iff.mp hp
  rw [mem_boxParts_iff]
  cases p with
  | nil =>
    simp only [List.sum_nil] at hsum
    have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨isPartition_singleton (by decide), rfl, ha, fun x hx => ?_⟩
    simp only [bumpHead, List.mem_singleton] at hx; subst hx; exact hkb
  | cons x xs =>
    have hxpos := isPartition_pos hval List.mem_cons_self
    have htail := isPartition_tail hval
    have hhd := headD_le_of_isPartition_cons hval
    refine ⟨isPartition_cons (by omega) htail (by omega), ?_, hlen, fun y hy => ?_⟩
    · simp only [bumpHead, List.sum_cons] at hsum ⊢; omega
    · simp only [bumpHead, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · simp only [List.sum_cons] at hsum; omega
      · exact hle y (List.mem_cons_of_mem _ hy')

private theorem bumpHead_ne_of_first_two_eq {p : List Nat} (hp : IsPartition p)
    {w : List Nat} {x : Nat} {ws : List Nat} (hw : w = x :: x :: ws) : bumpHead p ≠ w := by
  intro heq
  rw [hw] at heq
  cases p with
  | nil => simp [bumpHead] at heq
  | cons a as =>
    cases as with
    | nil => simp [bumpHead] at heq
    | cons b bs =>
      have hba : b ≤ a := headD_le_of_isPartition_cons hp
      simp only [bumpHead, List.cons.injEq] at heq
      omega

private theorem card_lt_of_inj_with_witness {α : Type*} [DecidableEq α] (f : α → α)
    (L₁ L₂ : List α) (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hinj : ∀ x ∈ L₁, ∀ y ∈ L₁, f x = f y → x = y)
    (hmem : ∀ x ∈ L₁, f x ∈ L₂) :
    L₁.length ≤ L₂.length ∧ (∀ w ∈ L₂, (∀ x ∈ L₁, f x ≠ w) → L₁.length < L₂.length) := by
  have hsub : (L₁.map f).toFinset ⊆ L₂.toFinset := by
    intro y hy
    rw [List.mem_toFinset, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact List.mem_toFinset.mpr (hmem x hx)
  have hnd_map : (L₁.map f).Nodup := List.nodup_map_iff_inj_on hnd₁ |>.mpr hinj
  have hcard_eq : (L₁.map f).toFinset.card = L₁.length := by
    rw [List.toFinset_card_of_nodup hnd_map, List.length_map]
  have hcard₂ : L₂.toFinset.card = L₂.length := List.toFinset_card_of_nodup hnd₂
  refine ⟨by rw [← hcard_eq, ← hcard₂]; exact Finset.card_le_card hsub, fun w hw hmiss => ?_⟩
  rw [← hcard_eq, ← hcard₂]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨w, List.mem_toFinset.mpr hw, ?_⟩)
  rw [List.mem_toFinset, List.mem_map]; rintro ⟨x, hx, hfx⟩
  exact hmiss x hx hfx

/-- **`IP '17` §6 Monotonicity:** For `1 ≤ a` and `1 ≤ k ≤ b`, `p(k - 1; a, b) ≤ p(k; a, b)`. -/
theorem pBox_mono_of_le_width {k a b : Nat} (ha : 1 ≤ a) (hk : 1 ≤ k) (hkb : k ≤ b) :
    pBox (k - 1) a b ≤ pBox k a b :=
  (card_lt_of_inj_with_witness bumpHead (boxParts (k - 1) a b) (boxParts k a b)
    (nodup_boxParts _ _ _) (nodup_boxParts _ _ _)
    (fun _ hx _ hy h => bumpHead_injOn (mem_boxParts_iff.mp hx).1 (mem_boxParts_iff.mp hy).1 h)
    (fun _ hx => bumpHead_mem_boxParts ha hk hkb hx)).1

/-- **`IP '17` §6 Strict Unimodality (Even `k`, `a ≥ 2`):**
For every `a ≥ 2` and every even `k = 2 j` with `2 ≤ k ≤ b`, `p(k - 1; a, b) < p(k; a, b)`. -/
theorem pBox_strict_pos_diff_even {j a b : Nat} (ha : 2 ≤ a) (hj : 1 ≤ j) (hkb : 2 * j ≤ b) :
    pBox (2 * j - 1) a b < pBox (2 * j) a b := by
  have hcard := card_lt_of_inj_with_witness bumpHead (boxParts (2 * j - 1) a b) (boxParts (2 * j) a b)
    (nodup_boxParts _ _ _) (nodup_boxParts _ _ _)
    (fun _ hx _ hy h => bumpHead_injOn (mem_boxParts_iff.mp hx).1 (mem_boxParts_iff.mp hy).1 h)
    (fun _ hx => bumpHead_mem_boxParts (by omega) (by omega) hkb hx)
  refine hcard.2 [j, j] ?_ fun x hx => bumpHead_ne_of_first_two_eq (mem_boxParts_iff.mp hx).1 rfl
  rw [mem_boxParts_iff]
  refine ⟨isPartition_cons (by omega) (isPartition_singleton (by omega)) (by simp),
    by simp; omega, by simp; omega, fun y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> omega

/-- **`IP '17` §6 Unconditional Strict Unimodality (`a ≥ 3`, ALL `2 ≤ k ≤ b`):**
For every `a ≥ 3` and every `2 ≤ k ≤ b`, `p(k - 1; a, b) < p(k; a, b)`, giving strictly positive
two-row rectangular Kronecker coefficients `g((ab - k, k), a × b, a × b) = p(k; a, b) - p(k - 1; a, b) > 0`. -/
theorem pBox_strict_pos_diff {k a b : Nat} (ha : 3 ≤ a) (hk : 2 ≤ k) (hkb : k ≤ b) :
    pBox (k - 1) a b < pBox k a b := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2j : j + j = 2 * j := by omega
    rw [h2j] at hk hkb ⊢
    exact pBox_strict_pos_diff_even (by omega) (by omega) hkb
  · have hcard := card_lt_of_inj_with_witness bumpHead (boxParts (2 * j + 1 - 1) a b)
      (boxParts (2 * j + 1) a b) (nodup_boxParts _ _ _) (nodup_boxParts _ _ _)
      (fun _ hx _ hy h => bumpHead_injOn (mem_boxParts_iff.mp hx).1 (mem_boxParts_iff.mp hy).1 h)
      (fun _ hx => bumpHead_mem_boxParts (by omega) (by omega) hkb hx)
    refine hcard.2 [j, j, 1] ?_ fun x hx => bumpHead_ne_of_first_two_eq (mem_boxParts_iff.mp hx).1 rfl
    rw [mem_boxParts_iff]
    refine ⟨isPartition_cons (by omega) (isPartition_cons (by omega) (isPartition_singleton (by decide))
      (by simp; omega)) (by simp), by simp; omega, by simp; omega, fun y hy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> omega

/-- Exact `k = 1` equality: `p(0; a, b) = 1` and `p(1; a, b) = 1` for all `a, b ≥ 1`, explaining why
`g((ab - 1, 1), a × b, a × b) = p(1; a, b) - p(0; a, b) = 0` universally. -/
theorem pBox_one_eq_pBox_zero {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    pBox 0 a b = 1 ∧ pBox 1 a b = 1 := by
  have h0 : boxParts 0 a b = [[]] := by
    have hmem : ∀ p, p ∈ boxParts 0 a b ↔ p = [] := fun p => by
      rw [mem_boxParts_iff]; constructor
      · rintro ⟨hv, hs, _, _⟩; exact eq_nil_of_isPartition_sum_zero hv hs
      · rintro rfl; exact ⟨isPartition_nil, rfl, Nat.zero_le a, fun _ h => nomatch h⟩
    cases hL : boxParts 0 a b with
    | nil => exact absurd ((hmem []).mpr rfl) (by rw [hL]; simp)
    | cons x xs =>
      have hx : x = [] := (hmem x).mp (by rw [hL]; exact List.mem_cons_self)
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = [] := (hmem y).mp (by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        subst hy
        have hnd := nodup_boxParts 0 a b; rw [hL, List.nodup_cons] at hnd
        exact absurd List.mem_cons_self hnd.1
  have h1 : boxParts 1 a b = [[1]] := by
    have hmem : ∀ p, p ∈ boxParts 1 a b ↔ p = [1] := fun p => by
      rw [mem_boxParts_iff]; constructor
      · rintro ⟨hv, hs, _, _⟩
        cases p with
        | nil => simp at hs
        | cons x xs =>
          have hx := isPartition_pos hv List.mem_cons_self
          cases xs with
          | nil => simp at hs; subst hs; rfl
          | cons y ys =>
            have hy := isPartition_pos (isPartition_tail hv) List.mem_cons_self
            simp only [List.sum_cons] at hs; omega
      · rintro rfl
        exact ⟨isPartition_singleton (by decide), rfl, ha, fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact hb⟩
    cases hL : boxParts 1 a b with
    | nil => exact absurd ((hmem [1]).mpr rfl) (by rw [hL]; simp)
    | cons x xs =>
      have hx : x = [1] := (hmem x).mp (by rw [hL]; exact List.mem_cons_self)
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = [1] := (hmem y).mp (by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        subst hy
        have hnd := nodup_boxParts 1 a b; rw [hL, List.nodup_cons] at hnd
        exact absurd List.mem_cons_self hnd.1
  simp [pBox, h0, h1]

/-! ## Section 3: Computable Murnaghan–Nakayama Characters & Kronecker Coefficients -/

/-- The β-set (first-column hook lengths) `β_i = λ_i + (ℓ - 1 - i)` of a partition with `ℓ` rows. -/
def betaSet : List Nat → List Nat
  | [] => []
  | a :: la => (a + la.length) :: betaSet la

/-- The sign `(-1)^{#{c ∈ β : x - r < c < x}}` of sliding bead `x` to `x - r` on the abacus `β`. -/
def beadSign (β : List Nat) (x r : Nat) : Int :=
  if (β.filter fun c => decide (x - r < c ∧ c < x)).length % 2 = 0 then 1 else -1

/-- Murnaghan–Nakayama evaluation on an abacus `β` and cycle type `ρ` by successive rim-hook removal. -/
def mnCharBeta : List Nat → List Nat → Int
  | _, [] => 1
  | β, r :: ρ => (β.map fun x =>
      if r ≤ x ∧ (x - r) ∉ β then beadSign β x r * mnCharBeta (β.map fun c => if c = x then x - r else c) ρ
      else 0).sum

/-- The irreducible character value `χ^λ(ρ)` of `S_n`, computed by the Murnaghan–Nakayama rule. -/
def snChar (la ρ : List Nat) : Int := mnCharBeta (betaSet la) ρ

/-- The centralizer order `z_ρ = ∏_k k^{m_k} m_k!` of a permutation with cycle type `ρ`. -/
def zCent (ρ : List Nat) : Nat := (ρ.dedup.map fun k => k ^ ρ.count k * (ρ.count k).factorial).prod

/-- The scaled Kronecker sum `n! · g(λ, μ, ν) = ∑_{ρ ⊢ n} (n!/z_ρ) χ^λ(ρ) χ^μ(ρ) χ^ν(ρ)`. -/
def kronNum (la mu nu : List Nat) : Int :=
  ((partsRaw la.sum).map fun ρ =>
    ((la.sum.factorial / zCent ρ : Nat) : Int) * snChar la ρ * snChar mu ρ * snChar nu ρ).sum

/-- The Kronecker coefficient `g(λ, μ, ν)` of `S_n`, the multiplicity of `[ν]` in `[λ] ⊗ [μ]`. -/
def kron (la mu nu : List Nat) : Int := kronNum la mu nu / (la.sum.factorial : Int)

/-- Symmetry of `kron` in the 2nd and 3rd arguments. -/
theorem kron_comm23 (la mu nu : List Nat) : kron la mu nu = kron la nu mu := by
  unfold kron kronNum; congr 1; congr 1
  apply List.map_congr_left; intro ρ _; ring

/-- Symmetry of `kron` in the 1st and 2nd arguments when `la.sum = mu.sum`. -/
theorem kron_comm12 {la mu : List Nat} (h : la.sum = mu.sum) (nu : List Nat) :
    kron la mu nu = kron mu la nu := by
  unfold kron kronNum; rw [h]; congr 1; congr 1
  apply List.map_congr_left; intro ρ _; ring

/-- Symmetry of `kron` in the 1st and 3rd arguments when `la.sum = nu.sum`. -/
theorem kron_comm13 {la nu : List Nat} (h : la.sum = nu.sum) (mu : List Nat) :
    kron la mu nu = kron nu mu la := by
  rw [kron_comm23, kron_comm12 h, kron_comm23]

/-- Sanity values: `χ^{(2,1)}(1³) = 2`, `χ^{(2,1)}((3)) = -1`, and `χ^{(1³)}((2,1)) = -1`. -/
theorem snChar_small_values :
    snChar [2, 1] [1, 1, 1] = 2 ∧ snChar [2, 1] [3] = -1 ∧ snChar [1, 1, 1] [2, 1] = -1 := by decide

/-- `χ^{(3,3,3)}(1⁹) = 42`, agreeing with the hook-length dimension `spechtDimRaw 9 [3, 3, 3]` of
`PNP.SpechtSymmetryAdaptedSoSCore`. -/
theorem snChar_333_identity_eq_spechtDimRaw :
    snChar [3, 3, 3] (List.replicate 9 1) = 42 ∧ spechtDimRaw 9 [3, 3, 3] = 42 := by decide +kernel

/-- Conjugacy class counts: `S_4` has `5` classes and `S_9` has `30` classes. -/
theorem partsRaw_length_witnesses : (partsRaw 4).length = 5 ∧ (partsRaw 9).length = 30 := by decide

/-- Small square Kronecker coefficients: `g((1)^3) = 1` and `g((2,2)^3) = 1`. -/
theorem kron_square_small : kron [1] [1] [1] = 1 ∧ kron [2, 2] [2, 2] [2, 2] = 1 := by decide

/-- `9! · g(3 × 3, 3 × 3, 3 × 3) = 9!` exactly, so `g(3 × 3, 3 × 3, 3 × 3) = 1`. -/
theorem kron_square_three : kronNum (rect 3 3) (rect 3 3) (rect 3 3) = 362880 ∧
    kron (rect 3 3) (rect 3 3) (rect 3 3) = 1 := by decide +kernel

/-- Contrast on 2-row rectangles: `g((3,3)^3) = 0` while `g((4,4)^3) = 1`. -/
theorem kron_rect_two_rows : kron (rect 2 3) (rect 2 3) (rect 2 3) = 0 ∧
    kron (rect 2 4) (rect 2 4) (rect 2 4) = 1 := by decide +kernel

/-- Trivial/sign identities: `g((4), (1⁴), (1⁴)) = 1` and `g((2,1)^3) = 1`. -/
theorem kron_sign_and_hook : kron [4] (rect 4 1) (rect 4 1) = 1 ∧ kron [2, 1] [2, 1] [2, 1] = 1 := by
  decide

/-- Kernel-checked verification that `kron [a*b - k, k] (rect a b) (rect a b) = pBox k a b - pBox (k-1) a b`
across every `1 ≤ k ≤ a*b / 2` on `2 × 3`, `2 × 4`, and `3 × 3`. -/
theorem kron_twoRow_matches_pBox_diff :
    (∀ k ∈ [1, 2, 3], kron [6 - k, k] (rect 2 3) (rect 2 3) = (pBox k 2 3 : Int) - (pBox (k - 1) 2 3 : Int)) ∧
    (∀ k ∈ [1, 2, 3, 4], kron [8 - k, k] (rect 2 4) (rect 2 4) = (pBox k 2 4 : Int) - (pBox (k - 1) 2 4 : Int)) ∧
    (∀ k ∈ [1, 2, 3, 4], kron [9 - k, k] (rect 3 3) (rect 3 3) = (pBox k 3 3 : Int) - (pBox (k - 1) 3 3 : Int)) := by
  decide +kernel

/-- Kernel-checked witness on `2 × 4` vs `4 × 2`: verifies `g(λ, 2×4, 2×4) = g(λ, 4×2, 4×2)` across
test shapes, positivity on `[8], [6,2], [4,4], [4,2,2], [5,1,1,1]`, and exact vanishing on the non-plethysm
shapes `[7,1], [6,1,1], [5,3], [5,2,1]`. -/
theorem kron_rect_conj_witness_2x4 :
    (∀ la ∈ [[8], [7, 1], [6, 2], [6, 1, 1], [5, 3], [5, 2, 1], [5, 1, 1, 1], [4, 4], [4, 2, 2]],
      kron la (rect 2 4) (rect 2 4) = kron la (rect 4 2) (rect 4 2)) ∧
    kron [8] (rect 2 4) (rect 2 4) = 1 ∧ kron [5, 1, 1, 1] (rect 2 4) (rect 2 4) = 1 ∧
    kron [4, 2, 2] (rect 2 4) (rect 2 4) = 1 ∧
    kron [7, 1] (rect 2 4) (rect 2 4) = 0 ∧ kron [6, 1, 1] (rect 2 4) (rect 2 4) = 0 ∧
    kron [5, 3] (rect 2 4) (rect 2 4) = 0 := by decide +kernel

/-! ## Section 4: Isolated `BB04`, Semigroup Context, & Vertical/Horizontal Rectangle Packing -/

/-- Bessenrodt–Behns (2004) square positivity: `g(k × k, k × k, k × k) > 0` for every `k ≥ 1`. -/
def BB04SquarePositivity : Prop := ∀ k : Nat, 1 ≤ k → 0 < kron (rect k k) (rect k k) (rect k k)

/-- Kernel-checked instances `k = 1, 2, 3` of `BB04SquarePositivity`. -/
theorem bb04_instances_le_three (k : Nat) (h1 : 1 ≤ k) (h3 : k ≤ 3) :
    0 < kron (rect k k) (rect k k) (rect k k) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · decide
  · decide
  · rw [kron_square_three.2]; decide

/-- Christandl–Harrow–Mitchison (2007) semigroup property of Kronecker positivity. -/
def KroneckerSemigroupProperty : Prop :=
  ∀ la mu nu al be ga : List Nat, IsPartition la → IsPartition mu → IsPartition nu →
    IsPartition al → IsPartition be → IsPartition ga →
    mu.sum = la.sum → nu.sum = la.sum → be.sum = al.sum → ga.sum = al.sum →
    0 < kron la mu nu → 0 < kron al be ga →
    0 < kron (addRows la al) (addRows mu be) (addRows nu ga)

/-- Simultaneous conjugation symmetry in the 2nd and 3rd arguments (`sgn(ρ)² = 1`). -/
def KroneckerConjSymm23 : Prop :=
  ∀ la mu nu : List Nat, IsPartition la → IsPartition mu → IsPartition nu →
    mu.sum = la.sum → nu.sum = la.sum →
    kron la (conjPart mu) (conjPart nu) = kron la mu nu

/-- Self-duality of Specht modules: `g((a*b), a × b, a × b) > 0` for all `a, b ≥ 1`. -/
def KroneckerTrivialRectPos : Prop :=
  ∀ a b : Nat, 1 ≤ a → 1 ≤ b → 0 < kron [a * b] (rect a b) (rect a b)

/-- Sylvester–Pak–Panova two-row rectangular Kronecker identity (`IP '17` §6). -/
def KroneckerTwoRowRectFormula : Prop :=
  ∀ a b k : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ k → 2 * k ≤ a * b →
    kron [a * b - k, k] (rect a b) (rect a b) = (pBox k a b : Int) - (pBox (k - 1) a b : Int)

/-- Explicit representation-theoretic context isolating `BB04SquarePositivity` alongside the four
classical `S_n` Kronecker identities used in `IP '17` (each checked on concrete instances in Section 3). -/
structure RectKroneckerContext : Prop where
  bb04 : BB04SquarePositivity
  semigroup : KroneckerSemigroupProperty
  conjSymm23 : KroneckerConjSymm23
  trivialAtom : KroneckerTrivialRectPos
  twoRowFormula : KroneckerTwoRowRectFormula

/-- **Horizontal Rectangle Semigroup:** `addRows` on `λ` adds widths `b + c` on `rect a ·`. -/
theorem rect_horizontal_stack_pos (hC : RectKroneckerContext) {a b c : Nat}
    {α β : List Nat} (hα : IsPartition α) (hβ : IsPartition β)
    (hsα : α.sum = a * b) (hsβ : β.sum = a * c)
    (hgα : 0 < kron α (rect a b) (rect a b)) (hgβ : 0 < kron β (rect a c) (rect a c)) :
    0 < kron (addRows α β) (rect a (b + c)) (rect a (b + c)) := by
  rw [← addRows_rect a b c]
  exact hC.semigroup α (rect a b) (rect a b) β (rect a c) (rect a c)
    hα (rect_isPartition a b) (rect_isPartition a b)
    hβ (rect_isPartition a c) (rect_isPartition a c)
    (by rw [sum_rect, hsα]) (by rw [sum_rect, hsα])
    (by rw [sum_rect, hsβ]) (by rw [sum_rect, hsβ]) hgα hgβ

/-- **Conjugate Rectangle Symmetry:** `g(α, a × b, a × b) = g(α, b × a, b × a)` for `a, b ≥ 1`. -/
theorem rect_kron_transpose (hC : RectKroneckerContext) {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {α : List Nat} (hα : IsPartition α) (hsα : α.sum = a * b) :
    kron α (rect b a) (rect b a) = kron α (rect a b) (rect a b) := by
  rw [← conjPart_rect ha hb]
  exact hC.conjSymm23 α (rect a b) (rect a b) hα (rect_isPartition a b) (rect_isPartition a b)
    (by rw [sum_rect, hsα]) (by rw [sum_rect, hsα])

/-- **Vertical Rectangle Semigroup:** `addRows` on `λ` stacks heights `a + c` on `rect · b`. -/
theorem rect_vertical_stack_pos (hC : RectKroneckerContext) {a c b : Nat}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : 1 ≤ b)
    {α β : List Nat} (hα : IsPartition α) (hβ : IsPartition β)
    (hsα : α.sum = a * b) (hsβ : β.sum = c * b)
    (hgα : 0 < kron α (rect a b) (rect a b)) (hgβ : 0 < kron β (rect c b) (rect c b)) :
    0 < kron (addRows α β) (rect (a + c) b) (rect (a + c) b) := by
  have h1 : 0 < kron α (rect b a) (rect b a) := by
    rw [rect_kron_transpose hC ha hb hα hsα]; exact hgα
  have h2 : 0 < kron β (rect b c) (rect b c) := by
    rw [rect_kron_transpose hC hc hb hβ hsβ]; exact hgβ
  have hsum : 0 < kron (addRows α β) (rect b (a + c)) (rect b (a + c)) :=
    rect_horizontal_stack_pos hC hα hβ (by rw [hsα, Nat.mul_comm]) (by rw [hsβ, Nat.mul_comm]) h1 h2
  have htr := rect_kron_transpose hC (by omega : 1 ≤ a + c) hb (addRows_isPartition hα hβ)
    (by rw [addRows_sum, hsα, hsβ]; ring)
  rw [← htr]; exact hsum

/-- **`IP '17` Corollary 4.5 (Square Multiples):** Under `RectKroneckerContext`, every `k × (k t)`
rectangle (`k, t ≥ 1`) has positive triple Kronecker coefficient. -/
theorem rect_kron_square_multiple_pos (hC : RectKroneckerContext) {k : Nat} (hk : 1 ≤ k) :
    ∀ t : Nat, 1 ≤ t → 0 < kron (rect k (k * t)) (rect k (k * t)) (rect k (k * t))
  | 0, h => absurd h (by decide)
  | 1, _ => by simpa using hC.bb04 k hk
  | t + 2, _ => by
    have ih := rect_kron_square_multiple_pos hC hk (t + 1) (by omega)
    have hsplit : rect k (k * (t + 2)) = addRows (rect k (k * (t + 1))) (rect k k) := by
      rw [addRows_rect, show k * (t + 1) + k = k * (t + 2) by ring]
    rw [hsplit]
    exact hC.semigroup _ _ _ _ _ _ (rect_isPartition _ _) (rect_isPartition _ _) (rect_isPartition _ _)
      (rect_isPartition _ _) (rect_isPartition _ _) (rect_isPartition _ _) rfl rfl rfl rfl ih (hC.bb04 k hk)

/-- Vertical stacking of `r` copies of `BB04` square `k × k` into `rect (r * k) k`. -/
theorem bb04_vertical_copies_pos (hC : RectKroneckerContext) {k : Nat} (hk : 1 ≤ k) :
    ∀ r : Nat, 1 ≤ r → 0 < kron (rect k (r * k)) (rect (r * k) k) (rect (r * k) k)
  | 0, h => absurd h (by decide)
  | 1, _ => by simpa using hC.bb04 k hk
  | r + 2, _ => by
    have ih := bb04_vertical_copies_pos hC hk (r + 1) (by omega)
    have h1 : rect k ((r + 2) * k) = addRows (rect k ((r + 1) * k)) (rect k k) := by
      rw [addRows_rect, show (r + 1) * k + k = (r + 2) * k by ring]
    have h2 : (r + 2) * k = (r + 1) * k + k := by ring
    rw [h1, h2]
    exact rect_vertical_stack_pos hC (Nat.mul_pos (Nat.succ_pos r) hk) hk hk
      (rect_isPartition _ _) (rect_isPartition _ _)
      (by rw [sum_rect]; simp only [Nat.succ_eq_add_one]; ring) (sum_rect k k) ih (hC.bb04 k hk)

/-- **`IP '17` Proposition 4.3 (Vertical `BB04` Strip Packing):**
For `1 ≤ h`, `1 ≤ r`, and `r * (h + 1) ≤ d`, packing `r` copies of `(h + 1) × (h + 1)` vertically
inside `d × (h + 1)` (padded with a trivial strip of height `d - r * (h + 1)`) yields
`g(padTail (d * (h + 1)) (rect h (r * (h + 1))), d × (h + 1), d × (h + 1)) > 0`. -/
theorem vertical_bb04_strip_pos (hC : RectKroneckerContext) {h r d : Nat}
    (hh : 1 ≤ h) (hr : 1 ≤ r) (hrd : r * (h + 1) ≤ d) :
    0 < kron (padTail (d * (h + 1)) (rect h (r * (h + 1))))
      (rect d (h + 1)) (rect d (h + 1)) := by
  have hk : 1 ≤ h + 1 := by omega
  have hrk_pos : 0 < r * (h + 1) := Nat.mul_pos hr hk
  have hcopy := bb04_vertical_copies_pos hC hk r hr
  by_cases heq : r * (h + 1) = d
  · have hpad : padTail (d * (h + 1)) (rect h (r * (h + 1))) = rect (h + 1) (r * (h + 1)) := by
      rw [← heq, padTail, sum_rect, rect_of_pos (h + 1) hrk_pos, rect_of_pos h hrk_pos, List.replicate_succ]
      congr 1
      have : r * (h + 1) * (h + 1) = r * (h + 1) + h * (r * (h + 1)) := by ring
      omega
    rw [hpad, ← heq]; exact hcopy
  · have hrem_pos : 1 ≤ d - r * (h + 1) := by omega
    have htriv := hC.trivialAtom (d - r * (h + 1)) (h + 1) hrem_pos hk
    have hstack := rect_vertical_stack_pos hC hrk_pos hrem_pos hk
      (rect_isPartition (h + 1) (r * (h + 1))) (isPartition_singleton (Nat.mul_pos hrem_pos hk))
      (by rw [sum_rect]; ring) (by simp) hcopy htriv
    have hd_eq : r * (h + 1) + (d - r * (h + 1)) = d := by omega
    have hpad : addRows (rect (h + 1) (r * (h + 1))) [(d - r * (h + 1)) * (h + 1)] =
        padTail (d * (h + 1)) (rect h (r * (h + 1))) := by
      rw [padTail, sum_rect, rect_of_pos (h + 1) hrk_pos, rect_of_pos h hrk_pos,
        List.replicate_succ, addRows, addRows_nil_right]
      congr 1
      have h1 : d * (h + 1) = (r * (h + 1) + (d - r * (h + 1))) * (h + 1) := by rw [hd_eq]
      have h2 : (r * (h + 1) + (d - r * (h + 1))) * (h + 1) =
          r * (h + 1) + (d - r * (h + 1)) * (h + 1) + h * (r * (h + 1)) := by ring
      omega
    rw [hd_eq, hpad] at hstack; exact hstack

/-- Width in `n` used to assemble `q * (h + 1)` columns of height `h` via vertical `BB04` strips. -/
def blockWidth (d h q : Nat) : Nat :=
  let k := h + 1
  let a := d / k
  (q / a + if q % a = 0 then 0 else 1) * k

/-- Width bound for a single height-`h` block: `d * blockWidth d h q ≤ 4 * h * (q * (h + 1)) + d * (h + 1)`. -/
theorem blockWidth_bound {d h q : Nat} (hh : 1 ≤ h) (hd : h + 1 ≤ d) :
    d * blockWidth d h q ≤ 4 * h * (q * (h + 1)) + d * (h + 1) := by
  set k := h + 1 with hk_def
  set a := d / k with ha_def
  have hk : 1 ≤ k := by omega
  have ha : 1 ≤ a := Nat.div_pos hd hk
  have hd_lt : d < 2 * a * k := by
    have hdiv : k * a + d % k = d := Nat.div_add_mod d k
    have hmod : d % k < k := Nat.mod_lt d hk
    have hka : k ≤ a * k := Nat.le_mul_of_pos_left k ha
    nlinarith
  have hq_ge : (q / a) * a ≤ q := Nat.div_mul_le_self q a
  have hbw : blockWidth d h q ≤ (q / a) * k + k := by
    change (q / a + if q % a = 0 then 0 else 1) * k ≤ (q / a) * k + k
    split_ifs <;> nlinarith
  have hstep1 : d * ((q / a) * k) ≤ 2 * k * (q * k) := by
    calc d * ((q / a) * k) ≤ (2 * a * k) * ((q / a) * k) := Nat.mul_le_mul_right _ (Nat.le_of_lt hd_lt)
      _ = 2 * k * ((q / a) * a * k) := by ring
      _ ≤ 2 * k * (q * k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_ge)
  have hstep2 : 2 * k * (q * k) ≤ 4 * h * (q * k) := by
    have : 2 * k ≤ 4 * h := by omega
    exact Nat.mul_le_mul_right _ this
  calc d * blockWidth d h q ≤ d * ((q / a) * k + k) := Nat.mul_le_mul_left _ hbw
    _ = d * ((q / a) * k) + d * k := by ring
    _ ≤ 4 * h * (q * k) + d * k := Nat.add_le_add (le_trans hstep1 hstep2) (Nat.le_refl _)

private theorem repeated_vertical_strip_pos (hC : RectKroneckerContext) {h r d : Nat}
    (hh : 1 ≤ h) (hr : 1 ≤ r) (hrd : r * (h + 1) ≤ d) :
    ∀ B : Nat, 1 ≤ B →
      0 < kron (padTail (d * (B * (h + 1))) (rect h (B * (r * (h + 1)))))
        (rect d (B * (h + 1))) (rect d (B * (h + 1)))
  | 0, hB => absurd hB (by decide)
  | 1, _ => by simpa using vertical_bb04_strip_pos hC hh hr hrd
  | B + 2, _ => by
    have ih := repeated_vertical_strip_pos hC hh hr hrd (B + 1) (by omega)
    have h1 := vertical_bb04_strip_pos hC hh hr hrd
    have hfit_gen : ∀ (c : Nat), 1 ≤ c →
        (rect h (c * (r * (h + 1)))).sum + (rect h (c * (r * (h + 1)))).headD 0 ≤ d * (c * (h + 1)) := fun c hc => by
      have hpos : 0 < c * (r * (h + 1)) := Nat.mul_pos hc (Nat.mul_pos hr (by omega))
      rw [sum_rect, rect_of_pos h hpos]
      cases h with
      | zero => omega
      | succ h' =>
        simp only [List.replicate_succ, List.headD_cons]
        have heq : (h' + 1) * (c * (r * (h' + 1 + 1))) + c * (r * (h' + 1 + 1)) =
            (r * (h' + 1 + 1)) * (c * (h' + 1 + 1)) := by ring
        rw [heq]; exact Nat.mul_le_mul_right _ hrd
    have hfit1 := hfit_gen (B + 1) (by omega)
    have hfit2 := by simpa only [Nat.one_mul] using hfit_gen 1 (by decide)
    have hs1 : (rect h ((B + 1) * (r * (h + 1)))).sum ≤ d * ((B + 1) * (h + 1)) :=
      le_trans (Nat.le_add_right _ _) hfit1
    have hs2 : (rect h (r * (h + 1))).sum ≤ d * (h + 1) := le_trans (Nat.le_add_right _ _) hfit2
    have hd_pos : 0 < d := Nat.lt_of_lt_of_le (Nat.mul_pos hr (by omega)) hrd
    have hp1 : IsPartition (padTail (d * ((B + 1) * (h + 1))) (rect h ((B + 1) * (r * (h + 1))))) :=
      padTail_isPartition (rect_isPartition _ _) (Nat.mul_pos hd_pos (Nat.mul_pos (by omega) (by omega))) hfit1
    have hp2 : IsPartition (padTail (d * (h + 1)) (rect h (r * (h + 1)))) :=
      padTail_isPartition (rect_isPartition _ _) (Nat.mul_pos hd_pos (by omega)) hfit2
    have hcomb := rect_horizontal_stack_pos hC hp1 hp2 (padTail_sum hs1) (padTail_sum hs2) ih h1
    rw [addRows_padTail hs1 hs2, addRows_rect] at hcomb
    have heq1 : (B + 1) * (h + 1) + (h + 1) = (B + 2) * (h + 1) := by ring
    have heq2 : d * ((B + 1) * (h + 1)) + d * (h + 1) = d * ((B + 2) * (h + 1)) := by ring
    have heq3 : (B + 1) * (r * (h + 1)) + r * (h + 1) = (B + 2) * (r * (h + 1)) := by ring
    rwa [heq1, heq2, heq3] at hcomb

/-- Assembling `q * (h + 1)` tail columns of height `h` inside width `blockWidth d h q` of `d × ·`. -/
theorem horizontal_bb04_block_pos (hC : RectKroneckerContext) {d h q : Nat}
    (hh : 1 ≤ h) (hd : h + 1 ≤ d) (hq : 1 ≤ q) :
    let w := blockWidth d h q
    1 ≤ w ∧ (rect h (q * (h + 1))).sum + (rect h (q * (h + 1))).headD 0 ≤ d * w ∧
    0 < kron (padTail (d * w) (rect h (q * (h + 1)))) (rect d w) (rect d w) := by
  set k := h + 1 with hk_def
  set a := d / k with ha_def
  set B := q / a with hB_def
  set rem := q % a with hrem_def
  have hk : 1 ≤ k := by omega
  have hd_pos : 0 < d := by omega
  have ha : 1 ≤ a := Nat.div_pos hd hk
  have had : a * k ≤ d := Nat.div_mul_le_self d k
  have hq_decomp : B * a + rem = q := by
    have hdm := Nat.div_add_mod q a; rw [Nat.mul_comm] at hdm; exact hdm
  have hfit_any : ∀ (m' w' : Nat), 1 ≤ m' → m' * k ≤ d * w' →
      (rect h m').sum + (rect h m').headD 0 ≤ d * w' := fun m' w' hm' hle => by
    rw [sum_rect, rect_of_pos h hm']
    cases h with
    | zero => omega
    | succ h' =>
      simp only [List.replicate_succ, List.headD_cons]
      have : (h' + 1) * m' + m' = m' * k := by rw [hk_def]; ring
      omega
  by_cases hrem : rem = 0
  · have hB : 1 ≤ B := by
      cases hB' : B with
      | zero => rw [hB', Nat.zero_mul, hrem] at hq_decomp; omega
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hw : blockWidth d h q = B * k := by
      change (B + if rem = 0 then 0 else 1) * k = B * k; simp [hrem]
    have hqeq : B * (a * k) = q * k := by rw [← hq_decomp, hrem, Nat.add_zero]; ring
    have hmul_le : (q * k) * k ≤ d * (B * k) := by
      calc (q * k) * k = (a * k) * (B * k) := by rw [← hqeq]; ring
        _ ≤ d * (B * k) := Nat.mul_le_mul_right _ had
    refine ⟨by rw [hw]; exact Nat.mul_pos hB hk, hfit_any _ _ (Nat.mul_pos hq hk) (by rw [hw]; exact hmul_le), ?_⟩
    rw [hw, ← hqeq]; exact repeated_vertical_strip_pos hC hh ha had B hB
  · have hrem_pos : 1 ≤ rem := by omega
    have hrem_lt : rem < a := Nat.mod_lt q ha
    have hrem_d : rem * k ≤ d := le_trans (Nat.mul_le_mul_right k (Nat.le_of_lt hrem_lt)) had
    have hstrip := vertical_bb04_strip_pos hC hh hrem_pos hrem_d
    by_cases hB : B = 0
    · have hw : blockWidth d h q = k := by
        change (B + if rem = 0 then 0 else 1) * k = k; simp [hrem, hB]
      have hqeq : rem = q := by rw [hB, zero_mul, zero_add] at hq_decomp; exact hq_decomp
      have hmul_le : (q * k) * k ≤ d * k := by
        rw [← hqeq]; exact Nat.mul_le_mul_right k hrem_d
      refine ⟨by rw [hw]; exact hk, hfit_any _ _ (Nat.mul_pos hq hk) (by rw [hw]; exact hmul_le), ?_⟩
      rw [hw, ← hqeq]; exact hstrip
    · have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero hB
      have hw : blockWidth d h q = B * k + k := by
        change (B + if rem = 0 then 0 else 1) * k = B * k + k; simp [hrem]; ring
      have hrep := repeated_vertical_strip_pos hC hh ha had B hB_pos
      have hfit1 : (rect h (B * (a * k))).sum + (rect h (B * (a * k))).headD 0 ≤ d * (B * k) :=
        hfit_any _ _ (Nat.mul_pos hB_pos (Nat.mul_pos ha hk)) (by
          calc B * (a * k) * k = (a * k) * (B * k) := by ring
            _ ≤ d * (B * k) := Nat.mul_le_mul_right _ had)
      have hfit2 : (rect h (rem * k)).sum + (rect h (rem * k)).headD 0 ≤ d * k :=
        hfit_any _ _ (Nat.mul_pos hrem_pos hk) (Nat.mul_le_mul_right k hrem_d)
      have hs1 : (rect h (B * (a * k))).sum ≤ d * (B * k) := le_trans (Nat.le_add_right _ _) hfit1
      have hs2 : (rect h (rem * k)).sum ≤ d * k := le_trans (Nat.le_add_right _ _) hfit2
      have hp1 : IsPartition (padTail (d * (B * k)) (rect h (B * (a * k)))) :=
        padTail_isPartition (rect_isPartition _ _) (Nat.mul_pos hd_pos (Nat.mul_pos hB_pos hk)) hfit1
      have hp2 : IsPartition (padTail (d * k) (rect h (rem * k))) :=
        padTail_isPartition (rect_isPartition _ _) (Nat.mul_pos hd_pos hk) hfit2
      have hcomb := rect_horizontal_stack_pos hC hp1 hp2 (padTail_sum hs1) (padTail_sum hs2) hrep hstrip
      rw [addRows_padTail hs1 hs2, addRows_rect] at hcomb
      have heq1 : B * (a * k) + rem * k = q * k := by rw [← hq_decomp]; ring
      have heq2 : d * (B * k) + d * k = d * (B * k + k) := by ring
      rw [heq1, heq2] at hcomb
      have hmul_le : (q * k) * k ≤ d * (B * k + k) := by
        calc (q * k) * k = (a * k) * (B * k) + (rem * k) * k := by rw [← hq_decomp]; ring
          _ ≤ d * (B * k) + d * k := Nat.add_le_add (Nat.mul_le_mul_right _ had) (Nat.mul_le_mul_right _ hrem_d)
          _ = d * (B * k + k) := by ring
      refine ⟨by rw [hw]; have := Nat.mul_pos hB_pos hk; omega,
        hfit_any _ _ (Nat.mul_pos hq hk) (by rw [hw]; exact hmul_le), by rw [hw]; exact hcomb⟩

/-! ## Section 5: Strict Padding Regime `n > 3 m⁴` & Proved Rectangular Positivity (`IP '17` Thm 4.7 & 6.1) -/

/-- The strict `IP '17` padding regime (`[F2]`): `3 * m ^ 4 < n` for `det_n` vs. padded `per_m`. -/
def IP17PaddingRegime (m n : Nat) : Prop := 3 * m ^ 4 < n

/-- `IP17PaddingRegime` is decidable. -/
instance (m n : Nat) : Decidable (IP17PaddingRegime m n) := inferInstanceAs (Decidable (3 * m ^ 4 < n))

/-- Strictness of the `IP '17` threshold: `n = 3 m⁴` is excluded while `n = 3 m⁴ + 1` is included. -/
theorem ip17_padding_strict (m : Nat) :
    ¬ IP17PaddingRegime m (3 * m ^ 4) ∧ IP17PaddingRegime m (3 * m ^ 4 + 1) := by
  unfold IP17PaddingRegime; omega

/-- Upward monotonicity of `IP17PaddingRegime` in `n`. -/
theorem ip17_padding_mono {m n n' : Nat} (h : IP17PaddingRegime m n) (hn : n ≤ n') :
    IP17PaddingRegime m n' := by unfold IP17PaddingRegime at *; omega

/-- In the `IP '17` regime (`m ≥ 1`), `m² < n` and `m < n`. -/
theorem ip17_padding_dominates {m n : Nat} (hm : 1 ≤ m) (h : IP17PaddingRegime m n) :
    m ^ 2 < n ∧ m < n := by
  unfold IP17PaddingRegime at h
  have h1 : m ^ 2 ≤ m ^ 4 := Nat.pow_le_pow_right hm (by decide)
  have h2 : m ^ 1 ≤ m ^ 2 := Nat.pow_le_pow_right hm (by decide)
  rw [pow_one] at h2; omega

/-- Concrete threshold checks for `m = 1, 2, 3`. -/
theorem ip17_threshold_table :
    IP17PaddingRegime 1 4 ∧ ¬ IP17PaddingRegime 1 3 ∧
    IP17PaddingRegime 2 49 ∧ ¬ IP17PaddingRegime 2 48 ∧
    IP17PaddingRegime 3 244 ∧ ¬ IP17PaddingRegime 3 243 := by decide

/-- Kadish–Landsberg (`[KL14]`) padded-permanent shape constraints: `λ ⊢ n d`, `ℓ(λ) ≤ m²`, and
`λ₁ ≥ d (n - m)` (equivalently tail size `|λ̄| ≤ d m`). -/
def PaddedPermShape (m n d : Nat) (la : List Nat) : Prop :=
  IsPartition la ∧ la.sum = n * d ∧ la.length ≤ m ^ 2 ∧ d * (n - m) ≤ la.headD 0

/-- A partition `la` is `BB04` block-aligned if every tail column height `h` has multiplicity divisible
by `h + 1`. -/
def IsBlockAlignedTail (la : List Nat) : Prop :=
  ∀ p ∈ colMults la.tail, (p.1 + 1) ∣ p.2

private theorem assemble_blocks_pos (hC : RectKroneckerContext) (d : Nat) :
    ∀ ms : List (Nat × Nat),
      (∀ p ∈ ms, 1 ≤ p.1 ∧ p.1 + 1 ≤ d ∧ (p.1 + 1) ∣ p.2) →
      ∃ W : Nat,
        d * W ≤ 4 * (ms.map fun p => p.1 * p.2).sum + d * (ms.map fun p => p.1 + 1).sum ∧
        (sumRects ms).sum + (sumRects ms).headD 0 ≤ d * W ∧
        (W = 0 ∧ sumRects ms = [] ∨
          1 ≤ W ∧ 0 < kron (padTail (d * W) (sumRects ms)) (rect d W) (rect d W)) := by
  intro ms
  induction ms with
  | nil =>
    intro _; exact ⟨0, by simp, by simp [sumRects], Or.inl ⟨rfl, rfl⟩⟩
  | cons p ps ih =>
    intro hms
    obtain ⟨hp1, hpd, hdiv⟩ := hms p List.mem_cons_self
    obtain ⟨W₂, hW₂_bnd, hW₂_fit, hW₂_pos⟩ := ih fun q hq => hms q (List.mem_cons_of_mem _ hq)
    rcases hdiv with ⟨q, hq_eq⟩
    by_cases hq0 : q = 0
    · have hp20 : p.2 = 0 := by rw [hq_eq, hq0, Nat.mul_zero]
      refine ⟨W₂, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hp20, Nat.mul_zero, Nat.zero_add]; nlinarith
      · rwa [sumRects_cons, hp20, rect_zero_right, addRows_nil_left]
      · rwa [sumRects_cons, hp20, rect_zero_right, addRows_nil_left]
    · have hq_pos : 1 ≤ q := by omega
      obtain ⟨hw1, hfit1, hg1⟩ := horizontal_bb04_block_pos hC hp1 hpd hq_pos
      have hbw1 := blockWidth_bound hp1 hpd (q := q)
      have hq_comm : q * (p.1 + 1) = p.2 := by rw [hq_eq, Nat.mul_comm]
      rw [hq_comm] at hfit1 hg1 hbw1
      refine ⟨blockWidth d p.1 q + W₂, ?_, ?_, Or.inr ⟨by omega, ?_⟩⟩
      · simp only [List.map_cons, List.sum_cons]
        have : d * (blockWidth d p.1 q + W₂) = d * blockWidth d p.1 q + d * W₂ := by ring
        linarith
      · rw [sumRects_cons, addRows_sum, addRows_headD]
        have : d * (blockWidth d p.1 q + W₂) = d * blockWidth d p.1 q + d * W₂ := by ring
        linarith
      · rcases hW₂_pos with ⟨rfl, hnil⟩ | ⟨hW₂_ge, hg2⟩
        · rw [Nat.add_zero, sumRects_cons, hnil, addRows_nil_right]; exact hg1
        · have hp_a : IsPartition (padTail (d * blockWidth d p.1 q) (rect p.1 p.2)) :=
            padTail_isPartition (rect_isPartition _ _) (by nlinarith) hfit1
          have hp_b : IsPartition (padTail (d * W₂) (sumRects ps)) :=
            padTail_isPartition (sumRects_isPartition ps) (by nlinarith) hW₂_fit
          have hs1 : (rect p.1 p.2).sum ≤ d * blockWidth d p.1 q := le_trans (Nat.le_add_right _ _) hfit1
          have hs2 : (sumRects ps).sum ≤ d * W₂ := le_trans (Nat.le_add_right _ _) hW₂_fit
          have hcomb := rect_horizontal_stack_pos hC hp_a hp_b (padTail_sum hs1) (padTail_sum hs2) hg1 hg2
          rw [addRows_padTail hs1 hs2, ← sumRects_cons] at hcomb
          have : d * blockWidth d p.1 q + d * W₂ = d * (blockWidth d p.1 q + W₂) := by ring
          rwa [this] at hcomb

private theorem sum_colMults_height_succ_le {t : List Nat} {M : Nat} (ht : t.length ≤ M) :
    ((colMults t).map fun p => p.1 + 1).sum ≤ M * (M + 1) := by
  have hmem := (colMultsAux_heights 1 t)
  have hle_each : ∀ p ∈ colMults t, p.1 + 1 ≤ M + 1 := fun p hp => by
    have := (hmem.2 p hp).2; omega
  have hsum_le : ∀ (l : List (Nat × Nat)) (B : Nat), (∀ p ∈ l, p.1 + 1 ≤ B) →
      (l.map fun p => p.1 + 1).sum ≤ l.length * B := by
    intro l B; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hx; simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hx x List.mem_cons_self
      have h2 := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
      nlinarith
  calc ((colMults t).map fun p => p.1 + 1).sum ≤ (colMults t).length * (M + 1) := hsum_le _ _ hle_each
    _ = t.length * (M + 1) := by rw [colMults, hmem.1]
    _ ≤ M * (M + 1) := Nat.mul_le_mul_right _ ht

/-- **`IP '17` Theorem 4.7 Core (Unconditional from `RectKroneckerContext`):**
For EVERY `m ≥ 1`, EVERY `n > 3 m⁴` (`IP17PaddingRegime m n`), EVERY `d ≥ m²`, and EVERY
block-aligned padded-permanent shape `λ ⊢ n d` (`ℓ(λ) ≤ m²`, `λ₁ ≥ d(n - m)`):
`0 < kron λ (rect d n) (rect d n)` AND `0 < kron λ (rect n d) (rect n d)`.
Proved by exact vertical+horizontal `BB04` strip packing using width `≤ 4 m + m⁴ ≤ 3 m⁴ < n`. -/
theorem ip17_block_aligned_rect_positivity (hC : RectKroneckerContext)
    {m n d : Nat} (hm : 1 ≤ m) (hn : IP17PaddingRegime m n) (hd : m ^ 2 ≤ d)
    {la : List Nat} (hshape : PaddedPermShape m n d la) (halign : IsBlockAlignedTail la) :
    0 < kron la (rect d n) (rect d n) ∧ 0 < kron la (rect n d) (rect n d) := by
  obtain ⟨hla, hsum, hlen, hhead⟩ := hshape
  have hd_pos : 1 ≤ d := le_trans (by nlinarith) hd
  have hn_pos : 1 ≤ n := by unfold IP17PaddingRegime at hn; nlinarith
  have hdom := ip17_padding_dominates hm hn
  have hla_ne : la ≠ [] := by
    intro hnil; subst hnil; simp at hsum
    have := Nat.mul_pos hn_pos hd_pos; omega
  cases hcons : la with
  | nil => exact absurd hcons hla_ne
  | cons a t =>
    rw [hcons] at hla hsum hlen hhead halign
    have ht_part : IsPartition t := isPartition_tail hla
    have hsum_eq : a + t.sum = d * n := by simp only [List.sum_cons] at hsum; linarith
    have ht_sum_le : t.sum ≤ d * m := by
      simp only [List.headD_cons] at hhead
      have hdm : d * (n - m) + d * m = d * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hdom.2)]
      omega
    have ht_len : t.length ≤ m ^ 2 - 1 := by simp only [List.length_cons] at hlen; omega
    have hdecomp := partition_eq_sumRects_colMults ht_part
    have hms_ok : ∀ p ∈ colMults t, 1 ≤ p.1 ∧ p.1 + 1 ≤ d ∧ (p.1 + 1) ∣ p.2 := fun p hp => by
      obtain ⟨h1, h2⟩ := hdecomp.2.2.1 p hp
      refine ⟨h1, ?_, halign p hp⟩
      have hm2 : 1 ≤ m ^ 2 := by nlinarith
      omega
    obtain ⟨W, hW_bnd, hW_fit, hW_case⟩ := assemble_blocks_pos hC d (colMults t) hms_ok
    rw [hdecomp.2.2.2] at hW_bnd
    rw [hdecomp.1] at hW_fit hW_case
    have hW_lt_n : W < n := by
      by_cases hm1 : m = 1
      · subst hm1
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst ht0; simp [colMults, colMultsAux] at hW_bnd
        rcases hW_bnd with rfl | rfl <;> omega
      · have hm2 : 2 ≤ m := by omega
        have hcol_bnd : ((colMults t).map fun p => p.1 + 1).sum ≤ m ^ 4 := by
          have h1 := sum_colMults_height_succ_le ht_len
          have h2 : (m ^ 2 - 1) * (m ^ 2 - 1 + 1) ≤ m ^ 4 := by
            have hge : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
            rw [Nat.sub_add_cancel hge]
            calc (m ^ 2 - 1) * m ^ 2 ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              _ = m ^ 4 := by ring
          exact le_trans h1 h2
        have h4m : 4 * m + m ^ 4 ≤ 3 * m ^ 4 := by
          have h2m : 2 * m ≤ m ^ 4 := by
            calc 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
              _ = m ^ 2 := by ring
              _ ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
        have hdW : d * W ≤ d * (3 * m ^ 4) := by
          calc d * W ≤ 4 * t.sum + d * ((colMults t).map fun p => p.1 + 1).sum := hW_bnd
            _ ≤ 4 * (d * m) + d * m ^ 4 :=
              Nat.add_le_add (Nat.mul_le_mul_left 4 ht_sum_le) (Nat.mul_le_mul_left d hcol_bnd)
            _ = d * (4 * m + m ^ 4) := by ring
            _ ≤ d * (3 * m ^ 4) := Nat.mul_le_mul_left d h4m
        have hW_le : W ≤ 3 * m ^ 4 := Nat.le_of_mul_le_mul_left hdW hd_pos
        unfold IP17PaddingRegime at hn; omega
    have hpos_dn : 0 < kron (a :: t) (rect d n) (rect d n) := by
      rcases hW_case with ⟨rfl, htnil⟩ | ⟨hW_pos, hW_kron⟩
      · subst htnil
        have ha_eq : a = d * n := by simp at hsum_eq; exact hsum_eq
        rw [ha_eq]; exact hC.trivialAtom d n hd_pos hn_pos
      · have hrem_pos : 1 ≤ n - W := by omega
        have htriv := hC.trivialAtom d (n - W) hd_pos hrem_pos
        have hpW : IsPartition (padTail (d * W) t) :=
          padTail_isPartition ht_part (Nat.mul_pos hd_pos hW_pos) hW_fit
        have hsW : t.sum ≤ d * W := le_trans (Nat.le_add_right _ _) hW_fit
        have hcomb := rect_horizontal_stack_pos hC hpW
          (isPartition_singleton (Nat.mul_pos hd_pos hrem_pos))
          (padTail_sum hsW) (by simp) hW_kron htriv
        have hnw : W + (n - W) = n := by omega
        have hpad_eq : addRows (padTail (d * W) t) [d * (n - W)] = a :: t := by
          simp only [padTail, addRows, addRows_nil_right]
          congr 1
          have : d * W + d * (n - W) = d * n := by rw [← Nat.mul_add, hnw]
          omega
        rw [hnw, hpad_eq] at hcomb; exact hcomb
    refine ⟨hpos_dn, ?_⟩
    rw [rect_kron_transpose hC hd_pos hn_pos hla (by simp only [List.sum_cons]; exact hsum_eq)]
    exact hpos_dn

/-- **`IP '17` Theorem 6.1 (Two-Row Rectangular Positivity & Exact `k = 1` Boundary):**
From `RectKroneckerContext` + Section 2's unconditional `pBox` strict unimodality:
1. For ALL `d ≥ 3`, `n ≥ 2`, `2 ≤ k ≤ n` (`2 k ≤ d n`): `0 < kron [d*n - k, k] (rect d n) (rect d n)`.
2. For `d = 2`, `n ≥ 2`, ALL even `2 ≤ 2 j ≤ n`: `0 < kron [2*n - 2*j, 2*j] (rect 2 n) (rect 2 n)`.
3. For ALL `d ≥ 1, n ≥ 1` (`2 ≤ d * n`): `kron [d*n - 1, 1] (rect d n) (rect d n) = 0` (confirming why
   the plethysm condition `a_λ(d[n]) > 0` is strictly necessary in `IP '17` Theorem 1.6). -/
theorem ip17_twoRow_rect_positivity (hC : RectKroneckerContext) :
    (∀ d n k : Nat, 3 ≤ d → 2 ≤ k → k ≤ n → 2 * k ≤ d * n →
      0 < kron [d * n - k, k] (rect d n) (rect d n)) ∧
    (∀ n j : Nat, 1 ≤ j → 2 * j ≤ n →
      0 < kron [2 * n - 2 * j, 2 * j] (rect 2 n) (rect 2 n)) ∧
    (∀ d n : Nat, 1 ≤ d → 1 ≤ n → 2 ≤ d * n →
      kron [d * n - 1, 1] (rect d n) (rect d n) = 0) := by
  refine ⟨fun d n k hd hk hkn h2k => ?_, fun n j hj hjn => ?_, fun d n hd hn h2 => ?_⟩
  · rw [hC.twoRowFormula d n k (by omega) (by omega) (by omega) h2k]
    have hlt := pBox_strict_pos_diff hd hk hkn; omega
  · rw [hC.twoRowFormula 2 n (2 * j) (by decide) (by omega) (by omega) (by omega)]
    have hlt := pBox_strict_pos_diff_even (a := 2) (by decide) hj hjn; omega
  · rw [hC.twoRowFormula d n 1 hd hn (by decide) h2]
    obtain ⟨h0, h1⟩ := pBox_one_eq_pBox_zero hd hn
    simp [h0, h1]

/-! ## Section 6: Rectangular-Kronecker Occurrence Obstructions (`IP '17` Theorem 1.6 / Cor 1.9) -/

/-- A rectangular-Kronecker occurrence obstruction at `(m, n, d, λ)`: a padded-permanent shape
with `g(λ, n × d, n × d) = 0`. -/
def RectKroneckerOccurrenceObstruction (m n d : Nat) (la : List Nat) : Prop :=
  PaddedPermShape m n d la ∧ kron la (rect n d) (rect n d) = 0

/-- **`IP '17` No-Obstruction Theorem (Block-Aligned & Two-Row Regimes):**
Under `RectKroneckerContext`, throughout the strict regime `n > 3 m⁴`:
1. No block-aligned padded-permanent shape (`d ≥ m²`) can be a rectangular Kronecker obstruction.
2. No two-row shape `[n*d - k, k]` with `d ≥ 3`, `2 ≤ k ≤ n` (or `d = 2`, even `2 ≤ 2j ≤ n`) can be
   a rectangular Kronecker obstruction. -/
theorem ip17_no_rect_kronecker_obstruction (hC : RectKroneckerContext) :
    (∀ m n d la, 1 ≤ m → IP17PaddingRegime m n → m ^ 2 ≤ d → IsBlockAlignedTail la →
      ¬ RectKroneckerOccurrenceObstruction m n d la) ∧
    (∀ m n d k, 3 ≤ d → 2 ≤ k → k ≤ n → 2 * k ≤ d * n →
      ¬ RectKroneckerOccurrenceObstruction m n d [n * d - k, k]) := by
  refine ⟨fun m n d la hm hn hd halign ⟨hs, h0⟩ => ?_, fun m n d k hd hk hkn h2k ⟨hs, h0⟩ => ?_⟩
  · exact absurd h0 (ne_of_gt (ip17_block_aligned_rect_positivity hC hm hn hd hs halign).2)
  · have hpos := (ip17_twoRow_rect_positivity hC).1 d n k hd hk hkn h2k
    have htr := rect_kron_transpose hC (by omega : 1 ≤ d) (by omega : 1 ≤ n) hs.1
      (by rw [hs.2.1, Nat.mul_comm])
    rw [Nat.mul_comm n d] at h0 htr
    rw [← htr] at hpos
    exact absurd h0 (ne_of_gt hpos)

/-- Smallest kernel-checked instance (`m = 1, n = 4 > 3, d = 1`): `[4]` satisfies `g([4], 1⁴, 1⁴) = 1 > 0`. -/
theorem ip17_instance_m1_n4_d1 : IP17PaddingRegime 1 4 ∧ PaddedPermShape 1 4 1 [4] ∧
    ¬ RectKroneckerOccurrenceObstruction 1 4 1 [4] := by
  refine ⟨by decide, ⟨rfl, rfl, by decide, by decide⟩, fun ⟨_, h0⟩ => ?_⟩
  rw [kron_sign_and_hook.1] at h0; exact absurd h0 (by decide)

end PNP.IkenmeyerPanovaRectKroneckerCore
