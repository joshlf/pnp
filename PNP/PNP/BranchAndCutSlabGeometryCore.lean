/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StabbingPlanesLowerBounds
import PNP.CuttingPlanesFixedDivisorCore

/-!
# Branch-and-Cut Slab Geometry, Tree Balancing, & Conditional Cutting Planes

Formalizes the geometric and proof-theoretic foundations of bounded-coefficient Stabbing Planes
(`SP*` / `SP_W`) and Branch-and-Cut (`BranchAndCutProof`) following Dadush & Tiwari (*IPCO 2020* /
*CCC 2020*) and Fleming, Göös, Impagliazzo, Pitassi, Robere, Tan, & Wigderson (*CCC 2021*,
LIPIcs vol. 200, Art. 6, `doi:10.4230/LIPIcs.CCC.2021.6`):

1. **Bounded-Coefficient Slab Geometry & Integer-Slab Decomposition (`Section 1`):**
   - Defines exact positive/negative coefficient sums (`lineqPosSum`, `lineqNegSum`) and `L_1`
     slab width (`lineqL1Norm`), proving `lineqPosSum l + lineqNegSum l = lineqL1Norm l`,
     `lineqL1Norm l ≤ n * lineqMaxCoeff l`, `lineqL1Norm l ≤ lineqUnaryWeight l`, and exact
     evaluation bounds `-(lineqNegSum l) ≤ l.lhs a ≤ lineqPosSum l`.
   - Proves the **Integer-Slab Decomposition Lemma** (`integer_slab_decomposition`): any query
     `q : CPLineq n` with max coefficient `≤ W` partitions `{0, 1}^n` across at most
     `lineqL1Norm q + 1 ≤ 2 * W * n + 1` discrete level hyperplanes `a · x = c` (`c ∈ [-Wn, Wn]`),
     splitting cleanly into `c ≥ q.rhs` (`q`) and `c ≤ q.rhs - 1` (`negSlab q`) with zero integer
     points in the open slab `(q.rhs - 1, q.rhs)`.
   - Defines query coefficient/width tree metrics (`spQueryMaxCoeff`, `spQueryL1Max`) and proves
     the **Binary Tree Centroid Balancing Lemma** (`sp_tree_balance`): every Stabbing Planes tree
     with `L ≥ 2` leaves contains a centroid subtree `u` with `L / 3 ≤ u.leaves ≤ 2 * L / 3`
     (`L ≤ 3 * u.leaves ∧ 3 * u.leaves ≤ 2 * L`), yielding `O(log S)` centroid-elimination depth
     (`sp_centroid_depth_bound`).

2. **Branch-and-Cut Proof System (`Section 2`):**
   - Defines `BranchAndCutTree` and `BranchAndCutProof`, uniting Cutting Planes deduction cuts
     (`.cut s next`) with Stabbing Planes integer-slab branching (`.branch q l r`) and Farkas leaf
     refutations (`.leaf cert`).
   - Proves choice-free unconditional soundness (`bc_sound`), direct embeddings of both `CPProof`
     and `StabbingPlanesProof` into `BranchAndCutProof`, and linear-size compilation
     `branchAndCutToSP` (`spProofSize ≤ 5 * bcProofSize`), establishing `BC ≡_p SP` and
     `DAG-CP ≤_p BC`.

3. **Choice-Free Cutting Planes Conditional Implication & Deduction (`Section 3`):**
   - Builds modular choice-free `CPDeriv` primitives: box lower/upper bounds (`cpDerivBoxLower`,
     `cpDerivBoxUpper`), RHS weakening (`cpDerivWeakenRhs`), canonical contradiction normalization
     (`cpDerivNormalizeContra`), and Farkas leaf simulation (`cpDerivFarkasCert`).
   - Proves the **Choice-Free Conditional Implication Simulation** (`cp_derive_conditional`): given
     an already-derived complementary inequality `negEq q` (`-a · x ≥ -b`) and any `CP` derivation
     `ss` under hypothesis `q` (`a · x ≥ b`), compiles `ss` unconditionally in `≤ 3 * ss.length + 1`
     steps so every derived inequality `E` is obtained in shifted form `E + k · negEq q` (encoding
     `if q then E` with zero rounding loss on Chvátal–Gomory division steps).
   - Specializes to the **Exact `CP` Deduction Step** (`cp_deduction_step`): any `CP` refutation
     under `q` alongside already-derived `negEq q` compiles choice-free in `≤ 3 * ss.length + 2`
     steps to an unconditional derivation of `negSlab q` (`-a · x ≥ 1 - b`).

## References

- Noah Fleming, Mika Göös, Russell Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, and
  Avi Wigderson, *On the Power and Limitations of Branch and Cut*, 36th Computational Complexity
  Conference (CCC 2021), LIPIcs vol. 200, Art. 6, pp. 6:1–6:30, 2021
  (`doi:10.4230/LIPIcs.CCC.2021.6`).
- Daniel Dadush and Samarth Tiwari, *On the Complexity of Branching Proofs*, IPCO 2020 /
  *On the Proof Complexity of Stabbing Planes*, CCC 2020.
- Paul Beame, Noah Fleming, Russell Impagliazzo, Antonina Kolokolova, Denis Pankratov,
  Toniann Pitassi, and Robert Robere, *Stabbing Planes*, ITCS 2018 / J. ACM 69(5), 2022.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BranchAndCutSlabGeometryCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.PudlakRealMonotoneCore
open PNP.StabbingPlanes
open PNP.CuttingPlanesFixedDivisorCore
open PNP.TC0Frege
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Bounded-Coefficient Slab Geometry & Integer-Slab Decomposition -/

/-- Sum of positive coefficient magnitudes `∑_{a_v > 0} a_v` of a linear inequality `l`. -/
def lineqPosSum {n : Nat} (l : CPLineq n) : Nat :=
  (List.finRange n).foldl (fun acc v => acc + if 0 < l.coeffs v then (l.coeffs v).natAbs else 0) 0

/-- Sum of negative coefficient magnitudes `∑_{a_v < 0} |a_v|` of a linear inequality `l`. -/
def lineqNegSum {n : Nat} (l : CPLineq n) : Nat :=
  (List.finRange n).foldl (fun acc v => acc + if l.coeffs v < 0 then (l.coeffs v).natAbs else 0) 0

/-- `L_1` coefficient norm `|a|_1 = ∑_v |a_v|` of a linear inequality `l`. -/
def lineqL1Norm {n : Nat} (l : CPLineq n) : Nat :=
  (List.finRange n).foldl (fun acc v => acc + (l.coeffs v).natAbs) 0

private theorem foldl_nat_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x)]
      omega

private theorem foldl_nat_add_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    (x :: xs).foldl (fun acc y => acc + f y) 0 = f x + xs.foldl (fun acc y => acc + f y) 0 := by
  rw [List.foldl_cons, Nat.zero_add, foldl_nat_add_shift]

private theorem foldl_nat_add_congr {α : Type} {f g : α → Nat} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) :
    xs.foldl (fun acc x => acc + f x) 0 = xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [foldl_nat_add_cons, foldl_nat_add_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem foldl_nat_add_le_const {α : Type} (f : α → Nat) (M : Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ M) :
    xs.foldl (fun acc x => acc + f x) 0 ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [foldl_nat_add_cons, List.length_cons, Nat.succ_mul]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

private theorem foldl_nat_add_add {α : Type} (f g : α → Nat) (xs : List α) :
    xs.foldl (fun acc x => acc + f x) 0 + xs.foldl (fun acc x => acc + g x) 0 =
      xs.foldl (fun acc x => acc + (f x + g x)) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [foldl_nat_add_cons, foldl_nat_add_cons, foldl_nat_add_cons, ← ih]
      omega

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f ys _)
      · exact ih _ hmem

/-- Exact decomposition of `L_1` norm into positive and negative parts:
`lineqPosSum l + lineqNegSum l = lineqL1Norm l`. -/
theorem lineqPosSum_add_negSum_eq_l1Norm {n : Nat} (l : CPLineq n) :
    lineqPosSum l + lineqNegSum l = lineqL1Norm l := by
  dsimp only [lineqPosSum, lineqNegSum, lineqL1Norm]
  rw [foldl_nat_add_add]
  refine foldl_nat_add_congr (List.finRange n) fun v _ => ?_
  by_cases hp : 0 < l.coeffs v
  · have hn : ¬ l.coeffs v < 0 := by omega
    simp [hp, hn]
  · by_cases hn : l.coeffs v < 0
    · simp [hp, hn]
    · have hz : l.coeffs v = 0 := by omega
      simp [hp, hn, hz]

/-- Every coefficient magnitude is bounded by `lineqMaxCoeff l`. -/
theorem coeff_natAbs_le_lineqMaxCoeff {n : Nat} (l : CPLineq n) (v : Fin n) :
    (l.coeffs v).natAbs ≤ lineqMaxCoeff l :=
  foldl_max_ge_mem (fun w => (l.coeffs w).natAbs) (List.finRange n) l.rhs.natAbs (List.mem_finRange v)

/-- The RHS magnitude is bounded by `lineqMaxCoeff l`. -/
theorem rhs_natAbs_le_lineqMaxCoeff {n : Nat} (l : CPLineq n) :
    l.rhs.natAbs ≤ lineqMaxCoeff l :=
  foldl_max_ge_init (fun w => (l.coeffs w).natAbs) (List.finRange n) l.rhs.natAbs

/-- The `L_1` slab width satisfies `lineqL1Norm l ≤ n * lineqMaxCoeff l`. -/
theorem lineqL1Norm_le_mul_maxCoeff {n : Nat} (l : CPLineq n) :
    lineqL1Norm l ≤ n * lineqMaxCoeff l := by
  have h := foldl_nat_add_le_const (fun v => (l.coeffs v).natAbs) (lineqMaxCoeff l)
    (List.finRange n) (fun v _ => coeff_natAbs_le_lineqMaxCoeff l v)
  rwa [List.length_finRange] at h

/-- Positive sum of `negSlab q` equals negative sum of `q`. -/
theorem lineqPosSum_negSlab {n : Nat} (q : CPLineq n) :
    lineqPosSum (negSlab q) = lineqNegSum q := by
  dsimp only [lineqPosSum, lineqNegSum, negSlab]
  refine foldl_nat_add_congr (List.finRange n) fun v _ => ?_
  by_cases h : q.coeffs v < 0
  · have h' : 0 < -q.coeffs v := by omega
    simp [h, h', Int.natAbs_neg]
  · have h' : ¬ 0 < -q.coeffs v := by omega
    simp [h, h']

/-- Negative sum of `negSlab q` equals positive sum of `q`. -/
theorem lineqNegSum_negSlab {n : Nat} (q : CPLineq n) :
    lineqNegSum (negSlab q) = lineqPosSum q := by
  dsimp only [lineqNegSum, lineqPosSum, negSlab]
  refine foldl_nat_add_congr (List.finRange n) fun v _ => ?_
  by_cases h : 0 < q.coeffs v
  · have h' : -q.coeffs v < 0 := by omega
    simp [h, h', Int.natAbs_neg]
  · have h' : ¬ -q.coeffs v < 0 := by omega
    simp [h, h']

/-- `L_1` norm is invariant under `negSlab`. -/
theorem lineqL1Norm_negSlab {n : Nat} (q : CPLineq n) :
    lineqL1Norm (negSlab q) = lineqL1Norm q := by
  rw [← lineqPosSum_add_negSum_eq_l1Norm, lineqPosSum_negSlab, lineqNegSum_negSlab,
    Nat.add_comm, lineqPosSum_add_negSum_eq_l1Norm]

private theorem lineqLits_length_eq_l1Norm_aux {n : Nat} (c : Fin n → Int) (vs : List (Fin n)) :
    (vs.flatMap fun v => coeffLits v (c v)).length =
      vs.foldl (fun acc v => acc + (c v).natAbs) 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      rw [List.flatMap_cons, List.length_append, ih, foldl_nat_add_cons]
      have hlen : (coeffLits v (c v)).length = (c v).natAbs := by
        dsimp only [coeffLits]
        split <;> simp only [List.length_replicate] <;> omega
      rw [hlen]

/-- The `L_1` norm of `l` equals `(lineqLits l).length` and is bounded by `lineqUnaryWeight l`. -/
theorem lineqL1Norm_le_unaryWeight {n : Nat} (l : CPLineq n) :
    lineqL1Norm l ≤ lineqUnaryWeight l := by
  have heq : (lineqLits l).length = lineqL1Norm l :=
    lineqLits_length_eq_l1Norm_aux l.coeffs (List.finRange n)
  dsimp only [lineqUnaryWeight]
  omega

/-- Exact Boolean cube bounds on `l.lhs a`:
`-(lineqNegSum l) ≤ l.lhs a ≤ lineqPosSum l`. -/
theorem lineq_lhs_bounds {n : Nat} (l : CPLineq n) (a : Assignment n) :
    -(lineqNegSum l : Int) ≤ l.lhs a ∧ l.lhs a ≤ (lineqPosSum l : Int) := by
  dsimp only [CPLineq.lhs, lineqNegSum, lineqPosSum]
  suffices ∀ vs : List (Fin n),
      -((vs.foldl (fun acc v => acc + if l.coeffs v < 0 then (l.coeffs v).natAbs else 0) 0 : Nat) : Int) ≤
        intSum vs (fun v => if a v then l.coeffs v else 0) ∧
      intSum vs (fun v => if a v then l.coeffs v else 0) ≤
        ((vs.foldl (fun acc v => acc + if 0 < l.coeffs v then (l.coeffs v).natAbs else 0) 0 : Nat) : Int)
      from this (List.finRange n)
  intro vs
  induction vs with
  | nil =>
      rw [intSum_nil]
      simp only [List.foldl_nil, Nat.cast_zero, Int.neg_zero]
      exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | cons v vs ih =>
      rw [intSum_cons, foldl_nat_add_cons, foldl_nat_add_cons]
      have hterm :
          -((if l.coeffs v < 0 then (l.coeffs v).natAbs else 0 : Nat) : Int) ≤
            (if a v then l.coeffs v else 0) ∧
          (if a v then l.coeffs v else 0) ≤
            ((if 0 < l.coeffs v then (l.coeffs v).natAbs else 0 : Nat) : Int) := by
        cases a v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split <;> split <;> omega
        · simp only [↓reduceIte]
          by_cases hp : 0 < l.coeffs v
          · have hn : ¬ l.coeffs v < 0 := by omega
            simp only [hp, hn, ↓reduceIte]; omega
          · by_cases hn : l.coeffs v < 0
            · simp only [hp, hn, ↓reduceIte]; omega
            · have hz : l.coeffs v = 0 := by omega
              simp only [hp, hn, ↓reduceIte]; omega
      have ⟨ih1, ih2⟩ := ih
      rw [Int.natCast_add, Int.natCast_add]
      omega

/-- Symmetric `L_1` evaluation bound: `-(lineqL1Norm l) ≤ l.lhs a ≤ lineqL1Norm l`. -/
theorem lineq_lhs_abs_le_l1Norm {n : Nat} (l : CPLineq n) (a : Assignment n) :
    -(lineqL1Norm l : Int) ≤ l.lhs a ∧ l.lhs a ≤ (lineqL1Norm l : Int) := by
  have ⟨hlo, hhi⟩ := lineq_lhs_bounds l a
  have hsum := lineqPosSum_add_negSum_eq_l1Norm l
  omega

/-- Enumerate the discrete integer range `[lo, lo + 1, ..., lo + count - 1]`. -/
def intRangeList (lo : Int) : Nat → List Int
  | 0 => []
  | k + 1 => lo :: intRangeList (lo + 1) k

/-- Length of `intRangeList lo k` is `k`. -/
theorem intRangeList_length (lo : Int) (k : Nat) : (intRangeList lo k).length = k := by
  induction k generalizing lo with
  | zero => rfl
  | succ k ih => simp [intRangeList, ih]

/-- Membership characterization of `intRangeList lo k`. -/
theorem mem_intRangeList {lo x : Int} {k : Nat} :
    x ∈ intRangeList lo k ↔ lo ≤ x ∧ x < lo + (k : Int) := by
  induction k generalizing lo with
  | zero =>
      simp only [intRangeList, List.not_mem_nil, false_iff]
      omega
  | succ k ih =>
      simp only [intRangeList, List.mem_cons, ih]
      omega

/-- `intRangeList lo k` is duplicate-free. -/
theorem intRangeList_nodup (lo : Int) (k : Nat) : (intRangeList lo k).Nodup := by
  induction k generalizing lo with
  | zero => exact List.nodup_nil
  | succ k ih =>
      rw [intRangeList, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih (lo + 1)⟩
      have := mem_intRangeList.mp hmem
      omega

/-- The exact discrete integer level hyperplanes `a · x = c` attained by `q` on `{0, 1}^n`:
`c ∈ [-lineqNegSum q, lineqPosSum q]`, of cardinality `lineqL1Norm q + 1`. -/
def slabLevels {n : Nat} (q : CPLineq n) : List Int :=
  intRangeList (-(lineqNegSum q : Int)) (lineqL1Norm q + 1)

/-- The symmetric discrete level hyperplanes `c ∈ [-W * n, W * n]` of cardinality `2 * W * n + 1`. -/
def slabLevelsBounded (n W : Nat) : List Int :=
  intRangeList (-((W * n : Nat) : Int)) (2 * W * n + 1)

/-- **Integer-Slab Decomposition Lemma (`integer_slab_decomposition`):**
Any bounded-coefficient hyperplane query `q : CPLineq n` (`lineqMaxCoeff q ≤ W`) decomposes the
Boolean cube `{0, 1}^n` into `lineqL1Norm q + 1 ≤ 2 * W * n + 1` discrete integer level hyperplanes
`a · x = c` (`c ∈ [-Wn, Wn]`), partitioned disjointly into the upper half-space `c ≥ q.rhs`
(satisfying `q`) and the lower half-space `c ≤ q.rhs - 1` (satisfying `negSlab q`), with no Boolean
assignment lying in the open slab `(q.rhs - 1, q.rhs)`. -/
theorem integer_slab_decomposition {n W : Nat} (q : CPLineq n) (hW : lineqMaxCoeff q ≤ W) :
    (slabLevels q).Nodup ∧
    (slabLevels q).length = lineqL1Norm q + 1 ∧
    (slabLevels q).length ≤ 2 * W * n + 1 ∧
    (slabLevelsBounded n W).Nodup ∧
    (slabLevelsBounded n W).length = 2 * W * n + 1 ∧
    (∀ a : Assignment n,
      q.lhs a ∈ slabLevels q ∧
      q.lhs a ∈ slabLevelsBounded n W ∧
      ((q.rhs ≤ q.lhs a ∧ q.eval a = true ∧ (negSlab q).eval a = false) ∨
       (q.lhs a ≤ q.rhs - 1 ∧ (negSlab q).eval a = true ∧ q.eval a = false))) := by
  have hlen1 : (slabLevels q).length = lineqL1Norm q + 1 := intRangeList_length _ _
  have hl1_le : lineqL1Norm q ≤ W * n := by
    have h1 := lineqL1Norm_le_mul_maxCoeff q
    have h2 := Nat.mul_le_mul_left n hW
    rw [Nat.mul_comm n W] at h2
    exact Nat.le_trans h1 h2
  have hsum := lineqPosSum_add_negSum_eq_l1Norm q
  have h2wn_le : W * n ≤ 2 * W * n := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  refine ⟨intRangeList_nodup _ _, hlen1, by omega, intRangeList_nodup _ _,
    intRangeList_length _ _, fun a => ?_⟩
  have ⟨hlo, hhi⟩ := lineq_lhs_bounds q a
  have hmem1 : q.lhs a ∈ slabLevels q := by
    dsimp only [slabLevels]
    rw [mem_intRangeList]
    have hsumZ : (lineqPosSum q : Int) + (lineqNegSum q : Int) = (lineqL1Norm q : Int) := by
      exact_mod_cast hsum
    push_cast
    omega
  have hmem2 : q.lhs a ∈ slabLevelsBounded n W := by
    dsimp only [slabLevelsBounded]
    rw [mem_intRangeList]
    have hl1Z : (lineqL1Norm q : Int) ≤ ((W * n : Nat) : Int) := by exact_mod_cast hl1_le
    have hsumZ : (lineqPosSum q : Int) + (lineqNegSum q : Int) = (lineqL1Norm q : Int) := by
      exact_mod_cast hsum
    have h2wn : ((2 * W * n + 1 : Nat) : Int) = 2 * ((W * n : Nat) : Int) + 1 := by
      push_cast; ring
    rw [h2wn]
    omega
  refine ⟨hmem1, hmem2, ?_⟩
  by_cases hge : q.rhs ≤ q.lhs a
  · left
    refine ⟨hge, (CPLineq.eval_eq_true_iff q a).mpr hge, ?_⟩
    dsimp only [CPLineq.eval, negSlab]
    rw [show (⟨fun v => -q.coeffs v, 1 - q.rhs⟩ : CPLineq n).lhs a = -q.lhs a from lhs_negSlab q a]
    exact decide_eq_false (by omega)
  · right
    have hle : q.lhs a ≤ q.rhs - 1 := by omega
    refine ⟨hle, ?_, ?_⟩
    · rw [CPLineq.eval_eq_true_iff, lhs_negSlab]
      dsimp only [negSlab]; omega
    · dsimp only [CPLineq.eval]; exact decide_eq_false (by omega)

/-- Maximum coefficient/RHS magnitude appearing on internal query hyperplanes of a
`StabbingPlanesTree` (ignoring Farkas leaf multipliers). -/
def spTreeQueryMaxCoeff {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf _ => 0
  | .branch q l r => max (lineqMaxCoeff q) (max (spTreeQueryMaxCoeff l) (spTreeQueryMaxCoeff r))

/-- Maximum `L_1` coefficient norm `|a|_1` appearing on internal query hyperplanes of a
`StabbingPlanesTree`. -/
def spTreeQueryL1Max {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf _ => 0
  | .branch q l r => max (lineqL1Norm q) (max (spTreeQueryL1Max l) (spTreeQueryL1Max r))

/-- Maximum internal query coefficient magnitude of a `StabbingPlanesProof`. -/
def spQueryMaxCoeff {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  spTreeQueryMaxCoeff π.tree

/-- Maximum internal query `L_1` norm of a `StabbingPlanesProof`. -/
def spQueryL1Max {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  spTreeQueryL1Max π.tree

/-- `spTreeQueryMaxCoeff` is bounded by `maxCoeff`. -/
theorem spTreeQueryMaxCoeff_le_maxCoeff {n : Nat} (t : StabbingPlanesTree n) :
    spTreeQueryMaxCoeff t ≤ t.maxCoeff := by
  induction t with
  | leaf _ => exact Nat.zero_le _
  | branch q l r ihl ihr =>
      dsimp only [spTreeQueryMaxCoeff, StabbingPlanesTree.maxCoeff]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.max_le.mpr ⟨Nat.le_trans ihl (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
          Nat.le_trans ihr (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩

/-- `spTreeQueryL1Max` is bounded by `n * spTreeQueryMaxCoeff`. -/
theorem spTreeQueryL1Max_le_mul_queryMaxCoeff {n : Nat} (t : StabbingPlanesTree n) :
    spTreeQueryL1Max t ≤ n * spTreeQueryMaxCoeff t := by
  induction t with
  | leaf _ => simp [spTreeQueryL1Max, spTreeQueryMaxCoeff]
  | branch q l r ihl ihr =>
      dsimp only [spTreeQueryL1Max, spTreeQueryMaxCoeff]
      refine Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, ?_⟩⟩
      · exact Nat.le_trans (lineqL1Norm_le_mul_maxCoeff q)
          (Nat.mul_le_mul_left n (Nat.le_max_left _ _))
      · exact Nat.le_trans ihl
          (Nat.mul_le_mul_left n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      · exact Nat.le_trans ihr
          (Nat.mul_le_mul_left n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- `spTreeQueryL1Max` is bounded by `unarySize ctx` for every context `ctx`. -/
theorem spTreeQueryL1Max_le_unarySize {n : Nat} (t : StabbingPlanesTree n) :
    ∀ ctx : List (CPLineq n), spTreeQueryL1Max t ≤ t.unarySize ctx := by
  induction t with
  | leaf _ => intro _; exact Nat.zero_le _
  | branch q l r ihl ihr =>
      intro ctx
      dsimp only [spTreeQueryL1Max, StabbingPlanesTree.unarySize]
      have hq := lineqL1Norm_le_unaryWeight q
      have hl := ihl (ctx ++ [q])
      have hr := ihr (ctx ++ [negSlab q])
      exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩

/-- Proof-level bound `spQueryL1Max π ≤ n * spQueryMaxCoeff π`. -/
theorem spQueryL1Max_le_mul_queryMaxCoeff {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) :
    spQueryL1Max π ≤ n * spQueryMaxCoeff π :=
  spTreeQueryL1Max_le_mul_queryMaxCoeff π.tree

/-- Proof-level bound `spQueryL1Max π ≤ spUnarySize π`. -/
theorem spQueryL1Max_le_unarySize {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) :
    spQueryL1Max π ≤ spUnarySize π :=
  spTreeQueryL1Max_le_unarySize π.tree []

/-! ### Part 1B: Binary Tree Centroid Balancing Lemma (`sp_tree_balance`) -/

/-- Structural subtree relation on `StabbingPlanesTree n`. -/
inductive IsSPSubtree {n : Nat} : StabbingPlanesTree n → StabbingPlanesTree n → Prop where
  | refl (t : StabbingPlanesTree n) : IsSPSubtree t t
  | left {q : CPLineq n} {u l r : StabbingPlanesTree n} (h : IsSPSubtree u l) :
      IsSPSubtree u (.branch q l r)
  | right {q : CPLineq n} {u l r : StabbingPlanesTree n} (h : IsSPSubtree u r) :
      IsSPSubtree u (.branch q l r)

/-- Transitivity of `IsSPSubtree`. -/
theorem IsSPSubtree.trans {n : Nat} {u v t : StabbingPlanesTree n}
    (h1 : IsSPSubtree u v) (h2 : IsSPSubtree v t) : IsSPSubtree u t := by
  induction h2 with
  | refl _ => exact h1
  | left _ ih => exact .left (ih h1)
  | right _ ih => exact .right (ih h1)

private theorem sp_tree_balance_aux {n : Nat} (L : Nat) :
    ∀ (t : StabbingPlanesTree n),
      L ≤ 3 * t.leaves →
      2 ≤ L →
      ∃ u : StabbingPlanesTree n,
        IsSPSubtree u t ∧ L ≤ 3 * u.leaves ∧ 3 * u.leaves ≤ 2 * L := by
  intro t hge hL
  induction t with
  | leaf cert =>
      refine ⟨.leaf cert, .refl _, hge, ?_⟩
      dsimp only [StabbingPlanesTree.leaves] at hge ⊢
      omega
  | branch q l r ihl ihr =>
      by_cases hfit : 3 * (StabbingPlanesTree.branch q l r).leaves ≤ 2 * L
      · exact ⟨.branch q l r, .refl _, hge, hfit⟩
      · dsimp only [StabbingPlanesTree.leaves] at hge hfit
        by_cases hl : L ≤ 3 * l.leaves
        · obtain ⟨u, hsub, hlo, hhi⟩ := ihl hl
          exact ⟨u, .left hsub, hlo, hhi⟩
        · have hr : L ≤ 3 * r.leaves := by omega
          obtain ⟨u, hsub, hlo, hhi⟩ := ihr hr
          exact ⟨u, .right hsub, hlo, hhi⟩

/-- **Binary Tree Centroid Balancing Lemma (`sp_tree_balance`):**
Every Stabbing Planes tree `t` with `L = t.leaves ≥ 2` contains a centroid subtree `u` satisfying
`L ≤ 3 * u.leaves` and `3 * u.leaves ≤ 2 * L` (equivalently `u.leaves ∈ [⌈L/3⌉, ⌊2L/3⌋]`), with
both `u` and its complement `L - u.leaves` strictly bounded by `2 * L / 3`, enabling `O(log S)`
balanced tree decomposition. -/
theorem sp_tree_balance {n : Nat} (t : StabbingPlanesTree n) (h2 : 2 ≤ t.leaves) :
    ∃ u : StabbingPlanesTree n,
      IsSPSubtree u t ∧
      t.leaves ≤ 3 * u.leaves ∧
      3 * u.leaves ≤ 2 * t.leaves ∧
      1 ≤ u.leaves ∧
      u.leaves < t.leaves ∧
      3 * (t.leaves - u.leaves) ≤ 2 * t.leaves := by
  obtain ⟨u, hsub, hlo, hhi⟩ :=
    sp_tree_balance_aux t.leaves t (by omega) h2
  have hu1 : 1 ≤ u.leaves := u.nodeCount_eq_two_leaves_sub_one.1
  exact ⟨u, hsub, hlo, hhi, hu1, by omega, by omega⟩

/-- **Logarithmic Centroid-Peeling Depth (`sp_centroid_depth_bound`):**
Repeatedly reducing leaf count by the centroid factor `≤ 2/3` reaches `≤ 1` in at most
`2 * Nat.log 2 S + 2` rounds (since `3 ^ k ≤ 2 ^ (2 * k)` and `(3 / 2) ^ (2 * log₂ S + 2) > S`). -/
theorem sp_centroid_depth_bound (S : Nat) (_hS : 1 ≤ S) :
    S * 2 ^ (2 * Nat.log 2 S + 2) < 3 ^ (2 * Nat.log 2 S + 2) := by
  have hlog : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  have hpow : ∀ k : Nat, 2 ^ k * 2 ^ (2 * k) ≤ 3 ^ (2 * k) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have h2a : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2b : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add, Nat.mul_comm]
        have h3b : 3 ^ (2 * (k + 1)) = 9 * 3 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add, Nat.mul_comm]
        rw [h2a, h2b, h3b]
        calc (2 * 2 ^ k) * (4 * 2 ^ (2 * k))
            = 8 * (2 ^ k * 2 ^ (2 * k)) := by ring
          _ ≤ 8 * 3 ^ (2 * k) := Nat.mul_le_mul_left 8 ih
          _ ≤ 9 * 3 ^ (2 * k) := Nat.mul_le_mul_right _ (by decide)
  have hbase := hpow (Nat.log 2 S + 1)
  rw [show 2 * (Nat.log 2 S + 1) = 2 * Nat.log 2 S + 2 by omega] at hbase
  have hpos2 : 0 < 2 ^ (2 * Nat.log 2 S + 2) := Nat.pow_pos (by decide : 0 < 2)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlog hpos2) hbase

/-! ## Section 2: Branch-and-Cut Proof System (`BranchAndCutProof`) -/

/-- A **Branch-and-Cut** refutation tree (Fleming et al., *CCC 2021*): at each node, the solver
either closes the current polytope with a `FarkasCert` (`.leaf`), appends a Cutting Planes
deduction step `.cut step next` (addition, scaling, axiom, or Chvátal–Gomory division), or branches
on an integer slab query `q` (`a · x ≥ b`) vs `negSlab q` (`a · x ≤ b - 1`). -/
inductive BranchAndCutTree (n : Nat) where
  | leaf (cert : FarkasCert n)
  | cut (step : CPStep n) (next : BranchAndCutTree n)
  | branch (query : CPLineq n) (left right : BranchAndCutTree n)

/-- Structural validity of a `BranchAndCutTree` against `cnf` and accumulated path context `ctx`. -/
def BranchAndCutTree.isValid {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) :
    BranchAndCutTree n → Bool
  | .leaf cert => cert.isValid cnf ctx
  | .cut s next => s.isValid cnf ctx && next.isValid cnf (ctx ++ [s.ineq ctx])
  | .branch q l r => l.isValid cnf (ctx ++ [q]) && r.isValid cnf (ctx ++ [negSlab q])

/-- Total node count (leaves + cuts + branches) of a `BranchAndCutTree`. -/
def BranchAndCutTree.nodeCount {n : Nat} : BranchAndCutTree n → Nat
  | .leaf _ => 1
  | .cut _ next => 1 + next.nodeCount
  | .branch _ l r => 1 + l.nodeCount + r.nodeCount

/-- Number of leaves of a `BranchAndCutTree`. -/
def BranchAndCutTree.leaves {n : Nat} : BranchAndCutTree n → Nat
  | .leaf _ => 1
  | .cut _ next => next.leaves
  | .branch _ l r => l.leaves + r.leaves

/-- Number of Cutting Planes cut steps in a `BranchAndCutTree`. -/
def BranchAndCutTree.cutCount {n : Nat} : BranchAndCutTree n → Nat
  | .leaf _ => 0
  | .cut _ next => 1 + next.cutCount
  | .branch _ l r => l.cutCount + r.cutCount

/-- Maximum branching depth (number of slab queries along any root-to-leaf path). -/
def BranchAndCutTree.branchDepth {n : Nat} : BranchAndCutTree n → Nat
  | .leaf _ => 0
  | .cut _ next => next.branchDepth
  | .branch _ l r => 1 + max l.branchDepth r.branchDepth

/-- Total Farkas certificate terms summed over all leaves of a `BranchAndCutTree`. -/
def BranchAndCutTree.totalFarkasTerms {n : Nat} : BranchAndCutTree n → Nat
  | .leaf cert => cert.terms.length
  | .cut _ next => next.totalFarkasTerms
  | .branch _ l r => l.totalFarkasTerms + r.totalFarkasTerms

/-- Total proof size (nodes + leaf Farkas terms) of a `BranchAndCutTree`. -/
def BranchAndCutTree.proofSize {n : Nat} (t : BranchAndCutTree n) : Nat :=
  t.nodeCount + t.totalFarkasTerms

/-- Maximum coefficient magnitude appearing on branching slab queries of a `BranchAndCutTree`. -/
def BranchAndCutTree.queryMaxCoeff {n : Nat} : BranchAndCutTree n → Nat
  | .leaf _ => 0
  | .cut _ next => next.queryMaxCoeff
  | .branch q l r => max (lineqMaxCoeff q) (max l.queryMaxCoeff r.queryMaxCoeff)

/-- Maximum `L_1` norm `|a|_1` appearing on branching slab queries of a `BranchAndCutTree`. -/
def BranchAndCutTree.queryL1Max {n : Nat} : BranchAndCutTree n → Nat
  | .leaf _ => 0
  | .cut _ next => next.queryL1Max
  | .branch q l r => max (lineqL1Norm q) (max l.queryL1Max r.queryL1Max)

/-- Every `BranchAndCutTree` has at least one leaf (`1 ≤ t.leaves`). -/
theorem BranchAndCutTree.leaves_pos {n : Nat} (t : BranchAndCutTree n) : 1 ≤ t.leaves := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | cut _ _ ih => exact ih
  | branch _ _ _ ihl _ => dsimp only [BranchAndCutTree.leaves]; omega

/-- `BranchAndCutTree.queryL1Max` is bounded by `n * queryMaxCoeff`. -/
theorem BranchAndCutTree.queryL1Max_le_mul_queryMaxCoeff {n : Nat} (t : BranchAndCutTree n) :
    t.queryL1Max ≤ n * t.queryMaxCoeff := by
  induction t with
  | leaf _ => simp [BranchAndCutTree.queryL1Max, BranchAndCutTree.queryMaxCoeff]
  | cut _ _ ih => exact ih
  | branch q l r ihl ihr =>
      dsimp only [BranchAndCutTree.queryL1Max, BranchAndCutTree.queryMaxCoeff]
      refine Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, ?_⟩⟩
      · exact Nat.le_trans (lineqL1Norm_le_mul_maxCoeff q)
          (Nat.mul_le_mul_left n (Nat.le_max_left _ _))
      · exact Nat.le_trans ihl
          (Nat.mul_le_mul_left n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      · exact Nat.le_trans ihr
          (Nat.mul_le_mul_left n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- A complete **Branch-and-Cut** refutation of `cnf : CNF n`. -/
structure BranchAndCutProof {n : Nat} (cnf : CNF n) where
  tree : BranchAndCutTree n
  valid : tree.isValid cnf [] = true

/-- Total proof size of a `BranchAndCutProof`. -/
def bcProofSize {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) : Nat :=
  π.tree.proofSize

/-- Leaf count of a `BranchAndCutProof`. -/
def bcLeaves {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) : Nat :=
  π.tree.leaves

/-- Cut count of a `BranchAndCutProof`. -/
def bcCutCount {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) : Nat :=
  π.tree.cutCount

/-- Branching depth of a `BranchAndCutProof`. -/
def bcBranchDepth {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) : Nat :=
  π.tree.branchDepth

/-- Maximum slab query coefficient magnitude of a `BranchAndCutProof`. -/
def bcQueryMaxCoeff {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) : Nat :=
  π.tree.queryMaxCoeff

/-- Maximum slab query `L_1` norm of a `BranchAndCutProof`. -/
def bcQueryL1Max {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) : Nat :=
  π.tree.queryL1Max

/-- Single `CPStep` soundness against a satisfied `cnf` and context `ctx`. -/
theorem cpStep_sound {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)} {s : CPStep n}
    (hs : s.isValid cnf ctx = true) {a : Assignment n}
    (hcnf : cnf.eval a = true) (hctx : ∀ l ∈ ctx, l.eval a = true) :
    (s.ineq ctx).eval a = true := by
  cases s with
  | axiomNonneg v => exact spBoxNonneg_eval v a
  | axiomUpper v => exact spBoxUpper_eval v a
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      exact clauseToCPLineq_sound c a ((CNF.eval_eq_true_iff cnf a).mp hcnf c hc)
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [CPStep.ineq]
      have hi : (ctx.getD i (.zero n)).eval a = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1, Option.getD_some]
        exact hctx _ (List.getElem_mem hs.1)
      have hj : (ctx.getD j (.zero n)).eval a = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2, Option.getD_some]
        exact hctx _ (List.getElem_mem hs.2)
      exact CPLineq.add_sound hi hj
  | scale k i =>
      simp only [CPStep.isValid, decide_eq_true_eq] at hs
      dsimp only [CPStep.ineq]
      have hi : (ctx.getD i (.zero n)).eval a = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
        exact hctx _ (List.getElem_mem hs)
      exact CPLineq.scale_sound k hi
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      dsimp only [CPStep.ineq]
      have hi : (ctx.getD i (.zero n)).eval a = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1.1, Option.getD_some]
        exact hctx _ (List.getElem_mem hs.1.1)
      exact CPLineq.div_sound hs.1.2 hs.2 hi

/-- Tree-level choice-free soundness of `BranchAndCutTree`. -/
theorem BranchAndCutTree.sound {n : Nat} {cnf : CNF n} :
    ∀ (t : BranchAndCutTree n) (ctx : List (CPLineq n)),
      t.isValid cnf ctx = true →
      ∀ a : Assignment n, cnf.eval a = true → (∀ l ∈ ctx, l.eval a = true) → False
  | .leaf cert, ctx, hv, a, hcnf, hctx => FarkasCert.sound hv hcnf hctx
  | .cut s next, ctx, hv, a, hcnf, hctx => by
      simp only [BranchAndCutTree.isValid, Bool.and_eq_true] at hv
      have hs := cpStep_sound hv.1 hcnf hctx
      refine next.sound (ctx ++ [s.ineq ctx]) hv.2 a hcnf fun x hx => ?_
      rcases List.mem_append.mp hx with h1 | h2
      · exact hctx x h1
      · rw [List.mem_singleton.mp h2]; exact hs
  | .branch q l r, ctx, hv, a, hcnf, hctx => by
      simp only [BranchAndCutTree.isValid, Bool.and_eq_true] at hv
      rcases eval_or_negSlab q a with hq | hnq
      · refine l.sound (ctx ++ [q]) hv.1 a hcnf fun x hx => ?_
        rcases List.mem_append.mp hx with h1 | h2
        · exact hctx x h1
        · rw [List.mem_singleton.mp h2]; exact hq
      · refine r.sound (ctx ++ [negSlab q]) hv.2 a hcnf fun x hx => ?_
        rcases List.mem_append.mp hx with h1 | h2
        · exact hctx x h1
        · rw [List.mem_singleton.mp h2]; exact hnq

/-- **Choice-Free Unconditional Soundness of Branch-and-Cut (`bc_sound`):**
Every `BranchAndCutProof cnf` certifies `cnf.Unsatisfiable` using only `[propext, Quot.sound]`. -/
theorem bc_sound {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true => exact False.elim (π.tree.sound [] π.valid a ha (fun _ h => by cases h))

/-- Branch-and-Cut packaged as a `CNFProofSystem` (measured by `bcProofSize`). -/
def branchAndCutSystem : CNFProofSystem where
  Proof := fun cnf => BranchAndCutProof cnf
  size := fun π => bcProofSize π
  sound := fun π => bc_sound π

/-- Direct cut-free embedding of a `StabbingPlanesTree` into `BranchAndCutTree`. -/
def spTreeToBC {n : Nat} : StabbingPlanesTree n → BranchAndCutTree n
  | .leaf cert => .leaf cert
  | .branch q l r => .branch q (spTreeToBC l) (spTreeToBC r)

/-- Exact validity and metric preservation of `spTreeToBC`. -/
theorem spTreeToBC_spec {n : Nat} {cnf : CNF n} (t : StabbingPlanesTree n) :
    (∀ ctx, (spTreeToBC t).isValid cnf ctx = t.isValid cnf ctx) ∧
    (spTreeToBC t).nodeCount = t.nodeCount ∧
    (spTreeToBC t).leaves = t.leaves ∧
    (spTreeToBC t).cutCount = 0 ∧
    (spTreeToBC t).branchDepth = t.depth ∧
    (spTreeToBC t).totalFarkasTerms = t.totalFarkasTerms ∧
    (spTreeToBC t).queryMaxCoeff = spTreeQueryMaxCoeff t ∧
    (spTreeToBC t).queryL1Max = spTreeQueryL1Max t := by
  induction t with
  | leaf cert =>
      exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | branch q l r ihl ihr =>
      rcases ihl with ⟨vl, nl, ll, cl, dl, tl, ql, l1l⟩
      rcases ihr with ⟨vr, nr, lr, cr, dr, tr, qr, l1r⟩
      refine ⟨fun ctx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [spTreeToBC, BranchAndCutTree.isValid, StabbingPlanesTree.isValid, vl, vr]
      · simp only [spTreeToBC, BranchAndCutTree.nodeCount, StabbingPlanesTree.nodeCount, nl, nr]
      · simp only [spTreeToBC, BranchAndCutTree.leaves, StabbingPlanesTree.leaves, ll, lr]
      · simp only [spTreeToBC, BranchAndCutTree.cutCount, cl, cr]
      · simp only [spTreeToBC, BranchAndCutTree.branchDepth, StabbingPlanesTree.depth, dl, dr]
      · simp only [spTreeToBC, BranchAndCutTree.totalFarkasTerms,
          StabbingPlanesTree.totalFarkasTerms, tl, tr]
      · simp only [spTreeToBC, BranchAndCutTree.queryMaxCoeff,
          spTreeQueryMaxCoeff, ql, qr]
      · simp only [spTreeToBC, BranchAndCutTree.queryL1Max,
          spTreeQueryL1Max, l1l, l1r]

/-- Direct cut-free embedding of a `StabbingPlanesProof` into `BranchAndCutProof`. -/
def spToBranchAndCut {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) :
    BranchAndCutProof cnf where
  tree := spTreeToBC π.tree
  valid := by rw [(spTreeToBC_spec (cnf := cnf) π.tree).1 []]; exact π.valid

/-- Embed a sequence of `CPStep`s (ending in a contradiction at index `targetIdx`) into a
branch-free `BranchAndCutTree`. -/
def cpStepsToBCTree {n : Nat} (targetIdx : Nat) : List (CPStep n) → BranchAndCutTree n
  | [] => .leaf ⟨[(1, .path targetIdx)]⟩
  | s :: ss => .cut s (cpStepsToBCTree targetIdx ss)

private theorem cpStepsToBCTree_valid {n : Nat} {cnf : CNF n} (targetIdx : Nat) :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      cpStepsValid cnf prev ss = true →
      targetIdx < (cpRun prev ss).length →
      ((cpRun prev ss).getD targetIdx (.zero n)).isContradiction = true →
      (cpStepsToBCTree targetIdx ss).isValid cnf prev = true
  | prev, [], _, hlt, hcon => by
      dsimp only [cpStepsToBCTree, BranchAndCutTree.isValid, FarkasCert.isValid,
        FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
        SPBaseSource.isValid, SPBaseSource.ineq]
      rw [cpRun] at hlt hcon
      rw [cplineq_scale_one_eq, cplineq_add_zero_right]
      simp only [decide_eq_true hlt, Bool.and_true, Bool.true_and, hcon]
  | prev, s :: ss, hv, hlt, hcon => by
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      dsimp only [cpStepsToBCTree, BranchAndCutTree.isValid]
      rw [hv.1, Bool.true_and]
      exact cpStepsToBCTree_valid targetIdx (prev ++ [s.ineq prev]) ss hv.2 hlt hcon

private theorem cpStepsToBCTree_metrics {n : Nat} (targetIdx : Nat) (ss : List (CPStep n)) :
    (cpStepsToBCTree targetIdx ss).nodeCount = ss.length + 1 ∧
    (cpStepsToBCTree targetIdx ss).leaves = 1 ∧
    (cpStepsToBCTree targetIdx ss).cutCount = ss.length ∧
    (cpStepsToBCTree targetIdx ss).branchDepth = 0 ∧
    (cpStepsToBCTree targetIdx ss).totalFarkasTerms = 1 := by
  induction ss with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons _ ss ih =>
      rcases ih with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, h2, ?_, h4, h5⟩
      · simp only [cpStepsToBCTree, BranchAndCutTree.nodeCount, List.length_cons, h1]; omega
      · simp only [cpStepsToBCTree, BranchAndCutTree.cutCount, List.length_cons, h3]; omega

/-- Direct branch-free embedding of any `CPProof cnf` into `BranchAndCutProof cnf`. -/
def cpToBranchAndCut {n : Nat} {cnf : CNF n} (π : CPProof cnf) : BranchAndCutProof cnf where
  tree := cpStepsToBCTree (π.steps.length - 1) π.steps
  valid := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlen : (cpRun [] π.steps).length = π.steps.length := by
      rw [cpRun_length, List.length_nil, Nat.zero_add]
    exact cpStepsToBCTree_valid (π.steps.length - 1) [] π.steps π.valid (by omega) π.last_contra

/-- Compile any `BranchAndCutTree` linearly into a `StabbingPlanesTree` by replacing each CP cut
`.cut s next` with a branch on `s.ineq ctx` whose right (`negSlab`) child closes via
`cpStepCloseCert ctx s`. -/
def bcTreeToSP {n : Nat} : List (CPLineq n) → BranchAndCutTree n → StabbingPlanesTree n
  | _, .leaf cert => .leaf cert
  | ctx, .cut s next =>
      let q := s.ineq ctx
      .branch q (bcTreeToSP (ctx ++ [q]) next) (.leaf (cpStepCloseCert ctx s))
  | ctx, .branch q l r =>
      .branch q (bcTreeToSP (ctx ++ [q]) l) (bcTreeToSP (ctx ++ [negSlab q]) r)

/-- Validity and linear size bound for `bcTreeToSP`. -/
theorem bcTreeToSP_spec {n : Nat} {cnf : CNF n} :
    ∀ (t : BranchAndCutTree n) (ctx : List (CPLineq n)),
      t.isValid cnf ctx = true →
      (bcTreeToSP ctx t).isValid cnf ctx = true ∧
      (bcTreeToSP ctx t).nodeCount ≤ 2 * t.nodeCount ∧
      (bcTreeToSP ctx t).totalFarkasTerms ≤ t.totalFarkasTerms + 3 * t.cutCount
  | .leaf cert, ctx, hv =>
      ⟨hv, by dsimp only [bcTreeToSP, StabbingPlanesTree.nodeCount, BranchAndCutTree.nodeCount]; omega,
       by dsimp only [bcTreeToSP, StabbingPlanesTree.totalFarkasTerms,
            BranchAndCutTree.totalFarkasTerms, BranchAndCutTree.cutCount]; omega⟩
  | .cut s next, ctx, hv => by
      simp only [BranchAndCutTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hvn, hnn, hfn⟩ := bcTreeToSP_spec next (ctx ++ [s.ineq ctx]) hv.2
      have hcl := cpStepCloseCert_valid hv.1
      have hct := cpStepCloseCert_terms_le ctx s
      refine ⟨?_, ?_, ?_⟩
      · simp only [bcTreeToSP, StabbingPlanesTree.isValid, hvn, hcl, Bool.and_self]
      · dsimp only [bcTreeToSP, StabbingPlanesTree.nodeCount, BranchAndCutTree.nodeCount]; omega
      · dsimp only [bcTreeToSP, StabbingPlanesTree.totalFarkasTerms,
          BranchAndCutTree.totalFarkasTerms, BranchAndCutTree.cutCount]; omega
  | .branch q l r, ctx, hv => by
      simp only [BranchAndCutTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hvl, hnl, hfl⟩ := bcTreeToSP_spec l (ctx ++ [q]) hv.1
      obtain ⟨hvr, hnr, hfr⟩ := bcTreeToSP_spec r (ctx ++ [negSlab q]) hv.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [bcTreeToSP, StabbingPlanesTree.isValid, hvl, hvr, Bool.and_self]
      · dsimp only [bcTreeToSP, StabbingPlanesTree.nodeCount, BranchAndCutTree.nodeCount]; omega
      · dsimp only [bcTreeToSP, StabbingPlanesTree.totalFarkasTerms,
          BranchAndCutTree.totalFarkasTerms, BranchAndCutTree.cutCount]; omega

/-- Linear-size compilation of `BranchAndCutProof` into `StabbingPlanesProof`. -/
def branchAndCutToSP {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) :
    StabbingPlanesProof cnf where
  tree := bcTreeToSP [] π.tree
  valid := (bcTreeToSP_spec π.tree [] π.valid).1

/-- Size bound: `spProofSize (branchAndCutToSP π) ≤ 5 * bcProofSize π`. -/
theorem branchAndCutToSP_size_le {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) :
    spProofSize (branchAndCutToSP π) ≤ 5 * bcProofSize π := by
  have ⟨_, hn, hf⟩ := bcTreeToSP_spec π.tree [] π.valid
  have hcut_le : π.tree.cutCount ≤ π.tree.nodeCount := by
    suffices ∀ t : BranchAndCutTree n, t.cutCount ≤ t.nodeCount from this π.tree
    intro t
    induction t with
    | leaf _ => exact Nat.zero_le _
    | cut _ _ ih => dsimp only [BranchAndCutTree.cutCount, BranchAndCutTree.nodeCount]; omega
    | branch _ _ _ ihl ihr =>
        dsimp only [BranchAndCutTree.cutCount, BranchAndCutTree.nodeCount]; omega
  dsimp only [spProofSize, StabbingPlanesTree.proofSize, branchAndCutToSP,
    bcProofSize, BranchAndCutTree.proofSize]
  omega

/-- Exact polynomial equivalence `BranchAndCut ≡_p SP` and `DAG-CP ≤_p BranchAndCut`. -/
theorem branchAndCut_equiv_sp_and_sim_cp :
    PSimulates branchAndCutSystem spSystem ∧
    PSimulates spSystem branchAndCutSystem ∧
    PSimulates branchAndCutSystem cuttingPlanesSystem := by
  refine ⟨⟨1, 1, fun {n cnf} π => ⟨spToBranchAndCut π, ?_⟩⟩,
    ⟨5, 1, fun {n cnf} π => ⟨branchAndCutToSP π, ?_⟩⟩,
    ⟨2, 1, fun {n cnf} π => ⟨cpToBranchAndCut π, ?_⟩⟩⟩
  · have ⟨_, hnc, _, _, _, htf, _, _⟩ := spTreeToBC_spec (cnf := cnf) π.tree
    show bcProofSize (spToBranchAndCut π) ≤ 1 * (spProofSize π + cnfSize cnf + n + 2) ^ 1
    dsimp only [bcProofSize, BranchAndCutTree.proofSize, spToBranchAndCut, spProofSize,
      StabbingPlanesTree.proofSize]
    rw [hnc, htf, Nat.pow_one, Nat.one_mul]; omega
  · have hle := branchAndCutToSP_size_le π
    show spProofSize (branchAndCutToSP π) ≤ 5 * (bcProofSize π + cnfSize cnf + n + 2) ^ 1
    rw [Nat.pow_one]; omega
  · have ⟨hnc, _, _, _, htf⟩ := cpStepsToBCTree_metrics (π.steps.length - 1) π.steps
    show bcProofSize (cpToBranchAndCut π) ≤ 2 * (π.size + cnfSize cnf + n + 2) ^ 1
    dsimp only [bcProofSize, BranchAndCutTree.proofSize, cpToBranchAndCut, CPProof.size]
    rw [hnc, htf, Nat.pow_one]; omega

/-! ## Section 3: Choice-Free Cutting Planes Conditional Implication & Deduction -/

/-- Complementary equality-partner inequality `negEq q` (`-a · x ≥ -b`) of `q` (`a · x ≥ b`),
satisfying `q.add (negEq q) = CPLineq.zero n`. -/
def negEq {n : Nat} (q : CPLineq n) : CPLineq n :=
  ⟨fun v => -q.coeffs v, -q.rhs⟩

/-- Adding `q` and `negEq q` yields `0 ≥ 0`. -/
theorem add_negEq_eq_zero {n : Nat} (q : CPLineq n) : q.add (negEq q) = .zero n := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.add, negEq, CPLineq.zero]; omega
  · dsimp only [CPLineq.add, negEq, CPLineq.zero]; omega

/-- Canonical contradiction inequality `0 ≥ 1` over `n` variables. -/
def cpContraIneq (n : Nat) : CPLineq n :=
  ⟨fun _ => 0, 1⟩

/-- `cpContraIneq n` is a syntactic contradiction. -/
theorem cpContraIneq_isContradiction (n : Nat) : (cpContraIneq n).isContradiction = true := by
  dsimp only [CPLineq.isContradiction, cpContraIneq]
  simp

/-- Adding `cpContraIneq n` (`0 ≥ 1`) to `negEq q` (`-a · x ≥ -b`) produces `negSlab q`
(`-a · x ≥ 1 - b`). -/
theorem contra_add_negEq_eq_negSlab {n : Nat} (q : CPLineq n) :
    (cpContraIneq n).add (negEq q) = negSlab q := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.add, cpContraIneq, negEq, negSlab]; omega
  · dsimp only [CPLineq.add, cpContraIneq, negEq, negSlab]; omega

/-- Dividing `(0 ≥ 1) + k · (negEq q)` by `k > 0` yields `negSlab q` (`-a · x ≥ 1 - b`) exactly. -/
theorem contra_add_scale_negEq_div {n : Nat} (q : CPLineq n) {k : Nat} (hk : 0 < k) :
    ((cpContraIneq n).add ((negEq q).scale k)).div k = negSlab q := by
  have hkne : (k : Int) ≠ 0 := by omega
  apply cplineq_ext
  · intro v
    dsimp only [CPLineq.div, CPLineq.add, CPLineq.scale, cpContraIneq, negEq, negSlab]
    rw [Int.zero_add, Int.mul_ediv_cancel_left _ hkne]
  · dsimp only [CPLineq.div, CPLineq.add, CPLineq.scale, cpContraIneq, negEq, negSlab]
    rw [Int.add_comm 1 ((k : Int) * (-q.rhs)), ceilDiv_mul_add_left (-q.rhs) 1 hk]
    have hc1 : ceilDiv 1 k = 1 := by
      symm
      rw [eq_ceilDiv_iff hk]
      have hk1 : (1 : Int) ≤ (k : Int) := Int.ofNat_le.mpr hk
      omega
    rw [hc1]; omega

/-- Every coefficient of `(0 ≥ 1) + k · (negEq q)` is divisible by `k`. -/
theorem contra_add_scale_negEq_divisible {n : Nat} (q : CPLineq n) (k : Nat) (v : Fin n) :
    ((cpContraIneq n).add ((negEq q).scale k)).coeffs v % (k : Int) = 0 := by
  dsimp only [CPLineq.add, CPLineq.scale, cpContraIneq, negEq]
  rw [Int.zero_add, Int.mul_emod_right]

/-- A self-contained, choice-free Cutting Planes derivation of `target` appended to context `prev`,
recording the output index `targetIdx < (cpRun prev steps).length`. -/
structure CPDeriv {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) (target : CPLineq n) where
  steps : List (CPStep n)
  valid : cpStepsValid cnf prev steps = true
  targetIdx : Nat
  target_lt : targetIdx < (cpRun prev steps).length
  target_eq : (cpRun prev steps).getD targetIdx (.zero n) = target

/-- Reuse an already-derived line at index `idx < prev.length` in `0` steps. -/
def CPDeriv.ofIndex {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)}
    (idx : Nat) (hlt : idx < prev.length) :
    CPDeriv cnf prev (prev.getD idx (.zero n)) where
  steps := []
  valid := rfl
  targetIdx := idx
  target_lt := hlt
  target_eq := rfl

/-- Rewrite the derived inequality of a `CPDeriv` along propositional equality. -/
def CPDeriv.cast {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)} {l₁ l₂ : CPLineq n}
    (d : CPDeriv cnf prev l₁) (heq : l₁ = l₂) : CPDeriv cnf prev l₂ where
  steps := d.steps
  valid := d.valid
  targetIdx := d.targetIdx
  target_lt := d.target_lt
  target_eq := heq ▸ d.target_eq

/-- Append a single valid `CPStep` to `prev`. -/
def CPDeriv.pushStep {n : Nat} {cnf : CNF n} (prev : List (CPLineq n)) (s : CPStep n)
    (hv : s.isValid cnf prev = true) : CPDeriv cnf prev (s.ineq prev) where
  steps := [s]
  valid := by simp only [cpStepsValid, hv, Bool.and_true]
  targetIdx := prev.length
  target_lt := by rw [cpRun_length, List.length_singleton]; omega
  target_eq := by
    simp only [cpRun, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some]

/-- Sequential composition of two `CPDeriv`s. -/
def CPDeriv.bind {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)} {l₁ l₂ : CPLineq n}
    (d₁ : CPDeriv cnf prev l₁) (d₂ : CPDeriv cnf (cpRun prev d₁.steps) l₂) :
    CPDeriv cnf prev l₂ where
  steps := d₁.steps ++ d₂.steps
  valid := by rw [cpStepsValid_append, d₁.valid, d₂.valid]; rfl
  targetIdx := d₂.targetIdx
  target_lt := by rw [cpRun_append]; exact d₂.target_lt
  target_eq := by rw [cpRun_append]; exact d₂.target_eq

/-- Convert a `CPDeriv` of `cpContraIneq n` from empty context `[]` into a `CPProof cnf`. -/
def CPDeriv.toCPProof {n : Nat} {cnf : CNF n} (d : CPDeriv cnf [] (cpContraIneq n)) :
    CPProof cnf where
  steps := d.steps ++ [.scale 1 d.targetIdx]
  valid := by
    rw [cpStepsValid_append, d.valid, Bool.true_and]
    simp only [cpStepsValid, CPStep.isValid, decide_eq_true d.target_lt, Bool.and_true]
  nonempty := by
    intro h
    have := congrArg List.length h
    rw [List.length_append, List.length_singleton, List.length_nil] at this
    omega
  last_contra := by
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, cpRun_append]
    have hlen : (cpRun [] d.steps).length = d.steps.length := by
      rw [cpRun_length, List.length_nil, Nat.zero_add]
    rw [← hlen]
    simp only [cpRun, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some, CPStep.ineq]
    rw [← List.getD_eq_getElem?_getD, d.target_eq, cplineq_scale_one_eq]
    exact cpContraIneq_isContradiction n

/-- Length of `d.toCPProof` is `d.steps.length + 1`. -/
theorem CPDeriv.toCPProof_size {n : Nat} {cnf : CNF n} (d : CPDeriv cnf [] (cpContraIneq n)) :
    d.toCPProof.size = d.steps.length + 1 := by
  dsimp only [CPDeriv.toCPProof, CPProof.size]
  rw [List.length_append, List.length_singleton]

/-- Derive `0 ≥ 0` in `2` steps whenever `0 < n`. -/
def cpDerivZero {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n)) :
    CPDeriv cnf prev (.zero n) :=
  let v0 : Fin n := ⟨0, hn⟩
  let d1 := CPDeriv.pushStep (cnf := cnf) prev (.axiomNonneg v0) rfl
  let d2 := CPDeriv.pushStep (cnf := cnf) (cpRun prev d1.steps) (.scale 0 d1.targetIdx)
    (by simp only [CPStep.isValid, decide_eq_true d1.target_lt])
  (d1.bind d2).cast (by
    dsimp only [CPStep.ineq]
    apply cplineq_ext
    · intro v; simp [CPLineq.scale, CPLineq.zero]
    · simp [CPLineq.scale, CPLineq.zero])

/-- `cpDerivZero` uses exactly `2` steps. -/
theorem cpDerivZero_len {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n)) :
    (cpDerivZero hn cnf prev).steps.length = 2 := rfl

/-- Derive `0 ≥ -1` in `3` steps whenever `0 < n`. -/
def cpDerivNegOne {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n)) :
    CPDeriv cnf prev ⟨fun _ => 0, -1⟩ :=
  let v0 : Fin n := ⟨0, hn⟩
  let d1 := CPDeriv.pushStep (cnf := cnf) prev (.axiomNonneg v0) rfl
  let d2 := CPDeriv.pushStep (cnf := cnf) (cpRun prev d1.steps) (.axiomUpper v0) rfl
  let d12 := d1.bind d2
  let i1 := d1.targetIdx
  let i2 := d2.targetIdx
  have hi1 : i1 < (cpRun prev d12.steps).length := by
    dsimp only [d12, CPDeriv.bind, i1]
    rw [cpRun_append, cpRun_length]; exact Nat.lt_of_lt_of_le d1.target_lt (Nat.le_add_right _ _)
  have hi2 : i2 < (cpRun prev d12.steps).length := d12.target_lt
  let d3 := CPDeriv.pushStep (cnf := cnf) (cpRun prev d12.steps) (.add i1 i2)
    (by simp only [CPStep.isValid, decide_eq_true hi1, decide_eq_true hi2, Bool.and_self])
  (d12.bind d3).cast (by
    dsimp only [CPStep.ineq, d12, i1, i2, CPDeriv.bind]
    rw [cpRun_append, cpRun_prefix_getD _ _ d1.target_lt, d1.target_eq, d2.target_eq]
    apply cplineq_ext
    · intro v; dsimp only [CPLineq.add, CPStep.ineq]; split <;> omega
    · dsimp only [CPLineq.add, CPStep.ineq]; omega)

/-- `cpDerivNegOne` uses exactly `3` steps. -/
theorem cpDerivNegOne_len {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n)) :
    (cpDerivNegOne hn cnf prev).steps.length = 3 := rfl

/-- Weaken the RHS of `prev.getD idx (.zero n)` from `l.rhs` down to any `r' ≤ l.rhs` in `≤ 5`
steps (choice-free, requiring `0 < n`). -/
def cpDerivWeakenRhs {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n))
    (idx : Nat) (hlt : idx < prev.length) (r' : Int)
    (hr : r' ≤ (prev.getD idx (.zero n)).rhs) :
    CPDeriv cnf prev ⟨(prev.getD idx (.zero n)).coeffs, r'⟩ :=
  let l := prev.getD idx (.zero n)
  let δ : Nat := (l.rhs - r').toNat
  let d0 := cpDerivNegOne hn cnf prev
  let prev1 := cpRun prev d0.steps
  have hd0_lt : d0.targetIdx < prev1.length := d0.target_lt
  let d1 := CPDeriv.pushStep (cnf := cnf) prev1 (.scale δ d0.targetIdx)
    (by simp only [CPStep.isValid, decide_eq_true hd0_lt])
  let d01 := d0.bind d1
  let prev2 := cpRun prev d01.steps
  have hidx2 : idx < prev2.length := by
    dsimp only [prev2]; rw [cpRun_length]; omega
  have hd01_lt : d01.targetIdx < prev2.length := d01.target_lt
  let d2 := CPDeriv.pushStep (cnf := cnf) prev2 (.add idx d01.targetIdx)
    (by simp only [CPStep.isValid, decide_eq_true hidx2, decide_eq_true hd01_lt,
      Bool.and_self])
  (d01.bind d2).cast (by
    dsimp only [CPStep.ineq, prev2, d01, CPDeriv.bind]
    rw [cpRun_prefix_getD prev _ hlt, cpRun_append, d1.target_eq]
    dsimp only [d1, CPDeriv.pushStep, CPStep.ineq, prev1]
    rw [d0.target_eq]
    apply cplineq_ext
    · intro v; dsimp only [CPLineq.add, CPLineq.scale]; omega
    · dsimp only [CPLineq.add, CPLineq.scale, δ, l]
      have hδ : (((prev.getD idx (.zero n)).rhs - r').toNat : Int) =
          (prev.getD idx (.zero n)).rhs - r' := by omega
      have hmul : (((prev.getD idx (.zero n)).rhs - r').toNat : Int) * (-1) =
          -((prev.getD idx (.zero n)).rhs - r') := by rw [hδ]; omega
      rw [hmul]; omega)

/-- `cpDerivWeakenRhs` uses at most `5` steps. -/
theorem cpDerivWeakenRhs_len {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n))
    (idx : Nat) (hlt : idx < prev.length) (r' : Int)
    (hr : r' ≤ (prev.getD idx (.zero n)).rhs) :
    (cpDerivWeakenRhs hn cnf prev idx hlt r' hr).steps.length ≤ 5 := by
  dsimp only [cpDerivWeakenRhs, CPDeriv.cast, CPDeriv.bind, CPDeriv.pushStep]
  rw [List.length_append, List.length_append, cpDerivNegOne_len, List.length_singleton,
    List.length_singleton]

/-- Normalize any syntactic contradiction `l` (`0 ≥ rhs`, `rhs ≥ 1`) at `idx < prev.length` to the
canonical contradiction `cpContraIneq n` (`0 ≥ 1`) in `1` division step. -/
def cpDerivNormalizeContra {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (idx : Nat) (hlt : idx < prev.length)
    (hcon : (prev.getD idx (.zero n)).isContradiction = true) :
    CPDeriv cnf prev (cpContraIneq n) :=
  let l := prev.getD idx (.zero n)
  let r : Nat := l.rhs.toNat
  have hpars : (∀ v ∈ List.finRange n, l.coeffs v = 0) ∧ 1 ≤ l.rhs := by
    dsimp only [CPLineq.isContradiction] at hcon
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcon
    exact hcon
  have hr_pos : 0 < r := by dsimp only [r]; omega
  have hr_eq : (r : Int) = l.rhs := by dsimp only [r]; omega
  let d := CPDeriv.pushStep (cnf := cnf) prev (.div r idx) (by
    simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true hlt, decide_eq_true hr_pos,
      List.all_eq_true, beq_iff_eq, true_and]
    intro v hv
    rw [hpars.1 v hv, Int.zero_emod])
  d.cast (by
    dsimp only [CPStep.ineq]
    apply cplineq_ext
    · intro v
      dsimp only [CPLineq.div, cpContraIneq]
      rw [hpars.1 v (List.mem_finRange v), Int.zero_ediv]
    · dsimp only [CPLineq.div, cpContraIneq]
      rw [← hr_eq]
      have h1 : ceilDiv ((r : Int) * 1) r = 1 := ceilDiv_mul_left 1 hr_pos
      rwa [Int.mul_one] at h1)

/-- `cpDerivNormalizeContra` uses exactly `1` step. -/
theorem cpDerivNormalizeContra_len {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (idx : Nat) (hlt : idx < prev.length)
    (hcon : (prev.getD idx (.zero n)).isContradiction = true) :
    (cpDerivNormalizeContra cnf prev idx hlt hcon).steps.length = 1 := rfl

private def boxTermIneq {n : Nat} (v : Fin n) (c : Int) : CPLineq n :=
  if 0 ≤ c then (spBoxNonneg v).scale c.natAbs else (spBoxUpper v).scale c.natAbs

private theorem boxTermIneq_spec {n : Nat} (v : Fin n) (c : Int) :
    (∀ w : Fin n, (boxTermIneq v c).coeffs w = if w == v then c else 0) ∧
    (boxTermIneq v c).rhs = -(if c < 0 then (c.natAbs : Int) else 0) := by
  dsimp only [boxTermIneq, spBoxNonneg, spBoxUpper]
  split
  · refine ⟨fun w => ?_, ?_⟩
    · dsimp only [CPLineq.scale]; split <;> omega
    · dsimp only [CPLineq.scale]; split <;> omega
  · refine ⟨fun w => ?_, ?_⟩
    · dsimp only [CPLineq.scale]; split <;> omega
    · dsimp only [CPLineq.scale]; split <;> omega

private def cpDerivBoxTerm {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (v : Fin n) (c : Int) : CPDeriv cnf prev (boxTermIneq v c) :=
  let stepAx : CPStep n := if 0 ≤ c then .axiomNonneg v else .axiomUpper v
  let d1 := CPDeriv.pushStep (cnf := cnf) prev stepAx (by dsimp only [stepAx]; split <;> rfl)
  let d2 := CPDeriv.pushStep (cnf := cnf) (cpRun prev d1.steps) (.scale c.natAbs d1.targetIdx)
    (by simp only [CPStep.isValid, decide_eq_true d1.target_lt])
  (d1.bind d2).cast (by
    dsimp only [CPStep.ineq, boxTermIneq]
    rw [d1.target_eq]
    dsimp only [stepAx]
    split <;> rfl)

private def boxListIneq {n : Nat} (a : Fin n → Int) : List (Fin n) → CPLineq n
  | [] => .zero n
  | v :: vs => (boxListIneq a vs).add (boxTermIneq v (a v))

private theorem boxListIneq_spec {n : Nat} (a : Fin n → Int) :
    ∀ (vs : List (Fin n)), vs.Nodup →
      (∀ w : Fin n, (boxListIneq a vs).coeffs w = if w ∈ vs then a w else 0) ∧
      (boxListIneq a vs).rhs =
        -((vs.foldl (fun acc v => acc + if a v < 0 then (a v).natAbs else 0) 0 : Nat) : Int)
  | [], _ => ⟨fun _ => rfl, rfl⟩
  | v :: vs, hnd => by
      obtain ⟨hv_not, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨hc, hr⟩ := boxListIneq_spec a vs hnd'
      obtain ⟨htc, htr⟩ := boxTermIneq_spec v (a v)
      refine ⟨fun w => ?_, ?_⟩
      · dsimp only [boxListIneq, CPLineq.add]
        rw [hc w, htc w]
        by_cases hwv : w = v
        · subst hwv
          simp only [List.mem_cons_self, hv_not, ↓reduceIte, beq_self_eq_true, Int.zero_add]
        · have hbf : (w == v) = false := decide_eq_false hwv
          simp only [List.mem_cons, hwv, false_or, hbf, ↓reduceIte, Bool.false_eq_true,
            Int.add_zero]
      · dsimp only [boxListIneq, CPLineq.add]
        rw [hr, htr, foldl_nat_add_cons]
        push_cast
        split <;> omega

private def cpDerivBoxList {n : Nat} (hn : 0 < n) (cnf : CNF n) (a : Fin n → Int) :
    ∀ (vs : List (Fin n)) (prev : List (CPLineq n)),
      CPDeriv cnf prev (boxListIneq a vs)
  | [], prev => cpDerivZero hn cnf prev
  | v :: vs, prev =>
      let d1 := cpDerivBoxList hn cnf a vs prev
      let prev1 := cpRun prev d1.steps
      let d2 := cpDerivBoxTerm cnf prev1 v (a v)
      let d12 := d1.bind d2
      let prev2 := cpRun prev d12.steps
      have hi1 : d1.targetIdx < prev2.length := by
        dsimp only [prev2, d12, CPDeriv.bind]
        rw [cpRun_append, cpRun_length]
        exact Nat.lt_of_lt_of_le d1.target_lt (Nat.le_add_right _ _)
      have hi2 : d12.targetIdx < prev2.length := d12.target_lt
      let d3 := CPDeriv.pushStep (cnf := cnf) prev2 (.add d1.targetIdx d12.targetIdx)
        (by simp only [CPStep.isValid, decide_eq_true hi1, decide_eq_true hi2,
          Bool.and_self])
      (d12.bind d3).cast (by
        dsimp only [CPStep.ineq, prev2, d12, CPDeriv.bind, boxListIneq]
        rw [cpRun_append, cpRun_prefix_getD _ _ d1.target_lt, d1.target_eq, d2.target_eq])

private theorem cpDerivBoxList_len {n : Nat} (hn : 0 < n) (cnf : CNF n) (a : Fin n → Int) :
    ∀ (vs : List (Fin n)) (prev : List (CPLineq n)),
      (cpDerivBoxList hn cnf a vs prev).steps.length = 3 * vs.length + 2
  | [], prev => cpDerivZero_len hn cnf prev
  | v :: vs, prev => by
      dsimp only [cpDerivBoxList, CPDeriv.cast, CPDeriv.bind, CPDeriv.pushStep, cpDerivBoxTerm]
      rw [List.length_append, List.length_append, List.length_append,
        cpDerivBoxList_len hn cnf a vs prev, List.length_singleton, List.length_singleton,
        List.length_singleton, List.length_cons]
      omega

/-- Derive the exact box lower bound `a · x ≥ -(lineqNegSum ⟨a, 0⟩)` in `3 * n + 2` `CP` steps
(choice-free, requiring `0 < n`). -/
def cpDerivBoxLower {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n))
    (a : Fin n → Int) :
    CPDeriv cnf prev ⟨a, -(lineqNegSum ⟨a, 0⟩ : Int)⟩ :=
  (cpDerivBoxList hn cnf a (List.finRange n) prev).cast (by
    obtain ⟨hc, hr⟩ := boxListIneq_spec a (List.finRange n) (List.nodup_finRange n)
    apply cplineq_ext
    · intro v; rw [hc v]; simp [List.mem_finRange]
    · exact hr)

/-- `cpDerivBoxLower` uses exactly `3 * n + 2` steps. -/
theorem cpDerivBoxLower_len {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n))
    (a : Fin n → Int) :
    (cpDerivBoxLower hn cnf prev a).steps.length = 3 * n + 2 := by
  dsimp only [cpDerivBoxLower, CPDeriv.cast]
  rw [cpDerivBoxList_len, List.length_finRange]

/-- Derive the exact box upper bound `-a · x ≥ -(lineqPosSum ⟨a, 0⟩)` in `3 * n + 2` `CP` steps
(choice-free, requiring `0 < n`). -/
def cpDerivBoxUpper {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n))
    (a : Fin n → Int) :
    CPDeriv cnf prev ⟨fun v => -a v, -(lineqPosSum ⟨a, 0⟩ : Int)⟩ :=
  (cpDerivBoxLower hn cnf prev (fun v => -a v)).cast (by
    apply cplineq_ext
    · intro _; rfl
    · have h : lineqNegSum ⟨fun v => -a v, 0⟩ = lineqPosSum ⟨a, 0⟩ := by
        dsimp only [lineqNegSum, lineqPosSum]
        refine foldl_nat_add_congr (List.finRange n) fun v _ => ?_
        by_cases hp : 0 < a v
        · have hn' : -a v < 0 := by omega
          simp [hp, hn', Int.natAbs_neg]
        · have hn' : ¬ -a v < 0 := by omega
          simp [hp, hn']
      rw [h])

/-- `cpDerivBoxUpper` uses exactly `3 * n + 2` steps. -/
theorem cpDerivBoxUpper_len {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n))
    (a : Fin n → Int) :
    (cpDerivBoxUpper hn cnf prev a).steps.length = 3 * n + 2 :=
  cpDerivBoxLower_len hn cnf prev (fun v => -a v)

/-- Mapping invariant tying a Stabbing Planes path context `ctx` into a Cutting Planes trace `prev`
via an index list `ctxMap`. -/
def CtxMapped {n : Nat} (prev : List (CPLineq n)) (ctx : List (CPLineq n))
    (ctxMap : List Nat) : Prop :=
  ctxMap.length = ctx.length ∧
  ∀ i : Nat, i < ctx.length →
    ctxMap.getD i 0 < prev.length ∧
    prev.getD (ctxMap.getD i 0) (.zero n) = ctx.getD i (.zero n)

/-- `CtxMapped` is preserved when appending steps to `prev` via `cpRun`. -/
theorem CtxMapped.mono_cpRun {n : Nat} {prev : List (CPLineq n)} {ctx : List (CPLineq n)}
    {ctxMap : List Nat} (h : CtxMapped prev ctx ctxMap) (ss : List (CPStep n)) :
    CtxMapped (cpRun prev ss) ctx ctxMap := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨hlt, heq⟩ := h.2 i hi
  refine ⟨by rw [cpRun_length]; omega, ?_⟩
  rw [cpRun_prefix_getD prev ss hlt, heq]

/-- `CtxMapped` extends when appending a new inequality `q` located at `idxQ < prev.length`. -/
theorem CtxMapped.snoc {n : Nat} {prev : List (CPLineq n)} {ctx : List (CPLineq n)}
    {ctxMap : List Nat} (h : CtxMapped prev ctx ctxMap)
    (q : CPLineq n) (idxQ : Nat) (hlt : idxQ < prev.length)
    (heq : prev.getD idxQ (.zero n) = q) :
    CtxMapped prev (ctx ++ [q]) (ctxMap ++ [idxQ]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  by_cases hilt : i < ctx.length
  · have hm : (ctxMap ++ [idxQ]).getD i 0 = ctxMap.getD i 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (h.1.symm ▸ hilt)]
    have hc : (ctx ++ [q]).getD i (.zero n) = ctx.getD i (.zero n) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
    rw [hm, hc]
    exact h.2 i hilt
  · have hieq : i = ctx.length := by omega
    subst hieq
    have hm : (ctxMap ++ [idxQ]).getD ctx.length 0 = idxQ := by
      simp only [List.getD_eq_getElem?_getD, ← h.1,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
    have hc : (ctx ++ [q]).getD ctx.length (.zero n) = q := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
    rw [hm, hc]
    exact ⟨hlt, heq⟩

private def cpDerivSPBaseSource {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (ctx : List (CPLineq n)) (ctxMap : List Nat) (hmap : CtxMapped prev ctx ctxMap)
    (src : SPBaseSource n) (hv : src.isValid cnf ctx = true) :
    CPDeriv cnf prev (src.ineq ctx) :=
  match src with
  | .boxNonneg v => CPDeriv.pushStep prev (.axiomNonneg v) rfl
  | .boxUpper v => CPDeriv.pushStep prev (.axiomUpper v) rfl
  | .clause c => CPDeriv.pushStep prev (.axiomClause c) hv
  | .path idx =>
      have hlt : idx < ctx.length := of_decide_eq_true hv
      let p := hmap.2 idx hlt
      (CPDeriv.ofIndex (ctxMap.getD idx 0) p.1).cast p.2

private theorem cpDerivSPBaseSource_len {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (ctx : List (CPLineq n)) (ctxMap : List Nat) (hmap : CtxMapped prev ctx ctxMap)
    (src : SPBaseSource n) (hv : src.isValid cnf ctx = true) :
    (cpDerivSPBaseSource cnf prev ctx ctxMap hmap src hv).steps.length ≤ 1 := by
  cases src <;> simp [cpDerivSPBaseSource, CPDeriv.pushStep, CPDeriv.ofIndex, CPDeriv.cast]

private def cpDerivFarkasTerms {n : Nat} (hn : 0 < n) (cnf : CNF n) (ctx : List (CPLineq n))
    (ctxMap : List Nat) :
    ∀ (terms : List (Nat × SPBaseSource n)) (prev : List (CPLineq n)),
      CtxMapped prev ctx ctxMap →
      terms.all (fun p => p.2.isValid cnf ctx) = true →
      { d : CPDeriv cnf prev (FarkasCert.combine ctx ⟨terms⟩) //
        d.steps.length ≤ 3 * terms.length + 2 }
  | [], prev, _, _ => ⟨cpDerivZero hn cnf prev, by rw [cpDerivZero_len]; simp⟩
  | (w, src) :: rest, prev, hmap, hvalid => by
      have hv : src.isValid cnf ctx = true ∧ rest.all (fun p => p.2.isValid cnf ctx) = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using hvalid
      let d1 := cpDerivSPBaseSource cnf prev ctx ctxMap hmap src hv.1
      have hs1 : d1.steps.length ≤ 1 := cpDerivSPBaseSource_len cnf prev ctx ctxMap hmap src hv.1
      let prev1 := cpRun prev d1.steps
      have hd1_lt : d1.targetIdx < prev1.length := d1.target_lt
      let d2 := CPDeriv.pushStep (cnf := cnf) prev1 (.scale w d1.targetIdx)
        (by simp only [CPStep.isValid, decide_eq_true hd1_lt])
      let d12 := d1.bind d2
      let prev2 := cpRun prev d12.steps
      have hmap2 : CtxMapped prev2 ctx ctxMap := hmap.mono_cpRun d12.steps
      obtain ⟨d3, hs3⟩ := cpDerivFarkasTerms hn cnf ctx ctxMap rest prev2 hmap2 hv.2
      let d123 := d12.bind d3
      let prev3 := cpRun prev d123.steps
      have hi12 : d12.targetIdx < prev3.length := by
        dsimp only [prev3, d123, CPDeriv.bind]
        rw [cpRun_append, cpRun_length]
        exact Nat.lt_of_lt_of_le d12.target_lt (Nat.le_add_right _ _)
      have hi123 : d123.targetIdx < prev3.length := d123.target_lt
      let d4 := CPDeriv.pushStep (cnf := cnf) prev3 (.add d12.targetIdx d123.targetIdx)
        (by simp only [CPStep.isValid, decide_eq_true hi12, decide_eq_true hi123,
          Bool.and_self])
      refine ⟨(d123.bind d4).cast ?_, ?_⟩
      · dsimp only [d4, CPDeriv.pushStep, CPStep.ineq, prev3, d123, CPDeriv.bind,
          FarkasCert.combine, List.foldr_cons]
        rw [cpRun_append, cpRun_prefix_getD _ _ d12.target_lt, d3.target_eq]
        dsimp only [d12, CPDeriv.bind]
        rw [cpRun_append, d2.target_eq]
        dsimp only [d2, CPDeriv.pushStep, CPStep.ineq, prev1]
        rw [d1.target_eq]
        rfl
      · dsimp only [CPDeriv.cast, d123, d12, d2, d4, CPDeriv.bind, CPDeriv.pushStep,
          List.length_cons]
        simp only [List.length_append, List.length_singleton]
        omega

/-- Compile any valid `FarkasCert` against `(cnf, ctx)` into a `CPDeriv` of the canonical
contradiction `cpContraIneq n` (`0 ≥ 1`) in `≤ 3 * cert.terms.length + 3` steps. -/
def cpDerivFarkasCert {n : Nat} (hn : 0 < n) (cnf : CNF n) (prev : List (CPLineq n))
    (ctx : List (CPLineq n)) (ctxMap : List Nat) (hmap : CtxMapped prev ctx ctxMap)
    (cert : FarkasCert n) (hv : cert.isValid cnf ctx = true) :
    { d : CPDeriv cnf prev (cpContraIneq n) // d.steps.length ≤ 3 * cert.terms.length + 3 } :=
  have hv' : cert.terms.all (fun p => p.2.isValid cnf ctx) = true ∧
      (cert.combine ctx).isContradiction = true := by
    dsimp only [FarkasCert.isValid] at hv
    exact Bool.and_eq_true_iff.mp hv
  let ⟨d1, hs1⟩ := cpDerivFarkasTerms hn cnf ctx ctxMap cert.terms prev hmap hv'.1
  let d2 := cpDerivNormalizeContra cnf (cpRun prev d1.steps) d1.targetIdx d1.target_lt
    (by rw [d1.target_eq]; exact hv'.2)
  ⟨d1.bind d2, by
    dsimp only [CPDeriv.bind]
    rw [List.length_append, cpDerivNormalizeContra_len]
    omega⟩

/-! ### Part 3B: Choice-Free Conditional Implication Simulation (`cp_derive_conditional`) -/

/-- State carried during `cp_derive_conditional`: maps each index `i` of the conditional trace
`cpRun (prev ++ [q]) ss` to `(idx', mult)` in the unconditional trace `out` such that
`out[idx'] = cond[i] + mult · negEq q`. -/
structure CondSimState {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) (q : CPLineq n)
    (condTrace : List (CPLineq n)) where
  outSteps : List (CPStep n)
  outValid : cpStepsValid cnf prev outSteps = true
  idxMap : List (Nat × Nat)
  mapLen : idxMap.length = condTrace.length
  mapInv : ∀ i : Nat, i < condTrace.length →
    let p := idxMap.getD i (0, 0)
    p.1 < (cpRun prev outSteps).length ∧
    (cpRun prev outSteps).getD p.1 (.zero n) =
      (condTrace.getD i (.zero n)).add ((negEq q).scale p.2)

private def initCondMapAux : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => initCondMapAux k ++ [(k, 0)]

private theorem initCondMapAux_len (k : Nat) : (initCondMapAux k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [initCondMapAux, List.length_append, List.length_singleton, ih]

private theorem initCondMapAux_getD (k i : Nat) (hi : i < k) :
    (initCondMapAux k).getD i (0, 0) = (i, 0) := by
  induction k with
  | zero => omega
  | succ k ih =>
      rw [initCondMapAux]
      by_cases hilt : i < k
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (initCondMapAux_len k ▸ hilt)]
        exact ih hilt
      · have hieq : i = k := by omega
        subst hieq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [initCondMapAux_len]),
          initCondMapAux_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private def condSimInit {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) (q : CPLineq n)
    (idxNegEq : Nat) (hidx : idxNegEq < prev.length) :
    CondSimState cnf prev q (prev ++ [q]) where
  outSteps := [.scale 0 idxNegEq]
  outValid := by simp only [cpStepsValid, CPStep.isValid, decide_eq_true hidx, Bool.and_true]
  idxMap := initCondMapAux prev.length ++ [(prev.length, 1)]
  mapLen := by
    rw [List.length_append, List.length_singleton, initCondMapAux_len,
      List.length_append, List.length_singleton]
  mapInv := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    have houtLen : (cpRun prev [.scale 0 idxNegEq]).length = prev.length + 1 := by
      rw [cpRun_length, List.length_singleton]
    by_cases hilt : i < prev.length
    · have hm : (initCondMapAux prev.length ++ [(prev.length, 1)]).getD i (0, 0) = (i, 0) := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (initCondMapAux_len prev.length ▸ hilt)]
        exact initCondMapAux_getD prev.length i hilt
      have hc : (prev ++ [q]).getD i (.zero n) = prev.getD i (.zero n) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
      dsimp only
      rw [hm, hc]
      refine ⟨by omega, ?_⟩
      rw [cpRun_prefix_getD prev [.scale 0 idxNegEq] hilt]
      apply cplineq_ext
      · intro v; dsimp only [CPLineq.add, CPLineq.scale]; omega
      · dsimp only [CPLineq.add, CPLineq.scale]; omega
    · have hieq : i = prev.length := by omega
      subst hieq
      have hm : (initCondMapAux prev.length ++ [(prev.length, 1)]).getD prev.length (0, 0) =
          (prev.length, 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [initCondMapAux_len]),
          initCondMapAux_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hc : (prev ++ [q]).getD prev.length (.zero n) = q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      dsimp only
      rw [hm, hc]
      refine ⟨by omega, ?_⟩
      rw [cplineq_scale_one_eq, add_negEq_eq_zero]
      simp only [cpRun, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some, CPStep.ineq]
      apply cplineq_ext
      · intro v; dsimp only [CPLineq.scale, CPLineq.zero]; omega
      · dsimp only [CPLineq.scale, CPLineq.zero]; omega

private def condSimExtend {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)} {q : CPLineq n}
    {condTrace : List (CPLineq n)} (st : CondSimState cnf prev q condTrace)
    (newIneq : CPLineq n) (kNew : Nat)
    (d : CPDeriv cnf (cpRun prev st.outSteps) (newIneq.add ((negEq q).scale kNew))) :
    CondSimState cnf prev q (condTrace ++ [newIneq]) where
  outSteps := st.outSteps ++ d.steps
  outValid := by rw [cpStepsValid_append, st.outValid, d.valid]; rfl
  idxMap := st.idxMap ++ [(d.targetIdx, kNew)]
  mapLen := by
    rw [List.length_append, List.length_singleton, st.mapLen,
      List.length_append, List.length_singleton]
  mapInv := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < condTrace.length
    · have hm : (st.idxMap ++ [(d.targetIdx, kNew)]).getD i (0, 0) = st.idxMap.getD i (0, 0) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (st.mapLen.symm ▸ hilt)]
      have hc : (condTrace ++ [newIneq]).getD i (.zero n) = condTrace.getD i (.zero n) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
      dsimp only
      rw [hm, hc]
      obtain ⟨hlt1, heq1⟩ := st.mapInv i hilt
      refine ⟨by rw [cpRun_append, cpRun_length]; omega, ?_⟩
      rw [cpRun_append, cpRun_prefix_getD _ _ hlt1, heq1]
    · have hieq : i = condTrace.length := by omega
      subst hieq
      have hm : (st.idxMap ++ [(d.targetIdx, kNew)]).getD condTrace.length (0, 0) =
          (d.targetIdx, kNew) := by
        simp only [List.getD_eq_getElem?_getD, ← st.mapLen,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      have hc : (condTrace ++ [newIneq]).getD condTrace.length (.zero n) = newIneq := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      dsimp only
      rw [hm, hc]
      refine ⟨by rw [cpRun_append]; exact d.target_lt, ?_⟩
      rw [cpRun_append]; exact d.target_eq

private def condSimOneStep {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)} {q : CPLineq n}
    (idxNegEq : Nat) (hidx : idxNegEq < prev.length)
    (hneg : prev.getD idxNegEq (.zero n) = negEq q)
    {condTrace : List (CPLineq n)} (st : CondSimState cnf prev q condTrace)
    (s : CPStep n) (hs : s.isValid cnf condTrace = true) :
    { st' : CondSimState cnf prev q (condTrace ++ [s.ineq condTrace]) //
      st'.outSteps.length ≤ st.outSteps.length + 3 } :=
  let cur := cpRun prev st.outSteps
  match s with
  | .axiomNonneg v =>
      let d := (CPDeriv.pushStep (cnf := cnf) cur (.axiomNonneg v) rfl).cast (by
        apply cplineq_ext
        · intro w; simp [CPStep.ineq, CPLineq.add, CPLineq.scale]
        · simp [CPStep.ineq, CPLineq.add, CPLineq.scale])
      ⟨condSimExtend st _ 0 d, by
        dsimp only [condSimExtend, d, CPDeriv.cast, CPDeriv.pushStep]
        rw [List.length_append, List.length_singleton]; omega⟩
  | .axiomUpper v =>
      let d := (CPDeriv.pushStep (cnf := cnf) cur (.axiomUpper v) rfl).cast (by
        apply cplineq_ext
        · intro w; simp [CPStep.ineq, CPLineq.add, CPLineq.scale]
        · simp [CPStep.ineq, CPLineq.add, CPLineq.scale])
      ⟨condSimExtend st _ 0 d, by
        dsimp only [condSimExtend, d, CPDeriv.cast, CPDeriv.pushStep]
        rw [List.length_append, List.length_singleton]; omega⟩
  | .axiomClause c =>
      let d := (CPDeriv.pushStep (cnf := cnf) cur (.axiomClause c) hs).cast (by
        apply cplineq_ext
        · intro w; simp [CPStep.ineq, CPLineq.add, CPLineq.scale]
        · simp [CPStep.ineq, CPLineq.add, CPLineq.scale])
      ⟨condSimExtend st _ 0 d, by
        dsimp only [condSimExtend, d, CPDeriv.cast, CPDeriv.pushStep]
        rw [List.length_append, List.length_singleton]; omega⟩
  | .add i j =>
      have hij : i < condTrace.length ∧ j < condTrace.length := by
        simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs
      let pi := st.idxMap.getD i (0, 0)
      let pj := st.idxMap.getD j (0, 0)
      have hpi := st.mapInv i hij.1
      have hpj := st.mapInv j hij.2
      have hpi_lt : pi.1 < cur.length := hpi.1
      have hpj_lt : pj.1 < cur.length := hpj.1
      let d := (CPDeriv.pushStep (cnf := cnf) cur (.add pi.1 pj.1) (by
        simp only [CPStep.isValid, decide_eq_true hpi_lt, decide_eq_true hpj_lt,
          Bool.and_self])).cast
        (by
          dsimp only [CPStep.ineq, cur]
          rw [hpi.2, hpj.2]
          apply cplineq_ext
          · intro v
            dsimp only [CPLineq.add, CPLineq.scale, pi, pj]
            rw [Int.natCast_add, Int.add_mul]; omega
          · dsimp only [CPLineq.add, CPLineq.scale, pi, pj]
            rw [Int.natCast_add, Int.add_mul]; omega)
      ⟨condSimExtend st _ (pi.2 + pj.2) d, by
        dsimp only [condSimExtend, d, CPDeriv.cast, CPDeriv.pushStep]
        rw [List.length_append, List.length_singleton]; omega⟩
  | .scale m i =>
      have hi : i < condTrace.length := by
        simp only [CPStep.isValid, decide_eq_true_eq] at hs; exact hs
      let pi := st.idxMap.getD i (0, 0)
      have hpi := st.mapInv i hi
      have hpi_lt : pi.1 < cur.length := hpi.1
      let d := (CPDeriv.pushStep (cnf := cnf) cur (.scale m pi.1) (by
        simp only [CPStep.isValid, decide_eq_true hpi_lt])).cast (by
          dsimp only [CPStep.ineq, cur]
          rw [hpi.2, cplineq_scale_add, cplineq_scale_mul])
      ⟨condSimExtend st _ (m * pi.2) d, by
        dsimp only [condSimExtend, d, CPDeriv.cast, CPDeriv.pushStep]
        rw [List.length_append, List.length_singleton]; omega⟩
  | .div divD i =>
      have hpars : i < condTrace.length ∧ 0 < divD ∧
          ∀ v ∈ List.finRange n, (condTrace.getD i (.zero n)).coeffs v % (divD : Int) = 0 := by
        simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          beq_iff_eq] at hs
        exact ⟨hs.1.1, hs.1.2, hs.2⟩
      let pi := st.idxMap.getD i (0, 0)
      have hpi := st.mapInv i hpars.1
      let r : Nat := (divD - pi.2 % divD) % divD
      let k' : Nat := (pi.2 + r) / divD
      have hkr : pi.2 + r = divD * k' := by
        have hmod : (pi.2 + r) % divD = 0 := by
          dsimp only [r]
          have hlt := Nat.mod_lt pi.2 hpars.2.1
          by_cases h0 : pi.2 % divD = 0
          · have hr0 : (divD - pi.2 % divD) % divD = 0 := by rw [h0, Nat.sub_zero, Nat.mod_self]
            rw [hr0, Nat.add_zero, h0]
          · have hsub : (divD - pi.2 % divD) % divD = divD - pi.2 % divD :=
              Nat.mod_eq_of_lt (by omega)
            rw [hsub]
            have hdecomp := Nat.div_add_mod pi.2 divD
            have heq : pi.2 + (divD - pi.2 % divD) = divD * (pi.2 / divD + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [heq, Nat.mul_mod_right]
        have := Nat.div_add_mod (pi.2 + r) divD
        dsimp only [k']; omega
      have hidx_cur : idxNegEq < cur.length := by
        dsimp only [cur]; rw [cpRun_length]; omega
      have hneg_cur : cur.getD idxNegEq (.zero n) = negEq q := by
        dsimp only [cur]; rw [cpRun_prefix_getD prev st.outSteps hidx, hneg]
      let d1 := CPDeriv.pushStep (cnf := cnf) cur (.scale r idxNegEq)
        (by simp only [CPStep.isValid, decide_eq_true hidx_cur])
      let cur1 := cpRun cur d1.steps
      have hpi1 : pi.1 < cur1.length := by
        dsimp only [cur1]; rw [cpRun_length]; exact Nat.lt_of_lt_of_le hpi.1 (Nat.le_add_right _ _)
      have hd1_lt : d1.targetIdx < cur1.length := d1.target_lt
      let d2 := CPDeriv.pushStep (cnf := cnf) cur1 (.add pi.1 d1.targetIdx)
        (by simp only [CPStep.isValid, decide_eq_true hpi1, decide_eq_true hd1_lt,
          Bool.and_self])
      let d12 := d1.bind d2
      let cur2 := cpRun cur d12.steps
      have hline2 : cur2.getD d12.targetIdx (.zero n) =
          (condTrace.getD i (.zero n)).add ((negEq q).scale (divD * k')) := by
        dsimp only [cur2, d12, CPDeriv.bind]
        rw [cpRun_append, d2.target_eq]
        dsimp only [d2, CPDeriv.pushStep, CPStep.ineq, cur1]
        rw [cpRun_prefix_getD cur _ hpi.1, hpi.2, d1.target_eq]
        dsimp only [d1, CPDeriv.pushStep, CPStep.ineq]
        rw [hneg_cur]
        apply cplineq_ext
        · intro v
          dsimp only [CPLineq.add, CPLineq.scale]
          have hcast : ((divD * k' : Nat) : Int) = (pi.2 : Int) + (r : Int) := by
            rw [← hkr, Int.natCast_add]
          rw [hcast, Int.add_mul]
          dsimp only [pi, r]; omega
        · dsimp only [CPLineq.add, CPLineq.scale]
          have hcast : ((divD * k' : Nat) : Int) = (pi.2 : Int) + (r : Int) := by
            rw [← hkr, Int.natCast_add]
          rw [hcast, Int.add_mul]
          dsimp only [pi, r]; omega
      have hd12_lt : d12.targetIdx < cur2.length := d12.target_lt
      have hdiv_valid : (CPStep.div divD d12.targetIdx).isValid cnf cur2 = true := by
        simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true hd12_lt,
          decide_eq_true hpars.2.1, List.all_eq_true, beq_iff_eq, true_and]
        intro v hv
        rw [hline2]
        dsimp only [CPLineq.add, CPLineq.scale]
        have h1 := hpars.2.2 v hv
        have hcast : ((divD * k' : Nat) : Int) * (negEq q).coeffs v =
            (divD : Int) * ((k' : Int) * (negEq q).coeffs v) := by
          rw [Int.natCast_mul, Int.mul_assoc]
        rw [hcast, Int.add_emod, h1, Int.mul_emod_right]; rfl
      let d3 := CPDeriv.pushStep (cnf := cnf) cur2 (.div divD d12.targetIdx) hdiv_valid
      let d123 := (d12.bind d3).cast (by
        dsimp only [CPStep.ineq]
        rw [hline2]
        have hd_ne : (divD : Int) ≠ 0 := by omega
        apply cplineq_ext
        · intro v
          dsimp only [CPLineq.div, CPLineq.add, CPLineq.scale]
          have h1 := hpars.2.2 v (List.mem_finRange v)
          have hed := Int.mul_ediv_add_emod ((condTrace.getD i (.zero n)).coeffs v) (divD : Int)
          rw [h1, Int.add_zero] at hed
          have hcast : ((divD * k' : Nat) : Int) * (negEq q).coeffs v =
              (divD : Int) * ((k' : Int) * (negEq q).coeffs v) := by
            rw [Int.natCast_mul, Int.mul_assoc]
          rw [hcast]
          conv_lhs => rw [← hed]
          rw [← Int.mul_add, Int.mul_ediv_cancel_left _ hd_ne]
        · dsimp only [CPLineq.div, CPLineq.add, CPLineq.scale]
          have hcast : ((divD * k' : Nat) : Int) * (negEq q).rhs =
              (divD : Int) * ((k' : Int) * (negEq q).rhs) := by
            rw [Int.natCast_mul, Int.mul_assoc]
          rw [hcast, Int.add_comm, ceilDiv_mul_add_left _ _ hpars.2.1, Int.add_comm])
      ⟨condSimExtend st _ k' d123, by
        dsimp only [condSimExtend, d123, d12, d1, d2, d3, CPDeriv.cast, CPDeriv.bind,
          CPDeriv.pushStep]
        simp only [List.length_append, List.length_singleton]; omega⟩

private def condSimLoop {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)} {q : CPLineq n}
    (idxNegEq : Nat) (hidx : idxNegEq < prev.length)
    (hneg : prev.getD idxNegEq (.zero n) = negEq q) :
    ∀ (ss : List (CPStep n)) {condTrace : List (CPLineq n)}
      (st : CondSimState cnf prev q condTrace),
      cpStepsValid cnf condTrace ss = true →
      { st' : CondSimState cnf prev q (cpRun condTrace ss) //
        st'.outSteps.length ≤ st.outSteps.length + 3 * ss.length }
  | [], _, st, _ => ⟨st, by simp⟩
  | s :: ss, condTrace, st, hv => by
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      obtain ⟨st1, hlen1⟩ := condSimOneStep idxNegEq hidx hneg st s hv.1
      obtain ⟨st2, hlen2⟩ := condSimLoop idxNegEq hidx hneg ss st1 hv.2
      refine ⟨st2, ?_⟩
      simp only [List.length_cons]
      omega

/-- **Choice-Free Cutting Planes Conditional Implication Simulation (`cp_derive_conditional`):**
Given an already-derived complementary inequality `negEq q` (`-a · x ≥ -b`) at `idxNegEq` in `prev`
and ANY valid Cutting Planes derivation `ss` from `prev ++ [q]`, constructs (completely choice-free,
in `≤ 3 * ss.length + 1` steps) a valid unconditional `CP` derivation `st.outSteps` from `prev`
alone such that every line `E` of `cpRun (prev ++ [q]) ss` is derived in shifted conditional form
`E.add ((negEq q).scale k)` (encoding `if q then E`, with zero slack loss across additions,
scalings, and Chvátal–Gomory divisions). -/
def cp_derive_conditional {n : Nat} {cnf : CNF n} (prev : List (CPLineq n)) (q : CPLineq n)
    (idxNegEq : Nat) (hidx : idxNegEq < prev.length)
    (hneg : prev.getD idxNegEq (.zero n) = negEq q)
    (ss : List (CPStep n)) (hv : cpStepsValid cnf (prev ++ [q]) ss = true) :
    { st : CondSimState cnf prev q (cpRun (prev ++ [q]) ss) //
      st.outSteps.length ≤ 3 * ss.length + 1 } :=
  let st0 := condSimInit cnf prev q idxNegEq hidx
  let ⟨st, hlen⟩ := condSimLoop idxNegEq hidx hneg ss st0 hv
  ⟨st, by
    have h0 : st0.outSteps.length = 1 := rfl
    omega⟩

/-- **Exact Choice-Free `CP` Deduction Step (`cp_deduction_step`):**
Given `negEq q` (`-a · x ≥ -b`) already derived at `idxNegEq` in `prev`, and a conditional `CP`
refutation `d : CPDeriv cnf (prev ++ [q]) (cpContraIneq n)`, compiles `d` choice-free in at most
`3 * d.steps.length + 2` `CP` steps into an unconditional derivation of `negSlab q`
(`-a · x ≥ 1 - b`) from `prev` alone. -/
def cp_deduction_step {n : Nat} {cnf : CNF n} (prev : List (CPLineq n)) (q : CPLineq n)
    (idxNegEq : Nat) (hidx : idxNegEq < prev.length)
    (hneg : prev.getD idxNegEq (.zero n) = negEq q)
    (d : CPDeriv cnf (prev ++ [q]) (cpContraIneq n)) :
    { out : CPDeriv cnf prev (negSlab q) // out.steps.length ≤ 3 * d.steps.length + 2 } :=
  let ⟨st, hlen⟩ := cp_derive_conditional prev q idxNegEq hidx hneg d.steps d.valid
  let p := st.idxMap.getD d.targetIdx (0, 0)
  have hp := st.mapInv d.targetIdx d.target_lt
  have hline : (cpRun prev st.outSteps).getD p.1 (.zero n) =
      (cpContraIneq n).add ((negEq q).scale p.2) := by
    rw [hp.2, d.target_eq]
  let cur := cpRun prev st.outSteps
  have hp1_lt : p.1 < cur.length := hp.1
  if hk0 : p.2 = 0 then
    have hidx_cur : idxNegEq < cur.length := by dsimp only [cur]; rw [cpRun_length]; omega
    have hneg_cur : cur.getD idxNegEq (.zero n) = negEq q := by
      dsimp only [cur]; rw [cpRun_prefix_getD prev st.outSteps hidx, hneg]
    let dLast := CPDeriv.pushStep (cnf := cnf) cur (.add p.1 idxNegEq)
      (by simp only [CPStep.isValid, decide_eq_true hp1_lt, decide_eq_true hidx_cur, Bool.and_self])
    let out : CPDeriv cnf prev (negSlab q) :=
      { steps := st.outSteps ++ dLast.steps
        valid := by rw [cpStepsValid_append, st.outValid, dLast.valid]; rfl
        targetIdx := dLast.targetIdx
        target_lt := by rw [cpRun_append]; exact dLast.target_lt
        target_eq := by
          rw [cpRun_append, dLast.target_eq]
          dsimp only [dLast, CPDeriv.pushStep, CPStep.ineq, cur]
          rw [hline, hneg_cur, hk0]
          have h0 : (cpContraIneq n).add ((negEq q).scale 0) = cpContraIneq n := by
            apply cplineq_ext
            · intro v; simp [CPLineq.add, CPLineq.scale]
            · simp [CPLineq.add, CPLineq.scale]
          rw [h0, contra_add_negEq_eq_negSlab] }
    ⟨out, by
      dsimp only [out, dLast, CPDeriv.pushStep]
      rw [List.length_append, List.length_singleton]; omega⟩
  else
    have hkpos : 0 < p.2 := Nat.pos_of_ne_zero hk0
    have hdiv_valid : (CPStep.div p.2 p.1).isValid cnf cur = true := by
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true hp1_lt, decide_eq_true hkpos,
        List.all_eq_true, beq_iff_eq, true_and]
      intro v _
      rw [hline]
      exact contra_add_scale_negEq_divisible q p.2 v
    let dLast := CPDeriv.pushStep (cnf := cnf) cur (.div p.2 p.1) hdiv_valid
    let out : CPDeriv cnf prev (negSlab q) :=
      { steps := st.outSteps ++ dLast.steps
        valid := by rw [cpStepsValid_append, st.outValid, dLast.valid]; rfl
        targetIdx := dLast.targetIdx
        target_lt := by rw [cpRun_append]; exact dLast.target_lt
        target_eq := by
          rw [cpRun_append, dLast.target_eq]
          dsimp only [dLast, CPDeriv.pushStep, CPStep.ineq, cur]
          rw [hline]
          exact contra_add_scale_negEq_div q hkpos }
    ⟨out, by
      dsimp only [out, dLast, CPDeriv.pushStep]
      rw [List.length_append, List.length_singleton]; omega⟩

end PNP.BranchAndCutSlabGeometryCore
