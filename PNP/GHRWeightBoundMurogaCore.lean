/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Linear Threshold Gates, Muroga's Weight Bound, and the Depth-1 Separation `\widehat{LT}_1 ⊊ LT_1`

This module establishes the foundational gate models, circuit hierarchies, and depth-1 weight
separation underlying Goldmann, Håstad, and Razborov's analysis of majority versus general
weighted threshold gates (Comput. Complexity 2(4):277–300, 1992):

1. **Threshold Gate Models & `{0, 1}` / `{±1}` Equivalence (`Section 1`):**
   - Defines arbitrary real-weighted linear threshold gates (`RealLTF n`), connects integer-weighted
     gates to `PNP.ThresholdAndNaturalProofsFrontier.LTFGate`, and defines unweighted majority gates
     with parallel literal/constant wires (`UnweightedMajGate n`).
   - Proves the `{0, 1}^n ↔ {±1}^n` linear threshold correspondence (`realLTF_pmOne_equiv`) and the
     exact polynomial-weight equivalence between `LTFGate n` and `UnweightedMajGate n`
     (`ltfGate_to_unweightedMaj`, `unweightedMaj_to_ltfGate`).
2. **Depth-`d` Threshold Circuit Hierarchies (`Section 2`):**
   - Defines leveled DAG hierarchies `LayeredRealTC n d` (`LT_d`, arbitrary real weights),
     `LayeredIntTC n d` (integer weights with explicit weight bounds), and `LayeredMajTC n d`
     (unweighted majority gates), together with single-output circuit wrappers and non-uniform
     depth-`d` complexity classes `InLT1`, `InHatLT1`, `InLTd`, and `InHatLTd`.
3. **Hadamard's Determinant Inequality (`Section 3`):**
   - Proves `(A.det) ^ 2 ≤ ∏ i, ∑ j, (A i j) ^ 2` for every real `m × m` matrix `A`
     (`hadamard_det_sq_le`) via `EuclideanSpace` volume forms and deduces `(A.det.natAbs) ^ 2 ≤ m ^ m`
     for integer matrices with entries in `{-1, 0, 1}` (`int_matrix_det_sq_le_of_abs_le_one`).
4. **Muroga's Theorem (1961/1971) (`Section 4`):**
   - Proves unconditionally (`muroga_theorem`) that every real-weighted linear threshold gate
     `g : RealLTF n` has an equivalent integer-weighted gate `g' : LTFGate n` with
     `ltfMaxWeight g' ^ 2 ≤ (n + 1) ^ (n + 1)` and hence
     `ltfMaxWeight g' ≤ 2 ^ (((n + 1) * (Nat.log 2 (n + 1) + 1) + 1) / 2)` (`2^{O(n log n)}`),
     by constructing a full-rank tight extreme point of the separating linear-inequality polytope
     and bounding its Cramer coordinates via Hadamard's determinant inequality.
5. **Exponential Depth-1 Weight Separation (`Section 5`):**
   - Formalizes `n`-bit binary comparison `comparisonFn n` (`∑_{i < n} 2^i x_i > ∑_{i < n} 2^i y_i`),
     computes it by a single `LT_1` gate (`comparison_in_LT1`), and proves unconditionally that
     every integer-weight `LTFGate (2 * n)` computing `comparisonFn n` satisfies
     `2 ^ (n - 1) ≤ ltfMaxWeight g` (for `1 ≤ n`) and `2 ^ n - 1 ≤ g.weightSum`
     (`comparison_ltf_weight_ge`), yielding the strict separation `\widehat{LT}_1 ⊊ LT_1`
     (`hat_lt1_strict_subset_lt1`).

## References

- Mikael Goldmann, Johan Håstad, and Alexander Razborov, *Majority gates vs. general weighted
  threshold gates*, Comput. Complexity 2(4):277–300, 1992, `doi:10.1007/bf01200426`.
- Saburo Muroga, *Threshold Logic and Its Applications*, Wiley-Interscience, 1971.
-/

namespace PNP.GHRWeightBoundMurogaCore

open scoped BigOperators Matrix
open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordAssignment)
open PNP.ThresholdAndNaturalProofsFrontier (LTFGate intSum intSum_nil intSum_cons intSum_append
  intSum_congr natSum natSum_nil natSum_cons natSum_append natSum_congr)

/-! ## Section 1: Threshold Gates, `{0, 1}` / `{±1}` Equivalence, and Unweighted Majority -/

/-- A Boolean input vector of length `n`. -/
abbrev BoolVec (n : Nat) := Fin n → Bool

/-- Integer `{0, 1}` encoding of a Boolean bit. -/
def bitInt (b : Bool) : Int :=
  if b then 1 else 0

/-- Real `{0, 1}` encoding of a Boolean bit. -/
def bitReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Integer `{±1}` encoding of a Boolean bit (`true ↦ 1`, `false ↦ -1`). -/
def pmOneInt (b : Bool) : Int :=
  if b then 1 else -1

/-- Real `{±1}` encoding of a Boolean bit (`true ↦ 1`, `false ↦ -1`). -/
def pmOneReal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Casting `bitInt` to `ℝ` equals `bitReal`. -/
@[simp] theorem bitInt_cast_real (b : Bool) : (bitInt b : ℝ) = bitReal b := by
  cases b <;> simp [bitInt, bitReal]

/-- Exact affine identity relating `{0, 1}` and `{±1}` encodings: `2 * bitReal b = pmOneReal b + 1`. -/
theorem two_mul_bitReal (b : Bool) : 2 * bitReal b = pmOneReal b + 1 := by
  cases b <;> norm_num [bitReal, pmOneReal]

/-- A real-weighted linear threshold gate (`LT_1` / `THR`) over `n` Boolean inputs. -/
structure RealLTF (n : Nat) where
  -- Real weights on the `n` input coordinates.
  weights : Fin n → ℝ
  -- Real firing threshold.
  threshold : ℝ

/-- Real weighted linear combination `∑_{i < n} w_i * x_i` of a `RealLTF` gate. -/
def RealLTF.weightedSum {n : Nat} (g : RealLTF n) (x : BoolVec n) : ℝ :=
  ∑ i : Fin n, g.weights i * bitReal (x i)

/-- Firing predicate `θ ≤ ∑_{i < n} w_i * x_i` of a `RealLTF` gate. -/
def RealLTF.fires {n : Nat} (g : RealLTF n) (x : BoolVec n) : Prop :=
  g.threshold ≤ g.weightedSum x

/-- Boolean evaluation of a `RealLTF` gate via classical decidability of real inequality. -/
noncomputable def RealLTF.eval {n : Nat} (g : RealLTF n) (x : BoolVec n) : Bool := by
  classical exact decide (g.fires x)

/-- `g.eval x = true` iff `g.fires x`. -/
theorem RealLTF.eval_eq_true_iff {n : Nat} (g : RealLTF n) (x : BoolVec n) :
    g.eval x = true ↔ g.fires x := by
  classical simp [RealLTF.eval]

/-- `g.eval x = false` iff `¬ g.fires x`. -/
theorem RealLTF.eval_eq_false_iff {n : Nat} (g : RealLTF n) (x : BoolVec n) :
    g.eval x = false ↔ ¬ g.fires x := by
  classical simp [RealLTF.eval]

/-- A `RealLTF` gate computes `f` if its Boolean evaluation agrees with `f` on every input. -/
def RealLTF.Computes {n : Nat} (g : RealLTF n) (f : BoolVec n → Bool) : Prop :=
  ∀ x, g.eval x = f x

/-- Exact `{0, 1}^n ↔ {±1}^n` equivalence for real linear threshold gates:
`θ ≤ ∑ w_i x_i` iff `2 θ - ∑ w_i ≤ ∑ w_i (2 x_i - 1)`. -/
theorem realLTF_pmOne_equiv {n : Nat} (g : RealLTF n) (x : BoolVec n) :
    g.fires x ↔
      2 * g.threshold - ∑ i : Fin n, g.weights i ≤ ∑ i : Fin n, g.weights i * pmOneReal (x i) := by
  have hsum : 2 * g.weightedSum x =
      (∑ i : Fin n, g.weights i * pmOneReal (x i)) + ∑ i : Fin n, g.weights i := by
    unfold RealLTF.weightedSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := two_mul_bitReal (x i)
    linear_combination g.weights i * h2
  unfold RealLTF.fires
  constructor <;> intro h <;> linarith

/-- Equivalence between `intSum` over a list and `Finset.sum` for `List.finRange n`. -/
theorem intSum_finRange_eq_sum {n : Nat} (f : Fin n → Int) :
    intSum (List.finRange n) f = ∑ i : Fin n, f i := by
  have hlist : ∀ l : List (Fin n), intSum l f = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [intSum_cons, ih]
  rw [hlist, Fin.sum_univ_def]

/-- Equivalence between `natSum` over `List.finRange n` and `Finset.sum`. -/
theorem natSum_finRange_eq_sum {n : Nat} (f : Fin n → Nat) :
    natSum (List.finRange n) f = ∑ i : Fin n, f i := by
  have hlist : ∀ l : List (Fin n), natSum l f = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [natSum_cons, ih]
  rw [hlist, Fin.sum_univ_def]

/-- `LTFGate.weightedSum` equals the Finset sum `∑ i, w_i * bitInt (x i)`. -/
theorem ltfGate_weightedSum_eq_sum {n : Nat} (g : LTFGate n) (x : BoolVec n) :
    g.weightedSum x = ∑ i : Fin n, g.weights i * bitInt (x i) := by
  unfold LTFGate.weightedSum
  rw [intSum_finRange_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp [bitInt]

/-- `LTFGate.weightSum` equals the Finset sum `∑ i, (g.weights i).natAbs`. -/
theorem ltfGate_weightSum_eq_sum {n : Nat} (g : LTFGate n) :
    g.weightSum = ∑ i : Fin n, (g.weights i).natAbs := by
  unfold LTFGate.weightSum
  exact natSum_finRange_eq_sum _

/-- Maximum absolute weight/threshold parameter of an integer `LTFGate`. -/
def ltfMaxWeight {n : Nat} (g : LTFGate n) : Nat :=
  max (Finset.univ.sup fun i : Fin n => (g.weights i).natAbs) g.threshold.natAbs

/-- Every coordinate weight magnitude is bounded by `ltfMaxWeight g`. -/
theorem ltf_weight_natAbs_le_maxWeight {n : Nat} (g : LTFGate n) (i : Fin n) :
    (g.weights i).natAbs ≤ ltfMaxWeight g :=
  le_trans (Finset.le_sup (f := fun j : Fin n => (g.weights j).natAbs) (Finset.mem_univ i))
    (Nat.le_max_left _ _)

/-- The threshold magnitude is bounded by `ltfMaxWeight g`. -/
theorem ltf_threshold_natAbs_le_maxWeight {n : Nat} (g : LTFGate n) :
    g.threshold.natAbs ≤ ltfMaxWeight g :=
  Nat.le_max_right _ _

/-- Bound on `LTFGate.maxWeight` from coordinate and threshold bounds. -/
theorem ltfMaxWeight_le_iff {n : Nat} (g : LTFGate n) (B : Nat) :
    ltfMaxWeight g ≤ B ↔ (∀ i : Fin n, (g.weights i).natAbs ≤ B) ∧ g.threshold.natAbs ≤ B := by
  unfold ltfMaxWeight
  simp [Finset.sup_le_iff]

/-- Embed an integer `LTFGate n` into `RealLTF n`. -/
def ltfToReal {n : Nat} (g : LTFGate n) : RealLTF n where
  weights i := (g.weights i : ℝ)
  threshold := (g.threshold : ℝ)

/-- Embedding an integer `LTFGate` into `RealLTF` preserves its weighted sum. -/
theorem ltfGate_toRealLTF_weightedSum {n : Nat} (g : LTFGate n) (x : BoolVec n) :
    (ltfToReal g).weightedSum x = (g.weightedSum x : ℝ) := by
  rw [ltfGate_weightedSum_eq_sum]
  unfold RealLTF.weightedSum ltfToReal
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [bitInt_cast_real]

/-- Embedding an integer `LTFGate` into `RealLTF` preserves exact Boolean semantics. -/
theorem ltfGate_toRealLTF_eval {n : Nat} (g : LTFGate n) (x : BoolVec n) :
    (ltfToReal g).eval x = g.eval x := by
  apply Bool.eq_iff_iff.mpr
  rw [RealLTF.eval_eq_true_iff]
  unfold RealLTF.fires LTFGate.eval
  rw [ltfGate_toRealLTF_weightedSum]
  simp only [ltfToReal, decide_eq_true_eq]
  exact_mod_cast Iff.rfl

/-- An input literal or constant wire feeding an unweighted majority gate. -/
inductive MajLit (n : Nat) : Type where
  -- Positive input wire `x_i`.
  | pos : Fin n → MajLit n
  -- Negated input wire `¬ x_i`.
  | neg : Fin n → MajLit n
  -- Constant Boolean wire `b`.
  | const : Bool → MajLit n
  deriving DecidableEq

/-- Evaluate a `MajLit` on an input assignment `x`. -/
def MajLit.eval {n : Nat} : MajLit n → BoolVec n → Bool
  | .pos i, x => x i
  | .neg i, x => !x i
  | .const b, _ => b

/-- An unweighted majority gate with parallel signed input and constant wires:
fires iff strictly more than half of its incoming wires evaluate to `true`
(`wires.length + 1 ≤ 2 * #{l ∈ wires | l.eval x}`). -/
structure UnweightedMajGate (n : Nat) where
  -- Incoming literal and constant wires (parallel repetitions permitted).
  wires : List (MajLit n)

/-- Evaluate an `UnweightedMajGate` by strict majority over its incoming wires. -/
def UnweightedMajGate.eval {n : Nat} (g : UnweightedMajGate n) (x : BoolVec n) : Bool :=
  decide (g.wires.length + 1 ≤ 2 * (g.wires.filter fun l => l.eval x).length)

/-- Parallel wire list realizing coordinate weight `w` on input `i`: `w` copies of `pos i` when
`w ≥ 0`, or `|w|` copies of `neg i` when `w < 0`. -/
def weightWires {n : Nat} (i : Fin n) (w : Int) : List (MajLit n) :=
  if 0 ≤ w then List.replicate w.natAbs (.pos i) else List.replicate w.natAbs (.neg i)

/-- Length of `weightWires i w` equals `w.natAbs`. -/
theorem weightWires_length {n : Nat} (i : Fin n) (w : Int) :
    (weightWires i w).length = w.natAbs := by
  unfold weightWires
  split_ifs <;> simp

/-- Exact count of true wires in `weightWires i w`: contributes `w * [x_i]` plus the negative
weight offset `max(-w, 0)`. -/
theorem weightWires_true_count {n : Nat} (i : Fin n) (w : Int) (x : BoolVec n) :
    (((weightWires i w).filter fun l => l.eval x).length : Int) =
      w * bitInt (x i) + (if 0 ≤ w then 0 else -w) := by
  unfold weightWires
  split_ifs with hw
  · have hwn : (w.natAbs : Int) = w := Int.natAbs_of_nonneg hw
    cases hx : x i
    · have hf : (List.replicate w.natAbs (MajLit.pos i)).filter (fun l => l.eval x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro l hl
        rw [List.mem_replicate.mp hl |>.2]
        simp [MajLit.eval, hx]
      simp [hf, bitInt]
    · have ht : (List.replicate w.natAbs (MajLit.pos i)).filter (fun l => l.eval x) =
          List.replicate w.natAbs (MajLit.pos i) := by
        rw [List.filter_eq_self]
        intro l hl
        rw [List.mem_replicate.mp hl |>.2]
        simp [MajLit.eval, hx]
      simp [ht, bitInt, hwn]
  · have hneg : w < 0 := Int.lt_of_not_ge hw
    have hwn : (w.natAbs : Int) = -w := by omega
    cases hx : x i
    · have ht : (List.replicate w.natAbs (MajLit.neg i)).filter (fun l => l.eval x) =
          List.replicate w.natAbs (MajLit.neg i) := by
        rw [List.filter_eq_self]
        intro l hl
        rw [List.mem_replicate.mp hl |>.2]
        simp [MajLit.eval, hx]
      simp [ht, bitInt, hwn]
    · have hf : (List.replicate w.natAbs (MajLit.neg i)).filter (fun l => l.eval x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro l hl
        rw [List.mem_replicate.mp hl |>.2]
        simp [MajLit.eval, hx]
      simp [hf, bitInt]

/-- Sum of negative-weight offsets `∑_{w_i < 0} (-w_i)` of an integer `LTFGate`. -/
def ltfNegWeightSum {n : Nat} (g : LTFGate n) : Int :=
  ∑ i : Fin n, if 0 ≤ g.weights i then 0 else -g.weights i

/-- `negWeightSum` is non-negative and at most `g.weightSum`. -/
theorem ltfNegWeightSum_bounds {n : Nat} (g : LTFGate n) :
    0 ≤ ltfNegWeightSum g ∧ ltfNegWeightSum g ≤ (g.weightSum : Int) := by
  rw [ltfNegWeightSum, ltfGate_weightSum_eq_sum]
  constructor
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> omega
  · push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact abs_nonneg _
    · exact neg_le_abs _

/-- Compile an integer `LTFGate n` into an equivalent unweighted `UnweightedMajGate n` by
repeating signed input wires and padding with constant wires to align the threshold with
strict majority. -/
def ltfToUnweightedMaj {n : Nat} (g : LTFGate n) : UnweightedMajGate n :=
  let baseWires := (List.finRange n).flatMap fun i => weightWires i (g.weights i)
  let delta : Int := (g.weightSum : Int) + 1 - 2 * (g.threshold + ltfNegWeightSum g)
  let pad :=
    if 0 ≤ delta then List.replicate delta.natAbs (.const true)
    else List.replicate (-delta).natAbs (.const false)
  ⟨baseWires ++ pad⟩

/-- The unweighted majority compilation of `g : LTFGate n` has fan-in at most
`4 * g.weightSum + 2 * g.threshold.natAbs + 1`. -/
theorem ltfToUnweightedMaj_length_le {n : Nat} (g : LTFGate n) :
    (ltfToUnweightedMaj g).wires.length ≤ 4 * g.weightSum + 2 * g.threshold.natAbs + 1 := by
  have hbase : ((List.finRange n).flatMap fun i => weightWires i (g.weights i)).length =
      g.weightSum := by
    rw [List.length_flatMap, ltfGate_weightSum_eq_sum, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro i _
    exact weightWires_length i (g.weights i)
  obtain ⟨hneg0, hnegLe⟩ := ltfNegWeightSum_bounds g
  unfold ltfToUnweightedMaj
  simp only [List.length_append, hbase]
  split_ifs <;> simp only [List.length_replicate] <;> omega

/-- **Exact simulation of `LTFGate` by `UnweightedMajGate` (`ltfGate_to_unweightedMaj`):**
every integer threshold gate `g` is computed identically by `(ltfToUnweightedMaj g)`. -/
theorem ltfGate_to_unweightedMaj {n : Nat} (g : LTFGate n) (x : BoolVec n) :
    (ltfToUnweightedMaj g).eval x = g.eval x := by
  have hbaseLen : ((List.finRange n).flatMap fun i => weightWires i (g.weights i)).length =
      g.weightSum := by
    rw [List.length_flatMap, ltfGate_weightSum_eq_sum, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro i _
    exact weightWires_length i (g.weights i)
  have hbaseCnt :
      ((((List.finRange n).flatMap fun i => weightWires i (g.weights i)).filter
        fun l => l.eval x).length : Int) = g.weightedSum x + ltfNegWeightSum g := by
    rw [List.filter_flatMap, List.length_flatMap, ltfGate_weightedSum_eq_sum,
      ltfNegWeightSum, ← Finset.sum_add_distrib, Fin.sum_univ_def]
    have hmap : ∀ l : List (Fin n),
        (((l.map fun i => ((weightWires i (g.weights i)).filter fun u => u.eval x).length).sum : Nat) :
          Int) =
          (l.map fun i => g.weights i * bitInt (x i) +
            if 0 ≤ g.weights i then 0 else -g.weights i).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i ls ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
        rw [weightWires_true_count]
    exact hmap (List.finRange n)
  unfold UnweightedMajGate.eval ltfToUnweightedMaj LTFGate.eval
  simp only [List.length_append, List.filter_append, hbaseLen]
  set delta : Int := (g.weightSum : Int) + 1 - 2 * (g.threshold + ltfNegWeightSum g)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  split_ifs with hd
  · have hpadT :
        ((List.replicate delta.natAbs (MajLit.const true : MajLit n)).filter
          fun l => l.eval x).length = delta.natAbs := by
      have hself :
          (List.replicate delta.natAbs (MajLit.const true : MajLit n)).filter (fun l => l.eval x) =
            List.replicate delta.natAbs (.const true) := by
        rw [List.filter_eq_self]
        intro l hl
        rw [(List.mem_replicate.mp hl).2]
        rfl
      rw [hself, List.length_replicate]
    rw [List.length_replicate, hpadT]
    constructor <;> intro h <;> omega
  · have hpadF :
        ((List.replicate (-delta).natAbs (MajLit.const false : MajLit n)).filter
          fun l => l.eval x).length = 0 := by
      have hnil :
          (List.replicate (-delta).natAbs (MajLit.const false : MajLit n)).filter
            (fun l => l.eval x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro l hl
        rw [(List.mem_replicate.mp hl).2]
        simp [MajLit.eval]
      rw [hnil]; rfl
    rw [List.length_replicate, hpadF]
    constructor <;> intro h <;> omega

/-- Compile an unweighted `UnweightedMajGate n` back into an integer `LTFGate n` whose weights
sum to at most `u.wires.length`. -/
def UnweightedMajGate.toLTFGate {n : Nat} (u : UnweightedMajGate n) : LTFGate n where
  weights i :=
    ((u.wires.count (.pos i) : Nat) : Int) - ((u.wires.count (.neg i) : Nat) : Int)
  threshold :=
    ((u.wires.length + 1 + 1) / 2 : Nat) -
      ((u.wires.count (.const true) : Nat) : Int) -
      ∑ i : Fin n, ((u.wires.count (.neg i) : Nat) : Int)

private theorem list_filter_majLit_eq {n : Nat} (l : List (MajLit n)) (x : BoolVec n) :
    ((l.filter fun a => a.eval x).length : Int) =
      (∑ i : Fin n, (((l.count (.pos i) : Nat) : Int) - ((l.count (.neg i) : Nat) : Int)) *
        bitInt (x i)) +
      ((l.count (.const true) : Nat) : Int) +
      ∑ i : Fin n, ((l.count (.neg i) : Nat) : Int) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.count_cons, beq_iff_eq]
    cases a with
    | pos j =>
      have hpos : ∀ i : Fin n,
          (if (MajLit.pos j : MajLit n) = MajLit.pos i then 1 else 0) = if j = i then 1 else 0 := by
        intro i; simp
      have hneg : ∀ i : Fin n,
          (if (MajLit.pos j : MajLit n) = MajLit.neg i then 1 else 0) = 0 := by
        intro i; simp
      simp only [hpos, hneg, Nat.add_zero, show (MajLit.pos j : MajLit n) ≠ .const true by simp,
        ↓reduceIte]
      have hsum :
          (∑ i : Fin n,
            (((rest.count (.pos i) + if j = i then 1 else 0 : Nat) : Int) -
              (rest.count (.neg i) : Int)) * bitInt (x i)) =
          (∑ i : Fin n, ((rest.count (.pos i) : Int) - (rest.count (.neg i) : Int)) *
            bitInt (x i)) + bitInt (x j) := by
        have hstep : ∀ i : Fin n,
            (((rest.count (.pos i) + if j = i then 1 else 0 : Nat) : Int) -
              (rest.count (.neg i) : Int)) * bitInt (x i) =
            ((rest.count (.pos i) : Int) - (rest.count (.neg i) : Int)) * bitInt (x i) +
              if j = i then bitInt (x i) else 0 := by
          intro i; split_ifs <;> push_cast <;> ring
        rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_add_distrib]
        simp
      rw [hsum]
      cases hx : x j
      · have hev : (MajLit.pos j).eval x = false := by simp [MajLit.eval, hx]
        have hbx : bitInt false = 0 := rfl
        simp only [hev, Bool.false_eq_true, ↓reduceIte]
        rw [ih, hbx]; ring
      · have hev : (MajLit.pos j).eval x = true := by simp [MajLit.eval, hx]
        have hbx : bitInt true = 1 := rfl
        simp only [hev, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [ih, hbx]; ring
    | neg j =>
      have hpos : ∀ i : Fin n,
          (if (MajLit.neg j : MajLit n) = MajLit.pos i then 1 else 0) = 0 := by
        intro i; simp
      have hneg : ∀ i : Fin n,
          (if (MajLit.neg j : MajLit n) = MajLit.neg i then 1 else 0) = if j = i then 1 else 0 := by
        intro i; simp
      simp only [hpos, hneg, Nat.add_zero, show (MajLit.neg j : MajLit n) ≠ .const true by simp,
        ↓reduceIte]
      have hsum1 :
          (∑ i : Fin n,
            ((rest.count (.pos i) : Int) -
              ((rest.count (.neg i) + if j = i then 1 else 0 : Nat) : Int)) * bitInt (x i)) =
          (∑ i : Fin n, ((rest.count (.pos i) : Int) - (rest.count (.neg i) : Int)) *
            bitInt (x i)) - bitInt (x j) := by
        have hstep : ∀ i : Fin n,
            ((rest.count (.pos i) : Int) -
              ((rest.count (.neg i) + if j = i then 1 else 0 : Nat) : Int)) * bitInt (x i) =
            ((rest.count (.pos i) : Int) - (rest.count (.neg i) : Int)) * bitInt (x i) -
              if j = i then bitInt (x i) else 0 := by
          intro i; split_ifs <;> push_cast <;> ring
        rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_sub_distrib]
        simp
      have hsum2 :
          (∑ i : Fin n, ((rest.count (.neg i) + if j = i then 1 else 0 : Nat) : Int)) =
          (∑ i : Fin n, (rest.count (.neg i) : Int)) + 1 := by
        have hstep : ∀ i : Fin n,
            ((rest.count (.neg i) + if j = i then 1 else 0 : Nat) : Int) =
            (rest.count (.neg i) : Int) + if j = i then 1 else 0 := by
          intro i; split_ifs <;> push_cast <;> ring
        rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_add_distrib]
        simp
      rw [hsum1, hsum2]
      cases hx : x j
      · have hev : (MajLit.neg j).eval x = true := by simp [MajLit.eval, hx]
        have hbx : bitInt false = 0 := rfl
        simp only [hev, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [ih, hbx]; ring
      · have hev : (MajLit.neg j).eval x = false := by simp [MajLit.eval, hx]
        have hbx : bitInt true = 1 := rfl
        simp only [hev, Bool.false_eq_true, ↓reduceIte]
        rw [ih, hbx]; ring
    | const b =>
      have hpos : ∀ i : Fin n,
          (if (MajLit.const b : MajLit n) = MajLit.pos i then 1 else 0) = 0 := by
        intro i; simp
      have hneg : ∀ i : Fin n,
          (if (MajLit.const b : MajLit n) = MajLit.neg i then 1 else 0) = 0 := by
        intro i; simp
      simp only [hpos, hneg, Nat.add_zero]
      cases b
      · have hev : (MajLit.const false : MajLit n).eval x = false := rfl
        simp only [hev, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · have hev : (MajLit.const true : MajLit n).eval x = true := rfl
        simp only [hev, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [ih]; ring

/-- **Exact simulation of `UnweightedMajGate` by `LTFGate` (`unweightedMaj_to_ltfGate`):**
every unweighted majority gate `u` is computed identically by `u.toLTFGate`. -/
theorem unweightedMaj_to_ltfGate {n : Nat} (u : UnweightedMajGate n) (x : BoolVec n) :
    u.toLTFGate.eval x = u.eval x := by
  unfold LTFGate.eval UnweightedMajGate.eval
  rw [ltfGate_weightedSum_eq_sum]
  have hcnt := list_filter_majLit_eq u.wires x
  unfold UnweightedMajGate.toLTFGate
  simp only
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> omega

private theorem list_count_pos_neg_sum_le {n : Nat} (l : List (MajLit n)) :
    (∑ i : Fin n, (l.count (.pos i) + l.count (.neg i))) + l.count (.const true) ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.count_cons, beq_iff_eq]
    cases a with
    | pos j =>
      have hstep :
          (∑ i : Fin n, ((rest.count (.pos i) + if (MajLit.pos j : MajLit n) = .pos i then 1 else 0) +
            (rest.count (.neg i) + if (MajLit.pos j : MajLit n) = .neg i then 1 else 0))) =
          (∑ i : Fin n, (rest.count (.pos i) + rest.count (.neg i))) + 1 := by
        have hpt : ∀ i : Fin n,
            ((rest.count (.pos i) + if (MajLit.pos j : MajLit n) = .pos i then 1 else 0) +
              (rest.count (.neg i) + if (MajLit.pos j : MajLit n) = .neg i then 1 else 0)) =
            (rest.count (.pos i) + rest.count (.neg i)) + if j = i then 1 else 0 := by
          intro i
          by_cases h : j = i
          · simp [h]; omega
          · simp [h]
        rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
        simp
      rw [hstep]
      simp only [show (MajLit.pos j : MajLit n) ≠ .const true by simp, ↓reduceIte, Nat.add_zero]
      omega
    | neg j =>
      have hstep :
          (∑ i : Fin n, ((rest.count (.pos i) + if (MajLit.neg j : MajLit n) = .pos i then 1 else 0) +
            (rest.count (.neg i) + if (MajLit.neg j : MajLit n) = .neg i then 1 else 0))) =
          (∑ i : Fin n, (rest.count (.pos i) + rest.count (.neg i))) + 1 := by
        have hpt : ∀ i : Fin n,
            ((rest.count (.pos i) + if (MajLit.neg j : MajLit n) = .pos i then 1 else 0) +
              (rest.count (.neg i) + if (MajLit.neg j : MajLit n) = .neg i then 1 else 0)) =
            (rest.count (.pos i) + rest.count (.neg i)) + if j = i then 1 else 0 := by
          intro i
          by_cases h : j = i
          · simp [h]; omega
          · simp [h]
        rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
        simp
      rw [hstep]
      simp only [show (MajLit.neg j : MajLit n) ≠ .const true by simp, ↓reduceIte, Nat.add_zero]
      omega
    | const b =>
      have hstep :
          (∑ i : Fin n,
            ((rest.count (.pos i) + if (MajLit.const b : MajLit n) = .pos i then 1 else 0) +
              (rest.count (.neg i) + if (MajLit.const b : MajLit n) = .neg i then 1 else 0))) =
          ∑ i : Fin n, (rest.count (.pos i) + rest.count (.neg i)) := by
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hstep]
      cases b <;> simp <;> omega

/-- Weight bounds for `u.toLTFGate`: both `weightSum` and `maxWeight` are bounded linearly by
the fan-in `u.wires.length`. -/
theorem unweightedMaj_to_ltfGate_weights {n : Nat} (u : UnweightedMajGate n) :
    u.toLTFGate.weightSum ≤ u.wires.length ∧ ltfMaxWeight u.toLTFGate ≤ u.wires.length + 1 := by
  have hsum := list_count_pos_neg_sum_le u.wires
  have hwSum : u.toLTFGate.weightSum ≤ u.wires.length := by
    rw [ltfGate_weightSum_eq_sum]
    refine le_trans ?_ (Nat.le_trans (Nat.le_add_right _ _) hsum)
    refine Finset.sum_le_sum fun i _ => ?_
    unfold UnweightedMajGate.toLTFGate
    simp only
    omega
  refine ⟨hwSum, (ltfMaxWeight_le_iff u.toLTFGate _).mpr ⟨fun i => ?_, ?_⟩⟩
  · have hle := Finset.single_le_sum (f := fun j : Fin n => (u.toLTFGate.weights j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← ltfGate_weightSum_eq_sum] at hle
    omega
  · unfold UnweightedMajGate.toLTFGate
    simp only
    have hneg : ∑ i : Fin n, u.wires.count (.neg i) ≤
        ∑ i : Fin n, (u.wires.count (.pos i) + u.wires.count (.neg i)) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left _ _
    have hnegCast : (∑ i : Fin n, ((u.wires.count (.neg i) : Nat) : Int)) =
        ((∑ i : Fin n, u.wires.count (.neg i) : Nat) : Int) := by push_cast; rfl
    rw [hnegCast]
    omega

/-! ## Section 2: Depth-`d` Threshold Circuits (`LT_d` and `\widehat{LT}_d`) -/

/-- Concatenate two Boolean vectors of lengths `a` and `b`. -/
def appendBoolVec {a b : Nat} (u : BoolVec a) (v : BoolVec b) : BoolVec (a + b) :=
  fun i => if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩

/-- A leveled DAG of `d` layers of arbitrary real-weighted linear threshold gates (`LT_d`),
indexed by the total number of wires `tw` (inputs plus gates). Layer `0` holds the `n` input
wires; each added layer reads all wires of all earlier layers. -/
inductive LayeredRealTC (n : Nat) : Nat → Nat → Type where
  -- Input layer with `n` variables.
  | inputs : LayeredRealTC n 0 n
  -- Append a new layer of `w` real-weighted threshold gates reading all prior wires.
  | addLayer {d tw : Nat} (prev : LayeredRealTC n d tw) (w : Nat)
      (gates : Fin w → RealLTF tw) : LayeredRealTC n (d + 1) (tw + w)

/-- Total number of threshold gates in a `LayeredRealTC`. -/
def LayeredRealTC.gateCount {n d tw : Nat} : LayeredRealTC n d tw → Nat
  | .inputs => 0
  | .addLayer prev w _ => prev.gateCount + w

/-- Exact relation between total wires `tw` and `gateCount`: `tw = n + C.gateCount`. -/
theorem LayeredRealTC.totalWires_eq {n d tw : Nat} (C : LayeredRealTC n d tw) :
    tw = n + C.gateCount := by
  induction C with
  | inputs => simp [LayeredRealTC.gateCount]
  | addLayer prev w _ ih =>
    simp [LayeredRealTC.gateCount, ih, Nat.add_assoc]

/-- Evaluate all `tw` wires of a `LayeredRealTC` on input `x`. -/
noncomputable def LayeredRealTC.evalWires {n d tw : Nat} :
    LayeredRealTC n d tw → BoolVec n → BoolVec tw
  | .inputs, x => x
  | .addLayer prev _ gates, x =>
      let prevVals := prev.evalWires x
      appendBoolVec prevVals (fun j => (gates j).eval prevVals)

/-- A single-output depth-`(d + 1)` real-weighted threshold circuit (`LT_{d+1}`). -/
structure RealThreshCircuit (n d : Nat) where
  -- Total wires in the lower `d` layers.
  totalWires : Nat
  -- Lower `d` layers of real-weighted threshold gates.
  base : LayeredRealTC n d totalWires
  -- Output real-weighted threshold gate (bringing total depth to `d + 1`).
  top : RealLTF totalWires

/-- Evaluate a `RealThreshCircuit` of depth `d + 1` on `x`. -/
noncomputable def RealThreshCircuit.eval {n d : Nat} (C : RealThreshCircuit n d) (x : BoolVec n) :
    Bool :=
  C.top.eval (C.base.evalWires x)

/-- Total gate count of a `RealThreshCircuit` (base gates plus the output gate). -/
def RealThreshCircuit.size {n d : Nat} (C : RealThreshCircuit n d) : Nat :=
  C.base.gateCount + 1

/-- A leveled DAG of `d` layers of integer-weighted linear threshold gates (`\widehat{LT}_d` when
weights are polynomially bounded), indexed by total wire count `tw`. -/
inductive LayeredIntTC (n : Nat) : Nat → Nat → Type where
  -- Input layer with `n` variables.
  | inputs : LayeredIntTC n 0 n
  -- Append a new layer of `w` integer-weighted threshold gates reading all prior wires.
  | addLayer {d tw : Nat} (prev : LayeredIntTC n d tw) (w : Nat)
      (gates : Fin w → LTFGate tw) : LayeredIntTC n (d + 1) (tw + w)

/-- Total number of gates in a `LayeredIntTC`. -/
def LayeredIntTC.gateCount {n d tw : Nat} : LayeredIntTC n d tw → Nat
  | .inputs => 0
  | .addLayer prev w _ => prev.gateCount + w

/-- Exact wire-count identity `tw = n + C.gateCount`. -/
theorem LayeredIntTC.totalWires_eq {n d tw : Nat} (C : LayeredIntTC n d tw) :
    tw = n + C.gateCount := by
  induction C with
  | inputs => simp [LayeredIntTC.gateCount]
  | addLayer prev w _ ih =>
    simp [LayeredIntTC.gateCount, ih, Nat.add_assoc]

/-- Maximum weight/threshold magnitude across all gates of a `LayeredIntTC`. -/
def LayeredIntTC.maxWeight {n d tw : Nat} : LayeredIntTC n d tw → Nat
  | .inputs => 0
  | .addLayer prev _ gates => max prev.maxWeight (Finset.univ.sup fun j => ltfMaxWeight (gates j))

/-- Evaluate all `tw` wires of a `LayeredIntTC` on input `x`. -/
def LayeredIntTC.evalWires {n d tw : Nat} :
    LayeredIntTC n d tw → BoolVec n → BoolVec tw
  | .inputs, x => x
  | .addLayer prev _ gates, x =>
      let prevVals := prev.evalWires x
      appendBoolVec prevVals (fun j => (gates j).eval prevVals)

/-- A single-output depth-`(d + 1)` integer-weighted threshold circuit. -/
structure IntThreshCircuit (n d : Nat) where
  -- Total wires in the lower `d` layers.
  totalWires : Nat
  -- Lower `d` layers of integer-weighted threshold gates.
  base : LayeredIntTC n d totalWires
  -- Output integer-weighted threshold gate.
  top : LTFGate totalWires

/-- Evaluate an `IntThreshCircuit` on `x`. -/
def IntThreshCircuit.eval {n d : Nat} (C : IntThreshCircuit n d) (x : BoolVec n) : Bool :=
  C.top.eval (C.base.evalWires x)

/-- Total gate count of an `IntThreshCircuit`. -/
def IntThreshCircuit.size {n d : Nat} (C : IntThreshCircuit n d) : Nat :=
  C.base.gateCount + 1

/-- Maximum absolute weight/threshold across all gates of an `IntThreshCircuit`. -/
def IntThreshCircuit.maxWeight {n d : Nat} (C : IntThreshCircuit n d) : Nat :=
  max C.base.maxWeight (ltfMaxWeight C.top)

/-- Embed a `LayeredIntTC n d tw` into `LayeredRealTC n d tw` preserving wire count and semantics. -/
def LayeredIntTC.toReal {n d tw : Nat} : LayeredIntTC n d tw → LayeredRealTC n d tw
  | .inputs => .inputs
  | .addLayer prev w gates => .addLayer prev.toReal w (fun j => ltfToReal (gates j))

/-- Gate count is preserved by `LayeredIntTC.toReal`. -/
theorem LayeredIntTC.toReal_gateCount {n d tw : Nat} (C : LayeredIntTC n d tw) :
    C.toReal.gateCount = C.gateCount := by
  induction C with
  | inputs => rfl
  | addLayer prev w _ ih => simp [LayeredIntTC.toReal, LayeredRealTC.gateCount, LayeredIntTC.gateCount, ih]

/-- Wire evaluation is preserved by `LayeredIntTC.toReal`. -/
theorem LayeredIntTC.toReal_evalWires {n d tw : Nat} (C : LayeredIntTC n d tw) (x : BoolVec n) :
    C.toReal.evalWires x = C.evalWires x := by
  induction C with
  | inputs => rfl
  | addLayer prev w gates ih =>
    funext i
    simp only [LayeredIntTC.toReal, LayeredRealTC.evalWires, LayeredIntTC.evalWires, appendBoolVec]
    split_ifs with hi
    · exact congrFun ih ⟨i.val, hi⟩
    · rw [ih, ltfGate_toRealLTF_eval]

/-- Embed a single-output `IntThreshCircuit n d` into `RealThreshCircuit n d`. -/
def IntThreshCircuit.toReal {n d : Nat} (C : IntThreshCircuit n d) : RealThreshCircuit n d where
  totalWires := C.totalWires
  base := C.base.toReal
  top := ltfToReal C.top

/-- Exact semantic preservation of `IntThreshCircuit.toReal`. -/
theorem IntThreshCircuit.toReal_eval {n d : Nat} (C : IntThreshCircuit n d) (x : BoolVec n) :
    C.toReal.eval x = C.eval x := by
  unfold RealThreshCircuit.eval IntThreshCircuit.toReal IntThreshCircuit.eval
  dsimp only
  rw [C.base.toReal_evalWires, ltfGate_toRealLTF_eval]

/-- Size preservation of `IntThreshCircuit.toReal`. -/
theorem IntThreshCircuit.toReal_size {n d : Nat} (C : IntThreshCircuit n d) :
    C.toReal.size = C.size := by
  simp [RealThreshCircuit.size, IntThreshCircuit.toReal, IntThreshCircuit.size,
    LayeredIntTC.toReal_gateCount]

/-- A leveled DAG of `d` layers of pure unweighted majority gates (`\widehat{LT}_d`), indexed by
total wire count `tw`. -/
inductive LayeredMajTC (n : Nat) : Nat → Nat → Type where
  -- Input layer with `n` variables.
  | inputs : LayeredMajTC n 0 n
  -- Append a new layer of `w` unweighted majority gates reading all prior wires.
  | addLayer {d tw : Nat} (prev : LayeredMajTC n d tw) (w : Nat)
      (gates : Fin w → UnweightedMajGate tw) : LayeredMajTC n (d + 1) (tw + w)

/-- Total gates in a `LayeredMajTC`. -/
def LayeredMajTC.gateCount {n d tw : Nat} : LayeredMajTC n d tw → Nat
  | .inputs => 0
  | .addLayer prev w _ => prev.gateCount + w

/-- Total parallel wire count across all majority gates in a `LayeredMajTC`. -/
def LayeredMajTC.wireCount {n d tw : Nat} : LayeredMajTC n d tw → Nat
  | .inputs => 0
  | .addLayer prev _ gates => prev.wireCount + ∑ j, (gates j).wires.length

/-- Evaluate all `tw` wires of a `LayeredMajTC` on input `x`. -/
def LayeredMajTC.evalWires {n d tw : Nat} :
    LayeredMajTC n d tw → BoolVec n → BoolVec tw
  | .inputs, x => x
  | .addLayer prev _ gates, x =>
      let prevVals := prev.evalWires x
      appendBoolVec prevVals (fun j => (gates j).eval prevVals)

/-- A single-output depth-`(d + 1)` pure unweighted majority circuit (`\widehat{LT}_{d+1}`). -/
structure UnweightedMajCircuit (n d : Nat) where
  -- Total wires in the lower `d` layers.
  totalWires : Nat
  -- Lower `d` layers of unweighted majority gates.
  base : LayeredMajTC n d totalWires
  -- Output unweighted majority gate.
  top : UnweightedMajGate totalWires

/-- Evaluate an `UnweightedMajCircuit` on `x`. -/
def UnweightedMajCircuit.eval {n d : Nat} (C : UnweightedMajCircuit n d) (x : BoolVec n) : Bool :=
  C.top.eval (C.base.evalWires x)

/-- Total gate count of an `UnweightedMajCircuit`. -/
def UnweightedMajCircuit.size {n d : Nat} (C : UnweightedMajCircuit n d) : Nat :=
  C.base.gateCount + 1

/-- Total parallel wire count of an `UnweightedMajCircuit`. -/
def UnweightedMajCircuit.wireCount {n d : Nat} (C : UnweightedMajCircuit n d) : Nat :=
  C.base.wireCount + C.top.wires.length

/-- Compile a `LayeredIntTC n d tw` into an exact-depth `LayeredMajTC n d tw` by replacing every
integer threshold gate with its equivalent unweighted majority gate. -/
def LayeredIntTC.toUnweightedMaj {n d tw : Nat} : LayeredIntTC n d tw → LayeredMajTC n d tw
  | .inputs => .inputs
  | .addLayer prev w gates => .addLayer prev.toUnweightedMaj w (fun j => ltfToUnweightedMaj (gates j))

/-- Gate count preservation of `LayeredIntTC.toUnweightedMaj`. -/
theorem LayeredIntTC.toUnweightedMaj_gateCount {n d tw : Nat} (C : LayeredIntTC n d tw) :
    C.toUnweightedMaj.gateCount = C.gateCount := by
  induction C with
  | inputs => rfl
  | addLayer prev w _ ih =>
    simp [LayeredIntTC.toUnweightedMaj, LayeredMajTC.gateCount, LayeredIntTC.gateCount, ih]

/-- Semantic preservation of `LayeredIntTC.toUnweightedMaj`. -/
theorem LayeredIntTC.toUnweightedMaj_evalWires {n d tw : Nat} (C : LayeredIntTC n d tw)
    (x : BoolVec n) :
    C.toUnweightedMaj.evalWires x = C.evalWires x := by
  induction C with
  | inputs => rfl
  | addLayer prev w gates ih =>
    funext i
    simp only [LayeredIntTC.toUnweightedMaj, LayeredMajTC.evalWires, LayeredIntTC.evalWires,
      appendBoolVec]
    split_ifs with hi
    · exact congrFun ih ⟨i.val, hi⟩
    · rw [ih, ltfGate_to_unweightedMaj]

/-- Parallel wire count bound for `LayeredIntTC.toUnweightedMaj`: each gate expands to at most
`4 * tw * maxWeight + 2 * maxWeight + 1` parallel wires. -/
theorem LayeredIntTC.toUnweightedMaj_wireCount_le {n d tw : Nat} (C : LayeredIntTC n d tw) :
    C.toUnweightedMaj.wireCount ≤
      C.gateCount * (4 * tw * C.maxWeight + 2 * C.maxWeight + 1) := by
  induction C with
  | inputs => simp [LayeredIntTC.toUnweightedMaj, LayeredMajTC.wireCount, LayeredIntTC.gateCount]
  | addLayer prev w gates ih =>
    rename_i d' tw'
    simp only [LayeredIntTC.toUnweightedMaj, LayeredMajTC.wireCount, LayeredIntTC.gateCount,
      LayeredIntTC.maxWeight]
    have hprevM : prev.maxWeight ≤ max prev.maxWeight (Finset.univ.sup fun j => ltfMaxWeight (gates j)) :=
      Nat.le_max_left _ _
    have hprevW : tw' ≤ tw' + w := Nat.le_add_right _ _
    have hprev : prev.toUnweightedMaj.wireCount ≤
        prev.gateCount * (4 * (tw' + w) *
          max prev.maxWeight (Finset.univ.sup fun j => ltfMaxWeight (gates j)) +
          2 * max prev.maxWeight (Finset.univ.sup fun j => ltfMaxWeight (gates j)) + 1) := by
      refine le_trans ih (Nat.mul_le_mul_left _ ?_)
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hprevW) hprevM
      omega
    have hgate : ∀ j : Fin w,
        (ltfToUnweightedMaj (gates j)).wires.length ≤
        4 * (tw' + w) *
          max prev.maxWeight (Finset.univ.sup fun k => ltfMaxWeight (gates k)) +
          2 * max prev.maxWeight (Finset.univ.sup fun k => ltfMaxWeight (gates k)) + 1 := by
      intro j
      have hlen := ltfToUnweightedMaj_length_le (gates j)
      have hjM : ltfMaxWeight (gates j) ≤
          max prev.maxWeight (Finset.univ.sup fun k => ltfMaxWeight (gates k)) :=
        le_trans (Finset.le_sup (f := fun k => ltfMaxWeight (gates k)) (Finset.mem_univ j))
          (Nat.le_max_right _ _)
      have hwSum : (gates j).weightSum ≤ tw' * ltfMaxWeight (gates j) := by
        rw [ltfGate_weightSum_eq_sum]
        calc ∑ i : Fin tw', ((gates j).weights i).natAbs
            ≤ ∑ _i : Fin tw', ltfMaxWeight (gates j) :=
              Finset.sum_le_sum fun i _ => ltf_weight_natAbs_le_maxWeight (gates j) i
          _ = tw' * ltfMaxWeight (gates j) := by simp
      have hth := ltf_threshold_natAbs_le_maxWeight (gates j)
      have hmul : 4 * (tw' * ltfMaxWeight (gates j)) ≤
          4 * (tw' + w) *
            max prev.maxWeight (Finset.univ.sup fun k => ltfMaxWeight (gates k)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hprevW hjM)
      omega
    have hsumL :
        (∑ j : Fin w, (ltfToUnweightedMaj (gates j)).wires.length) ≤
        w * (4 * (tw' + w) *
          max prev.maxWeight (Finset.univ.sup fun k => ltfMaxWeight (gates k)) +
          2 * max prev.maxWeight (Finset.univ.sup fun k => ltfMaxWeight (gates k)) + 1) := by
      calc _ ≤ ∑ _j : Fin w, (4 * (tw' + w) *
                max prev.maxWeight (Finset.univ.sup fun k => ltfMaxWeight (gates k)) +
                2 * max prev.maxWeight (Finset.univ.sup fun k => ltfMaxWeight (gates k)) + 1) :=
              Finset.sum_le_sum fun j _ => hgate j
        _ = _ := by simp
    rw [Nat.add_mul]
    exact Nat.add_le_add hprev hsumL

/-- Compile a single-output `IntThreshCircuit n d` into an exact-depth `UnweightedMajCircuit n d`
with polynomial parallel wire blowup. -/
def IntThreshCircuit.toUnweightedMaj {n d : Nat} (C : IntThreshCircuit n d) :
    UnweightedMajCircuit n d where
  totalWires := C.totalWires
  base := C.base.toUnweightedMaj
  top := ltfToUnweightedMaj C.top

/-- Exact semantic preservation of `IntThreshCircuit.toUnweightedMaj`. -/
theorem IntThreshCircuit.toUnweightedMaj_eval {n d : Nat} (C : IntThreshCircuit n d)
    (x : BoolVec n) : C.toUnweightedMaj.eval x = C.eval x := by
  unfold UnweightedMajCircuit.eval IntThreshCircuit.toUnweightedMaj IntThreshCircuit.eval
  dsimp only
  rw [C.base.toUnweightedMaj_evalWires, ltfGate_to_unweightedMaj]

/-- Size and parallel wire bounds for `IntThreshCircuit.toUnweightedMaj`. -/
theorem IntThreshCircuit.toUnweightedMaj_bounds {n d : Nat} (C : IntThreshCircuit n d) :
    C.toUnweightedMaj.size = C.size ∧
      C.toUnweightedMaj.wireCount ≤
        C.size * (4 * (n + C.size) * C.maxWeight + 2 * C.maxWeight + 1) := by
  refine ⟨by simp [UnweightedMajCircuit.size, IntThreshCircuit.toUnweightedMaj,
      IntThreshCircuit.size, LayeredIntTC.toUnweightedMaj_gateCount], ?_⟩
  unfold UnweightedMajCircuit.wireCount IntThreshCircuit.toUnweightedMaj
  dsimp only
  have hbase := C.base.toUnweightedMaj_wireCount_le
  have hbw : C.totalWires = n + C.base.gateCount := C.base.totalWires_eq
  have hsz : C.size = C.base.gateCount + 1 := rfl
  have hM1 : C.base.maxWeight ≤ C.maxWeight := Nat.le_max_left _ _
  have hM2 : ltfMaxWeight C.top ≤ C.maxWeight := Nat.le_max_right _ _
  have hbase' : C.base.toUnweightedMaj.wireCount ≤
      C.base.gateCount * (4 * (n + C.size) * C.maxWeight + 2 * C.maxWeight + 1) := by
    refine le_trans hbase (Nat.mul_le_mul_left _ ?_)
    have h1 : 4 * C.totalWires * C.base.maxWeight ≤ 4 * (n + C.size) * C.maxWeight :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hM1
    omega
  have htop : (ltfToUnweightedMaj C.top).wires.length ≤
      4 * (n + C.size) * C.maxWeight + 2 * C.maxWeight + 1 := by
    have hlen := ltfToUnweightedMaj_length_le C.top
    have hwSum : C.top.weightSum ≤ C.totalWires * ltfMaxWeight C.top := by
      rw [ltfGate_weightSum_eq_sum]
      calc ∑ i : Fin C.totalWires, (C.top.weights i).natAbs
          ≤ ∑ _i : Fin C.totalWires, ltfMaxWeight C.top :=
            Finset.sum_le_sum fun i _ => ltf_weight_natAbs_le_maxWeight C.top i
        _ = C.totalWires * ltfMaxWeight C.top := by simp
    have hth := ltf_threshold_natAbs_le_maxWeight C.top
    have h1 : 4 * (C.totalWires * ltfMaxWeight C.top) ≤ 4 * (n + C.size) * C.maxWeight := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) hM2)
    omega
  rw [hsz, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hbase' htop

/-- Non-uniform depth-1 arbitrary-real-weight threshold class `LT_1` over binary words. -/
def InLT1 (L : Word → Bool) : Prop :=
  ∀ n : Nat, ∃ g : RealLTF n, ∀ x ∈ wordsOfLen n, g.eval (wordAssignment x) = L x

/-- Non-uniform depth-1 polynomial-weight threshold class `\widehat{LT}_1` over binary words. -/
def InHatLT1 (L : Word → Bool) : Prop :=
  ∃ (A k : Nat), ∀ n : Nat, ∃ g : LTFGate n,
    ltfMaxWeight g ≤ A * (n + 2) ^ k ∧ ∀ x ∈ wordsOfLen n, g.eval (wordAssignment x) = L x

/-- Non-uniform depth-1 polynomial-fan-in unweighted majority class over binary words. -/
def InUnweightedMaj1 (L : Word → Bool) : Prop :=
  ∃ (A k : Nat), ∀ n : Nat, ∃ u : UnweightedMajGate n,
    u.wires.length ≤ A * (n + 2) ^ k ∧ ∀ x ∈ wordsOfLen n, u.eval (wordAssignment x) = L x

/-- Exact equality of depth-1 polynomial-weight threshold gates and polynomial-fan-in unweighted
majority gates: `InHatLT1 L ↔ InUnweightedMaj1 L`. -/
theorem inHatLT1_iff_inUnweightedMaj1 (L : Word → Bool) :
    InHatLT1 L ↔ InUnweightedMaj1 L := by
  constructor
  · rintro ⟨A, k, h⟩
    refine ⟨6 * A + 1, k + 1, fun n => ?_⟩
    obtain ⟨g, hW, hev⟩ := h n
    refine ⟨(ltfToUnweightedMaj g), ?_, fun x hx => by rw [ltfGate_to_unweightedMaj, hev x hx]⟩
    have hlen := ltfToUnweightedMaj_length_le g
    have hwSum : g.weightSum ≤ n * ltfMaxWeight g := by
      rw [ltfGate_weightSum_eq_sum]
      calc ∑ i : Fin n, (g.weights i).natAbs
          ≤ ∑ _i : Fin n, ltfMaxWeight g := Finset.sum_le_sum fun i _ => ltf_weight_natAbs_le_maxWeight g i
        _ = n * ltfMaxWeight g := by simp
    have hth := ltf_threshold_natAbs_le_maxWeight g
    have hpow : 1 ≤ (n + 2) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hmul : (4 * n + 2) * ltfMaxWeight g ≤ 6 * A * (n + 2) ^ (k + 1) := by
      calc (4 * n + 2) * ltfMaxWeight g
          ≤ (6 * (n + 2)) * (A * (n + 2) ^ k) := Nat.mul_le_mul (by omega) hW
        _ = 6 * A * (n + 2) ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have hcomb : 4 * g.weightSum + 2 * g.threshold.natAbs ≤ (4 * n + 2) * ltfMaxWeight g := by
      calc 4 * g.weightSum + 2 * g.threshold.natAbs
          ≤ 4 * (n * ltfMaxWeight g) + 2 * ltfMaxWeight g :=
            Nat.add_le_add (Nat.mul_le_mul_left 4 hwSum) (Nat.mul_le_mul_left 2 hth)
        _ = (4 * n + 2) * ltfMaxWeight g := by ring
    have hadd : 6 * A * (n + 2) ^ (k + 1) + 1 ≤ (6 * A + 1) * (n + 2) ^ (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  · rintro ⟨A, k, h⟩
    refine ⟨A + 1, k, fun n => ?_⟩
    obtain ⟨u, hlen, hev⟩ := h n
    refine ⟨u.toLTFGate, ?_, fun x hx => by rw [unweightedMaj_to_ltfGate, hev x hx]⟩
    have hW := (unweightedMaj_to_ltfGate_weights u).2
    have hpow : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Non-uniform depth-`(d + 1)` polynomial-size arbitrary-real-weight threshold class `LT_{d+1}`. -/
def InLTd (d : Nat) (L : Word → Bool) : Prop :=
  ∃ (A k : Nat), ∀ n : Nat, ∃ C : RealThreshCircuit n d,
    C.size ≤ A * (n + 2) ^ k ∧ ∀ x ∈ wordsOfLen n, C.eval (wordAssignment x) = L x

/-- Non-uniform depth-`(d + 1)` polynomial-size polynomial-weight threshold class
`\widehat{LT}_{d+1}` (equivalently polynomial-size unweighted majority circuits). -/
def InHatLTd (d : Nat) (L : Word → Bool) : Prop :=
  ∃ (A k : Nat), ∀ n : Nat, ∃ C : IntThreshCircuit n d,
    C.size ≤ A * (n + 2) ^ k ∧ C.maxWeight ≤ A * (n + 2) ^ k ∧
      ∀ x ∈ wordsOfLen n, C.eval (wordAssignment x) = L x

/-- Non-uniform depth-`(d + 1)` polynomial-wire unweighted majority circuit class. -/
def InUnweightedMajDepth (d : Nat) (L : Word → Bool) : Prop :=
  ∃ (A k : Nat), ∀ n : Nat, ∃ C : UnweightedMajCircuit n d,
    C.size ≤ A * (n + 2) ^ k ∧ C.wireCount ≤ A * (n + 2) ^ k ∧
      ∀ x ∈ wordsOfLen n, C.eval (wordAssignment x) = L x

/-- Every language in `\widehat{LT}_{d+1}` lies in `LT_{d+1}`. -/
theorem inHatLTd_subset_inLTd {d : Nat} {L : Word → Bool} (h : InHatLTd d L) : InLTd d L := by
  obtain ⟨A, k, hC⟩ := h
  refine ⟨A, k, fun n => ?_⟩
  obtain ⟨C, hsz, _, hev⟩ := hC n
  exact ⟨C.toReal, by rw [C.toReal_size]; exact hsz, fun x hx => by rw [C.toReal_eval, hev x hx]⟩

/-- Every language in `\widehat{LT}_{d+1}` is computed by a polynomial-wire depth-`(d+1)`
unweighted majority circuit (`InHatLTd d L → InUnweightedMajDepth d L`). -/
theorem inHatLTd_implies_inUnweightedMajDepth {d : Nat} {L : Word → Bool} (h : InHatLTd d L) :
    InUnweightedMajDepth d L := by
  obtain ⟨A, k, hC⟩ := h
  refine ⟨7 * (A + 1) ^ 3 + 1, 3 * k + 1, fun n => ?_⟩
  obtain ⟨C, hsz, hW, hev⟩ := hC n
  refine ⟨C.toUnweightedMaj, ?_, ?_, fun x hx => by rw [C.toUnweightedMaj_eval, hev x hx]⟩
  · rw [(C.toUnweightedMaj_bounds).1]
    have hpow : (n + 2) ^ k ≤ (n + 2) ^ (3 * k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hA : A ≤ 7 * (A + 1) ^ 3 + 1 := by
      have h1 : A + 1 ≤ (A + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (A + 1)
      omega
    exact Nat.le_trans hsz (Nat.mul_le_mul hA hpow)
  · have hwc := (C.toUnweightedMaj_bounds).2
    set P := (n + 2) ^ k with hPdef
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hnP : n ≤ (n + 2) * P := by
      calc n ≤ n + 2 := by omega
        _ = (n + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + 2) * P := Nat.mul_le_mul_left _ hP1
    have hsz' : C.size ≤ (A + 1) * (n + 2) * P := by
      calc C.size ≤ A * P := hsz
        _ ≤ (A + 1) * 1 * P := by nlinarith
        _ ≤ (A + 1) * (n + 2) * P := by nlinarith
    have hnS : n + C.size ≤ (A + 1) * (n + 2) * P := by
      have : n + A * P ≤ (A + 1) * (n + 2) * P := by nlinarith
      omega
    have hinner : 4 * (n + C.size) * C.maxWeight + 2 * C.maxWeight + 1 ≤
        (7 * (A + 1) ^ 2 + 1) * (n + 2) * P ^ 2 := by
      have h1 : 4 * (n + C.size) * C.maxWeight ≤ 4 * ((A + 1) * (n + 2) * P) * (A * P) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hnS) hW
      have h2 : 4 * ((A + 1) * (n + 2) * P) * (A * P) ≤ 4 * (A + 1) ^ 2 * (n + 2) * P ^ 2 := by
        nlinarith
      have h3 : 2 * C.maxWeight ≤ 2 * (A + 1) ^ 2 * (n + 2) * P ^ 2 := by
        have hA2 : A ≤ (A + 1) ^ 2 := by nlinarith
        have hP2 : P ≤ (n + 2) * P ^ 2 := by nlinarith
        have := Nat.mul_le_mul hA2 hP2
        nlinarith
      have h4 : 1 ≤ (n + 2) * P ^ 2 := by nlinarith
      nlinarith
    have hprod : C.size * (4 * (n + C.size) * C.maxWeight + 2 * C.maxWeight + 1) ≤
        (A * P) * ((7 * (A + 1) ^ 2 + 1) * (n + 2) * P ^ 2) :=
      Nat.mul_le_mul hsz hinner
    have hpow3 : P * ((n + 2) * P ^ 2) = (n + 2) ^ (3 * k + 1) := by
      rw [hPdef, show 3 * k + 1 = k + 1 + 2 * k by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one,
        Nat.mul_comm 2 k, Nat.pow_mul]
      ring
    have hcoef : A * (7 * (A + 1) ^ 2 + 1) ≤ 7 * (A + 1) ^ 3 + 1 := by nlinarith
    calc C.toUnweightedMaj.wireCount
        ≤ C.size * (4 * (n + C.size) * C.maxWeight + 2 * C.maxWeight + 1) := hwc
      _ ≤ (A * P) * ((7 * (A + 1) ^ 2 + 1) * (n + 2) * P ^ 2) := hprod
      _ = (A * (7 * (A + 1) ^ 2 + 1)) * (P * ((n + 2) * P ^ 2)) := by ring
      _ = (A * (7 * (A + 1) ^ 2 + 1)) * (n + 2) ^ (3 * k + 1) := by rw [hpow3]
      _ ≤ (7 * (A + 1) ^ 3 + 1) * (n + 2) ^ (3 * k + 1) := Nat.mul_le_mul_right _ hcoef

/-- Every language in `\widehat{LT}_1` lies in `LT_1`. -/
theorem inHatLT1_subset_inLT1 {L : Word → Bool} (h : InHatLT1 L) : InLT1 L := by
  obtain ⟨_, _, hG⟩ := h
  intro n
  obtain ⟨g, _, hev⟩ := hG n
  exact ⟨(ltfToReal g), fun x hx => by rw [ltfGate_toRealLTF_eval, hev x hx]⟩

/-! ## Section 3: Hadamard's Determinant Inequality -/

/-- **Hadamard's Determinant Inequality (`hadamard_det_sq_le`):** for every real `m × m` matrix
`A`, `(det A)^2 ≤ ∏_i ∑_j A_{i,j}^2`. -/
theorem hadamard_det_sq_le {m : Nat} (A : Matrix (Fin m) (Fin m) ℝ) :
    (A.det) ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 := by
  have hdim : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m) :=
    ⟨finrank_euclideanSpace_fin⟩
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 (A i)
  have hdet_eq : b.toBasis.det v = A.det := by
    rw [← Matrix.det_transpose, b.toBasis.det_apply]
    congr 1
  have hvol : |A.det| ≤ ∏ i : Fin m, ‖v i‖ := by
    let o := b.toBasis.orientation
    have h1 := o.abs_volumeForm_apply_le v
    rw [o.volumeForm_robust' b v, hdet_eq] at h1
    exact h1
  have hnorm_sq : ∀ i : Fin m, ‖v i‖ ^ 2 = ∑ j : Fin m, (A i j) ^ 2 := by
    intro i
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [v, Real.norm_eq_abs, sq_abs]
  calc (A.det) ^ 2 = |A.det| ^ 2 := (sq_abs A.det).symm
    _ ≤ (∏ i : Fin m, ‖v i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hvol 2
    _ = ∏ i : Fin m, ‖v i‖ ^ 2 := (Finset.prod_pow _ _ _).symm
    _ = ∏ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 :=
        Finset.prod_congr rfl fun i _ => hnorm_sq i

/-- **Hadamard Bound for `{-1, 0, 1}` Integer Matrices (`int_matrix_det_sq_le_of_abs_le_one`):**
if every entry of `A : Matrix (Fin m) (Fin m) ℤ` satisfies `|A i j| ≤ 1`, then
`(A.det.natAbs) ^ 2 ≤ m ^ m`. -/
theorem int_matrix_det_sq_le_of_abs_le_one {m : Nat} (A : Matrix (Fin m) (Fin m) Int)
    (hA : ∀ i j, (A i j).natAbs ≤ 1) :
    (A.det.natAbs) ^ 2 ≤ m ^ m := by
  let AR : Matrix (Fin m) (Fin m) ℝ := A.map (Int.cast : Int → ℝ)
  have hdetCast : (A.det : ℝ) = AR.det := by
    simpa [AR] using (RingHom.map_det (Int.castRingHom ℝ) A)
  have hhad := hadamard_det_sq_le AR
  have hrow : ∀ i : Fin m, ∑ j : Fin m, (AR i j) ^ 2 ≤ (m : ℝ) := by
    intro i
    calc ∑ j : Fin m, (AR i j) ^ 2
        ≤ ∑ _j : Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := hA i j
          have h1 : (A i j) ^ 2 ≤ (1 : Int) := by
            have habs : (A i j) ^ 2 = ((A i j).natAbs : Int) ^ 2 := (Int.natAbs_sq (A i j)).symm
            rw [habs]
            have hle : ((A i j).natAbs : Int) ≤ 1 := by exact_mod_cast hj
            have hnn : (0 : Int) ≤ ((A i j).natAbs : Int) := Int.natCast_nonneg _
            nlinarith
          have h1R : ((A i j : ℝ)) ^ 2 ≤ (1 : ℝ) := by exact_mod_cast h1
          simpa [AR] using h1R
      _ = (m : ℝ) := by simp
  have hprod : (∏ i : Fin m, ∑ j : Fin m, (AR i j) ^ 2) ≤ (m : ℝ) ^ m := by
    calc (∏ i : Fin m, ∑ j : Fin m, (AR i j) ^ 2)
        ≤ ∏ _i : Fin m, (m : ℝ) := by
          gcongr with i _
          exact hrow i
      _ = (m : ℝ) ^ m := by simp
  have hreal : ((A.det.natAbs ^ 2 : Nat) : ℝ) ≤ ((m ^ m : Nat) : ℝ) := by
    have hsq : ((A.det.natAbs ^ 2 : Nat) : ℝ) = (AR.det) ^ 2 := by
      rw [← hdetCast]
      have hint : ((A.det.natAbs ^ 2 : Nat) : Int) = A.det ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      calc ((A.det.natAbs ^ 2 : Nat) : ℝ)
          = (((A.det.natAbs ^ 2 : Nat) : Int) : ℝ) := by norm_cast
        _ = ((A.det ^ 2 : Int) : ℝ) := by rw [hint]
        _ = (A.det : ℝ) ^ 2 := by push_cast; rfl
    rw [hsq]
    simpa using le_trans hhad hprod
  exact_mod_cast hreal

/-! ## Section 4: Muroga's Theorem (`2^{O(n log n)}` Integer Weight Bound) -/

/-- The signed homogeneous constraint row `a(x) ∈ {-1, 0, 1}^{n+1}` associated to a Boolean
function `f` at input `x`: `+(x_0, ..., x_{n-1}, 1)` when `f x = true`, and
`-(x_0, ..., x_{n-1}, 1)` when `f x = false`. -/
def constraintRowInt {n : Nat} (f : BoolVec n → Bool) (x : BoolVec n) : Fin (n + 1) → Int :=
  fun k =>
    let s : Int := if f x then 1 else -1
    if h : k.val < n then s * bitInt (x ⟨k.val, h⟩) else s

/-- Real-valued version of `constraintRowInt`. -/
noncomputable def constraintRowReal {n : Nat} (f : BoolVec n → Bool) (x : BoolVec n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k => (constraintRowInt f x k : ℝ)

/-- Every entry of `constraintRowInt f x` lies in `{-1, 0, 1}`. -/
theorem constraintRowInt_natAbs_le_one {n : Nat} (f : BoolVec n → Bool) (x : BoolVec n)
    (k : Fin (n + 1)) : (constraintRowInt f x k).natAbs ≤ 1 := by
  unfold constraintRowInt
  dsimp only
  by_cases h : k.val < n
  · simp only [h, ↓reduceDIte]
    cases f x <;> cases x ⟨k.val, h⟩ <;> decide
  · simp only [h, ↓reduceDIte]
    cases f x <;> decide

/-- The inner product `⟪constraintRowReal f x, v⟫` in `EuclideanSpace` equals the signed affine
evaluation `s(f x) * (∑_{i < n} v_i x_i + v_n)`. -/
theorem inner_constraintRowReal {n : Nat} (f : BoolVec n → Bool) (x : BoolVec n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (constraintRowReal f x) v =
      (if f x then (1 : ℝ) else -1) *
        ((∑ i : Fin n, v.ofLp ⟨i.val, by omega⟩ * bitReal (x i)) + v.ofLp ⟨n, by omega⟩) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, constraintRowReal]
  rw [Fin.sum_univ_castSucc]
  have hlast :
      v.ofLp (Fin.last n) * (constraintRowInt f x (Fin.last n) : ℝ) =
        (if f x then (1 : ℝ) else -1) * v.ofLp ⟨n, by omega⟩ := by
    unfold constraintRowInt
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    cases f x
    · simp [Fin.last]
    · simp [Fin.last]
  rw [hlast, mul_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold constraintRowInt
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
  have hcs : v.ofLp i.castSucc = v.ofLp ⟨i.val, by omega⟩ := rfl
  rw [hcs]
  cases f x
  · simp [bitInt_cast_real]
  · simp [bitInt_cast_real]

/-- The constraint vectors `{ constraintRowReal f x | x : BoolVec n }` always span the entire
space `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem span_constraintRowReal_eq_top {n : Nat} (f : BoolVec n → Bool) :
    Submodule.span ℝ (Set.range (constraintRowReal f)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hmem_last : b (Fin.last n) ∈ Submodule.span ℝ (Set.range (constraintRowReal f)) := by
    let x0 : BoolVec n := fun _ => false
    let s0 : ℝ := if f x0 then 1 else -1
    have hs0 : b (Fin.last n) = s0 • constraintRowReal f x0 := by
      ext k
      simp only [b, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul,
        constraintRowReal, constraintRowInt, x0, bitInt]
      by_cases hk : k.val < n
      · have hne : k ≠ Fin.last n := by intro heq; subst heq; simp at hk
        simp [hk, hne]
      · have heq : k = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        subst heq
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, PiLp.single_apply,
          ↓reduceIte, s0]
        cases f (fun _ => false) <;> norm_num
    rw [hs0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x0, rfl⟩)
  have hmem_basis : ∀ k : Fin (n + 1),
      b k ∈ Submodule.span ℝ (Set.range (constraintRowReal f)) := by
    intro k
    by_cases hk : k.val < n
    · let i0 : Fin n := ⟨k.val, hk⟩
      let xi : BoolVec n := fun j => decide (j = i0)
      let si : ℝ := if f xi then 1 else -1
      have hsi : b k = si • constraintRowReal f xi - b (Fin.last n) := by
        ext j
        simp only [b, EuclideanSpace.basisFun_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          constraintRowReal, constraintRowInt, xi, bitInt]
        by_cases hj : j.val < n
        · have hne_last : j ≠ Fin.last n := by intro h; subst h; simp at hj
          by_cases hjk : j = k
          · subst hjk
            have heqi : (⟨j.val, hj⟩ : Fin n) = i0 := Fin.ext rfl
            simp only [hj, ↓reduceDIte, heqi, decide_true, ↓reduceIte, PiLp.single_apply,
              hne_last, sub_zero, si]
            cases f (fun j_1 => decide (j_1 = i0)) <;> norm_num
          · have hnei : (⟨j.val, hj⟩ : Fin n) ≠ i0 := by
              intro h
              apply hjk
              exact Fin.ext (by simpa [i0] using congrArg Fin.val h)
            simp [hj, hnei, hjk, hne_last]
        · have heq_last : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          subst heq_last
          have hne_k : Fin.last n ≠ k := by intro h; rw [← h] at hk; simp at hk
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, PiLp.single_apply,
            hne_k, ↓reduceIte, si]
          cases f (fun j_1 => decide (j_1 = i0)) <;> norm_num
      rw [hsi]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨xi, rfl⟩)) hmem_last
    · have heq : k = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      rw [heq]
      exact hmem_last
  have hv : v = ∑ k : Fin (n + 1), v.ofLp k • b k := by
    ext j
    simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem_basis k)

/-- The set of tight inputs at `v` in the separating polytope `{ v | ∀ x, 1 ≤ ⟪a(x), v⟫ }`. -/
def tightSet {n : Nat} (f : BoolVec n → Bool) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  { w | ∃ x : BoolVec n, inner ℝ (constraintRowReal f x) v = 1 ∧ w = constraintRowReal f x }

/-- **Extreme-Point Rank-Raising Lemma (`exists_full_rank_tight_point`):** given any feasible
point `v` in `{ v | ∀ x, 1 ≤ ⟪a(x), v⟫ }`, there exists a feasible point `v*` whose tight
constraint rows span all of `ℝ^{n+1}`. -/
theorem exists_full_rank_tight_point {n : Nat} (f : BoolVec n → Bool)
    (v0 : EuclideanSpace ℝ (Fin (n + 1)))
    (hv0 : ∀ x : BoolVec n, 1 ≤ inner ℝ (constraintRowReal f x) v0) :
    ∃ v : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ x : BoolVec n, 1 ≤ inner ℝ (constraintRowReal f x) v) ∧
      Submodule.span ℝ (tightSet f v) = ⊤ := by
  suffices hrec : ∀ k : Nat, ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ x : BoolVec n, 1 ≤ inner ℝ (constraintRowReal f x) v) →
      (n + 1) - Module.finrank ℝ (Submodule.span ℝ (tightSet f v)) ≤ k →
      ∃ v' : EuclideanSpace ℝ (Fin (n + 1)),
        (∀ x : BoolVec n, 1 ≤ inner ℝ (constraintRowReal f x) v') ∧
        Submodule.span ℝ (tightSet f v') = ⊤ by
    exact hrec (n + 1) v0 hv0 (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro v hv hrank
    refine ⟨v, hv, ?_⟩
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
      finrank_euclideanSpace_fin
    have hge : n + 1 ≤ Module.finrank ℝ (Submodule.span ℝ (tightSet f v)) := by omega
    exact Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by rw [hdim]; exact hge))
  | succ k ih =>
    intro v hv hrank
    let W := Submodule.span ℝ (tightSet f v)
    by_cases htop : W = ⊤
    · exact ⟨v, hv, htop⟩
    · have hne_bot : Wᗮ ≠ ⊥ := by
        intro hbot
        apply htop
        rw [← Submodule.orthogonal_orthogonal W, hbot, Submodule.bot_orthogonal_eq_top]
      obtain ⟨d0, hd0_mem, hd0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hex_ne : ∃ x : BoolVec n, inner ℝ (constraintRowReal f x) d0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hd0_top : d0 ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
          rw [← span_constraintRowReal_eq_top f, Submodule.mem_orthogonal]
          intro u hu
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨x, rfl⟩
            exact hall x
          · simp
          · intro a b _ _ ha hb
            rw [inner_add_left, ha, hb, add_zero]
          · intro c a _ ha
            rw [inner_smul_left, ha, mul_zero]
        rw [Submodule.top_orthogonal_eq_bot] at hd0_top
        exact hd0_ne ((Submodule.mem_bot ℝ).mp hd0_top)
      obtain ⟨d, hd_mem, hex_neg⟩ :
          ∃ d ∈ Wᗮ, ∃ x : BoolVec n, inner ℝ (constraintRowReal f x) d < 0 := by
        obtain ⟨x, hx⟩ := hex_ne
        rcases lt_or_gt_of_ne hx with hlt | hgt
        · exact ⟨d0, hd0_mem, x, hlt⟩
        · refine ⟨-d0, Submodule.neg_mem _ hd0_mem, x, ?_⟩
          rw [inner_neg_right]
          linarith
      classical
      let negSet : Finset (BoolVec n) :=
        Finset.univ.filter fun x => inner ℝ (constraintRowReal f x) d < 0
      have hneg_ne : negSet.Nonempty := by
        obtain ⟨x, hx⟩ := hex_neg
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      let ratio : BoolVec n → ℝ :=
        fun x => (inner ℝ (constraintRowReal f x) v - 1) / (-inner ℝ (constraintRowReal f x) d)
      obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := Finset.exists_min_image negSet ratio hneg_ne
      have hxStar_neg : inner ℝ (constraintRowReal f xStar) d < 0 :=
        (Finset.mem_filter.mp hxStar_mem).2
      have htight_orth : ∀ x : BoolVec n, inner ℝ (constraintRowReal f x) v = 1 →
          inner ℝ (constraintRowReal f x) d = 0 := by
        intro x hx
        exact hd_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      have hxStar_gt : 1 < inner ℝ (constraintRowReal f xStar) v := by
        have hle := hv xStar
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · have := htight_orth xStar heq.symm
          linarith
      set tStar : ℝ := ratio xStar
      have htStar_pos : 0 < tStar := by
        unfold tStar ratio
        exact div_pos (by linarith) (by linarith)
      let v' : EuclideanSpace ℝ (Fin (n + 1)) := v + tStar • d
      have hv' : ∀ x : BoolVec n, 1 ≤ inner ℝ (constraintRowReal f x) v' := by
        intro x
        have hlin : inner ℝ (constraintRowReal f x) v' =
            inner ℝ (constraintRowReal f x) v + tStar * inner ℝ (constraintRowReal f x) d := by
          simp [v', inner_add_right, inner_smul_right]
        rw [hlin]
        by_cases hneg : inner ℝ (constraintRowReal f x) d < 0
        · have hxmem : x ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hneg⟩
          have hmin : tStar ≤ ratio x := hxStar_min x hxmem
          have hden : 0 < -inner ℝ (constraintRowReal f x) d := by linarith
          have hmul := (le_div_iff₀ hden).mp hmin
          linarith
        · have hge : 0 ≤ inner ℝ (constraintRowReal f x) d := not_lt.mp hneg
          have hmul : 0 ≤ tStar * inner ℝ (constraintRowReal f x) d :=
            mul_nonneg htStar_pos.le hge
          linarith [hv x]
      have hxStar_tight : inner ℝ (constraintRowReal f xStar) v' = 1 := by
        have hlin : inner ℝ (constraintRowReal f xStar) v' =
            inner ℝ (constraintRowReal f xStar) v +
              tStar * inner ℝ (constraintRowReal f xStar) d := by
          simp [v', inner_add_right, inner_smul_right]
        rw [hlin]
        have hden0 : inner ℝ (constraintRowReal f xStar) d ≠ 0 := by linarith
        unfold tStar ratio
        have hcalc : (inner ℝ (constraintRowReal f xStar) v - 1) /
            (-inner ℝ (constraintRowReal f xStar) d) *
            inner ℝ (constraintRowReal f xStar) d =
            -(inner ℝ (constraintRowReal f xStar) v - 1) := by
          field_simp [hden0]
        linarith
      have hsub : tightSet f v ⊆ tightSet f v' := by
        rintro w ⟨x, hx, rfl⟩
        refine ⟨x, ?_, rfl⟩
        simp [v', inner_add_right, inner_smul_right, hx, htight_orth x hx]
      have hW_lt : W < Submodule.span ℝ (tightSet f v') := by
        refine lt_of_le_of_ne (Submodule.span_mono hsub) ?_
        intro heq
        have hmemW : constraintRowReal f xStar ∈ W := by
          rw [heq]
          exact Submodule.subset_span ⟨xStar, hxStar_tight, rfl⟩
        have hzero : inner ℝ (constraintRowReal f xStar) d = 0 := hd_mem _ hmemW
        linarith
      have hrank_lt : Module.finrank ℝ (Submodule.span ℝ (tightSet f v)) <
          Module.finrank ℝ (Submodule.span ℝ (tightSet f v')) :=
        Submodule.finrank_lt_finrank_of_lt hW_lt
      have hdim_le : Module.finrank ℝ (Submodule.span ℝ (tightSet f v')) ≤ n + 1 := by
        have h1 := Submodule.finrank_le (Submodule.span ℝ (tightSet f v'))
        simpa [finrank_euclideanSpace_fin] using h1
      exact ih v' hv' (by omega)

/-- Extract `n + 1` tight inputs whose constraint rows form a basis of `ℝ^{n+1}`. -/
theorem exists_tight_basis_rows {n : Nat} (f : BoolVec n → Bool)
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (hspan : Submodule.span ℝ (tightSet f v) = ⊤) :
    ∃ xs : Fin (n + 1) → BoolVec n,
      (∀ r : Fin (n + 1), inner ℝ (constraintRowReal f (xs r)) v = 1) ∧
      LinearIndependent ℝ (fun r : Fin (n + 1) => constraintRowReal f (xs r)) := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (tightSet f v)
  have ht_top : Submodule.span ℝ t = ⊤ := by rw [ht_span, hspan]
  let b : Module.Basis t ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    Module.Basis.mk ht_li (by rw [Subtype.range_coe_subtype]; exact le_of_eq ht_top.symm)
  let _instFin : Fintype t := by
    have hfin : Set.Finite (tightSet f v) := by
      refine (Set.finite_range (constraintRowReal f)).subset ?_
      rintro w ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    exact (hfin.subset ht_sub).fintype
  have hcard : Fintype.card t = n + 1 := by
    have h1 := Module.finrank_eq_card_basis b
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  let e : Fin (n + 1) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hxs : ∀ r : Fin (n + 1), ∃ x : BoolVec n,
      inner ℝ (constraintRowReal f x) v = 1 ∧ (e r : EuclideanSpace ℝ (Fin (n + 1))) =
        constraintRowReal f x := by
    intro r
    exact ht_sub (e r).2
  choose xs hxs_tight hxs_eq using hxs
  refine ⟨xs, hxs_tight, ?_⟩
  have hfun : (fun r : Fin (n + 1) => constraintRowReal f (xs r)) =
      (fun u : t => (u : EuclideanSpace ℝ (Fin (n + 1)))) ∘ e := by
    funext r
    exact (hxs_eq r).symm
  rw [hfun]
  exact ht_li.comp e e.injective

/-- **Muroga's Theorem (1961/1971, Hadamard Form):** every real-weighted linear threshold gate
`g : RealLTF n` has an equivalent integer-weighted gate `g' : LTFGate n` whose weights and
threshold satisfy `(g'.weights i).natAbs ^ 2 ≤ (n + 1) ^ (n + 1)` and
`g'.threshold.natAbs ^ 2 ≤ (n + 1) ^ (n + 1)` (i.e. `ltfMaxWeight g' ^ 2 ≤ (n + 1) ^ (n + 1)`). -/
theorem muroga_theorem {n : Nat} (g : RealLTF n) :
    ∃ g' : LTFGate n,
      ltfMaxWeight g' ^ 2 ≤ (n + 1) ^ (n + 1) ∧
      ∀ x : BoolVec n, g'.eval x = g.eval x := by
  classical
  let f : BoolVec n → Bool := g.eval
  by_cases hAllT : ∀ x : BoolVec n, f x = true
  · refine ⟨⟨fun _ => 0, 0⟩, ?_, fun x => ?_⟩
    · have h0 : ltfMaxWeight (LTFGate.mk (fun _ : Fin n => (0 : Int)) 0) = 0 :=
        Nat.eq_zero_of_le_zero ((ltfMaxWeight_le_iff _ 0).mpr ⟨fun _ => by simp, by simp⟩)
      simp [h0]
    · change (LTFGate.mk (fun _ => 0) 0).eval x = f x
      rw [hAllT x]
      unfold LTFGate.eval
      rw [ltfGate_weightedSum_eq_sum]
      simp
  · by_cases hAllF : ∀ x : BoolVec n, f x = false
    · refine ⟨⟨fun _ => 0, 1⟩, ?_, fun x => ?_⟩
      · have h1 : ltfMaxWeight (LTFGate.mk (fun _ : Fin n => (0 : Int)) 1) ≤ 1 :=
          (ltfMaxWeight_le_iff _ 1).mpr ⟨fun _ => by simp, by simp⟩
        calc ltfMaxWeight (LTFGate.mk (fun _ : Fin n => (0 : Int)) 1) ^ 2
            ≤ 1 ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 1 := by norm_num
          _ ≤ (n + 1) ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
      · change (LTFGate.mk (fun _ => 0) 1).eval x = f x
        rw [hAllF x]
        unfold LTFGate.eval
        rw [ltfGate_weightedSum_eq_sum]
        simp
    · push Not at hAllT hAllF
      let Sfalse : Finset (BoolVec n) := Finset.univ.filter fun x => f x = false
      have hSfalse_ne : Sfalse.Nonempty := by
        obtain ⟨x, hx⟩ := hAllT
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Bool.eq_false_iff.mpr hx⟩⟩
      obtain ⟨xMax, hxMax_mem, hxMax_max⟩ :=
        Finset.exists_max_image Sfalse g.weightedSum hSfalse_ne
      have hxMax_lt : g.weightedSum xMax < g.threshold := by
        have hfF : g.eval xMax = false := (Finset.mem_filter.mp hxMax_mem).2
        exact lt_of_not_ge ((RealLTF.eval_eq_false_iff g xMax).mp hfF)
      let θ0 : ℝ := (g.threshold + g.weightedSum xMax) / 2
      let δ : ℝ := (g.threshold - g.weightedSum xMax) / 2
      have hδ_pos : 0 < δ := by unfold δ; linarith
      let v0 : EuclideanSpace ℝ (Fin (n + 1)) :=
        WithLp.toLp 2 fun k =>
          if hk : k.val < n then g.weights ⟨k.val, hk⟩ / δ else -θ0 / δ
      have hv0 : ∀ x : BoolVec n, 1 ≤ inner ℝ (constraintRowReal f x) v0 := by
        intro x
        rw [inner_constraintRowReal]
        have hsum_v0 :
            (∑ i : Fin n, v0.ofLp ⟨i.val, by omega⟩ * bitReal (x i)) + v0.ofLp ⟨n, by omega⟩ =
              (g.weightedSum x - θ0) / δ := by
          unfold RealLTF.weightedSum
          have h1 : (∑ i : Fin n, v0.ofLp ⟨i.val, by omega⟩ * bitReal (x i)) =
              (∑ i : Fin n, g.weights i * bitReal (x i)) / δ := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [v0, i.isLt, ↓reduceDIte]
            ring
          have h2 : v0.ofLp ⟨n, by omega⟩ = -θ0 / δ := by
            simp [v0]
          rw [h1, h2]
          ring
        rw [hsum_v0]
        cases hfx : f x
        · have hxmem : x ∈ Sfalse := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩
          have hle : g.weightedSum x ≤ g.weightedSum xMax := hxMax_max x hxmem
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (-1 : ℝ) * ((g.weightedSum x - θ0) / δ) = (θ0 - g.weightedSum x) / δ by ring]
          rw [le_div_iff₀ hδ_pos]
          unfold θ0 δ
          linarith
        · have hge : g.threshold ≤ g.weightedSum x := (RealLTF.eval_eq_true_iff g x).mp hfx
          simp only [↓reduceIte, one_mul]
          rw [le_div_iff₀ hδ_pos]
          unfold θ0 δ
          linarith
      obtain ⟨vStar, hvStar, hspan⟩ := exists_full_rank_tight_point f v0 hv0
      obtain ⟨xs, hxs_tight, hxs_li⟩ := exists_tight_basis_rows f vStar hspan
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) Int :=
        Matrix.of fun r k => constraintRowInt f (xs r) k
      let MR : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := M.map (Int.cast : Int → ℝ)
      have hMR_det_ne : MR.det ≠ 0 := by
        let bStd : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
        have hli_span : ⊤ ≤ Submodule.span ℝ
            (Set.range (fun r : Fin (n + 1) => constraintRowReal f (xs r))) := by
          have hcard := LinearIndependent.fintype_card_le_finrank hxs_li
          have hfr : Module.finrank ℝ (Submodule.span ℝ
              (Set.range (fun r : Fin (n + 1) => constraintRowReal f (xs r)))) = n + 1 := by
            rw [finrank_span_eq_card hxs_li, Fintype.card_fin]
          have htop : Submodule.span ℝ
              (Set.range (fun r : Fin (n + 1) => constraintRowReal f (xs r))) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [hfr, finrank_euclideanSpace_fin])
          exact le_of_eq htop.symm
        let bRows : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
          Module.Basis.mk hxs_li hli_span
        have hdet_eq : bStd.det bRows = MR.det := by
          rw [← Matrix.det_transpose, bStd.det_apply]
          congr 1
          ext k r
          rw [Module.Basis.toMatrix_apply]
          simp [Matrix.transpose_apply, bStd, bRows, EuclideanSpace.basisFun_repr, MR, M,
            constraintRowReal]
        rw [← hdet_eq]
        exact (bStd.isUnit_det bRows).ne_zero
      have hdetCast : (M.det : ℝ) = MR.det := by
        simpa [MR] using (RingHom.map_det (Int.castRingHom ℝ) M)
      have hM_det_ne : M.det ≠ 0 := by
        intro h0
        apply hMR_det_ne
        rw [← hdetCast, h0, Int.cast_zero]
      have hMR_mulVec : MR *ᵥ vStar.ofLp = fun _ => (1 : ℝ) := by
        ext r
        have ht := hxs_tight r
        rw [EuclideanSpace.inner_eq_star_dotProduct] at ht
        simp only [Matrix.mulVec, dotProduct, star_trivial, constraintRowReal] at ht ⊢
        rw [← ht]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [MR, M, mul_comm]
      have hcramerR : MR.det • vStar.ofLp = MR.cramer (fun _ => (1 : ℝ)) := by
        rw [Matrix.cramer_eq_adjugate_mulVec, ← hMR_mulVec, Matrix.mulVec_mulVec,
          Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      let u0 : Fin (n + 1) → Int := M.cramer (fun _ => (1 : Int))
      have hu0_cast : ∀ k : Fin (n + 1), (u0 k : ℝ) = MR.det * vStar.ofLp k := by
        intro k
        have hc := congrFun hcramerR k
        simp only [Pi.smul_apply, smul_eq_mul] at hc
        rw [hc]
        unfold u0
        rw [Matrix.cramer_apply, Matrix.cramer_apply]
        have hupd : (M.updateCol k (fun _ => (1 : Int))).map (Int.cast : Int → ℝ) =
            MR.updateCol k (fun _ => (1 : ℝ)) := by
          ext r j
          by_cases hjk : j = k <;> simp [MR, hjk]
        rw [← hupd]
        simpa using (RingHom.map_det (Int.castRingHom ℝ) (M.updateCol k (fun _ => (1 : Int))))
      let sgnD : Int := if 0 < M.det then 1 else -1
      let u : Fin (n + 1) → Int := fun k => sgnD * u0 k
      have hu_scale : ∀ k : Fin (n + 1), (u k : ℝ) = ((M.det.natAbs : Nat) : ℝ) * vStar.ofLp k := by
        intro k
        simp only [u, Int.cast_mul, hu0_cast k, ← hdetCast]
        have habs : (sgnD : ℝ) * (M.det : ℝ) = ((M.det.natAbs : Nat) : ℝ) := by
          have hint : sgnD * M.det = (M.det.natAbs : Int) := by
            unfold sgnD
            split_ifs with hpos
            · have h1 : (M.det.natAbs : Int) = M.det := Int.natAbs_of_nonneg (le_of_lt hpos)
              linarith
            · have hneg : M.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hM_det_ne
              have h1 : (M.det.natAbs : Int) = -M.det := by omega
              linarith
          calc (sgnD : ℝ) * (M.det : ℝ)
              = ((sgnD * M.det : Int) : ℝ) := by push_cast; rfl
            _ = (((M.det.natAbs : Nat) : Int) : ℝ) := by rw [hint]
            _ = ((M.det.natAbs : Nat) : ℝ) := Int.cast_natCast _
        rw [← mul_assoc, habs]
      let g' : LTFGate n :=
        { weights := fun i => u ⟨i.val, by omega⟩
          threshold := -u ⟨n, by omega⟩ }
      refine ⟨g', ?_, ?_⟩
      · have hu_bound : ∀ k : Fin (n + 1), (u k).natAbs ^ 2 ≤ (n + 1) ^ (n + 1) := by
          intro k
          have habs_eq : (u k).natAbs = (u0 k).natAbs := by
            unfold u sgnD
            split_ifs <;> simp
          rw [habs_eq]
          unfold u0
          rw [Matrix.cramer_apply]
          apply int_matrix_det_sq_le_of_abs_le_one
          intro r j
          by_cases hjk : j = k
          · simp [hjk]
          · simp [hjk, M, constraintRowInt_natAbs_le_one]
        have hmw : ltfMaxWeight g' ^ 2 ≤ (n + 1) ^ (n + 1) := by
          by_cases hle : (Finset.univ.sup fun i : Fin n => (g'.weights i).natAbs) ≤
              g'.threshold.natAbs
          · unfold ltfMaxWeight
            rw [Nat.max_eq_right hle]
            simpa [g'] using hu_bound ⟨n, by omega⟩
          · unfold ltfMaxWeight
            rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              obtain ⟨i0, _, hi0⟩ :=
                Finset.exists_mem_eq_sup _ hne (fun i : Fin n => (g'.weights i).natAbs)
              rw [hi0]
              exact hu_bound ⟨i0.val, by omega⟩
        exact hmw
      · intro x
        have hvx := hvStar x
        rw [inner_constraintRowReal] at hvx
        have hDpos : (0 : ℝ) < ((M.det.natAbs : Nat) : ℝ) := by
          have : 0 < M.det.natAbs := Int.natAbs_pos.mpr hM_det_ne
          exact_mod_cast this
        have hmul := mul_le_mul_of_nonneg_left hvx hDpos.le
        have hscale :
            ((M.det.natAbs : Nat) : ℝ) *
              ((if f x then (1 : ℝ) else -1) *
                ((∑ i : Fin n, vStar.ofLp ⟨i.val, by omega⟩ * bitReal (x i)) +
                  vStar.ofLp ⟨n, by omega⟩)) =
            (if f x then (1 : ℝ) else -1) *
              (((g'.weightedSum x - g'.threshold : Int) : ℝ)) := by
          rw [ltfGate_weightedSum_eq_sum]
          have h1 :
              ((M.det.natAbs : Nat) : ℝ) *
                ((∑ i : Fin n, vStar.ofLp ⟨i.val, by omega⟩ * bitReal (x i)) +
                  vStar.ofLp ⟨n, by omega⟩) =
              ((∑ i : Fin n, g'.weights i * bitInt (x i) - g'.threshold : Int) : ℝ) := by
            rw [mul_add, Finset.mul_sum]
            push_cast
            have hsumEq :
                (∑ i : Fin n, ((M.det.natAbs : Nat) : ℝ) *
                  (vStar.ofLp ⟨i.val, by omega⟩ * bitReal (x i))) =
                ∑ i : Fin n, (g'.weights i : ℝ) * (bitInt (x i) : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [bitInt_cast_real, ← mul_assoc, ← hu_scale ⟨i.val, by omega⟩]
            rw [hsumEq, ← hu_scale ⟨n, by omega⟩]
            simp [g']
          calc _ = (if f x then (1 : ℝ) else -1) *
                (((M.det.natAbs : Nat) : ℝ) *
                  ((∑ i : Fin n, vStar.ofLp ⟨i.val, by omega⟩ * bitReal (x i)) +
                    vStar.ofLp ⟨n, by omega⟩)) := by ring
            _ = _ := by rw [h1]
        rw [mul_one, hscale] at hmul
        unfold LTFGate.eval
        change decide (g'.threshold ≤ g'.weightedSum x) = f x
        cases hfx : f x
        · rw [hfx] at hmul
          simp only [Bool.false_eq_true, ↓reduceIte] at hmul
          have hltR : (g'.weightedSum x : ℝ) < (g'.threshold : ℝ) := by
            have : -((g'.weightedSum x : ℝ) - (g'.threshold : ℝ)) ≥ ((M.det.natAbs : Nat) : ℝ) := by
              simpa using hmul
            linarith
          have hltI : g'.weightedSum x < g'.threshold := by exact_mod_cast hltR
          exact decide_eq_false (not_le.mpr hltI)
        · rw [hfx] at hmul
          simp only [↓reduceIte, one_mul] at hmul
          have hgeR : (g'.threshold : ℝ) ≤ (g'.weightedSum x : ℝ) := by
            have : ((g'.weightedSum x : ℝ) - (g'.threshold : ℝ)) ≥ ((M.det.natAbs : Nat) : ℝ) := by
              simpa using hmul
            linarith
          have hgeI : g'.threshold ≤ g'.weightedSum x := by exact_mod_cast hgeR
          exact decide_eq_true hgeI

/-- Explicit `2^{O(n log n)}` bit-length exponent for Muroga's theorem. -/
def murogaBitBound (n : Nat) : Nat :=
  ((n + 1) * (Nat.log 2 (n + 1) + 1) + 1) / 2

/-- **Muroga's `2^{O(n log n)}` Weight Bound (`muroga_weight_bound_two_pow`):** every real
linear threshold gate on `n` bits has an equivalent integer `LTFGate n` whose weights and
threshold have magnitude at most `2 ^ murogaBitBound n = 2^{O(n log n)}`. -/
theorem muroga_weight_bound_two_pow {n : Nat} (g : RealLTF n) :
    ∃ g' : LTFGate n,
      ltfMaxWeight g' ≤ 2 ^ murogaBitBound n ∧
      ∀ x : BoolVec n, g'.eval x = g.eval x := by
  obtain ⟨g', hsq, hev⟩ := muroga_theorem g
  refine ⟨g', ?_, hev⟩
  have hlog : n + 1 ≤ 2 ^ (Nat.log 2 (n + 1) + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)).le
  have hpow : (n + 1) ^ (n + 1) ≤ (2 ^ murogaBitBound n) ^ 2 := by
    calc (n + 1) ^ (n + 1)
        ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ (n + 1) := Nat.pow_le_pow_left hlog (n + 1)
      _ = 2 ^ ((Nat.log 2 (n + 1) + 1) * (n + 1)) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ (murogaBitBound n * 2) := by
          apply Nat.pow_le_pow_right (by decide)
          unfold murogaBitBound
          rw [Nat.mul_comm]
          omega
      _ = (2 ^ murogaBitBound n) ^ 2 := Nat.pow_mul _ _ _
  have hle := le_trans hsq hpow
  exact PNP.ThresholdAndNaturalProofsFrontier.nat_sq_le_iff hle

/-! ## Section 5: Exponential Depth-1 Weight Separation (`Comparison_n` and `\widehat{LT}_1 ⊊ LT_1`) -/

/-- Unsigned binary integer value `∑_{i < n} 2^i * x_i` of an `n`-bit vector. -/
def binVal {n : Nat} (x : BoolVec n) : Nat :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

/-- `Comparison_n(x, y)`: true iff the first `n`-bit integer strictly exceeds the second
`n`-bit integer (`∑_{i < n} 2^i x_i > ∑_{i < n} 2^i y_i`). -/
def comparisonFn (n : Nat) (z : BoolVec (2 * n)) : Bool :=
  decide (binVal (fun i : Fin n => z ⟨n + i.val, by omega⟩) <
    binVal (fun i : Fin n => z ⟨i.val, by omega⟩))

/-- `Comparison` language over binary words `Word`: splits `w` at `w.length / 2` and compares
the first half against the second half as unsigned binary numbers. -/
def comparisonWord (w : Word) : Bool :=
  let n := w.length / 2
  comparisonFn n (wordAssignment w)

/-- Explicit `LT_1` gate (`2^i` on `x_i`, `-2^i` on `y_i`, threshold `1`) computing
`comparisonFn n`. -/
def comparisonLTF (n : Nat) : LTFGate (2 * n) where
  weights j :=
    if j.val < n then ((2 ^ j.val : Nat) : Int)
    else -((2 ^ (j.val - n) : Nat) : Int)
  threshold := 1

/-- Weighted sum of `comparisonLTF n` equals `binVal x - binVal y`. -/
theorem comparisonLTF_weightedSum (n : Nat) (z : BoolVec (2 * n)) :
    (comparisonLTF n).weightedSum z =
      (binVal (fun i : Fin n => z ⟨i.val, by omega⟩) : Int) -
        (binVal (fun i : Fin n => z ⟨n + i.val, by omega⟩) : Int) := by
  rw [ltfGate_weightedSum_eq_sum]
  have hsplit : ∀ f : Fin (2 * n) → Int,
      ∑ j : Fin (2 * n), f j =
        (∑ i : Fin n, f ⟨i.val, by omega⟩) + ∑ i : Fin n, f ⟨n + i.val, by omega⟩ := by
    intro f
    let e : Fin (n + n) ≃ Fin (2 * n) := (Fin.castOrderIso (by omega)).toEquiv
    rw [← Fintype.sum_equiv e (fun k => f (e k)) f (fun _ => rfl), Fin.sum_univ_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext rfl))
      (Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext rfl))
  rw [hsplit]
  have h1 :
      (∑ i : Fin n, (comparisonLTF n).weights ⟨i.val, by omega⟩ * bitInt (z ⟨i.val, by omega⟩)) =
      (binVal (fun i : Fin n => z ⟨i.val, by omega⟩) : Int) := by
    unfold binVal comparisonLTF
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.isLt, ↓reduceIte]
    cases z ⟨i.val, by omega⟩ <;> simp [bitInt]
  have h2 :
      (∑ i : Fin n,
        (comparisonLTF n).weights ⟨n + i.val, by omega⟩ * bitInt (z ⟨n + i.val, by omega⟩)) =
      -(binVal (fun i : Fin n => z ⟨n + i.val, by omega⟩) : Int) := by
    unfold binVal comparisonLTF
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hge : ¬ (n + i.val < n) := by omega
    have hsub : n + i.val - n = i.val := by omega
    simp only [hge, ↓reduceIte, hsub]
    cases z ⟨n + i.val, by omega⟩ <;> simp [bitInt]
  rw [h1, h2]
  omega

/-- **Upper bound (`comparison_in_LT1`):** `comparisonLTF n` (and its `RealLTF` embedding)
computes `comparisonFn n` in a single linear threshold gate. -/
theorem comparison_in_LT1 (n : Nat) (z : BoolVec (2 * n)) :
    (comparisonLTF n).eval z = comparisonFn n z ∧
      (ltfToReal (comparisonLTF n)).eval z = comparisonFn n z := by
  have hev : (comparisonLTF n).eval z = comparisonFn n z := by
    unfold LTFGate.eval comparisonFn
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq, comparisonLTF_weightedSum, ← Int.ofNat_lt]
    change (1 : Int) ≤ _ ↔ _
    constructor <;> intro h <;> linarith
  exact ⟨hev, by rw [ltfGate_toRealLTF_eval, hev]⟩

/-- Pair input `(x, y)` encoded into `BoolVec (2 * n)`. -/
def pairVec {n : Nat} (x y : BoolVec n) : BoolVec (2 * n) :=
  fun j => if h : j.val < n then x ⟨j.val, h⟩ else y ⟨j.val - n, by omega⟩

/-- The weighted sum of an `LTFGate (2 * n)` on `pairVec x y` splits cleanly into `x`-weights
and `y`-weights. -/
theorem ltfGate_weightedSum_pairVec {n : Nat} (g : LTFGate (2 * n)) (x y : BoolVec n) :
    g.weightedSum (pairVec x y) =
      (∑ i : Fin n, g.weights ⟨i.val, by omega⟩ * bitInt (x i)) +
        ∑ i : Fin n, g.weights ⟨n + i.val, by omega⟩ * bitInt (y i) := by
  rw [ltfGate_weightedSum_eq_sum]
  let e : Fin (n + n) ≃ Fin (2 * n) := (Fin.castOrderIso (by omega)).toEquiv
  rw [← Fintype.sum_equiv e (fun k => g.weights (e k) * bitInt (pairVec x y (e k))) _
    (fun _ => rfl), Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : e (Fin.castAdd n i) = ⟨i.val, by omega⟩ := Fin.ext rfl
    rw [hi]
    simp [pairVec, i.isLt]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : e (Fin.natAdd n i) = ⟨n + i.val, by omega⟩ := Fin.ext rfl
    rw [hi]
    have hge : ¬ (n + i.val < n) := by omega
    have hsub : n + i.val - n = i.val := by omega
    simp [pairVec, hge, hsub]

/-- `comparisonFn n (pairVec x y)` equals `decide (binVal y < binVal x)`. -/
theorem comparisonFn_pairVec {n : Nat} (x y : BoolVec n) :
    comparisonFn n (pairVec x y) = decide (binVal y < binVal x) := by
  unfold comparisonFn
  congr 1
  have hx : (fun i : Fin n => pairVec x y ⟨i.val, by omega⟩) = x := by
    funext i; simp [pairVec, i.isLt]
  have hy : (fun i : Fin n => pairVec x y ⟨n + i.val, by omega⟩) = y := by
    funext i
    have hge : ¬ (n + i.val < n) := by omega
    have hsub : n + i.val - n = i.val := by omega
    simp [pairVec, hge, hsub]
  rw [hx, hy]

/-- Indicator vector with a single `1` at bit `k`. -/
def unitBit {n : Nat} (k : Fin n) : BoolVec n :=
  fun i => decide (i = k)

/-- Prefix-ones vector with `1` on every bit `< k` and `0` on bits `≥ k`. -/
def prefixOnes {n : Nat} (k : Nat) : BoolVec n :=
  fun i => decide (i.val < k)

/-- `binVal (unitBit k) = 2 ^ k.val`. -/
theorem binVal_unitBit {n : Nat} (k : Fin n) : binVal (unitBit k) = 2 ^ k.val := by
  unfold binVal unitBit
  simp

/-- `binVal (prefixOnes k) = 2 ^ k - 1` whenever `k ≤ n`. -/
theorem binVal_prefixOnes {n k : Nat} (hk : k ≤ n) :
    binVal (prefixOnes (n := n) k) = 2 ^ k - 1 := by
  unfold binVal prefixOnes
  have hsum : (∑ i : Fin n, if decide (i.val < k) = true then 2 ^ i.val else 0) =
      ∑ j ∈ Finset.range k, 2 ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if decide (j < k) = true then 2 ^ j else 0) n]
    have hfil : (Finset.range n).filter (fun j => j < k) = Finset.range k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter]
    have hcongr : (Finset.range n).filter (fun j => decide (j < k) = true) = Finset.range k := by
      simpa using hfil
    rw [hcongr]
  rw [hsum]
  clear hsum hk n
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- **Unconditional Exponential Weight Lower Bound for `Comparison_n` (`comparison_ltf_weight_ge`):**
every integer `LTFGate (2 * n)` computing `comparisonFn n` satisfies `u_k ≥ 2 ^ k` and
`-v_k ≥ 2 ^ k` for every bit position `k < n`; consequently `2 ^ (n - 1) ≤ ltfMaxWeight g`
(for `1 ≤ n`) and `2 ^ (n + 1) - 2 ≤ g.weightSum`. -/
theorem comparison_ltf_weight_ge {n : Nat} (g : LTFGate (2 * n))
    (hcomp : ∀ z : BoolVec (2 * n), g.eval z = comparisonFn n z) :
    (∀ k : Fin n, (2 : Int) ^ k.val ≤ g.weights ⟨k.val, by omega⟩ ∧
      (2 : Int) ^ k.val ≤ -g.weights ⟨n + k.val, by omega⟩) ∧
    (1 ≤ n → 2 ^ (n - 1) ≤ ltfMaxWeight g) ∧
    (2 ^ (n + 1) - 2 ≤ g.weightSum) := by
  have hstep : ∀ k : Fin n,
      1 + (∑ j ∈ Finset.range k.val,
            if hj : j < n then g.weights ⟨j, by omega⟩ else 0) ≤
          g.weights ⟨k.val, by omega⟩ ∧
      1 + (∑ j ∈ Finset.range k.val,
            if hj : j < n then -g.weights ⟨n + j, by omega⟩ else 0) ≤
          -g.weights ⟨n + k.val, by omega⟩ := by
    intro k
    have hT := hcomp (pairVec (unitBit k) (prefixOnes k.val))
    have hF1 := hcomp (pairVec (prefixOnes k.val) (prefixOnes k.val))
    have hF2 := hcomp (pairVec (unitBit k) (unitBit k))
    rw [comparisonFn_pairVec, binVal_unitBit, binVal_prefixOnes (le_of_lt k.isLt)] at hT
    rw [comparisonFn_pairVec] at hF1 hF2
    have hpos2 : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    have hT' : g.threshold ≤ g.weightedSum (pairVec (unitBit k) (prefixOnes k.val)) := by
      have : decide (2 ^ k.val - 1 < 2 ^ k.val) = true := decide_eq_true (by omega)
      rw [this] at hT
      exact of_decide_eq_true hT
    have hF1' : g.weightedSum (pairVec (prefixOnes k.val) (prefixOnes k.val)) < g.threshold := by
      have : decide (binVal (prefixOnes (n := n) k.val) <
          binVal (prefixOnes (n := n) k.val)) = false := decide_eq_false (lt_irrefl _)
      rw [this] at hF1
      exact lt_of_not_ge (of_decide_eq_false hF1)
    have hF2' : g.weightedSum (pairVec (unitBit k) (unitBit k)) < g.threshold := by
      have : decide (binVal (unitBit k) < binVal (unitBit k)) = false :=
        decide_eq_false (lt_irrefl _)
      rw [this] at hF2
      exact lt_of_not_ge (of_decide_eq_false hF2)
    rw [ltfGate_weightedSum_pairVec] at hT' hF1' hF2'
    have hsum_unit : ∀ (w : Fin n → Int),
        (∑ i : Fin n, w i * bitInt (unitBit k i)) = w k := by
      intro w
      have hpt : ∀ i : Fin n, w i * bitInt (unitBit k i) = if i = k then w i else 0 := by
        intro i; by_cases hi : i = k <;> simp [unitBit, hi, bitInt]
      rw [Finset.sum_congr rfl (fun i _ => hpt i)]
      simp
    have hsum_pref : ∀ (w : Fin n → Int),
        (∑ i : Fin n, w i * bitInt (prefixOnes k.val i)) =
          ∑ j ∈ Finset.range k.val, if hj : j < n then w ⟨j, hj⟩ else 0 := by
      intro w
      have hrew : (∑ i : Fin n, w i * bitInt (prefixOnes (n := n) k.val i)) =
          ∑ j ∈ Finset.range n,
            if hj : j < n then w ⟨j, hj⟩ * bitInt (prefixOnes (n := n) k.val ⟨j, hj⟩) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j =>
          if hj : j < n then w ⟨j, hj⟩ * bitInt (prefixOnes (n := n) k.val ⟨j, hj⟩) else 0) n]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [i.isLt, ↓reduceDIte]
      rw [hrew]
      have hpt : ∀ j ∈ Finset.range n,
          (if hj : j < n then w ⟨j, hj⟩ * bitInt (prefixOnes (n := n) k.val ⟨j, hj⟩) else 0) =
            if j < k.val then (if hj : j < n then w ⟨j, hj⟩ else 0) else 0 := by
        intro j _
        by_cases hj : j < n <;> by_cases hjk : j < k.val <;>
          simp [hj, hjk, prefixOnes, bitInt]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
      have hfil : (Finset.range n).filter (fun j => j < k.val) = Finset.range k.val := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfil]
    rw [hsum_unit, hsum_pref] at hT'
    rw [hsum_pref, hsum_pref] at hF1'
    rw [hsum_unit, hsum_unit] at hF2'
    have hneg_sum :
        -(∑ j ∈ Finset.range k.val,
            if hj : j < n then g.weights ⟨n + j, by omega⟩ else 0) =
        ∑ j ∈ Finset.range k.val,
          if hj : j < n then -g.weights ⟨n + j, by omega⟩ else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    constructor <;> linarith
  have hcoord : ∀ (m : Nat) (hm : m < n),
      (2 : Int) ^ m ≤ g.weights ⟨m, by omega⟩ ∧
      (2 : Int) ^ m ≤ -g.weights ⟨n + m, by omega⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      obtain ⟨hu, hv⟩ := hstep ⟨m, hm⟩
      have hpow_sum : (∑ j ∈ Finset.range m, (2 : Int) ^ j) + 1 = (2 : Int) ^ m := by
        clear * -
        induction m with
        | zero => simp
        | succ m ih' => rw [Finset.sum_range_succ, pow_succ]; linarith
      have hu_sum : (∑ j ∈ Finset.range m, (2 : Int) ^ j) ≤
          ∑ j ∈ Finset.range m, if hj : j < n then g.weights ⟨j, by omega⟩ else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hjn : j < n := lt_trans hjm hm
        simp only [hjn, ↓reduceDIte]
        exact (ih j hjm hjn).1
      have hv_sum : (∑ j ∈ Finset.range m, (2 : Int) ^ j) ≤
          ∑ j ∈ Finset.range m, if hj : j < n then -g.weights ⟨n + j, by omega⟩ else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hjn : j < n := lt_trans hjm hm
        simp only [hjn, ↓reduceDIte]
        exact (ih j hjm hjn).2
      exact ⟨by linarith, by linarith⟩
  refine ⟨fun k => hcoord k.val k.isLt, ?_, ?_⟩
  · intro hn
    have hlt : n - 1 < n := by omega
    have h1 := (hcoord (n - 1) hlt).1
    have hnat : 2 ^ (n - 1) ≤ (g.weights ⟨n - 1, by omega⟩).natAbs := by
      have : ((2 ^ (n - 1) : Nat) : Int) ≤ g.weights ⟨n - 1, by omega⟩ := by exact_mod_cast h1
      omega
    exact le_trans hnat (ltf_weight_natAbs_le_maxWeight g ⟨n - 1, by omega⟩)
  · rw [ltfGate_weightSum_eq_sum]
    let e : Fin (n + n) ≃ Fin (2 * n) := (Fin.castOrderIso (by omega)).toEquiv
    rw [← Fintype.sum_equiv e (fun k => (g.weights (e k)).natAbs) _ (fun _ => rfl), Fin.sum_univ_add]
    have hsum1 : 2 ^ n - 1 ≤ ∑ i : Fin n, (g.weights ⟨i.val, by omega⟩).natAbs := by
      have hge : ∑ i : Fin n, 2 ^ i.val ≤ ∑ i : Fin n, (g.weights ⟨i.val, by omega⟩).natAbs := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := (hcoord i.val i.isLt).1
        have : ((2 ^ i.val : Nat) : Int) ≤ g.weights ⟨i.val, by omega⟩ := by exact_mod_cast h1
        omega
      have hgeo : ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) n]
        clear * -
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Nat.pow_succ]
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
      omega
    have hsum2 : 2 ^ n - 1 ≤ ∑ i : Fin n, (g.weights ⟨n + i.val, by omega⟩).natAbs := by
      have hge : ∑ i : Fin n, 2 ^ i.val ≤ ∑ i : Fin n, (g.weights ⟨n + i.val, by omega⟩).natAbs := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h2 := (hcoord i.val i.isLt).2
        have : ((2 ^ i.val : Nat) : Int) ≤ -g.weights ⟨n + i.val, by omega⟩ := by exact_mod_cast h2
        omega
      have hgeo : ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) n]
        clear * -
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Nat.pow_succ]
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
      omega
    have h1 : (∑ i : Fin n, (g.weights (e (Fin.castAdd n i))).natAbs) =
        ∑ i : Fin n, (g.weights ⟨i.val, by omega⟩).natAbs := rfl
    have h2 : (∑ i : Fin n, (g.weights (e (Fin.natAdd n i))).natAbs) =
        ∑ i : Fin n, (g.weights ⟨n + i.val, by omega⟩).natAbs := rfl
    rw [h1, h2, Nat.pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- **Unconditional Exponential Fan-In Lower Bound for Unweighted Majority:** every unweighted
majority gate computing `comparisonFn n` needs at least `2 ^ (n + 1) - 2` parallel wires
(and at least `2 ^ (n - 1)` when `1 ≤ n`). -/
theorem comparison_unweightedMaj_fanin_ge {n : Nat} (u : UnweightedMajGate (2 * n))
    (hcomp : ∀ z : BoolVec (2 * n), u.eval z = comparisonFn n z) :
    2 ^ (n + 1) - 2 ≤ u.wires.length ∧ (1 ≤ n → 2 ^ (n - 1) ≤ u.wires.length) := by
  have hg : ∀ z : BoolVec (2 * n), u.toLTFGate.eval z = comparisonFn n z := fun z => by
    rw [unweightedMaj_to_ltfGate, hcomp z]
  have hlb := comparison_ltf_weight_ge u.toLTFGate hg
  have hw := (unweightedMaj_to_ltfGate_weights u).1
  refine ⟨le_trans hlb.2.2 hw, fun hn => ?_⟩
  have hpow : 2 ^ (n - 1) ≤ 2 ^ (n + 1) - 2 := by
    have h1 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
      have : n + 1 = (n - 1) + 2 := by omega
      rw [this, Nat.pow_add]; ring
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  exact le_trans hpow (le_trans hlb.2.2 hw)

/-- Helper: `m ^ 2 ≤ 2 ^ m` for every `m ≥ 4`. -/
theorem sq_le_two_pow_of_ge_four {m : Nat} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.pow_succ]
    nlinarith

/-- Helper: polynomials are eventually strictly dominated by `2 ^ (n - 1)`. -/
theorem exists_nat_poly_lt_two_pow_pred (A k : Nat) :
    ∃ n : Nat, 1 ≤ n ∧ A * (2 * n + 2) ^ k < 2 ^ (n - 1) := by
  let L := Nat.log 2 (A + 2) + 1
  let m := (k + 2) * (L + 4) + 8
  have hm4 : 4 ≤ m := by omega
  have hsq : m * m ≤ 2 ^ m := sq_le_two_pow_of_ge_four hm4
  let n := 2 ^ m
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  refine ⟨n, hn1, ?_⟩
  have hA : A < 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (A + 2)
    dsimp only [L]
    omega
  have hbase : 2 * n + 2 ≤ 2 ^ (m + 2) := by
    have h2 : 2 ≤ 2 ^ m := by
      have : 2 = 2 ^ 1 := rfl
      rw [this]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 * n + 2 = 2 * 2 ^ m + 2 := rfl
      _ ≤ 2 * 2 ^ m + 2 * 2 ^ m := by omega
      _ = 2 ^ m * 4 := by ring
      _ = 2 ^ m * 2 ^ 2 := by norm_num
      _ = 2 ^ (m + 2) := (Nat.pow_add 2 m 2).symm
  have hprod : A * (2 * n + 2) ^ k < 2 ^ (L + k * (m + 2)) := by
    have hpow : (2 * n + 2) ^ k ≤ 2 ^ (k * (m + 2)) := by
      calc (2 * n + 2) ^ k ≤ (2 ^ (m + 2)) ^ k := Nat.pow_le_pow_left hbase k
        _ = 2 ^ ((m + 2) * k) := (Nat.pow_mul _ _ _).symm
        _ = 2 ^ (k * (m + 2)) := by rw [Nat.mul_comm]
    calc A * (2 * n + 2) ^ k
        ≤ A * 2 ^ (k * (m + 2)) := Nat.mul_le_mul_left A hpow
      _ < 2 ^ L * 2 ^ (k * (m + 2)) :=
          Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos (by decide))
      _ = 2 ^ (L + k * (m + 2)) := (Nat.pow_add _ _ _).symm
  refine lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by decide) ?_)
  have hL : L ≤ m := by dsimp only [m]; nlinarith
  have hk4 : 4 * (k + 2) ≤ m := by dsimp only [m]; nlinarith
  have hbound : L + k * (m + 2) + 1 ≤ m * m := by nlinarith
  dsimp only [n]
  omega

/-- `comparisonWord` lies in `InLT1`. -/
theorem comparisonWord_in_LT1 : InLT1 comparisonWord := by
  intro m
  let n := m / 2
  refine ⟨{ weights := fun i =>
              if h : i.val < 2 * n then ((comparisonLTF n).weights ⟨i.val, h⟩ : ℝ) else 0
            threshold := ((comparisonLTF n).threshold : ℝ) }, fun x hx => ?_⟩
  have hlen : x.length = m := (mem_wordsOfLen_iff m x).mp hx
  unfold comparisonWord
  rw [hlen]
  have hev := (comparison_in_LT1 n (wordAssignment (m := 2 * n) x)).2
  rw [← hev]
  apply Bool.eq_iff_iff.mpr
  rw [RealLTF.eval_eq_true_iff, RealLTF.eval_eq_true_iff]
  unfold RealLTF.fires RealLTF.weightedSum ltfToReal
  simp only
  have hsum :
      (∑ i : Fin m,
        (if h : i.val < 2 * n then ((comparisonLTF n).weights ⟨i.val, h⟩ : ℝ) else 0) *
          bitReal (wordAssignment (m := m) x i)) =
      ∑ j : Fin (2 * n), ((comparisonLTF n).weights j : ℝ) *
        bitReal (wordAssignment (m := 2 * n) x j) := by
    have h2n : 2 * n ≤ m := by omega
    have hL : (∑ i : Fin m,
        (if h : i.val < 2 * n then ((comparisonLTF n).weights ⟨i.val, h⟩ : ℝ) else 0) *
          bitReal (wordAssignment (m := m) x i)) =
        ∑ i ∈ Finset.range m,
          if hm : i < m then
            (if h : i < 2 * n then ((comparisonLTF n).weights ⟨i, h⟩ : ℝ) else 0) *
              bitReal (wordAssignment (m := m) x ⟨i, hm⟩)
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i =>
        if hm : i < m then
          (if h : i < 2 * n then ((comparisonLTF n).weights ⟨i, h⟩ : ℝ) else 0) *
            bitReal (wordAssignment (m := m) x ⟨i, hm⟩)
        else 0) m]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [i.isLt, ↓reduceDIte]
    have hR : (∑ j : Fin (2 * n), ((comparisonLTF n).weights j : ℝ) *
          bitReal (wordAssignment (m := 2 * n) x j)) =
        ∑ j ∈ Finset.range (2 * n),
          if h : j < 2 * n then ((comparisonLTF n).weights ⟨j, h⟩ : ℝ) *
            bitReal (wordAssignment (m := 2 * n) x ⟨j, h⟩) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j =>
        if h : j < 2 * n then ((comparisonLTF n).weights ⟨j, h⟩ : ℝ) *
          bitReal (wordAssignment (m := 2 * n) x ⟨j, h⟩) else 0) (2 * n)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [j.isLt, ↓reduceDIte]
    rw [hL, hR]
    have hsplit : Finset.range m = Finset.range (2 * n) ∪ (Finset.Ico (2 * n) m) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (2 * n)) (Finset.Ico (2 * n) m) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : (∑ i ∈ Finset.Ico (2 * n) m,
        if hm : i < m then
          (if h : i < 2 * n then ((comparisonLTF n).weights ⟨i, h⟩ : ℝ) else 0) *
            bitReal (wordAssignment (m := m) x ⟨i, hm⟩)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hge : ¬ (i < 2 * n) := by have := (Finset.mem_Ico.mp hi).1; omega
      split_ifs <;> simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi2 : i < 2 * n := Finset.mem_range.mp hi
    have him : i < m := lt_of_lt_of_le hi2 h2n
    simp only [him, hi2, ↓reduceDIte]
  rw [hsum]

/-- `comparisonWord` does not lie in `InHatLT1` (no polynomial-weight depth-1 threshold family
computes `comparisonWord`). -/
theorem comparisonWord_not_in_HatLT1 : ¬ InHatLT1 comparisonWord := by
  rintro ⟨A, k, hG⟩
  obtain ⟨n, hn, hlt⟩ := exists_nat_poly_lt_two_pow_pred A k
  obtain ⟨g, hW, hev⟩ := hG (2 * n)
  have hcomp : ∀ z : BoolVec (2 * n), g.eval z = comparisonFn n z := by
    intro z
    let w : Word := (List.finRange (2 * n)).map z
    have hw_len : w.length = 2 * n := by simp [w]
    have hw_mem : w ∈ wordsOfLen (2 * n) := (mem_wordsOfLen_iff (2 * n) w).mpr hw_len
    have hwa : wordAssignment (m := 2 * n) w = z := by
      funext i
      simp [wordAssignment, lookup, w]
    have h1 := hev w hw_mem
    rw [hwa] at h1
    unfold comparisonWord at h1
    rw [hw_len, Nat.mul_div_right n (by decide : 0 < 2)] at h1
    dsimp only at h1
    rw [hwa] at h1
    exact h1
  have hlb := (comparison_ltf_weight_ge g hcomp).2.1 hn
  omega

/-- **Strict Depth-1 Separation `\widehat{LT}_1 ⊊ LT_1` (`hat_lt1_strict_subset_lt1`):**
every polynomial-weight depth-1 threshold language is in `LT_1`, while `comparisonWord` lies in
`LT_1` and outside both `\widehat{LT}_1` and polynomial-fan-in unweighted `MAJ_1`. -/
theorem hat_lt1_strict_subset_lt1 :
    (∀ L, InHatLT1 L → InLT1 L) ∧
      InLT1 comparisonWord ∧ ¬ InHatLT1 comparisonWord ∧ ¬ InUnweightedMaj1 comparisonWord :=
  ⟨fun _ h => inHatLT1_subset_inLT1 h, comparisonWord_in_LT1, comparisonWord_not_in_HatLT1,
    fun h => comparisonWord_not_in_HatLT1 ((inHatLT1_iff_inUnweightedMaj1 _).mpr h)⟩

end PNP.GHRWeightBoundMurogaCore
