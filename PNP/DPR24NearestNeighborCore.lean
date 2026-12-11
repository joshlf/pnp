/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Nearest Neighbor Complexity, Min-Plus PTFs, and Fundamental Circuit Separations (DPR24)

This module formalizes Sections 3 and 5 (plus Appendix A.1–A.3 and A.11) of DiCicco, Podolskii,
and Reichman, *"Nearest Neighbor Complexity and Boolean Circuits"* (ECCC `TR24-025`, 2024;
`arXiv:2402.06740`, `doi:10.48550/arXiv.2402.06740`):

1. **Concrete Models & Subfunction Closure (`Section 1`):**
   - Defines Boolean vectors, Hamming weight `hammingWeight`, Hamming distance `hammingDist`,
     squared Euclidean distance `sqDist` (real) and `sqDistBoolRat` (rational), and variable
     substitutions `SubstCoord` and `IsSubfunction`.
   - Defines nearest neighbor representations `NNRep`, rational representations `NNRatRep`
     (including common-denominator fixed-precision `HasCommonDenomBound`), Hamming representations
     `HNNRep`, and min-plus polynomial threshold functions `MPPTF`.
2. **Min-Plus PTF Equivalence & Log-Bit Complexity (`Section 2`):**
   - Proves `lemma4_nn_to_mpptf` (via finite-precision rounding on `{0, 1}^n`),
     `lemma4_nnRatCommon_to_mpptf`, and `lemma4_hnn_to_mpptf`.
   - Proves `lemma5_mpptf_to_nnRat` (`n + 1` dimensions with explicit dyadic denominator
     `O(n W^2)` and numerator `O(n^2 W^4)`), `lemma5_mpptf_to_nn` (via `toNNRep`), and
     `lemma5_mpptf_to_hnn` (`6nW + 4W + 1` dimensions via opposite-parity padding to avoid ties).
   - Derives quantitative `thm1_nn_closure_iff_mpptf`, `thm1_hnn_closure_poly_iff`,
     `thm13_nnRat_logBits_iff`, and `corollary1_xor_in_hnn_closure` (`XOR_n` in `n + 1`
     HNN-closure anchors, separating fixed-dimension `HNN` from its closure `HNN_closure`).
3. **DNFs & CNFs in `NN` (`Section 3`, `Theorem 9`):**
   - Proves `thm9_dnf_width7_nnRat` using DPR24's `{-1/4, 1/2, 5/4}` construction for width `1 ≤ k ≤ 7`.
   - Exhibits `thm9_width8_counterexample` showing DPR24's literal `{-1/4, 1/2, 5/4}` ties at width
     `8` and fails at width `9`.
   - Supplies two complete repairs for arbitrary clause widths `k ≥ 0`:
     `thm9_dnf_general_nnRat` in `n` dimensions (`3/2 - 1/(2k)` / `-1/2 + 1/(2k)`) and
     `thm9_dnf_const_bits_nnRat` in `n + 1` dimensions with constant half-integer coordinates
     `{-1/2, 0, 1/2, 1, 3/2}`, plus the dual CNF corollaries `thm9_cnf_*`.
4. **Disjointness, Hamming Components, `k`-CNFs, and Even Majority (`Section 4`):**
   - Proves `thm10_disj_hnn` (`3n` HNN anchors for `DISJ_n` with `P`/`N` corrected) and
     `thm10_paper_swap_computes_not_disj` (showing the swapped anchor sets compute `¬DISJ_n`).
   - Proves `lemma3_hnn_anchors_ge_components`, `lemma7_kcnf_many_components`,
     `thm11_kcnf_separates_hnn_from_nn` (`HNN ⊊ NN`), and `thm12_even_maj_hnn_lb` (`n/2 + 2`
     lower bound for even-input majority).
-/

set_option autoImplicit false

namespace PNP.DPR24NearestNeighborCore

open scoped BigOperators

/-! ## Section 1: Boolean Distance, Nearest Neighbor Representations, and Min-Plus PTFs -/

/-- Embed a Boolean bit into `ℝ` (`true ↦ 1`, `false ↦ 0`). -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- Embed a Boolean bit into `ℚ` (`true ↦ 1`, `false ↦ 0`). -/
def boolToRat (b : Bool) : ℚ := if b then 1 else 0

/-- Embed a Boolean bit into `ℤ` (`true ↦ 1`, `false ↦ 0`). -/
def boolToInt (b : Bool) : ℤ := if b then 1 else 0

/-- Embed a Boolean bit into `ℕ` (`true ↦ 1`, `false ↦ 0`). -/
def boolToNat (b : Bool) : ℕ := if b then 1 else 0

/-- Hamming weight of a Boolean vector. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, boolToNat (x i)

/-- Hamming distance between two Boolean vectors. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i != y i then 1 else 0

/-- Squared Euclidean distance `Δ(x, p) = ∑ (x_i - p_i)^2` from a Boolean vector to a real anchor. -/
def sqDist {n : ℕ} (x : Fin n → Bool) (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (boolToReal (x i) - p i) ^ 2

/-- Euclidean distance `‖x - p‖_2 = √(Δ(x, p))` from a Boolean vector to a real anchor. -/
noncomputable def euclidDist {n : ℕ} (x : Fin n → Bool) (p : Fin n → ℝ) : ℝ :=
  Real.sqrt (sqDist x p)

/-- Squared Euclidean distance `Δ(x, p) = ∑ (x_i - p_i)^2` in `ℚ`. -/
def sqDistRat {n : ℕ} (x : Fin n → ℚ) (p : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, (x i - p i) ^ 2

/-- Squared Euclidean distance `Δ(x, p)` in `ℚ` from a Boolean vector. -/
def sqDistBoolRat {n : ℕ} (x : Fin n → Bool) (p : Fin n → ℚ) : ℚ :=
  sqDistRat (fun i => boolToRat (x i)) p

/-- Real embedding of `true` is `1`. -/
@[simp] lemma boolToReal_true : boolToReal true = 1 := rfl
/-- Real embedding of `false` is `0`. -/
@[simp] lemma boolToReal_false : boolToReal false = 0 := rfl
/-- Rational embedding of `true` is `1`. -/
@[simp] lemma boolToRat_true : boolToRat true = 1 := rfl
/-- Rational embedding of `false` is `0`. -/
@[simp] lemma boolToRat_false : boolToRat false = 0 := rfl
/-- Integer embedding of `true` is `1`. -/
@[simp] lemma boolToInt_true : boolToInt true = 1 := rfl
/-- Integer embedding of `false` is `0`. -/
@[simp] lemma boolToInt_false : boolToInt false = 0 := rfl
/-- Natural-number embedding of `true` is `1`. -/
@[simp] lemma boolToNat_true : boolToNat true = 1 := rfl
/-- Natural-number embedding of `false` is `0`. -/
@[simp] lemma boolToNat_false : boolToNat false = 0 := rfl

/-- Squared Boolean real embedding satisfies `(boolToReal b)^2 = boolToReal b`. -/
@[simp] lemma boolToReal_sq (b : Bool) : (boolToReal b) ^ 2 = boolToReal b := by
  cases b <;> norm_num

/-- Squared Boolean rational embedding satisfies `(boolToRat b)^2 = boolToRat b`. -/
@[simp] lemma boolToRat_sq (b : Bool) : (boolToRat b) ^ 2 = boolToRat b := by
  cases b <;> norm_num

private lemma sum_sub_distrib_nat {α : Type} (s : Finset α) (f g : α → ℕ)
    (hle : ∀ x ∈ s, g x ≤ f x) :
    (∑ x ∈ s, (f x - g x)) = (∑ x ∈ s, f x) - (∑ x ∈ s, g x) := by
  have hadd : (∑ x ∈ s, (f x - g x)) + ∑ x ∈ s, g x = ∑ x ∈ s, f x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hle x hx))
  omega

private lemma natAbs_le_of_abs_le {k : ℤ} {M : ℕ} (h : |k| ≤ (M : ℤ)) : k.natAbs ≤ M := by
  have hcast : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
  omega

private lemma abs_le_of_natAbs_le {k : ℤ} {M : ℕ} (h : k.natAbs ≤ M) : |k| ≤ (M : ℤ) := by
  have hcast : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
  omega

/-- Minimum element witness in a nonempty list with respect to `f`. -/
lemma list_min_witness {β α : Type} [LinearOrder α] (ls : List β) (hne : ls ≠ [])
    (f : β → α) : ∃ b ∈ ls, ∀ b' ∈ ls, f b ≤ f b' := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨a, by simp, fun b' hb' => by simp_all⟩
    | cons c tl' =>
      obtain ⟨m, hm_mem, hm_le⟩ := ih (List.cons_ne_nil c tl')
      by_cases h : f a ≤ f m
      · refine ⟨a, by simp, fun b' hb' => ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact le_rfl
        · exact le_trans h (hm_le b' hb')
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun b' hb' => ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact le_of_lt (lt_of_not_ge h)
        · exact hm_le b' hb'

/-- Squared Euclidean distance is always nonnegative. -/
lemma sqDist_nonneg {n : ℕ} (x : Fin n → Bool) (p : Fin n → ℝ) : 0 ≤ sqDist x p :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Euclidean distance strictly compares identically to squared Euclidean distance. -/
lemma euclidDist_lt_iff_sqDist_lt {n : ℕ} (x : Fin n → Bool) (p q : Fin n → ℝ) :
    euclidDist x p < euclidDist x q ↔ sqDist x p < sqDist x q :=
  Real.sqrt_lt_sqrt_iff (sqDist_nonneg x p)

/-- Squared distance to a Boolean anchor equals Hamming distance in `ℝ`. -/
lemma sqDist_bool_eq_hammingDist {n : ℕ} (x p : Fin n → Bool) :
    sqDist x (fun i => boolToReal (p i)) = (hammingDist x p : ℝ) := by
  unfold sqDist hammingDist
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rcases Bool.dichotomy (x i) with hx | hx <;> rcases Bool.dichotomy (p i) with hp | hp <;>
    rw [hx, hp] <;> simp [boolToReal]

/-- Casting `sqDistBoolRat` to `ℝ` agrees with `sqDist` at cast coordinates. -/
lemma sqDistBoolRat_cast_real {n : ℕ} (x : Fin n → Bool) (p : Fin n → ℚ) :
    ((sqDistBoolRat x p : ℚ) : ℝ) = sqDist x (fun i => (p i : ℝ)) := by
  unfold sqDistBoolRat sqDistRat sqDist
  rw [show ((∑ i : Fin n, (boolToRat (x i) - p i) ^ 2 : ℚ) : ℝ) =
      (Rat.castHom ℝ) (∑ i : Fin n, (boolToRat (x i) - p i) ^ 2) from rfl, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Rat.coe_castHom, map_pow, map_sub]
  cases x i <;> norm_num [boolToRat, boolToReal]

/-- Hamming distance is symmetric. -/
lemma hammingDist_symm {n : ℕ} (x y : Fin n → Bool) : hammingDist x y = hammingDist y x := by
  unfold hammingDist
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases x i <;> cases y i <;> rfl

/-- Hamming distance vanishes if and only if the vectors are equal. -/
lemma hammingDist_eq_zero_iff {n : ℕ} (x y : Fin n → Bool) : hammingDist x y = 0 ↔ x = y := by
  unfold hammingDist
  rw [@Finset.sum_eq_zero_iff (Fin n) ℕ]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
  · intro h i _
    subst h
    simp

/-- Triangle inequality for Hamming distance. -/
lemma hammingDist_triangle {n : ℕ} (x y z : Fin n → Bool) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  cases x i <;> cases y i <;> cases z i <;> decide

/-- Standard basis vector `e_i` in `{0, 1}^n` (`true` at `i`, `false` elsewhere). -/
def unitBoolVec {n : ℕ} (i : Fin n) : Fin n → Bool := fun j => decide (j = i)

/-- The all-`false` vector `0^n`. -/
def allFalseVec (n : ℕ) : Fin n → Bool := fun _ => false

/-- The all-`true` vector `1^n`. -/
def allTrueVec (n : ℕ) : Fin n → Bool := fun _ => true

/-- Hamming weight of `unitBoolVec i` is `1`. -/
lemma hammingWeight_unitBoolVec {n : ℕ} (i : Fin n) : hammingWeight (unitBoolVec i) = 1 := by
  unfold hammingWeight unitBoolVec
  have heq : (∑ j : Fin n, boolToNat (decide (j = i))) =
      ∑ j : Fin n, if j = i then 1 else 0 :=
    Finset.sum_congr rfl (fun j _ => by by_cases hj : j = i <;> simp [hj])
  rw [heq, Finset.sum_ite_eq']
  simp

/-- Hamming weight of `allFalseVec n` is `0`. -/
lemma hammingWeight_allFalseVec (n : ℕ) : hammingWeight (allFalseVec n) = 0 := by
  simp [hammingWeight, allFalseVec]

/-- Hamming weight of `allTrueVec n` is `n`. -/
lemma hammingWeight_allTrueVec (n : ℕ) : hammingWeight (allTrueVec n) = n := by
  simp [hammingWeight, allTrueVec]

/-- Hamming weight bounded above by dimension `n`. -/
lemma hammingWeight_le_dim {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  calc ∑ i : Fin n, boolToNat (x i) ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum (fun i _ => by cases x i <;> simp)
    _ = n := by simp

/-- Variable-substitution coordinate (`DPR24 Def 10`): duplicates an input variable or fixes a constant. -/
inductive SubstCoord (n : ℕ) where
  | var (i : Fin n)
  | const (b : Bool)
deriving DecidableEq

/-- Evaluate a variable substitution `v : {0,1}^n → {0,1}^{n'}`. -/
def evalSubst {n n' : ℕ} (v : Fin n' → SubstCoord n) (x : Fin n → Bool) : Fin n' → Bool :=
  fun j => match v j with
    | SubstCoord.var i => x i
    | SubstCoord.const b => b

/-- A function `f` is a subfunction of `g` (`DPR24 Def 10`) if `f(x) = g(v(x))` for some `v`. -/
def IsSubfunction {n n' : ℕ} (f : (Fin n → Bool) → Bool) (g : (Fin n' → Bool) → Bool) : Prop :=
  ∃ v : Fin n' → SubstCoord n, ∀ x : Fin n → Bool, f x = g (evalSubst v x)

/-- Drop the last coordinate fixed to `false`: `x ↦ (x_0, ..., x_{n-1}, false)`. -/
def appendFalseSubst (n : ℕ) : Fin (n + 1) → SubstCoord n :=
  Fin.snoc (fun i => SubstCoord.var i) (SubstCoord.const false)

/-- Evaluating `appendFalseSubst` appends `false` at `Fin.last n`. -/
lemma evalSubst_appendFalse {n : ℕ} (x : Fin n → Bool) :
    evalSubst (appendFalseSubst n) x = Fin.snoc x false := by
  ext j
  refine Fin.lastCases ?_ ?_ j <;> simp [evalSubst, appendFalseSubst]

/-- Real-valued Nearest Neighbor (`NN`) representation (`DPR24 Def 2`). -/
structure NNRep (n : ℕ) where
  -- Positive anchor points in `ℝ^n`.
  pos : List (Fin n → ℝ)
  -- Negative anchor points in `ℝ^n`.
  neg : List (Fin n → ℝ)
  -- Positive and negative anchor sets are disjoint.
  disjoint : ∀ p ∈ pos, p ∉ neg

/-- Total number of anchors `|P| + |N|` in an `NNRep`. -/
def NNRep.size {n : ℕ} (r : NNRep n) : ℕ := r.pos.length + r.neg.length

/-- Strict nearest-neighbor computation semantics (`DPR24 Def 2`). -/
def NNRep.Computes {n : ℕ} (r : NNRep n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    if f x then ∃ p ∈ r.pos, ∀ q ∈ r.neg, sqDist x p < sqDist x q
    else ∃ q ∈ r.neg, ∀ p ∈ r.pos, sqDist x q < sqDist x p

/-- Rational-valued Nearest Neighbor (`NNRat`) representation (`DPR24 §2, Thm 9, Thm 13`). -/
structure NNRatRep (n : ℕ) where
  -- Positive rational anchors in `ℚ^n`.
  pos : List (Fin n → ℚ)
  -- Negative rational anchors in `ℚ^n`.
  neg : List (Fin n → ℚ)
  -- Positive and negative anchor sets are disjoint.
  disjoint : ∀ p ∈ pos, p ∉ neg

/-- Total number of anchors `|P| + |N|` in an `NNRatRep`. -/
def NNRatRep.size {n : ℕ} (r : NNRatRep n) : ℕ := r.pos.length + r.neg.length

/-- Exact nearest-neighbor computation predicate over `ℚ^n`. -/
def NNRatRep.Computes {n : ℕ} (r : NNRatRep n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    if f x then ∃ p ∈ r.pos, ∀ q ∈ r.neg, sqDistBoolRat x p < sqDistBoolRat x q
    else ∃ q ∈ r.neg, ∀ p ∈ r.pos, sqDistBoolRat x q < sqDistBoolRat x p

/-- Negate an `NNRatRep` by swapping positive and negative anchor lists. -/
def NNRatRep.negate {n : ℕ} (r : NNRatRep n) : NNRatRep n where
  pos := r.neg
  neg := r.pos
  disjoint := fun q hq hp => r.disjoint q hp hq

/-- Negating an `NNRatRep` preserves size. -/
lemma NNRatRep.negate_size {n : ℕ} (r : NNRatRep n) : r.negate.size = r.size := by
  simp [NNRatRep.negate, NNRatRep.size, Nat.add_comm]

/-- Negating an `NNRatRep` computes `fun x => !(f x)`. -/
lemma NNRatRep.negate_computes {n : ℕ} {r : NNRatRep n} {f : (Fin n → Bool) → Bool}
    (hr : r.Computes f) : r.negate.Computes (fun x => !(f x)) := by
  intro x
  have hx := hr x
  cases hfx : f x <;> simp [NNRatRep.negate, hfx] at hx ⊢ <;> exact hx

/-- Common-denominator fixed-precision bound on an `NNRatRep` (formalizing bit-complexity). -/
def NNRatRep.HasCommonDenomBound {n : ℕ} (r : NNRatRep n) (D : ℕ) (M : ℕ) : Prop :=
  0 < D ∧
    ∀ p ∈ r.pos ++ r.neg, ∀ i : Fin n,
      ∃ num : ℤ, num.natAbs ≤ M ∧ p i = (num : ℚ) / (D : ℚ)

/-- Lift a rational `NNRatRep` to a real `NNRep`. -/
noncomputable def NNRatRep.toNNRep {n : ℕ} (r : NNRatRep n) : NNRep n where
  pos := r.pos.map (fun p i => (p i : ℝ))
  neg := r.neg.map (fun q i => (q i : ℝ))
  disjoint := by
    intro p hp hq
    simp only [List.mem_map] at hp hq
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, hqp⟩
    have hEq : p₀ = q₀ := by
      ext i; exact Rat.cast_injective (congrFun hqp i).symm
    subst hEq
    exact r.disjoint p₀ hp₀ hq₀

/-- Lifting an `NNRatRep` to `NNRep` preserves anchor count. -/
lemma NNRatRep.toNNRep_size {n : ℕ} (r : NNRatRep n) : r.toNNRep.size = r.size := by
  simp [NNRep.size, NNRatRep.size, NNRatRep.toNNRep]

/-- Lifting an `NNRatRep` to `NNRep` preserves computed functions. -/
lemma NNRatRep.toNNRep_computes {n : ℕ} {r : NNRatRep n} {f : (Fin n → Bool) → Bool}
    (h : r.Computes f) : r.toNNRep.Computes f := by
  intro x
  have hx := h x
  cases hfx : f x <;> simp [hfx] at hx ⊢
  · rcases hx with ⟨q, hq, hlt⟩
    refine ⟨fun i => (q i : ℝ), by simp only [NNRatRep.toNNRep]; exact List.mem_map_of_mem hq, ?_⟩
    intro p hp
    simp only [NNRatRep.toNNRep, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rw [← sqDistBoolRat_cast_real, ← sqDistBoolRat_cast_real]
    exact_mod_cast hlt p₀ hp₀
  · rcases hx with ⟨p, hp, hlt⟩
    refine ⟨fun i => (p i : ℝ), by simp only [NNRatRep.toNNRep]; exact List.mem_map_of_mem hp, ?_⟩
    intro q hq
    simp only [NNRatRep.toNNRep, List.mem_map] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    rw [← sqDistBoolRat_cast_real, ← sqDistBoolRat_cast_real]
    exact_mod_cast hlt q₀ hq₀

/-- Boolean Hamming Nearest Neighbor (`HNN`) representation (`DPR24 Def 2`). -/
structure HNNRep (n : ℕ) where
  -- Positive Boolean anchors in `{0, 1}^n`.
  pos : List (Fin n → Bool)
  -- Negative Boolean anchors in `{0, 1}^n`.
  neg : List (Fin n → Bool)
  -- Positive and negative anchor sets are disjoint.
  disjoint : ∀ p ∈ pos, p ∉ neg

/-- Total number of anchors `|P| + |N|` in an `HNNRep`. -/
def HNNRep.size {n : ℕ} (r : HNNRep n) : ℕ := r.pos.length + r.neg.length

/-- Strict Hamming nearest-neighbor computation predicate (`DPR24 Def 2`). -/
def HNNRep.Computes {n : ℕ} (r : HNNRep n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    if f x then ∃ p ∈ r.pos, ∀ q ∈ r.neg, hammingDist x p < hammingDist x q
    else ∃ q ∈ r.neg, ∀ p ∈ r.pos, hammingDist x q < hammingDist x p

/-- Embed an `HNNRep` into `NNRep` via `boolToReal`. -/
noncomputable def HNNRep.toNNRep {n : ℕ} (r : HNNRep n) : NNRep n where
  pos := r.pos.map (fun p i => boolToReal (p i))
  neg := r.neg.map (fun q i => boolToReal (q i))
  disjoint := by
    intro p hp hq
    simp only [List.mem_map] at hp hq
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, hqp⟩
    have hEq : p₀ = q₀ := by
      ext i
      have hi := congrFun hqp i
      cases hp0 : p₀ i <;> cases hq0 : q₀ i <;> simp [hp0, hq0, boolToReal] at hi ⊢
    subst hEq
    exact r.disjoint p₀ hp₀ hq₀

/-- Lifting `HNNRep` to `NNRep` preserves size. -/
lemma HNNRep.toNNRep_size {n : ℕ} (r : HNNRep n) : r.toNNRep.size = r.size := by
  simp [NNRep.size, HNNRep.size, HNNRep.toNNRep]

/-- Lifting `HNNRep` to `NNRep` preserves computed functions. -/
lemma HNNRep.toNNRep_computes {n : ℕ} {r : HNNRep n} {f : (Fin n → Bool) → Bool}
    (h : r.Computes f) : r.toNNRep.Computes f := by
  intro x
  have hx := h x
  cases hfx : f x <;> simp [hfx] at hx ⊢
  · rcases hx with ⟨q, hq, hlt⟩
    refine ⟨fun i => boolToReal (q i),
      by simp only [HNNRep.toNNRep]; exact List.mem_map_of_mem hq, ?_⟩
    intro p hp
    simp only [HNNRep.toNNRep, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rw [sqDist_bool_eq_hammingDist, sqDist_bool_eq_hammingDist]
    exact_mod_cast hlt p₀ hp₀
  · rcases hx with ⟨p, hp, hlt⟩
    refine ⟨fun i => boolToReal (p i),
      by simp only [HNNRep.toNNRep]; exact List.mem_map_of_mem hp, ?_⟩
    intro q hq
    simp only [HNNRep.toNNRep, List.mem_map] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    rw [sqDist_bool_eq_hammingDist, sqDist_bool_eq_hammingDist]
    exact_mod_cast hlt q₀ hq₀

/-- Integral affine linear form `L(x) = ∑_i w_i x_i + c` used in `MPPTF` (`DPR24 Def 4`). -/
structure IntAffineForm (n : ℕ) where
  -- Integer variable coefficients `w_i`.
  weights : Fin n → ℤ
  -- Integer constant term `c`.
  const : ℤ

/-- Evaluate an integral affine form on `x : Fin n → Bool`. -/
def IntAffineForm.eval {n : ℕ} (L : IntAffineForm n) (x : Fin n → Bool) : ℤ :=
  (∑ i : Fin n, L.weights i * boolToInt (x i)) + L.const

/-- Coefficient-and-constant magnitude bound `|w_i| ≤ W` and `|c| ≤ W`. -/
def IntAffineForm.BoundedBy {n : ℕ} (L : IntAffineForm n) (W : ℤ) : Prop :=
  (∀ i : Fin n, |L.weights i| ≤ W) ∧ |L.const| ≤ W

/-- Uniform bound on `|L.eval x|` from `L.BoundedBy (W : ℤ)`. -/
lemma IntAffineForm.eval_abs_le {n W : ℕ} {L : IntAffineForm n}
    (hL : L.BoundedBy (W : ℤ)) (x : Fin n → Bool) :
    |L.eval x| ≤ (W : ℤ) * ((n : ℤ) + 1) := by
  rcases hL with ⟨hw, hc⟩
  unfold IntAffineForm.eval
  calc |((∑ i : Fin n, L.weights i * boolToInt (x i)) + L.const)|
      ≤ |∑ i : Fin n, L.weights i * boolToInt (x i)| + |L.const| := abs_add_le _ _
    _ ≤ (∑ i : Fin n, |L.weights i * boolToInt (x i)|) + |L.const| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ ≤ (∑ _i : Fin n, (W : ℤ)) + (W : ℤ) := by
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_) hc
        rw [abs_mul]
        have hbi : |boolToInt (x i)| ≤ 1 := by cases x i <;> simp
        calc |L.weights i| * |boolToInt (x i)| ≤ |L.weights i| * 1 :=
              mul_le_mul_of_nonneg_left hbi (abs_nonneg _)
          _ = |L.weights i| := mul_one _
          _ ≤ (W : ℤ) := hw i
    _ = (W : ℤ) * ((n : ℤ) + 1) := by simp [Finset.sum_const]; ring

/-- Monotonicity of `IntAffineForm.BoundedBy` under larger bounds. -/
lemma IntAffineForm.BoundedBy.mono {n : ℕ} {L : IntAffineForm n} {W₁ W₂ : ℤ}
    (h1 : L.BoundedBy W₁) (hle : W₁ ≤ W₂) : L.BoundedBy W₂ :=
  ⟨fun i => le_trans (h1.1 i) hle, le_trans h1.2 hle⟩

/-- Real-valued affine linear form used in finite-precision rounding (`Lemma 4`). -/
structure RealAffineForm (n : ℕ) where
  -- Real variable coefficients `w_i`.
  weights : Fin n → ℝ
  -- Real constant term `c`.
  const : ℝ

/-- Evaluate a real affine form on `x : Fin n → Bool`. -/
def RealAffineForm.eval {n : ℕ} (L : RealAffineForm n) (x : Fin n → Bool) : ℝ :=
  (∑ i : Fin n, L.weights i * boolToReal (x i)) + L.const

/-- Min-plus polynomial threshold function (`MPPTF`, `DPR24 Def 4`). -/
structure MPPTF (n : ℕ) where
  -- Left-hand family `{L_1, ..., L_{ℓ_1}}`.
  left : List (IntAffineForm n)
  -- Right-hand family `{R_1, ..., R_{ℓ_2}}`.
  right : List (IntAffineForm n)

/-- Total number of affine terms `ℓ_1 + ℓ_2` in an `MPPTF`. -/
def MPPTF.termCount {n : ℕ} (M : MPPTF n) : ℕ := M.left.length + M.right.length

/-- Maximum weight-and-constant magnitude bound for an `MPPTF`. -/
def MPPTF.WeightBoundedBy {n : ℕ} (M : MPPTF n) (W : ℤ) : Prop :=
  ∀ L ∈ M.left ++ M.right, L.BoundedBy W

/-- Computation predicate `f(x) = 1 ↔ min_i L_i(x) ≤ min_j R_j(x)` (`DPR24 Def 4`). -/
def MPPTF.Computes {n : ℕ} (M : MPPTF n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    if f x then ∃ L ∈ M.left, ∀ R ∈ M.right, L.eval x ≤ R.eval x
    else ∃ R ∈ M.right, ∀ L ∈ M.left, R.eval x < L.eval x

/-- Pull an integral affine form back along a variable substitution `v`. -/
def IntAffineForm.subst {n n' : ℕ} (L : IntAffineForm n') (v : Fin n' → SubstCoord n) :
    IntAffineForm n where
  weights := fun i => ∑ j : Fin n', if v j = SubstCoord.var i then L.weights j else 0
  const := L.const + ∑ j : Fin n', if v j = SubstCoord.const true then L.weights j else 0

/-- Substitution preserves evaluation of an integral affine form: `(L.subst v).eval x = L.eval (evalSubst v x)`. -/
lemma IntAffineForm.eval_subst {n n' : ℕ} (L : IntAffineForm n') (v : Fin n' → SubstCoord n)
    (x : Fin n → Bool) : (L.subst v).eval x = L.eval (evalSubst v x) := by
  unfold IntAffineForm.eval IntAffineForm.subst evalSubst
  dsimp only
  have hswap : (∑ i : Fin n, (∑ j : Fin n', if v j = SubstCoord.var i then L.weights j else 0) *
      boolToInt (x i)) =
      ∑ j : Fin n', match v j with | SubstCoord.var i => L.weights j * boolToInt (x i) | _ => 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    cases hv : v j with
    | var k =>
      have hite : (∑ i : Fin n, (if SubstCoord.var k = SubstCoord.var i then L.weights j else 0) *
          boolToInt (x i)) =
          ∑ i : Fin n, if i = k then L.weights j * boolToInt (x k) else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hik : i = k
        · subst hik; simp
        · have hneq : SubstCoord.var k ≠ SubstCoord.var i := fun h => hik (SubstCoord.var.inj h).symm
          simp [hik, hneq]
      rw [hite]; simp
    | const _ => simp
  have hconst : (∑ j : Fin n', if v j = SubstCoord.const true then L.weights j else 0) =
      ∑ j : Fin n', match v j with | SubstCoord.const b => L.weights j * boolToInt b | _ => 0 :=
    Finset.sum_congr rfl (fun j _ => by cases v j with | var _ => simp | const b => cases b <;> simp)
  have hsplit : (∑ j : Fin n', L.weights j * boolToInt (match v j with
      | SubstCoord.var i => x i
      | SubstCoord.const b => b)) =
      (∑ j : Fin n', match v j with | SubstCoord.var i => L.weights j * boolToInt (x i) | _ => 0) +
      (∑ j : Fin n', match v j with | SubstCoord.const b => L.weights j * boolToInt b | _ => 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by cases v j <;> simp)
  rw [hswap, hconst]
  linarith

/-- Magnitude bound for a substituted integral affine form. -/
lemma IntAffineForm.subst_boundedBy {n n' : ℕ} {L : IntAffineForm n'} {W : ℤ}
    (v : Fin n' → SubstCoord n) (hL : L.BoundedBy W) (hW : 0 ≤ W) :
    (L.subst v).BoundedBy ((n' + 1 : ℤ) * W) := by
  rcases hL with ⟨hw, hc⟩
  have hrow : ∀ P : Fin n' → Prop, ∀ [DecidablePred P],
      |∑ j : Fin n', if P j then L.weights j else 0| ≤ (n' : ℤ) * W := by
    intro P _
    calc |∑ j : Fin n', if P j then L.weights j else 0|
        ≤ ∑ j : Fin n', |if P j then L.weights j else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n', W := Finset.sum_le_sum (fun j _ => by split_ifs; exact hw j; simp [hW])
      _ = (n' : ℤ) * W := by simp [Finset.sum_const]
  constructor
  · intro i
    exact le_trans (hrow _) (by nlinarith)
  · calc |(L.subst v).const|
        ≤ |L.const| + |∑ j : Fin n', if v j = SubstCoord.const true then L.weights j else 0| :=
          abs_add_le _ _
      _ ≤ W + (n' : ℤ) * W := add_le_add hc (hrow _)
      _ = (n' + 1 : ℤ) * W := by ring

/-- Pull an `MPPTF` back along a variable substitution `v`. -/
def MPPTF.subst {n n' : ℕ} (M : MPPTF n') (v : Fin n' → SubstCoord n) : MPPTF n where
  left := M.left.map (fun L => L.subst v)
  right := M.right.map (fun R => R.subst v)

/-- Substitution preserves `MPPTF` term count. -/
lemma MPPTF.subst_termCount {n n' : ℕ} (M : MPPTF n') (v : Fin n' → SubstCoord n) :
    (M.subst v).termCount = M.termCount := by
  simp [MPPTF.subst, MPPTF.termCount]

/-- Substitution computes any subfunction `f x = g (evalSubst v x)`. -/
lemma MPPTF.subst_computes {n n' : ℕ} {M : MPPTF n'} {g : (Fin n' → Bool) → Bool}
    {f : (Fin n → Bool) → Bool} {v : Fin n' → SubstCoord n}
    (hM : M.Computes g) (hv : ∀ x, f x = g (evalSubst v x)) :
    (M.subst v).Computes f := by
  intro x
  have hgx := hM (evalSubst v x)
  rw [← hv x] at hgx
  cases hfx : f x <;> simp [hfx] at hgx ⊢
  · rcases hgx with ⟨R, hR, hlt⟩
    refine ⟨R.subst v, by simp only [MPPTF.subst]; exact List.mem_map_of_mem hR, ?_⟩
    intro L hL
    simp only [MPPTF.subst, List.mem_map] at hL
    rcases hL with ⟨L₀, hL₀, rfl⟩
    rw [IntAffineForm.eval_subst, IntAffineForm.eval_subst]
    exact hlt L₀ hL₀
  · rcases hgx with ⟨L, hL, hle⟩
    refine ⟨L.subst v, by simp only [MPPTF.subst]; exact List.mem_map_of_mem hL, ?_⟩
    intro R hR
    simp only [MPPTF.subst, List.mem_map] at hR
    rcases hR with ⟨R₀, hR₀, rfl⟩
    rw [IntAffineForm.eval_subst, IntAffineForm.eval_subst]
    exact hle R₀ hR₀

/-- Substitution scales an `MPPTF` weight bound by at most `n' + 1`. -/
lemma MPPTF.subst_weightBoundedBy {n n' : ℕ} {M : MPPTF n'} {W : ℤ}
    (v : Fin n' → SubstCoord n) (hM : M.WeightBoundedBy W) (hW : 0 ≤ W) :
    (M.subst v).WeightBoundedBy ((n' + 1 : ℤ) * W) := by
  intro L hL
  simp only [MPPTF.subst, List.mem_append, List.mem_map] at hL
  rcases hL with ⟨L₀, hL₀, rfl⟩ | ⟨R₀, hR₀, rfl⟩
  · exact IntAffineForm.subst_boundedBy v (hM L₀ (List.mem_append_left _ hL₀)) hW
  · exact IntAffineForm.subst_boundedBy v (hM R₀ (List.mem_append_right _ hR₀)) hW

/-! ## Section 2: `Lemma 4`, `Lemma 5`, `Theorem 1`, `Theorem 13`, and `Corollary 1` -/

/-- Exact decomposition of squared Euclidean distance: `Δ(x, p) = ∑ x_i + ∑ (-2 p_i) x_i + ∑ p_i^2`. -/
lemma sqDist_eq_boolWeight_add_realForm {n : ℕ} (x : Fin n → Bool) (p : Fin n → ℝ) :
    sqDist x p = (∑ i : Fin n, boolToReal (x i)) +
      RealAffineForm.eval ⟨fun i => -2 * p i, ∑ i : Fin n, (p i) ^ 2⟩ x := by
  unfold sqDist RealAffineForm.eval
  dsimp only
  calc
    ∑ i : Fin n, (boolToReal (x i) - p i) ^ 2
        = ∑ i : Fin n, (boolToReal (x i) + (-2 * p i * boolToReal (x i) + (p i) ^ 2)) :=
          Finset.sum_congr rfl (fun i _ => by have hx := boolToReal_sq (x i); nlinarith [hx])
    _ = (∑ i : Fin n, boolToReal (x i)) +
          ((∑ i : Fin n, -2 * p i * boolToReal (x i)) + ∑ i : Fin n, (p i) ^ 2) := by
          simp only [Finset.sum_add_distrib]

/-- Exact real affine form representing `‖p‖_2^2 - 2 ⟨p, x⟩`. -/
def realFormOfAnchor {n : ℕ} (p : Fin n → ℝ) : RealAffineForm n where
  weights := fun i => -2 * p i
  const := ∑ i : Fin n, (p i) ^ 2

private lemma sqDist_lt_iff_realForm_lt {n : ℕ} (x : Fin n → Bool) (p q : Fin n → ℝ) :
    sqDist x p < sqDist x q ↔ (realFormOfAnchor p).eval x < (realFormOfAnchor q).eval x := by
  rw [sqDist_eq_boolWeight_add_realForm x p, sqDist_eq_boolWeight_add_realForm x q]
  exact add_lt_add_iff_left _

/-- Floor-rounded integral affine form scaled by `D` (`Lemma 4`). -/
noncomputable def roundAnchorForm {n : ℕ} (D : ℕ) (p : Fin n → ℝ) : IntAffineForm n where
  weights := fun i => ⌊(D : ℝ) * (-2 * p i)⌋
  const := ⌊(D : ℝ) * (∑ i : Fin n, (p i) ^ 2)⌋

/-- Rounding error bound `0 ≤ D * (realFormOfAnchor p).eval x - (roundAnchorForm D p).eval x < n + 1`. -/
lemma roundAnchorForm_error {n : ℕ} (D : ℕ) (p : Fin n → ℝ) (x : Fin n → Bool) :
    0 ≤ (D : ℝ) * (realFormOfAnchor p).eval x - ((roundAnchorForm D p).eval x : ℝ) ∧
    (D : ℝ) * (realFormOfAnchor p).eval x - ((roundAnchorForm D p).eval x : ℝ) < (n + 1 : ℝ) := by
  unfold RealAffineForm.eval IntAffineForm.eval realFormOfAnchor roundAnchorForm
  dsimp only
  push_cast
  have hsum : (∑ i : Fin n, (D : ℝ) * (-2 * p i * boolToReal (x i))) -
      ∑ i : Fin n, (⌊(D : ℝ) * (-2 * p i)⌋ : ℝ) * (boolToInt (x i) : ℝ) =
      ∑ i : Fin n, ((D : ℝ) * (-2 * p i) - (⌊(D : ℝ) * (-2 * p i)⌋ : ℝ)) *
        boolToReal (x i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hbi : (boolToInt (x i) : ℝ) = boolToReal (x i) := by cases x i <;> simp
    rw [hbi]; ring
  have hdiff :
      (D : ℝ) * ((∑ i : Fin n, (-2 * p i) * boolToReal (x i)) + ∑ i : Fin n, (p i) ^ 2) -
        ((∑ i : Fin n, (⌊(D : ℝ) * (-2 * p i)⌋ : ℝ) * (boolToInt (x i) : ℝ)) +
          (⌊(D : ℝ) * ∑ i : Fin n, (p i) ^ 2⌋ : ℝ)) =
      (∑ i : Fin n, ((D : ℝ) * (-2 * p i) - (⌊(D : ℝ) * (-2 * p i)⌋ : ℝ)) *
        boolToReal (x i)) +
        ((D : ℝ) * ∑ i : Fin n, (p i) ^ 2 - (⌊(D : ℝ) * ∑ i : Fin n, (p i) ^ 2⌋ : ℝ)) := by
    rw [mul_add, Finset.mul_sum]
    have hmul_assoc : (∑ i : Fin n, (D : ℝ) * ((-2 * p i) * boolToReal (x i))) =
        ∑ i : Fin n, (D : ℝ) * (-2 * p i * boolToReal (x i)) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [hmul_assoc]
    linarith [hsum]
  rw [hdiff]
  have hw0 : ∀ i : Fin n, 0 ≤ ((D : ℝ) * (-2 * p i) - (⌊(D : ℝ) * (-2 * p i)⌋ : ℝ)) *
      boolToReal (x i) := fun i => by
    have := Int.floor_le ((D : ℝ) * (-2 * p i))
    cases x i
    · simp [boolToReal]
    · simp [boolToReal]
  have hw1 : ∀ i : Fin n, ((D : ℝ) * (-2 * p i) - (⌊(D : ℝ) * (-2 * p i)⌋ : ℝ)) *
      boolToReal (x i) ≤ 1 := fun i => by
    have hlt := Int.lt_floor_add_one ((D : ℝ) * (-2 * p i))
    cases x i
    · simp [boolToReal]
    · simp only [boolToReal, ↓reduceIte, mul_one]; linarith
  have hc0 : 0 ≤ (D : ℝ) * ∑ i : Fin n, (p i) ^ 2 -
      (⌊(D : ℝ) * ∑ i : Fin n, (p i) ^ 2⌋ : ℝ) := by
    linarith [Int.floor_le ((D : ℝ) * ∑ i : Fin n, (p i) ^ 2)]
  have hc1 : (D : ℝ) * ∑ i : Fin n, (p i) ^ 2 -
      (⌊(D : ℝ) * ∑ i : Fin n, (p i) ^ 2⌋ : ℝ) < 1 := by
    linarith [Int.lt_floor_add_one ((D : ℝ) * ∑ i : Fin n, (p i) ^ 2)]
  constructor
  · exact add_nonneg (Finset.sum_nonneg (fun i _ => hw0 i)) hc0
  · have hsum_le : (∑ i : Fin n, ((D : ℝ) * (-2 * p i) - (⌊(D : ℝ) * (-2 * p i)⌋ : ℝ)) *
        boolToReal (x i)) ≤ (n : ℝ) :=
      (Finset.sum_le_sum (fun i _ => hw1 i)).trans (by simp)
    linarith

/-- `Lemma 4` (`NN ⊆ mpPTF(∞)`): any `m`-anchor `NNRep n` compiles to an `m`-term `MPPTF n`. -/
theorem lemma4_nn_to_mpptf {n : ℕ} (r : NNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes f) :
    ∃ M : MPPTF n, M.termCount = r.size ∧ M.Computes f := by
  classical
  let S : Finset ℝ :=
    (Finset.univ : Finset (Fin n → Bool)).biUnion fun x =>
      if f x then
        (r.pos.toFinset ×ˢ r.neg.toFinset).image
          (fun pq => (realFormOfAnchor pq.2).eval x - (realFormOfAnchor pq.1).eval x)
      else
        (r.neg.toFinset ×ˢ r.pos.toFinset).image
          (fun qp => (realFormOfAnchor qp.2).eval x - (realFormOfAnchor qp.1).eval x)
  let Spos := S.filter (fun z => 0 < z)
  obtain ⟨δ, hδpos, hδmin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, 0 < z → δ ≤ z := by
    by_cases hne : Spos.Nonempty
    · exact ⟨Spos.min' hne, (Finset.mem_filter.mp (Finset.min'_mem Spos hne)).2,
        fun z hz hzp => Finset.min'_le Spos z (Finset.mem_filter.mpr ⟨hz, hzp⟩)⟩
    · exact ⟨1, zero_lt_one, fun z hz hzp => absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzp⟩⟩ hne⟩
  obtain ⟨D, hDgt⟩ := exists_nat_gt ((2 * ((n : ℝ) + 1)) / δ)
  let D' := max D 1
  have hD'_delta : 2 * ((n : ℝ) + 1) < (D' : ℝ) * δ := by
    have h1 : (2 * ((n : ℝ) + 1)) / δ < (D' : ℝ) :=
      lt_of_lt_of_le hDgt (by exact_mod_cast le_max_left D 1)
    have h2 := mul_lt_mul_of_pos_right h1 hδpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hδpos)] at h2
  let M : MPPTF n := { left := r.pos.map (roundAnchorForm D'), right := r.neg.map (roundAnchorForm D') }
  refine ⟨M, by simp [M, MPPTF.termCount, NNRep.size], fun x => ?_⟩
  have hx := hr x
  have round_preserve : ∀ {u v : Fin n → ℝ},
      ((realFormOfAnchor v).eval x - (realFormOfAnchor u).eval x ∈ S) →
      sqDist x u < sqDist x v →
      (roundAnchorForm D' u).eval x < (roundAnchorForm D' v).eval x := by
    intro u v hmem hlt
    have hgap : δ ≤ (realFormOfAnchor v).eval x - (realFormOfAnchor u).eval x :=
      hδmin _ hmem (sub_pos.mpr ((sqDist_lt_iff_realForm_lt x u v).mp hlt))
    have hu := roundAnchorForm_error D' u x
    have hv := roundAnchorForm_error D' v x
    exact_mod_cast (show ((roundAnchorForm D' u).eval x : ℝ) < ((roundAnchorForm D' v).eval x : ℝ) by
      nlinarith [hu.1, hu.2, hv.1, hv.2, hD'_delta, hgap])
  cases hfx : f x <;> simp [hfx] at hx ⊢
  · rcases hx with ⟨q, hq, hlt⟩
    refine ⟨roundAnchorForm D' q, by simp only [M]; exact List.mem_map_of_mem hq, ?_⟩
    intro L hL
    simp only [M, List.mem_map] at hL
    rcases hL with ⟨p, hp, rfl⟩
    refine round_preserve (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, ?_⟩) (hlt p hp)
    simp only [hfx, Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_product,
      List.mem_toFinset]
    exact ⟨(q, p), ⟨hq, hp⟩, rfl⟩
  · rcases hx with ⟨p, hp, hlt⟩
    refine ⟨roundAnchorForm D' p, by simp only [M]; exact List.mem_map_of_mem hp, ?_⟩
    intro R hR
    simp only [M, List.mem_map] at hR
    rcases hR with ⟨q, hq, rfl⟩
    refine le_of_lt (round_preserve (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, ?_⟩) (hlt q hq))
    simp only [hfx, ↓reduceIte, Finset.mem_image, Finset.mem_product, List.mem_toFinset]
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

private def hnnAnchorForm {n : ℕ} (p : Fin n → Bool) : IntAffineForm n where
  weights := fun i => if p i then -1 else 1
  const := (hammingWeight p : ℤ)

private lemma eval_hnnAnchorForm {n : ℕ} (p x : Fin n → Bool) :
    (hnnAnchorForm p).eval x = (hammingDist x p : ℤ) := by
  unfold IntAffineForm.eval hnnAnchorForm hammingWeight hammingDist
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by
    cases x i <;> cases p i <;> simp [boolToInt, boolToNat])

/-- `Lemma 4` (`HNN ⊆ mpPTF(1)`): an `m`-anchor `HNNRep n` compiles to an `m`-term `MPPTF n`
with variable weights in `{-1, 1}` and constants in `[0, n]`. -/
theorem lemma4_hnn_to_mpptf {n : ℕ} (r : HNNRep n) (f : (Fin n → Bool) → Bool)
    (hr : r.Computes f) :
    ∃ M : MPPTF n,
      M.termCount = r.size ∧
      M.WeightBoundedBy (n : ℤ) ∧
      (∀ L ∈ M.left ++ M.right, ∀ i, |L.weights i| ≤ 1) ∧
      M.Computes f := by
  let M : MPPTF n := { left := r.pos.map hnnAnchorForm, right := r.neg.map hnnAnchorForm }
  have hbnd : ∀ p : Fin n → Bool, (hnnAnchorForm p).BoundedBy (n : ℤ) := fun p =>
    ⟨fun i => by
      have hnpos : (1 : ℤ) ≤ n := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      cases hp : p i <;> simp [hnnAnchorForm, hp] <;> omega, by
      have hle_nat : hammingWeight p ≤ n := hammingWeight_le_dim p
      have hle_int : (hammingWeight p : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle_nat
      change |(hammingWeight p : ℤ)| ≤ (n : ℤ)
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact hle_int⟩
  refine ⟨M, by simp [M, MPPTF.termCount, HNNRep.size], ?_, ?_, ?_⟩
  · intro L hL
    simp only [M, List.mem_append, List.mem_map] at hL
    rcases hL with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩
    · exact hbnd p
    · exact hbnd q
  · intro L hL i
    simp only [M, List.mem_append, List.mem_map] at hL
    rcases hL with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩
    · cases hp : p i <;> simp [hnnAnchorForm, hp]
    · cases hq : q i <;> simp [hnnAnchorForm, hq]
  · intro x
    have hx := hr x
    cases hfx : f x <;> simp [hfx] at hx ⊢
    · rcases hx with ⟨q, hq, hlt⟩
      refine ⟨hnnAnchorForm q, by simp only [M]; exact List.mem_map_of_mem hq, ?_⟩
      intro L hL
      simp only [M, List.mem_map] at hL
      rcases hL with ⟨p, hp, rfl⟩
      rw [eval_hnnAnchorForm, eval_hnnAnchorForm]
      exact_mod_cast hlt p hp
    · rcases hx with ⟨p, hp, hlt⟩
      refine ⟨hnnAnchorForm p, by simp only [M]; exact List.mem_map_of_mem hp, ?_⟩
      intro R hR
      simp only [M, List.mem_map] at hR
      rcases hR with ⟨q, hq, rfl⟩
      rw [eval_hnnAnchorForm, eval_hnnAnchorForm]
      exact le_of_lt (by exact_mod_cast hlt q hq)

private def ratCommonForm {n : ℕ} (D : ℕ) (p : Fin n → ℚ) : IntAffineForm n where
  weights := fun i => -2 * (D : ℤ) * (p i * (D : ℚ)).num
  const := ∑ i : Fin n, (p i * (D : ℚ)).num ^ 2

private lemma sqDistBoolRat_mul_sq_common {n : ℕ} (D : ℕ) (hD : 0 < D) (p : Fin n → ℚ)
    (hp : ∀ i, ∃ num : ℤ, p i = (num : ℚ) / (D : ℚ)) (x : Fin n → Bool) :
    ((D : ℚ) ^ 2) * (sqDistBoolRat x p - ∑ i : Fin n, boolToRat (x i)) =
      ((ratCommonForm D p).eval x : ℚ) := by
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hnum_eq : ∀ i, p i * (D : ℚ) = ((p i * (D : ℚ)).num : ℚ) := fun i => by
    rcases hp i with ⟨num, hpi⟩
    have hmul : p i * (D : ℚ) = (num : ℚ) := by rw [hpi, div_mul_cancel₀ _ hDne]
    rw [hmul]; simp
  unfold sqDistBoolRat sqDistRat IntAffineForm.eval ratCommonForm
  dsimp only
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hpi : p i = ((p i * (D : ℚ)).num : ℚ) / (D : ℚ) := by
    rw [← hnum_eq i, mul_div_cancel_right₀ _ hDne]
  have hbi : (boolToInt (x i) : ℚ) = boolToRat (x i) := by cases x i <;> simp
  rw [hbi, hpi]
  field_simp [hDne]
  cases x i <;> simp [boolToRat] <;> ring

/-- `Lemma 4` (common-denominator fixed-precision `NNRatRep` -> `MPPTF(poly)`): converts an `m`-anchor
rational representation with common denominator `D` and numerator bound `M` into an `m`-term `MPPTF`
with weights bounded by `max (2 * D * M) (n * M^2)`. -/
theorem lemma4_nnRatCommon_to_mpptf {n : ℕ} (r : NNRatRep n) (f : (Fin n → Bool) → Bool)
    {D M : ℕ} (hr : r.Computes f) (hbound : r.HasCommonDenomBound D M) :
    ∃ mp : MPPTF n,
      mp.termCount = r.size ∧
      mp.WeightBoundedBy (max (2 * (D : ℤ) * M) ((n : ℤ) * (M : ℤ) ^ 2)) ∧
      mp.Computes f := by
  rcases hbound with ⟨hD, hp_form⟩
  let mp : MPPTF n := { left := r.pos.map (ratCommonForm D), right := r.neg.map (ratCommonForm D) }
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨mp, by simp [mp, MPPTF.termCount, NNRatRep.size], ?_, ?_⟩
  · intro L hL
    have handleAnchor : ∀ u ∈ r.pos ++ r.neg,
        (ratCommonForm D u).BoundedBy (max (2 * (D : ℤ) * M) ((n : ℤ) * (M : ℤ) ^ 2)) := by
      intro u hu
      have hu' := hp_form u hu
      constructor
      · intro i
        rcases hu' i with ⟨num, hnum, hui⟩
        have hmul : u i * (D : ℚ) = (num : ℚ) := by rw [hui, div_mul_cancel₀ _ hDne]
        change |-2 * (D : ℤ) * (u i * (D : ℚ)).num| ≤ _
        rw [hmul, Rat.num_intCast]
        have hnum_le : |num| ≤ (M : ℤ) := abs_le_of_natAbs_le hnum
        have habs : |-2 * (D : ℤ) * num| = 2 * (D : ℤ) * |num| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by exact_mod_cast hD)]
        rw [habs]
        exact le_trans (mul_le_mul_of_nonneg_left hnum_le (by positivity)) (le_max_left _ _)
      · change |∑ i : Fin n, (u i * (D : ℚ)).num ^ 2| ≤ _
        rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
        calc ∑ i : Fin n, (u i * (D : ℚ)).num ^ 2
            ≤ ∑ _i : Fin n, (M : ℤ) ^ 2 := Finset.sum_le_sum (fun i _ => by
                rcases hu' i with ⟨num, hnum, hui⟩
                have hmul : u i * (D : ℚ) = (num : ℚ) := by rw [hui, div_mul_cancel₀ _ hDne]
                rw [hmul, Rat.num_intCast]
                have habs : |num| ≤ (M : ℤ) := abs_le_of_natAbs_le hnum
                nlinarith [sq_abs num, abs_nonneg num])
          _ = (n : ℤ) * (M : ℤ) ^ 2 := by simp [Finset.sum_const]
          _ ≤ max (2 * (D : ℤ) * M) ((n : ℤ) * (M : ℤ) ^ 2) := le_max_right _ _
    simp only [mp, List.mem_append, List.mem_map] at hL
    rcases hL with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact handleAnchor u (List.mem_append_left _ hu)
    · exact handleAnchor u (List.mem_append_right _ hu)
  · intro x
    have hx := hr x
    have hD2pos : (0 : ℚ) < (D : ℚ) ^ 2 := by positivity
    have hlt_map : ∀ {u v}, u ∈ r.pos ++ r.neg → v ∈ r.pos ++ r.neg →
        sqDistBoolRat x u < sqDistBoolRat x v →
        (ratCommonForm D u).eval x < (ratCommonForm D v).eval x := by
      intro u v hu hv hlt
      have hu' := sqDistBoolRat_mul_sq_common D hD u (fun i => by
        rcases hp_form u hu i with ⟨num, _, hui⟩; exact ⟨num, hui⟩) x
      have hv' := sqDistBoolRat_mul_sq_common D hD v (fun i => by
        rcases hp_form v hv i with ⟨num, _, hvi⟩; exact ⟨num, hvi⟩) x
      exact_mod_cast (show ((ratCommonForm D u).eval x : ℚ) < ((ratCommonForm D v).eval x : ℚ) by
        rw [← hu', ← hv']; exact mul_lt_mul_of_pos_left (sub_lt_sub_right hlt _) hD2pos)
    cases hfx : f x <;> simp [hfx] at hx ⊢
    · rcases hx with ⟨q, hq, hlt⟩
      refine ⟨ratCommonForm D q, by simp only [mp]; exact List.mem_map_of_mem hq, ?_⟩
      intro L hL
      simp only [mp, List.mem_map] at hL
      rcases hL with ⟨p, hp, rfl⟩
      exact hlt_map (List.mem_append_right _ hq) (List.mem_append_left _ hp) (hlt p hp)
    · rcases hx with ⟨p, hp, hlt⟩
      refine ⟨ratCommonForm D p, by simp only [mp]; exact List.mem_map_of_mem hp, ?_⟩
      intro R hR
      simp only [mp, List.mem_map] at hR
      rcases hR with ⟨q, hq, rfl⟩
      exact le_of_lt (hlt_map (List.mem_append_left _ hp) (List.mem_append_right _ hq) (hlt q hq))

/-! ### `Lemma 5`: `MPPTF → NNRatRep (n+1)`, `MPPTF → NNRep (n+1)`, and `MPPTF → HNNRep` -/

/-- Parity-breaking shift `2 c + (if isRight then 1 else 0)` separating left and right sides. -/
def tieBreakCoeff (isRight : Bool) (c : ℤ) : ℤ :=
  2 * c + if isRight then 1 else 0

private def formSqSum {n : ℕ} (L : IntAffineForm n) : ℕ :=
  ∑ i : Fin n, (1 - 2 * L.weights i).natAbs ^ 2

/-- Uniform ceiling `W` bound derived from an `MPPTF`'s list of forms. -/
def MPPTF.maxWeightNat {n : ℕ} (M : MPPTF n) : ℕ :=
  (M.left ++ M.right).foldl (fun acc L =>
    max acc (max L.const.natAbs ((Finset.univ : Finset (Fin n)).sup (fun i => (L.weights i).natAbs)))) 0

/-- Every form in `M` is bounded by `(M.maxWeightNat : ℤ)`. -/
lemma MPPTF.weightBoundedBy_maxWeightNat {n : ℕ} (M : MPPTF n) :
    M.WeightBoundedBy (M.maxWeightNat : ℤ) := by
  have hfold_mono : ∀ (ls : List (IntAffineForm n)) (a : ℕ),
      a ≤ ls.foldl (fun acc L =>
        max acc (max L.const.natAbs ((Finset.univ : Finset (Fin n)).sup
          (fun i => (L.weights i).natAbs)))) a := by
    intro ls
    induction ls with
    | nil => intro a; exact le_rfl
    | cons _ tl ih => intro a; exact le_trans (le_max_left _ _) (ih _)
  have hfold_mem : ∀ (ls : List (IntAffineForm n)) (a : ℕ), ∀ L ∈ ls,
      max L.const.natAbs ((Finset.univ : Finset (Fin n)).sup (fun i => (L.weights i).natAbs)) ≤
        ls.foldl (fun acc L =>
          max acc (max L.const.natAbs ((Finset.univ : Finset (Fin n)).sup
            (fun i => (L.weights i).natAbs)))) a := by
    intro ls
    induction ls with
    | nil => intro _ _ h; simp at h
    | cons hd tl ih =>
      intro a L hL
      simp only [List.mem_cons] at hL
      rcases hL with rfl | htl
      · exact le_trans (le_max_right _ _) (hfold_mono tl _)
      · exact ih _ L htl
  intro L hL
  have hle := hfold_mem (M.left ++ M.right) 0 L hL
  exact ⟨fun i => abs_le_of_natAbs_le
      (le_trans (Finset.le_sup (f := fun j => (L.weights j).natAbs) (Finset.mem_univ i))
      (le_trans (le_max_right _ _) hle)),
    abs_le_of_natAbs_le (le_trans (le_max_left _ _) hle)⟩

private def nnSlackNum {n : ℕ} (T₀ T : ℕ) (isRight : Bool) (L : IntAffineForm n) : ℕ :=
  Int.toNat (4 * ((T : ℤ) ^ 2) + 4 * tieBreakCoeff isRight L.const - (formSqSum L : ℤ) + (T₀ : ℤ))

private lemma nnSlackNum_bounds {n W : ℕ} {L : IntAffineForm n}
    (hL : L.BoundedBy (W : ℤ)) (isRight : Bool) :
    let T₀ := n * (2 * W + 1) ^ 2 + 4 * (2 * W + 1)
    let T := 4 * T₀ + 4
    4 * T ^ 2 ≤ nnSlackNum T₀ T isRight L ∧
      nnSlackNum T₀ T isRight L ≤ 4 * T ^ 2 + 2 * T₀ ∧
      ((nnSlackNum T₀ T isRight L : ℤ) =
        4 * ((T : ℤ) ^ 2) + 4 * tieBreakCoeff isRight L.const - (formSqSum L : ℤ) + (T₀ : ℤ)) := by
  intro T₀ T
  rcases hL with ⟨hw, hc⟩
  have hS : formSqSum L ≤ n * (2 * W + 1) ^ 2 := by
    calc ∑ i : Fin n, (1 - 2 * L.weights i).natAbs ^ 2
        ≤ ∑ _i : Fin n, (2 * W + 1) ^ 2 := Finset.sum_le_sum (fun i _ => by
            have h1 := abs_le.mp (hw i)
            have hwi : |1 - 2 * L.weights i| ≤ (2 * W + 1 : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
            exact Nat.pow_le_pow_left (natAbs_le_of_abs_le hwi) 2)
      _ = n * (2 * W + 1) ^ 2 := by simp [Finset.sum_const]
  have hconst_abs : |tieBreakCoeff isRight L.const| ≤ 2 * (W : ℤ) + 1 := by
    unfold tieBreakCoeff
    have h1 := abs_le.mp hc
    cases isRight <;> rw [abs_le] <;> simp <;> constructor <;> linarith
  have hcsum_abs : |4 * tieBreakCoeff isRight L.const - (formSqSum L : ℤ)| ≤ (T₀ : ℤ) := by
    have h1 := abs_le.mp hconst_abs
    have h2 : (formSqSum L : ℤ) ≤ (n : ℤ) * (2 * (W : ℤ) + 1) ^ 2 := by exact_mod_cast hS
    have h3 : (0 : ℤ) ≤ (formSqSum L : ℤ) := Int.natCast_nonneg _
    have hT₀ : (T₀ : ℤ) = (n : ℤ) * (2 * (W : ℤ) + 1) ^ 2 + 4 * (2 * (W : ℤ) + 1) := by
      push_cast [T₀]; ring
    rw [abs_le]; constructor <;> linarith
  have hpos_int : 4 * ((T : ℤ) ^ 2) ≤
      4 * ((T : ℤ) ^ 2) + 4 * tieBreakCoeff isRight L.const - (formSqSum L : ℤ) + (T₀ : ℤ) := by
    linarith [(abs_le.mp hcsum_abs).1]
  have hup_int :
      4 * ((T : ℤ) ^ 2) + 4 * tieBreakCoeff isRight L.const - (formSqSum L : ℤ) + (T₀ : ℤ) ≤
      4 * ((T : ℤ) ^ 2) + 2 * (T₀ : ℤ) := by
    linarith [(abs_le.mp hcsum_abs).2]
  have htoNat : (nnSlackNum T₀ T isRight L : ℤ) =
      4 * ((T : ℤ) ^ 2) + 4 * tieBreakCoeff isRight L.const - (formSqSum L : ℤ) + (T₀ : ℤ) :=
    Int.toNat_of_nonneg (le_trans (by positivity) hpos_int)
  exact ⟨by exact_mod_cast (show (4 * T ^ 2 : ℤ) ≤ (nnSlackNum T₀ T isRight L : ℤ) by linarith),
    by exact_mod_cast (show (nnSlackNum T₀ T isRight L : ℤ) ≤ 4 * T ^ 2 + 2 * T₀ by linarith), htoNat⟩

private def ratCeilSqrtQuarter (d N : ℕ) : ℚ :=
  ((Nat.sqrt (d ^ 2 * N) + 1 : ℤ) : ℚ) / ((2 * d : ℕ) : ℚ)

private lemma ratCeilSqrtQuarter_approx {T₀ T N : ℕ}
    (hT₀_def : T = 4 * T₀ + 4) (hlo : 4 * T ^ 2 ≤ N) (hhi : N ≤ 4 * T ^ 2 + 2 * T₀) :
    let d := 32 * (2 * T + 1)
    let r := ratCeilSqrtQuarter d N
    0 ≤ r ^ 2 - (N : ℚ) / 4 ∧ r ^ 2 - (N : ℚ) / 4 < 1 / 32 ∧
      (T : ℚ) ≤ r ∧ r < (T : ℚ) + 1 / 8 := by
  intro d r
  have hd_pos : 0 < d := by dsimp [d]; positivity
  let s := Nat.sqrt (d ^ 2 * N)
  have hs_le : s ^ 2 ≤ d ^ 2 * N := by rw [sq]; exact Nat.sqrt_le _
  have hs_lt : d ^ 2 * N < (s + 1) ^ 2 := by
    calc d ^ 2 * N < ((d ^ 2 * N).sqrt + 1) * ((d ^ 2 * N).sqrt + 1) := Nat.lt_succ_sqrt (d ^ 2 * N)
      _ = (s + 1) ^ 2 := by dsimp [s]; ring
  have hs_bound_nat : s ≤ d * (2 * T + 1) := by
    have hN_lt : N < (2 * T + 1) ^ 2 := by nlinarith [hT₀_def, hhi]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (calc s ^ 2 ≤ d ^ 2 * N := hs_le
      _ ≤ d ^ 2 * (2 * T + 1) ^ 2 := Nat.mul_le_mul_left _ hN_lt.le
      _ = (d * (2 * T + 1)) ^ 2 := by ring)
  have hrsq : r ^ 2 = (((s + 1 : ℕ) : ℚ) ^ 2) / (4 * (d : ℚ) ^ 2) := by
    unfold r ratCeilSqrtQuarter; push_cast; ring
  have h1 : 0 < r ^ 2 - (N : ℚ) / 4 := by
    rw [hrsq]
    have hlt_q : (d : ℚ) ^ 2 * (N : ℚ) < ((s + 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast hs_lt
    have hden : (0 : ℚ) < 4 * (d : ℚ) ^ 2 := by positivity
    rw [div_sub_div _ _ hden.ne' (by norm_num)]
    exact div_pos (by linarith) (by positivity)
  have h2 : r ^ 2 - (N : ℚ) / 4 < 1 / 32 := by
    rw [hrsq]
    have hnum_le : ((s + 1 : ℕ) : ℚ) ^ 2 - (d : ℚ) ^ 2 * (N : ℚ) ≤ 2 * (s : ℚ) + 1 := by
      have hs_ge : (s : ℚ) ^ 2 ≤ (d : ℚ) ^ 2 * (N : ℚ) := by exact_mod_cast hs_le
      have : ((s + 1 : ℕ) : ℚ) ^ 2 = (s : ℚ) ^ 2 + 2 * (s : ℚ) + 1 := by push_cast; ring
      linarith
    have hs_q : (s : ℚ) ≤ (d : ℚ) * (2 * (T : ℚ) + 1) := by exact_mod_cast hs_bound_nat
    have hd_q : (d : ℚ) = 32 * (2 * (T : ℚ) + 1) := by push_cast [d]; ring
    have hT_q : (4 : ℚ) ≤ (T : ℚ) := by exact_mod_cast (show 4 ≤ T by omega)
    have hnum_bound : 2 * (s : ℚ) + 1 < (d : ℚ) ^ 2 / 8 := by rw [hd_q] at hs_q ⊢; nlinarith
    have hden : (0 : ℚ) < 4 * (d : ℚ) ^ 2 := by positivity
    calc ((s + 1 : ℕ) : ℚ) ^ 2 / (4 * (d : ℚ) ^ 2) - (N : ℚ) / 4
        = (((s + 1 : ℕ) : ℚ) ^ 2 - (d : ℚ) ^ 2 * (N : ℚ)) / (4 * (d : ℚ) ^ 2) := by
          field_simp [hd_pos.ne']
      _ ≤ (2 * (s : ℚ) + 1) / (4 * (d : ℚ) ^ 2) := div_le_div_of_nonneg_right hnum_le hden.le
      _ < ((d : ℚ) ^ 2 / 8) / (4 * (d : ℚ) ^ 2) := div_lt_div_of_pos_right hnum_bound hden
      _ = 1 / 32 := by field_simp [hd_pos.ne']; norm_num
  have h3 : (T : ℚ) ≤ r := by
    have hsq_lt : (2 * d * T) ^ 2 < (s + 1) ^ 2 := lt_of_le_of_lt
      (calc (2 * d * T) ^ 2 = d ^ 2 * (4 * T ^ 2) := by ring
        _ ≤ d ^ 2 * N := Nat.mul_le_mul_left _ hlo) hs_lt
    have hlt_nat : 2 * d * T < s + 1 := by
      by_contra hnot; push Not at hnot
      exact absurd (Nat.pow_le_pow_left hnot 2) (not_le_of_gt hsq_lt)
    unfold r ratCeilSqrtQuarter
    rw [le_div_iff₀ (by positivity)]
    push_cast
    exact_mod_cast (show T * (2 * d) ≤ s + 1 by nlinarith)
  have h4 : r < (T : ℚ) + 1 / 8 := by
    have hT₀_q : (T : ℚ) = 4 * (T₀ : ℚ) + 4 := by exact_mod_cast hT₀_def
    have hN_q : (N : ℚ) ≤ 4 * (T : ℚ) ^ 2 + 2 * (T₀ : ℚ) := by exact_mod_cast hhi
    have hT4 : (4 : ℚ) ≤ (T : ℚ) := by exact_mod_cast (show 4 ≤ T by omega)
    have hr_sq_lt : r ^ 2 < ((T : ℚ) + 1 / 8) ^ 2 := by
      have : (N : ℚ) / 4 + 1 / 32 < ((T : ℚ) + 1 / 8) ^ 2 := by nlinarith
      linarith
    by_contra hnot
    push Not at hnot
    linarith [sq_le_sq' (by linarith) hnot]
  exact ⟨h1.le, h2, h3, h4⟩

/-- Rational `(n + 1)`-dimensional anchor realizing an integral affine form with weight bound `W`. -/
def nnAnchorQ (n W : ℕ) (isRight : Bool) (L : IntAffineForm n) : Fin (n + 1) → ℚ :=
  let T₀ := n * (2 * W + 1) ^ 2 + 4 * (2 * W + 1)
  let T := 4 * T₀ + 4
  let d := 32 * (2 * T + 1)
  Fin.snoc (fun i : Fin n => (1 - 2 * (L.weights i : ℚ)) / 2)
    (ratCeilSqrtQuarter d (nnSlackNum T₀ T isRight L))

/-- Exact rational squared-distance expansion for `nnAnchorQ` on `Fin.snoc x b`. -/
lemma nnAnchorQ_dist_rat {n W : ℕ} {L : IntAffineForm n} (hL : L.BoundedBy (W : ℤ))
    (isRight : Bool) (x : Fin n → Bool) (b : Bool) :
    let T₀ := n * (2 * W + 1) ^ 2 + 4 * (2 * W + 1)
    let T := 4 * T₀ + 4
    let d := 32 * (2 * T + 1)
    let qv := ratCeilSqrtQuarter d (nnSlackNum T₀ T isRight L)
    let eps := qv ^ 2 - (nnSlackNum T₀ T isRight L : ℚ) / 4
    sqDistBoolRat (Fin.snoc x b) (nnAnchorQ n W isRight L) =
      ((tieBreakCoeff isRight (L.eval x) : ℚ) + ((T : ℚ) ^ 2 + (T₀ : ℚ) / 4) + eps) +
        (if b then 1 - 2 * qv else 0) := by
  intro T₀ T d qv eps
  have hN_q : (nnSlackNum T₀ T isRight L : ℚ) =
      4 * ((T : ℚ) ^ 2) + 4 * (tieBreakCoeff isRight L.const : ℚ) - (formSqSum L : ℚ) + (T₀ : ℚ) := by
    exact_mod_cast (nnSlackNum_bounds hL isRight).2.2
  unfold sqDistBoolRat sqDistRat nnAnchorQ
  rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have hhead : ∑ i : Fin n, (boolToRat (x i) - (1 - 2 * (L.weights i : ℚ)) / 2) ^ 2 =
      (∑ i : Fin n, 2 * (L.weights i : ℚ) * boolToRat (x i)) + (formSqSum L : ℚ) / 4 := by
    have hcongr : ∑ i : Fin n, (boolToRat (x i) - (1 - 2 * (L.weights i : ℚ)) / 2) ^ 2 =
        ∑ i : Fin n, (2 * (L.weights i : ℚ) * boolToRat (x i) +
          ((1 - 2 * (L.weights i : ℚ)) ^ 2) / 4) := Finset.sum_congr rfl (fun i _ => by
        cases x i <;> simp [boolToRat] <;> ring)
    rw [hcongr, Finset.sum_add_distrib]
    congr 1; unfold formSqSum; push_cast; rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsq : ((1 - 2 * L.weights i).natAbs : ℚ) ^ 2 = (1 - 2 * (L.weights i : ℚ)) ^ 2 := by
      have h1 : (((1 - 2 * L.weights i).natAbs : ℤ) : ℚ) ^ 2 = ((1 - 2 * L.weights i : ℤ) : ℚ) ^ 2 := by
        exact_mod_cast Int.natAbs_sq (1 - 2 * L.weights i)
      simp only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1
      exact h1
    rw [hsq, div_eq_mul_inv]
  have htail : (boolToRat b - qv) ^ 2 = qv ^ 2 + (if b then 1 - 2 * qv else 0) := by
    cases b
    · simp [boolToRat]
    · simp [boolToRat]; ring
  have heval : (tieBreakCoeff isRight (L.eval x) : ℚ) =
      (∑ i : Fin n, 2 * (L.weights i : ℚ) * boolToRat (x i)) + (tieBreakCoeff isRight L.const : ℚ) := by
    unfold IntAffineForm.eval tieBreakCoeff; push_cast; rw [mul_add, Finset.mul_sum]
    have hsum : (∑ i : Fin n, 2 * ((L.weights i : ℚ) * (boolToInt (x i) : ℚ))) =
        ∑ i : Fin n, 2 * (L.weights i : ℚ) * boolToRat (x i) :=
      Finset.sum_congr rfl (fun i _ => by cases x i <;> simp)
    rw [hsum, add_assoc]
  rw [hhead, htail, heval]; dsimp [eps]; linarith [hN_q]

/-- Common-denominator numerator and denominator bounds for `nnAnchorQ`. -/
lemma nnAnchorQ_denom_bound {n W : ℕ} {L : IntAffineForm n} (hL : L.BoundedBy (W : ℤ))
    (isRight : Bool) (i : Fin (n + 1)) :
    let T₀ := n * (2 * W + 1) ^ 2 + 4 * (2 * W + 1)
    let T := 4 * T₀ + 4
    let d := 32 * (2 * T + 1)
    ∃ num : ℤ, num.natAbs ≤ d * (2 * T + 1) + 1 ∧
      nnAnchorQ n W isRight L i = (num : ℚ) / ((2 * d : ℕ) : ℚ) := by
  intro T₀ T d
  refine Fin.lastCases
    ⟨(Nat.sqrt (d ^ 2 * nnSlackNum T₀ T isRight L) + 1 : ℤ), ?_, by
      simp only [nnAnchorQ, Fin.snoc_last, ratCeilSqrtQuarter, T₀, T, d]⟩
    (fun j => ⟨(d : ℤ) * (1 - 2 * L.weights j), ?_, by
      simp only [nnAnchorQ, Fin.snoc_castSucc]; push_cast
      field_simp [show (d : ℚ) ≠ 0 by dsimp [d]; positivity]⟩) i
  · have hN := nnSlackNum_bounds hL isRight
    have hT₀T : 2 * T₀ ≤ 4 * T := by omega
    have hN_lt : nnSlackNum T₀ T isRight L ≤ (2 * T + 1) ^ 2 := by
      have h1 : nnSlackNum T₀ T isRight L ≤ 4 * T ^ 2 + 2 * T₀ := hN.2.1; nlinarith
    have hs_le : Nat.sqrt (d ^ 2 * nnSlackNum T₀ T isRight L) ≤ d * (2 * T + 1) :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (calc
        (Nat.sqrt (d ^ 2 * nnSlackNum T₀ T isRight L)) ^ 2
            ≤ d ^ 2 * nnSlackNum T₀ T isRight L := by rw [sq]; exact Nat.sqrt_le _
        _ ≤ d ^ 2 * (2 * T + 1) ^ 2 := Nat.mul_le_mul_left _ hN_lt
        _ = (d * (2 * T + 1)) ^ 2 := by ring)
    have hnat_le := Nat.succ_le_succ hs_le
    have hcast : ((Nat.sqrt (d ^ 2 * nnSlackNum T₀ T isRight L) : ℤ) + 1) =
        ((Nat.sqrt (d ^ 2 * nnSlackNum T₀ T isRight L) + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Int.natAbs_natCast]; exact hnat_le
  · have hwj := abs_le.mp (hL.1 j)
    have hW_le : 2 * (W : ℤ) + 1 ≤ 2 * (T : ℤ) + 1 := by exact_mod_cast (by omega : 2 * W + 1 ≤ 2 * T + 1)
    have h2 : |1 - 2 * L.weights j| ≤ 2 * (T : ℤ) + 1 :=
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans hW_le
    have hd_pos : (0 : ℤ) ≤ d := by positivity
    have h3 : |(d : ℤ) * (1 - 2 * L.weights j)| ≤ (d : ℤ) * (2 * (T : ℤ) + 1) := by
      rw [abs_mul, abs_of_nonneg hd_pos]; exact mul_le_mul_of_nonneg_left h2 hd_pos
    exact natAbs_le_of_abs_le (h3.trans (by push_cast; linarith))

/-- Order-preservation lemma for `nnAnchorQ` across any `Fin.snoc x b` (`L₁.eval x < L₂.eval x`). -/
lemma nnAnchorQ_lt_of_eval_lt {n W : ℕ} {L₁ L₂ : IntAffineForm n}
    (h1 : L₁.BoundedBy (W : ℤ)) (h2 : L₂.BoundedBy (W : ℤ))
    (b₁ b₂ : Bool) (x : Fin n → Bool) (b : Bool) (hlt : L₁.eval x < L₂.eval x) :
    sqDistBoolRat (Fin.snoc x b) (nnAnchorQ n W b₁ L₁) <
      sqDistBoolRat (Fin.snoc x b) (nnAnchorQ n W b₂ L₂) := by
  let T₀ := n * (2 * W + 1) ^ 2 + 4 * (2 * W + 1)
  let T := 4 * T₀ + 4
  have hA1 := ratCeilSqrtQuarter_approx (T₀ := T₀) (N := nnSlackNum T₀ T b₁ L₁) rfl
    (nnSlackNum_bounds h1 b₁).1 (nnSlackNum_bounds h1 b₁).2.1
  have hA2 := ratCeilSqrtQuarter_approx (T₀ := T₀) (N := nnSlackNum T₀ T b₂ L₂) rfl
    (nnSlackNum_bounds h2 b₂).1 (nnSlackNum_bounds h2 b₂).2.1
  have hd1 := nnAnchorQ_dist_rat h1 b₁ x b
  have hd2 := nnAnchorQ_dist_rat h2 b₂ x b
  have htie : (tieBreakCoeff b₁ (L₁.eval x) : ℚ) + 1 ≤ (tieBreakCoeff b₂ (L₂.eval x) : ℚ) := by
    have hlt_z : tieBreakCoeff b₁ (L₁.eval x) + 1 ≤ tieBreakCoeff b₂ (L₂.eval x) := by
      unfold tieBreakCoeff; cases b₁ <;> cases b₂ <;> omega
    exact_mod_cast hlt_z
  cases b <;> simp at hd1 hd2 <;> linarith [hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2,
    hA2.1, hA2.2.1, hA2.2.2.1, hA2.2.2.2]

/-- Cross-side separation for `nnAnchorQ` (`L` vs `R`, handling `L.eval x ≤ R.eval x`). -/
lemma nnAnchorQ_sep_left_right {n W : ℕ} {L R : IntAffineForm n}
    (hL : L.BoundedBy (W : ℤ)) (hR : R.BoundedBy (W : ℤ))
    (x : Fin n → Bool) (b : Bool) :
    if L.eval x ≤ R.eval x then
      sqDistBoolRat (Fin.snoc x b) (nnAnchorQ n W false L) <
        sqDistBoolRat (Fin.snoc x b) (nnAnchorQ n W true R)
    else
      sqDistBoolRat (Fin.snoc x b) (nnAnchorQ n W true R) <
        sqDistBoolRat (Fin.snoc x b) (nnAnchorQ n W false L) := by
  let T₀ := n * (2 * W + 1) ^ 2 + 4 * (2 * W + 1)
  let T := 4 * T₀ + 4
  have hAL := ratCeilSqrtQuarter_approx (T₀ := T₀) (N := nnSlackNum T₀ T false L) rfl
    (nnSlackNum_bounds hL false).1 (nnSlackNum_bounds hL false).2.1
  have hAR := ratCeilSqrtQuarter_approx (T₀ := T₀) (N := nnSlackNum T₀ T true R) rfl
    (nnSlackNum_bounds hR true).1 (nnSlackNum_bounds hR true).2.1
  have hdL := nnAnchorQ_dist_rat hL false x b
  have hdR := nnAnchorQ_dist_rat hR true x b
  split_ifs with hle
  · have htie : (tieBreakCoeff false (L.eval x) : ℚ) + 1 ≤ (tieBreakCoeff true (R.eval x) : ℚ) := by
      unfold tieBreakCoeff; exact_mod_cast (show 2 * L.eval x + 0 + 1 ≤ 2 * R.eval x + 1 by omega)
    cases b <;> simp at hdL hdR <;> linarith [hAL.1, hAL.2.1, hAL.2.2.1, hAL.2.2.2,
      hAR.1, hAR.2.1, hAR.2.2.1, hAR.2.2.2]
  · have htie : (tieBreakCoeff true (R.eval x) : ℚ) + 1 ≤ (tieBreakCoeff false (L.eval x) : ℚ) := by
      unfold tieBreakCoeff; exact_mod_cast (show 2 * R.eval x + 1 + 1 ≤ 2 * L.eval x + 0 by omega)
    cases b <;> simp at hdL hdR <;> linarith [hAL.1, hAL.2.1, hAL.2.2.1, hAL.2.2.2,
      hAR.1, hAR.2.1, hAR.2.2.1, hAR.2.2.2]

/-- Parameterized `Lemma 5` (rational `NNRatRep (n + 1)` from any explicit weight bound `W`). -/
theorem lemma5_mpptf_to_nnRat_of_bound {n W : ℕ} (M : MPPTF n) (f : (Fin n → Bool) → Bool)
    (hW : M.WeightBoundedBy (W : ℤ)) (hM : M.Computes f) :
    let T₀ := n * (2 * W + 1) ^ 2 + 4 * (2 * W + 1)
    let T := 4 * T₀ + 4
    let d := 32 * (2 * T + 1)
    ∃ (r : NNRatRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
      r.size = M.termCount ∧
      r.HasCommonDenomBound (2 * d) (d * (2 * T + 1) + 1) ∧
      r.Computes g ∧
      (∀ x : Fin n → Bool, f x = g (evalSubst (appendFalseSubst n) x)) := by
  classical
  intro T₀ T d
  let anchorQ : Bool → IntAffineForm n → Fin (n + 1) → ℚ := nnAnchorQ n W
  have hsep_any : ∀ L ∈ M.left, ∀ R ∈ M.right, ∀ x b,
      if L.eval x ≤ R.eval x then
        sqDistBoolRat (Fin.snoc x b) (anchorQ false L) <
          sqDistBoolRat (Fin.snoc x b) (anchorQ true R)
      else
        sqDistBoolRat (Fin.snoc x b) (anchorQ true R) <
          sqDistBoolRat (Fin.snoc x b) (anchorQ false L) :=
    fun L hL R hR x b => nnAnchorQ_sep_left_right
      (hW L (List.mem_append_left _ hL)) (hW R (List.mem_append_right _ hR)) x b
  let posList := M.left.map (anchorQ false)
  let negList := M.right.map (anchorQ true)
  have hdisj : ∀ p ∈ posList, p ∉ negList := by
    intro p hp hq; rw [List.mem_map] at hp hq
    rcases hp with ⟨L, hL, rfl⟩; rcases hq with ⟨R, hR, heq⟩
    have hlt := hsep_any L hL R hR (allFalseVec n) false
    have hsq_eq : sqDistBoolRat (Fin.snoc (allFalseVec n) false) (anchorQ false L) =
        sqDistBoolRat (Fin.snoc (allFalseVec n) false) (anchorQ true R) := by rw [heq]
    split_ifs at hlt <;> linarith
  let rep : NNRatRep (n + 1) := ⟨posList, negList, hdisj⟩
  let g : (Fin (n + 1) → Bool) → Bool := fun y =>
    decide (∃ L ∈ M.left, ∀ R ∈ M.right, sqDistBoolRat y (anchorQ false L) < sqDistBoolRat y (anchorQ true R))
  refine ⟨rep, g, by simp [rep, posList, negList, NNRatRep.size, MPPTF.termCount], ?_, ?_, ?_⟩
  · refine ⟨by dsimp [d]; positivity, fun p hp i => ?_⟩
    simp only [rep, posList, negList, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨L, hL, rfl⟩ | ⟨R, hR, rfl⟩
    · exact nnAnchorQ_denom_bound (hW L (List.mem_append_left _ hL)) false i
    · exact nnAnchorQ_denom_bound (hW R (List.mem_append_right _ hR)) true i
  · intro y
    have hy_split : ∃ (x : Fin n → Bool) (b : Bool), y = Fin.snoc x b :=
      ⟨Fin.init y, y (Fin.last n), (Fin.snoc_init_self y).symm⟩
    rcases hy_split with ⟨x, b, rfl⟩
    by_cases hwin : ∃ L ∈ M.left, ∀ R ∈ M.right,
        sqDistBoolRat (Fin.snoc x b) (anchorQ false L) < sqDistBoolRat (Fin.snoc x b) (anchorQ true R)
    · simp only [g, decide_eq_true hwin, ↓reduceIte]
      rcases hwin with ⟨L, hL, hlt⟩
      refine ⟨anchorQ false L, by simp only [rep, posList]; exact List.mem_map_of_mem hL, ?_⟩
      intro q hq
      simp only [rep, negList, List.mem_map] at hq
      rcases hq with ⟨R, hR, rfl⟩
      exact hlt R hR
    · simp only [g, decide_eq_false hwin, Bool.false_eq_true, ↓reduceIte]
      have hno : ∀ L ∈ M.left, ∃ R ∈ M.right,
          sqDistBoolRat (Fin.snoc x b) (anchorQ true R) < sqDistBoolRat (Fin.snoc x b) (anchorQ false L) := by
        intro L hL
        by_contra hnone
        push Not at hnone
        apply hwin
        refine ⟨L, hL, fun R hR => ?_⟩
        have hs := hsep_any L hL R hR x b
        split_ifs at hs
        · exact hs
        · exact absurd (hnone R hR) (not_le_of_gt hs)
      have hRne : M.right ≠ [] := by
        intro hRe
        have hfalse := hM (allFalseVec n)
        cases hfa : f (allFalseVec n)
        · simp [hfa, hRe] at hfalse
        · simp only [hfa, ↓reduceIte] at hfalse
          rcases hfalse with ⟨L, hL, _⟩
          exact hwin ⟨L, hL, fun R hR => by simp [hRe] at hR⟩
      obtain ⟨Rmin, hRmin_mem, hRmin_le⟩ := list_min_witness M.right hRne
        (fun R => sqDistBoolRat (Fin.snoc x b) (anchorQ true R))
      refine ⟨anchorQ true Rmin, by simp only [rep, negList]; exact List.mem_map_of_mem hRmin_mem, ?_⟩
      intro p hp
      simp only [rep, posList, List.mem_map] at hp
      rcases hp with ⟨L, hL, rfl⟩
      obtain ⟨R', hR', hltR'⟩ := hno L hL
      exact lt_of_le_of_lt (hRmin_le R' hR') hltR'
  · intro x
    rw [evalSubst_appendFalse]
    have hx := hM x
    cases hfx : f x
    · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hx
      symm
      rw [Bool.eq_false_iff]
      intro htrue
      have hwin : ∃ L ∈ M.left, ∀ R ∈ M.right,
          sqDistBoolRat (Fin.snoc x false) (anchorQ false L) <
            sqDistBoolRat (Fin.snoc x false) (anchorQ true R) := by simpa [g] using htrue
      rcases hx with ⟨R, hR, hlt⟩
      rcases hwin with ⟨L, hL, hLwins⟩
      have hsep := hsep_any L hL R hR x false
      have hnot : ¬ (L.eval x ≤ R.eval x) := not_le_of_gt (hlt L hL)
      simp only [hnot, ↓reduceIte] at hsep
      exact lt_asymm hsep (hLwins R hR)
    · simp only [hfx, ↓reduceIte] at hx
      rcases hx with ⟨L, hL, hle⟩
      have hwin : ∃ L ∈ M.left, ∀ R ∈ M.right,
          sqDistBoolRat (Fin.snoc x false) (anchorQ false L) <
            sqDistBoolRat (Fin.snoc x false) (anchorQ true R) :=
        ⟨L, hL, fun R hR => by simpa [hle R hR] using hsep_any L hL R hR x false⟩
      simpa [g] using decide_eq_true hwin

/-- `Lemma 5` (rational `NNRatRep (n + 1)` with explicit `O(log(nW))` common denominator). -/
theorem lemma5_mpptf_to_nnRat {n : ℕ} (M : MPPTF n) (f : (Fin n → Bool) → Bool)
    (hM : M.Computes f) :
    let W := M.maxWeightNat
    let T₀ := n * (2 * W + 1) ^ 2 + 4 * (2 * W + 1)
    let T := 4 * T₀ + 4
    let d := 32 * (2 * T + 1)
    ∃ (r : NNRatRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
      r.size = M.termCount ∧ r.HasCommonDenomBound (2 * d) (d * (2 * T + 1) + 1) ∧
      r.Computes g ∧ (∀ x : Fin n → Bool, f x = g (evalSubst (appendFalseSubst n) x)) :=
  lemma5_mpptf_to_nnRat_of_bound M f M.weightBoundedBy_maxWeightNat hM

/-- `Lemma 5` (`mpPTF(∞) ⊆ NN` in `n + 1` dimensions): derived directly from `lemma5_mpptf_to_nnRat`. -/
theorem lemma5_mpptf_to_nn {n : ℕ} (M : MPPTF n) (f : (Fin n → Bool) → Bool)
    (hM : M.Computes f) :
    ∃ (r : NNRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
      r.size = M.termCount ∧ r.Computes g ∧
      (∀ x : Fin n → Bool, f x = g (evalSubst (appendFalseSubst n) x)) := by
  obtain ⟨rq, g, hsz, _, hrq, hsub⟩ := lemma5_mpptf_to_nnRat M f hM
  exact ⟨rq.toNNRep, g, rq.toNNRep_size.trans hsz, rq.toNNRep_computes hrq, hsub⟩

private lemma sum_decide_lt_fin (t m : ℕ) :
    (∑ j : Fin t, if decide (j.val < m) then 1 else 0) = min m t := by
  have h1 : (∑ j : Fin t, if decide (j.val < m) then 1 else 0) =
      ((Finset.univ : Finset (Fin t)).filter (fun j => j.val < m)).card := by
    simp only [decide_eq_true_eq]
    rw [Finset.card_filter]
  have h_eq : ((Finset.univ : Finset (Fin t)).filter (fun j => j.val < m)).image Fin.val =
      Finset.range (min m t) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨j, hj, hjk⟩ => by subst hjk; exact ⟨hj, j.isLt⟩, fun ⟨hkm, hkt⟩ => ⟨⟨k, hkt⟩, hkm, rfl⟩⟩
  rw [h1, ← Finset.card_image_of_injective _ (fun _ _ h => Fin.ext h), h_eq, Finset.card_range]

private lemma block_hamming_sum (xk : Bool) {t a : ℕ} (ha_even : a % 2 = 0) (ha_le : a ≤ t)
    (ht_even : t % 2 = 0) :
    (∑ j : Fin t, if xk != decide (j.val < (t - a) / 2) then 1 else 0) =
      (t - a) / 2 + if xk then a else 0 := by
  have hones_le : (t - a) / 2 ≤ t := by omega
  cases xk
  · simp only [Bool.false_bne, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [show (∑ j : Fin t, if decide (j.val < (t - a) / 2) = true then 1 else 0) =
        ∑ j : Fin t, if decide (j.val < (t - a) / 2) then 1 else 0 by rfl, sum_decide_lt_fin, min_eq_left hones_le]
  · simp only [Bool.true_bne, ↓reduceIte]
    have hsplit : ∑ j : Fin t, (if !decide (j.val < (t - a) / 2) then 1 else 0) =
        ∑ j : Fin t, (1 - (if decide (j.val < (t - a) / 2) then 1 else 0)) :=
      Finset.sum_congr rfl (fun j _ => by cases decide (j.val < (t - a) / 2) <;> simp)
    rw [hsplit, sum_sub_distrib_nat _ _ _ (fun j _ => by split_ifs <;> omega),
      sum_decide_lt_fin, min_eq_left hones_le, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    omega

private def hnnDimEquiv (n W : ℕ) :
    (Fin n × Fin (4 * W)) ⊕ Fin (2 * n * W + 4 * W + 1) ≃ Fin (6 * n * W + 4 * W + 1) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (Fin.castOrderIso (by ring)).symm.toEquiv)

private def hnnRawAnchor (n W : ℕ) (isRight : Bool) (L : IntAffineForm n) :
    (Fin n × Fin (4 * W)) ⊕ Fin (2 * n * W + 4 * W + 1) → Bool
  | Sum.inl (k, j) => decide (j.val < (4 * W - Int.toNat (2 * L.weights k + 2 * (W : ℤ))) / 2)
  | Sum.inr c =>
    let t := 4 * W
    let Θ := 2 * n * W
    let C := Θ + 4 * W + 1
    let resSum := ∑ k : Fin n, (t - Int.toNat (2 * L.weights k + 2 * (W : ℤ))) / 2
    let zPad := Θ + Int.toNat (tieBreakCoeff isRight L.const + 2 * (W : ℤ)) - resSum
    decide (c.val < C - zPad)

private def hnnRawSubst (n W : ℕ) : (Fin n × Fin (4 * W)) ⊕ Fin (2 * n * W + 4 * W + 1) → SubstCoord n
  | Sum.inl (k, _) => SubstCoord.var k
  | Sum.inr _ => SubstCoord.const true

/-- Boolean `(6 n W + 4 W + 1)`-dim Hamming anchor for an integral affine form bounded by `W`. -/
def hnnAnchorH (n W : ℕ) (isRight : Bool) (L : IntAffineForm n) :
    Fin (6 * n * W + 4 * W + 1) → Bool :=
  fun idx => hnnRawAnchor n W isRight L ((hnnDimEquiv n W).symm idx)

/-- Embedding substitution `Fin (6 n W + 4 W + 1) → SubstCoord n` matching `hnnAnchorH`. -/
def hnnSubstCoord (n W : ℕ) : Fin (6 * n * W + 4 * W + 1) → SubstCoord n :=
  fun idx => hnnRawSubst n W ((hnnDimEquiv n W).symm idx)

private lemma hnn_cCoeff_props {n W : ℕ} {L : IntAffineForm n} (hL : L.BoundedBy (W : ℤ))
    (isRight : Bool) :
    let c := Int.toNat (tieBreakCoeff isRight L.const + 2 * (W : ℤ))
    (c : ℤ) = tieBreakCoeff isRight L.const + 2 * (W : ℤ) ∧
    c ≤ 4 * W + 1 ∧ c % 2 = if isRight then 1 else 0 := by
  have hc := abs_le.mp hL.2
  cases isRight
  · have htie : tieBreakCoeff false L.const = 2 * L.const := by simp [tieBreakCoeff]
    have h1 : (Int.toNat (tieBreakCoeff false L.const + 2 * (W : ℤ)) : ℤ) =
        2 * L.const + 2 * (W : ℤ) := by rw [htie]; exact Int.toNat_of_nonneg (by linarith)
    refine ⟨by rw [htie]; exact Int.toNat_of_nonneg (by linarith), ?_, ?_⟩
    · exact_mod_cast (by omega : Int.toNat (tieBreakCoeff false L.const + 2 * (W : ℤ)) ≤ 4 * W + 1)
    · have : (Int.toNat (tieBreakCoeff false L.const + 2 * (W : ℤ)) : ℤ) % 2 = 0 := by omega
      exact_mod_cast this
  · have htie : tieBreakCoeff true L.const = 2 * L.const + 1 := by simp [tieBreakCoeff]
    have h1 : (Int.toNat (tieBreakCoeff true L.const + 2 * (W : ℤ)) : ℤ) =
        2 * L.const + 1 + 2 * (W : ℤ) := by rw [htie]; exact Int.toNat_of_nonneg (by linarith)
    refine ⟨by rw [htie]; exact Int.toNat_of_nonneg (by linarith), ?_, ?_⟩
    · exact_mod_cast (by omega : Int.toNat (tieBreakCoeff true L.const + 2 * (W : ℤ)) ≤ 4 * W + 1)
    · have : (Int.toNat (tieBreakCoeff true L.const + 2 * (W : ℤ)) : ℤ) % 2 = 1 := by omega
      exact_mod_cast this

/-- Parity of `hammingWeight (hnnAnchorH n W isRight L)` flips between `isRight = false` and `true`. -/
lemma hnnAnchorH_parity_diff {n W : ℕ} {L R : IntAffineForm n}
    (hL : L.BoundedBy (W : ℤ)) (hR : R.BoundedBy (W : ℤ)) :
    hammingWeight (hnnAnchorH n W false L) % 2 ≠ hammingWeight (hnnAnchorH n W true R) % 2 := by
  let t := 4 * W; let Θ := 2 * n * W; let C := Θ + 4 * W + 1
  have hwp : ∀ (b : Bool) (F : IntAffineForm n), F.BoundedBy (W : ℤ) →
      (hammingWeight (hnnAnchorH n W b F) +
        Int.toNat (tieBreakCoeff b F.const + 2 * (W : ℤ))) % 2 = (C - Θ) % 2 := by
    intro b F hF
    let bCoeff := fun k => Int.toNat (2 * F.weights k + 2 * (W : ℤ))
    let cCoeff := Int.toNat (tieBreakCoeff b F.const + 2 * (W : ℤ))
    let resSum := ∑ k : Fin n, (t - bCoeff k) / 2
    let zPad := Θ + cCoeff - resSum
    have hres : resSum ≤ Θ := calc
      ∑ k : Fin n, (t - bCoeff k) / 2 ≤ ∑ _k : Fin n, 2 * W :=
        Finset.sum_le_sum (fun _ _ => by dsimp [t]; omega)
      _ = Θ := by simp [Θ, Finset.sum_const]; ring
    have hc_le : cCoeff ≤ 4 * W + 1 := (hnn_cCoeff_props hF b).2.1
    have hz : zPad ≤ C := by dsimp [zPad, C]; omega
    have hhw : hammingWeight (hnnAnchorH n W b F) = resSum + (C - zPad) := by
      unfold hammingWeight hnnAnchorH
      rw [Equiv.sum_comp (hnnDimEquiv n W).symm (fun s => boolToNat (hnnRawAnchor n W b F s)),
        Fintype.sum_sum_type, Fintype.sum_prod_type]
      congr 1
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        have h1 : (∑ j : Fin t, boolToNat (hnnRawAnchor n W b F (Sum.inl (k, j)))) =
            ∑ j : Fin t, if decide (j.val < (t - bCoeff k) / 2) then 1 else 0 :=
          Finset.sum_congr rfl (fun j _ => by
            dsimp [hnnRawAnchor, t, bCoeff]; cases decide (j.val < _) <;> rfl)
        rw [h1, sum_decide_lt_fin, min_eq_left (by omega : (t - bCoeff k) / 2 ≤ t)]
      · have h1 : (∑ c : Fin C, boolToNat (hnnRawAnchor n W b F (Sum.inr c))) =
            ∑ c : Fin C, if decide (c.val < C - zPad) then 1 else 0 :=
          Finset.sum_congr rfl (fun c _ => by
            dsimp [hnnRawAnchor, t, Θ, C, resSum, zPad, bCoeff, cCoeff]
            cases decide (c.val < _) <;> rfl)
        rw [h1, sum_decide_lt_fin, min_eq_left (Nat.sub_le C _)]
    have heq : hammingWeight (hnnAnchorH n W b F) + cCoeff = 2 * resSum + (C - Θ) := by
      rw [hhw]; dsimp [zPad, C] at *; omega
    rw [heq, Nat.add_mod, Nat.mul_mod_right]; simp
  have h1 := hwp false L hL; have h2 := hwp true R hR
  have hcL := (hnn_cCoeff_props hL false).2.2
  have hcR := (hnn_cCoeff_props hR true).2.2
  simp only [Bool.false_eq_true, ↓reduceIte] at hcL hcR
  omega

/-- Exact Hamming distance formula from `evalSubst (hnnSubstCoord n W) x` to `hnnAnchorH`. -/
lemma hnnAnchorH_dist_eval {n W : ℕ} {L : IntAffineForm n} (hL : L.BoundedBy (W : ℤ))
    (isRight : Bool) (x : Fin n → Bool) :
    (hammingDist (evalSubst (hnnSubstCoord n W) x) (hnnAnchorH n W isRight L) : ℤ) =
      tieBreakCoeff isRight (L.eval x) +
        2 * (W : ℤ) * ((∑ k : Fin n, boolToInt (x k)) + 1) + (2 * n * W : ℤ) := by
  let t := 4 * W; let Θ := 2 * n * W; let C := Θ + 4 * W + 1
  let bCoeff := fun k => Int.toNat (2 * L.weights k + 2 * (W : ℤ))
  let cCoeff := Int.toNat (tieBreakCoeff isRight L.const + 2 * (W : ℤ))
  let resSum := ∑ k : Fin n, (t - bCoeff k) / 2
  let zPad := Θ + cCoeff - resSum
  have hb_props : ∀ k : Fin n,
      (bCoeff k : ℤ) = 2 * L.weights k + 2 * (W : ℤ) ∧ bCoeff k ≤ t ∧ bCoeff k % 2 = 0 := fun k => by
    have hk := abs_le.mp (hL.1 k)
    have htoNat : (bCoeff k : ℤ) = 2 * L.weights k + 2 * (W : ℤ) := Int.toNat_of_nonneg (by linarith)
    refine ⟨htoNat, ?_, by have hrem : (bCoeff k : ℤ) % 2 = 0 := by omega
                           exact_mod_cast hrem⟩
    have : (t : ℤ) = 4 * (W : ℤ) := by push_cast [t]; ring
    exact_mod_cast (show (bCoeff k : ℤ) ≤ (t : ℤ) by linarith)
  have hc_props := hnn_cCoeff_props hL isRight
  have hres : resSum ≤ Θ := calc
    ∑ k : Fin n, (t - bCoeff k) / 2 ≤ ∑ _k : Fin n, 2 * W := Finset.sum_le_sum (fun _ _ => by dsimp [t]; omega)
    _ = Θ := by simp [Θ, Finset.sum_const]; ring
  have hz : zPad ≤ C := by have := hc_props.2.1; dsimp [zPad, C]; omega
  have hdist_nat : hammingDist (evalSubst (hnnSubstCoord n W) x) (hnnAnchorH n W isRight L) =
      (∑ k : Fin n, ((t - bCoeff k) / 2 + if x k then bCoeff k else 0)) + zPad := by
    unfold hammingDist evalSubst hnnAnchorH hnnSubstCoord
    rw [Equiv.sum_comp (hnnDimEquiv n W).symm (fun s => if (match hnnRawSubst n W s with
      | SubstCoord.var i => x i | SubstCoord.const b => b) != hnnRawAnchor n W isRight L s
      then 1 else 0), Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      have hsub : (∑ j : Fin t, if (match hnnRawSubst n W (Sum.inl (k, j)) with
          | SubstCoord.var i => x i | SubstCoord.const b => b) !=
            hnnRawAnchor n W isRight L (Sum.inl (k, j)) then 1 else 0) =
          ∑ j : Fin t, if x k != decide (j.val < (t - bCoeff k) / 2) then 1 else 0 := rfl
      rw [hsub]
      exact block_hamming_sum (x k) (hb_props k).2.2 (hb_props k).2.1 (by dsimp [t]; omega)
    · have hc_sum : (∑ c : Fin C, if (match hnnRawSubst n W (Sum.inr c) with
          | SubstCoord.var i => x i | SubstCoord.const b => b) !=
            hnnRawAnchor n W isRight L (Sum.inr c) then 1 else 0) =
          ∑ c : Fin C, (1 - if decide (c.val < C - zPad) then 1 else 0) :=
        Finset.sum_congr rfl (fun c _ => by
          change (if (true != decide (c.val < C - zPad)) = true then 1 else 0) =
            1 - if decide (c.val < C - zPad) = true then 1 else 0
          cases decide (c.val < C - zPad) <;> simp)
      rw [hc_sum, sum_sub_distrib_nat _ _ _ (fun c _ => by split_ifs <;> omega),
        sum_decide_lt_fin, min_eq_left (Nat.sub_le C _), Finset.sum_const, Finset.card_fin, smul_eq_mul]
      omega
  have hsplit_nat : (∑ k : Fin n, ((t - bCoeff k) / 2 + if x k then bCoeff k else 0)) + zPad =
      (∑ k : Fin n, if x k then bCoeff k else 0) + Θ + cCoeff := by
    rw [Finset.sum_add_distrib]
    change resSum + (∑ k : Fin n, if x k then bCoeff k else 0) + (Θ + cCoeff - resSum) = _
    omega
  rw [hdist_nat, hsplit_nat]; push_cast
  have hb_sum : (∑ k : Fin n, ((if x k then bCoeff k else 0 : ℕ) : ℤ)) =
      ∑ k : Fin n, (2 * L.weights k + 2 * (W : ℤ)) * boolToInt (x k) :=
    Finset.sum_congr rfl (fun k _ => by have hbk := (hb_props k).1; cases x k <;> simp [hbk])
  have hcast_ite : (∑ k : Fin n, (if x k = true then (bCoeff k : ℤ) else 0)) =
      ∑ k : Fin n, ((if x k then bCoeff k else 0 : ℕ) : ℤ) :=
    Finset.sum_congr rfl (fun k _ => by cases x k <;> simp)
  rw [hcast_ite, hb_sum, hc_props.1]
  have hadd : (∑ k : Fin n, (2 * L.weights k + 2 * (W : ℤ)) * boolToInt (x k)) =
      2 * (∑ k : Fin n, L.weights k * boolToInt (x k)) + 2 * (W : ℤ) * (∑ k : Fin n, boolToInt (x k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hadd]; unfold IntAffineForm.eval tieBreakCoeff; dsimp [Θ]; ring

/-- Parameterized `Lemma 5` (`mpPTF(poly(n)) ⊆ HNN` in `6 n W + 4 W + 1` dimensions)
taking any explicit weight bound `W : ℕ`. -/
theorem lemma5_mpptf_to_hnn_of_bound {n W : ℕ} (M : MPPTF n) (f : (Fin n → Bool) → Bool)
    (hW : M.WeightBoundedBy (W : ℤ)) (hM : M.Computes f) :
    let dim := 6 * n * W + 4 * W + 1
    ∃ (r : HNNRep dim) (g : (Fin dim → Bool) → Bool) (v : Fin dim → SubstCoord n),
      r.size = M.termCount ∧ r.Computes g ∧ (∀ x : Fin n → Bool, f x = g (evalSubst v x)) := by
  classical
  intro dim
  let anchorH := hnnAnchorH n W
  let v := hnnSubstCoord n W
  have hparity_diff : ∀ L ∈ M.left, ∀ R ∈ M.right,
      hammingWeight (anchorH false L) % 2 ≠ hammingWeight (anchorH true R) % 2 := fun L hL R hR =>
    hnnAnchorH_parity_diff (hW L (List.mem_append_left _ hL)) (hW R (List.mem_append_right _ hR))
  have hdist_eval : ∀ isRight L, L ∈ M.left ++ M.right → ∀ x : Fin n → Bool,
      (hammingDist (evalSubst v x) (anchorH isRight L) : ℤ) =
        tieBreakCoeff isRight (L.eval x) +
          2 * (W : ℤ) * ((∑ k : Fin n, boolToInt (x k)) + 1) + (2 * n * W : ℤ) :=
    fun isRight L hL x => hnnAnchorH_dist_eval (hW L hL) isRight x
  let posList := M.left.map (anchorH false)
  let negList := M.right.map (anchorH true)
  have hdisj : ∀ p ∈ posList, p ∉ negList := by
    intro p hp hq; rw [List.mem_map] at hp hq
    rcases hp with ⟨L, hL, rfl⟩; rcases hq with ⟨R, hR, heq⟩
    exact hparity_diff L hL R hR (by rw [heq])
  let rep : HNNRep dim := ⟨posList, negList, hdisj⟩
  have hno_tie_all : ∀ y : Fin dim → Bool, ∀ L ∈ M.left, ∀ R ∈ M.right,
      hammingDist y (anchorH false L) ≠ hammingDist y (anchorH true R) := by
    intro y L hL R hR heq
    have hmod2 : ∀ a b : Fin dim → Bool, hammingDist a b % 2 = (hammingWeight a + hammingWeight b) % 2 := by
      intro a b; unfold hammingDist hammingWeight
      have hpar : ∀ s : Finset (Fin dim), (∑ i ∈ s, if a i != b i then 1 else 0) % 2 =
          ((∑ i ∈ s, boolToNat (a i)) + ∑ i ∈ s, boolToNat (b i)) % 2 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
          cases a i <;> cases b i <;> simp [Nat.add_mod] at ih ⊢ <;> omega
      exact hpar Finset.univ
    have hLmod := hmod2 y (anchorH false L); have hRmod := hmod2 y (anchorH true R)
    have hdiff := hparity_diff L hL R hR; omega
  let g : (Fin dim → Bool) → Bool := fun y =>
    decide (∃ L ∈ M.left, ∀ R ∈ M.right, hammingDist y (anchorH false L) < hammingDist y (anchorH true R))
  refine ⟨rep, g, v, by simp [rep, posList, negList, HNNRep.size, MPPTF.termCount], ?_, ?_⟩
  · intro y
    by_cases hwin : ∃ L ∈ M.left, ∀ R ∈ M.right,
        hammingDist y (anchorH false L) < hammingDist y (anchorH true R)
    · simp only [g, decide_eq_true hwin, ↓reduceIte]
      rcases hwin with ⟨L, hL, hlt⟩
      refine ⟨anchorH false L, by simp only [rep, posList]; exact List.mem_map_of_mem hL, ?_⟩
      intro q hq
      simp only [rep, negList, List.mem_map] at hq
      rcases hq with ⟨R, hR, rfl⟩
      exact hlt R hR
    · simp only [g, decide_eq_false hwin, Bool.false_eq_true, ↓reduceIte]
      have hno : ∀ L ∈ M.left, ∃ R ∈ M.right,
          hammingDist y (anchorH true R) < hammingDist y (anchorH false L) := by
        intro L hL; by_contra hnone; push Not at hnone
        exact hwin ⟨L, hL, fun R hR => lt_of_le_of_ne (hnone R hR) (hno_tie_all y L hL R hR)⟩
      have hRne : M.right ≠ [] := by
        intro hRe
        have hfalse := hM (allFalseVec n)
        cases hfa : f (allFalseVec n)
        · simp [hfa, hRe] at hfalse
        · simp only [hfa, ↓reduceIte] at hfalse
          rcases hfalse with ⟨L, hL, _⟩
          exact hwin ⟨L, hL, fun R hR => by simp [hRe] at hR⟩
      obtain ⟨Rmin, hRmin_mem, hRmin_le⟩ :=
        list_min_witness M.right hRne (fun R => hammingDist y (anchorH true R))
      refine ⟨anchorH true Rmin, by simp only [rep, negList]; exact List.mem_map_of_mem hRmin_mem, ?_⟩
      intro p hp
      simp only [rep, posList, List.mem_map] at hp
      rcases hp with ⟨L, hL, rfl⟩
      obtain ⟨R', hR', hltR'⟩ := hno L hL
      exact lt_of_le_of_lt (hRmin_le R' hR') hltR'
  · intro x
    have hx := hM x
    have hsep_x : ∀ L ∈ M.left, ∀ R ∈ M.right,
        (L.eval x ≤ R.eval x ↔
          hammingDist (evalSubst v x) (anchorH false L) < hammingDist (evalSubst v x) (anchorH true R)) := by
      intro L hL R hR
      have hdL := hdist_eval false L (List.mem_append_left _ hL) x
      have hdR := hdist_eval true R (List.mem_append_right _ hR) x
      unfold tieBreakCoeff at hdL hdR
      exact ⟨fun hle => by
        have hlt_z : (hammingDist (evalSubst v x) (anchorH false L) : ℤ) <
            (hammingDist (evalSubst v x) (anchorH true R) : ℤ) := by
          simp only [hdL, hdR, Bool.false_eq_true, ↓reduceIte]
          linarith
        exact_mod_cast hlt_z,
        fun hlt => by
          have hlt_z : (hammingDist (evalSubst v x) (anchorH false L) : ℤ) <
              (hammingDist (evalSubst v x) (anchorH true R) : ℤ) := by exact_mod_cast hlt
          rw [hdL, hdR] at hlt_z
          simp only [↓reduceIte, Bool.false_eq_true] at hlt_z
          linarith⟩
    cases hfx : f x
    · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hx
      symm; rw [Bool.eq_false_iff]
      intro htrue
      have hwin : ∃ L ∈ M.left, ∀ R ∈ M.right,
          hammingDist (evalSubst v x) (anchorH false L) <
            hammingDist (evalSubst v x) (anchorH true R) := by simpa [g] using htrue
      rcases hx with ⟨R, hR, hlt⟩
      rcases hwin with ⟨L, hL, hLwins⟩
      exact absurd ((hsep_x L hL R hR).mpr (hLwins R hR)) (not_le_of_gt (hlt L hL))
    · simp only [hfx, ↓reduceIte] at hx
      rcases hx with ⟨L, hL, hle⟩
      have hwin : ∃ L ∈ M.left, ∀ R ∈ M.right,
          hammingDist (evalSubst v x) (anchorH false L) <
            hammingDist (evalSubst v x) (anchorH true R) :=
        ⟨L, hL, fun R hR => (hsep_x L hL R hR).mp (hle R hR)⟩
      simpa [g] using decide_eq_true hwin

/-- `Lemma 5` (`mpPTF(poly(n)) ⊆ HNN` in `6 n M.maxWeightNat + 4 M.maxWeightNat + 1` dimensions). -/
theorem lemma5_mpptf_to_hnn {n : ℕ} (M : MPPTF n) (f : (Fin n → Bool) → Bool)
    (hM : M.Computes f) :
    let W := M.maxWeightNat
    let dim := 6 * n * W + 4 * W + 1
    ∃ (r : HNNRep dim) (g : (Fin dim → Bool) → Bool) (v : Fin dim → SubstCoord n),
      r.size = M.termCount ∧ r.Computes g ∧ (∀ x : Fin n → Bool, f x = g (evalSubst v x)) :=
  lemma5_mpptf_to_hnn_of_bound M f M.weightBoundedBy_maxWeightNat hM

/-- Quantitative `Theorem 1` (`NN` closure = `mpPTF(∞)`): `f` is a subfunction of an `m`-anchor
`NNRep n'` iff `f` is computed by an `m`-term `MPPTF n`. -/
theorem thm1_nn_closure_iff_mpptf {n m : ℕ} (f : (Fin n → Bool) → Bool) :
    (∃ (n' : ℕ) (r : NNRep n') (g : (Fin n' → Bool) → Bool),
        r.size ≤ m ∧ r.Computes g ∧ IsSubfunction f g) ↔
      (∃ M : MPPTF n, M.termCount ≤ m ∧ M.Computes f) := by
  constructor
  · rintro ⟨n', r, g, hsz, hrg, ⟨v, hv⟩⟩
    obtain ⟨M', hterm, hM'⟩ := lemma4_nn_to_mpptf r g hrg
    exact ⟨M'.subst v, by rw [MPPTF.subst_termCount, hterm]; exact hsz, M'.subst_computes hM' hv⟩
  · rintro ⟨M, hterm, hM⟩
    obtain ⟨r, g, hsz, hrg, hsub⟩ := lemma5_mpptf_to_nn M f hM
    exact ⟨n + 1, r, g, hsz ▸ hterm, hrg, ⟨appendFalseSubst n, hsub⟩⟩

/-- Quantitative `Theorem 1` (`HNN` closure = `mpPTF(poly)`): explicit polynomial equivalence
relating `m`-anchor `HNN` subfunctions in `n'` dimensions to `m`-term `MPPTF`s with weights `W`. -/
theorem thm1_hnn_closure_poly_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∀ {n' : ℕ} (r : HNNRep n') (g : (Fin n' → Bool) → Bool),
        r.Computes g → IsSubfunction f g →
        ∃ M : MPPTF n, M.termCount = r.size ∧
          M.WeightBoundedBy (((n' : ℤ) + 1) * (n' : ℤ)) ∧ M.Computes f) ∧
    (∀ (M : MPPTF n) (W : ℕ), M.WeightBoundedBy (W : ℤ) → M.Computes f →
        ∃ (r : HNNRep (6 * n * W + 4 * W + 1))
          (g : (Fin (6 * n * W + 4 * W + 1) → Bool) → Bool),
          r.size = M.termCount ∧ r.Computes g ∧ IsSubfunction f g) := by
  constructor
  · intro n' r g hrg ⟨v, hv⟩
    obtain ⟨M', hterm, hW', _, hM'⟩ := lemma4_hnn_to_mpptf r g hrg
    exact ⟨M'.subst v, by rw [MPPTF.subst_termCount, hterm],
      M'.subst_weightBoundedBy v hW' (Int.natCast_nonneg n'), M'.subst_computes hM' hv⟩
  · intro M W hW hM
    obtain ⟨r, g, v, hsz, hrg, hv⟩ := lemma5_mpptf_to_hnn_of_bound M f hW hM
    exact ⟨r, g, hsz, hrg, ⟨v, hv⟩⟩

/-- `Theorem 13` (quantitative equivalence between `O(log n)`-bit `NNRatRep` and `MPPTF(poly(n))`). -/
theorem thm13_nnRat_logBits_iff {n m : ℕ} (f : (Fin n → Bool) → Bool) :
    (∀ (r : NNRatRep n) {D M : ℕ}, r.Computes f → r.HasCommonDenomBound D M →
        ∃ mp : MPPTF n, mp.termCount = r.size ∧
          mp.WeightBoundedBy (max (2 * (D : ℤ) * M) ((n : ℤ) * (M : ℤ) ^ 2)) ∧
          mp.Computes f) ∧
    (∀ (mp : MPPTF n) {W : ℕ}, mp.termCount ≤ m → mp.WeightBoundedBy (W : ℤ) → mp.Computes f →
        let T₀ := n * (2 * W + 1) ^ 2 + 4 * (2 * W + 1)
        let T := 4 * T₀ + 4
        let d := 32 * (2 * T + 1)
        ∃ (r : NNRatRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
          r.size ≤ m ∧ r.HasCommonDenomBound (2 * d) (d * (2 * T + 1) + 1) ∧
          r.Computes g ∧ IsSubfunction f g) := by
  constructor
  · intro r D M hr hbound; exact lemma4_nnRatCommon_to_mpptf r f hr hbound
  · intro mp W hterm hW hmp T₀ T d
    obtain ⟨r, g, hsz, hcd, hrg, hsub⟩ := lemma5_mpptf_to_nnRat_of_bound mp f hW hmp
    exact ⟨r, g, hsz ▸ hterm, hcd, hrg, ⟨appendFalseSubst n, hsub⟩⟩

/-- Parity function `XOR_n(x) = 1[hammingWeight x % 2 = 1]`. -/
def xorBool (n : ℕ) (x : Fin n → Bool) : Bool := decide (hammingWeight x % 2 = 1)

/-- `Corollary 1` (`XOR ∈ mpPTF(poly) ⊆ HNN_closure`): `XOR_n` admits an `(n + 1)`-term `MPPTF`
with weights bounded by `max (2 * n) (n ^ 2)`, hence an `(n + 1)`-anchor `HNN` subfunction. -/
theorem corollary1_xor_in_hnn_closure (n : ℕ) :
    let W := max (2 * n) (n ^ 2)
    let dim := 6 * n * W + 4 * W + 1
    (∃ mp : MPPTF n, mp.termCount = n + 1 ∧ mp.WeightBoundedBy (W : ℤ) ∧ mp.Computes (xorBool n)) ∧
      (∃ (r : HNNRep dim) (g : (Fin dim → Bool) → Bool),
        r.size = n + 1 ∧ r.Computes g ∧ IsSubfunction (xorBool n) g) := by
  intro W dim
  let xorForm : ℕ → IntAffineForm n := fun i => ⟨fun _ => -2 * (i : ℤ), (i : ℤ) ^ 2⟩
  let mp : MPPTF n :=
    { left := ((List.range (n + 1)).filter (fun i => i % 2 == 1)).map xorForm
      right := ((List.range (n + 1)).filter (fun i => i % 2 == 0)).map xorForm }
  have hterm : mp.termCount = n + 1 := by
    simp only [mp, MPPTF.termCount, List.length_map]
    have hpart : ∀ (ls : List ℕ),
        (ls.filter (fun i => i % 2 == 1)).length + (ls.filter (fun i => i % 2 == 0)).length = ls.length := by
      intro ls
      induction ls with
      | nil => simp
      | cons a tl ih =>
        by_cases ha : a % 2 = 1
        · simp [ha]; omega
        · have ha0 : a % 2 = 0 := by omega
          simp [ha0]; omega
    rw [hpart, List.length_range]
  have hW : mp.WeightBoundedBy (W : ℤ) := by
    intro L hL
    have hi_le : ∀ i < n + 1, (xorForm i).BoundedBy (W : ℤ) := fun i hi =>
      ⟨fun _ => by
        change |-2 * (i : ℤ)| ≤ (W : ℤ)
        rw [show (-2 * (i : ℤ)) = -(2 * (i : ℤ)) by ring, abs_neg, abs_mul,
          abs_of_pos (by norm_num), abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast le_trans (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp hi)) (le_max_left _ _),
      by
        change |(i : ℤ) ^ 2| ≤ (W : ℤ)
        rw [abs_of_nonneg (sq_nonneg _)]
        exact_mod_cast le_trans (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp hi) 2) (le_max_right _ _)⟩
    simp only [mp, List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hL
    rcases hL with ⟨i, ⟨hi, _⟩, rfl⟩ | ⟨i, ⟨hi, _⟩, rfl⟩ <;> exact hi_le i hi
  have heval_xor : ∀ (i : ℕ) (x : Fin n → Bool),
      (xorForm i).eval x = ((i : ℤ) - (hammingWeight x : ℤ)) ^ 2 - (hammingWeight x : ℤ) ^ 2 := by
    intro i x
    unfold IntAffineForm.eval xorForm hammingWeight
    dsimp only
    have hsum : (∑ _j : Fin n, (-2 * (i : ℤ)) * boolToInt (x _j)) =
        (-2 * (i : ℤ)) * ∑ j : Fin n, (boolToNat (x j) : ℤ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by cases x j <;> simp)
    rw [hsum]; push_cast; ring
  have hcomp : mp.Computes (xorBool n) := by
    intro x
    let k := hammingWeight x
    have hk_range : k ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le_dim x))
    have hsq_ne : ∀ j : ℕ, j ≠ k → 1 ≤ ((j : ℤ) - (k : ℤ)) ^ 2 := fun j hne => by
      have hnz : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
      exact Int.one_le_abs hnz |>.trans (by nlinarith [sq_abs ((j : ℤ) - (k : ℤ))])
    cases hfx : xorBool n x
    · have hk0 : k % 2 = 0 := by
        have hnot : ¬ (k % 2 = 1) := by simpa [xorBool, k] using hfx
        omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨xorForm k, ?_, ?_⟩
      · simp only [mp]; exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hk_range, by simp [hk0]⟩)
      · intro L hL
        simp only [mp, List.mem_map, List.mem_filter] at hL
        rcases hL with ⟨j, ⟨_, hj⟩, rfl⟩
        have hj1 : j % 2 = 1 := by simpa using hj
        rw [heval_xor k x, heval_xor j x]
        have hne : j ≠ k := by omega
        linarith [hsq_ne j hne]
    · have hk1 : k % 2 = 1 := by simpa [xorBool, k] using hfx
      simp only [↓reduceIte]
      refine ⟨xorForm k, ?_, ?_⟩
      · simp only [mp]; exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hk_range, by simp [hk1]⟩)
      · intro R hR
        simp only [mp, List.mem_map, List.mem_filter] at hR
        rcases hR with ⟨j, ⟨_, hj⟩, rfl⟩
        have hj0 : j % 2 = 0 := by simpa using hj
        rw [heval_xor k x, heval_xor j x]
        have hne : j ≠ k := by omega
        linarith [hsq_ne j hne]
  obtain ⟨r, g, v, hsz, hrg, hv⟩ := lemma5_mpptf_to_hnn_of_bound mp (xorBool n) hW hcomp
  exact ⟨⟨mp, hterm, hW, hcomp⟩, ⟨r, g, hsz ▸ hterm, hrg, ⟨v, hv⟩⟩⟩

/-! ## Section 3: DNFs and CNFs in `NNRatRep` (`Theorem 9` & Width-8 Repair) -/

/-- A conjunctive clause `⋀_{i ∈ pos} x_i ∧ ⋀_{i ∈ neg} ¬x_i` over `Fin n` with disjoint literal sets. -/
structure LitClause (n : ℕ) where
  -- Positive variables occurring in the clause.
  pos : Finset (Fin n)
  -- Negated variables occurring in the clause.
  neg : Finset (Fin n)
  -- Positive and negative variable sets are disjoint.
  disjoint : Disjoint pos neg

/-- Number of literals `|pos| + |neg|` in a `LitClause`. -/
def LitClause.width {n : ℕ} (C : LitClause n) : ℕ := C.pos.card + C.neg.card

/-- Evaluate a conjunctive clause on `x : Fin n → Bool`. -/
def LitClause.eval {n : ℕ} (C : LitClause n) (x : Fin n → Bool) : Bool :=
  decide ((∀ i ∈ C.pos, x i = true) ∧ (∀ i ∈ C.neg, x i = false))

/-- Evaluate a DNF (`⋁_{C ∈ cs} C(x)`). -/
def dnfEval {n : ℕ} (cs : List (LitClause n)) (x : Fin n → Bool) : Bool :=
  cs.any (fun C => C.eval x)

/-- Evaluate a disjunctive CNF clause `(⋁_{i ∈ pos} x_i) ∨ (⋁_{i ∈ neg} ¬x_i)`. -/
def LitClause.evalDisj {n : ℕ} (C : LitClause n) (x : Fin n → Bool) : Bool :=
  decide ((∃ i ∈ C.pos, x i = true) ∨ (∃ i ∈ C.neg, x i = false))

/-- Evaluate a CNF (`⋀_{C ∈ cs} (⋁_{i ∈ C.pos} x_i ∨ ⋁_{i ∈ C.neg} ¬x_i)`). -/
def cnfEval {n : ℕ} (cs : List (LitClause n)) (x : Fin n → Bool) : Bool :=
  cs.all (fun C => C.evalDisj x)

/-- Swap positive and negative literals of a clause (`De Morgan` duality). -/
def LitClause.negate {n : ℕ} (C : LitClause n) : LitClause n where
  pos := C.neg
  neg := C.pos
  disjoint := C.disjoint.symm

/-- Negating literals preserves clause width. -/
lemma LitClause.negate_width {n : ℕ} (C : LitClause n) : C.negate.width = C.width := by
  simp [LitClause.negate, LitClause.width, Nat.add_comm]

/-- `cnfEval cs x = !(dnfEval (cs.map LitClause.negate) x)`. -/
lemma cnfEval_eq_not_dnfEval_negate {n : ℕ} (cs : List (LitClause n)) (x : Fin n → Bool) :
    cnfEval cs x = !(dnfEval (cs.map LitClause.negate) x) := by
  unfold cnfEval dnfEval
  induction cs with
  | nil => simp
  | cons C tl ih =>
    have hclause : C.evalDisj x = !C.negate.eval x := by
      unfold LitClause.evalDisj LitClause.eval LitClause.negate
      dsimp only
      by_cases h1 : (∃ i ∈ C.pos, x i = true) ∨ (∃ i ∈ C.neg, x i = false)
      · have hnot : ¬ ((∀ i ∈ C.neg, x i = true) ∧ (∀ i ∈ C.pos, x i = false)) := by
          rintro ⟨hn, hp⟩
          rcases h1 with ⟨i, hi, hxt⟩ | ⟨i, hi, hxf⟩
          · have := hp i hi; rw [hxt] at this; exact Bool.noConfusion this
          · have := hn i hi; rw [hxf] at this; exact Bool.noConfusion this
        simp [h1, hnot]
      · have hyes : (∀ i ∈ C.neg, x i = true) ∧ (∀ i ∈ C.pos, x i = false) :=
          ⟨fun i hi => by cases hxi : x i; exact absurd (Or.inr ⟨i, hi, hxi⟩) h1; rfl,
           fun i hi => by cases hxi : x i; rfl; exact absurd (Or.inl ⟨i, hi, hxi⟩) h1⟩
        rw [decide_eq_false h1, decide_eq_true hyes]; rfl
    simp only [List.all_cons, List.map_cons, List.any_cons, Bool.not_or, hclause, ih]

private lemma sqDistBoolRat_centered_shift {n : ℕ} (C : LitClause n) (a : ℚ) (x : Fin n → Bool) :
    let p : Fin n → ℚ := fun i =>
      if i ∈ C.pos then 1 / 2 + a else if i ∈ C.neg then 1 / 2 - a else 1 / 2
    sqDistBoolRat x p = (n : ℚ) / 4 +
      (∑ i ∈ C.pos, if x i then -(a - a ^ 2) else (a + a ^ 2)) +
      (∑ i ∈ C.neg, if !x i then -(a - a ^ 2) else (a + a ^ 2)) := by
  intro p
  have hterm : ∀ i : Fin n, (boolToRat (x i) - p i) ^ 2 = (1 / 4 : ℚ) +
      (if i ∈ C.pos then if x i then -(a - a ^ 2) else (a + a ^ 2) else 0) +
      (if i ∈ C.neg then if !x i then -(a - a ^ 2) else (a + a ^ 2) else 0) := by
    intro i
    by_cases hpos : i ∈ C.pos
    · have hnotneg : i ∉ C.neg := Finset.disjoint_left.mp C.disjoint hpos
      dsimp [p]; simp only [hpos, hnotneg, ↓reduceIte, add_zero]
      cases x i <;> simp [boolToRat] <;> ring
    · by_cases hneg : i ∈ C.neg
      · dsimp [p]; simp only [hpos, hneg, ↓reduceIte, add_zero]
        cases x i <;> simp [boolToRat] <;> ring
      · dsimp [p]; simp only [hpos, hneg, ↓reduceIte, add_zero]
        cases x i <;> simp [boolToRat] <;> ring
  unfold sqDistBoolRat sqDistRat
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ _i : Fin n, (1 / 4 : ℚ)) = (n : ℚ) / 4 := by simp [Finset.sum_const]; ring
  have h2 : (∑ i : Fin n, if i ∈ C.pos then if x i then -(a - a ^ 2) else (a + a ^ 2) else 0) =
      ∑ i ∈ C.pos, if x i then -(a - a ^ 2) else (a + a ^ 2) := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  have h3 : (∑ i : Fin n, if i ∈ C.neg then if !x i then -(a - a ^ 2) else (a + a ^ 2) else 0) =
      ∑ i ∈ C.neg, if !x i then -(a - a ^ 2) else (a + a ^ 2) := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [h1, h2, h3]

private lemma litClause_centered_sep {n : ℕ} (C : LitClause n) (a : ℚ)
    (hw1 : 1 ≤ C.width) (hsave : 0 < a - a ^ 2)
    (hgap : 0 < (a + a ^ 2) - ((C.width : ℚ) - 1) * (a - a ^ 2)) (x : Fin n → Bool) :
    let p : Fin n → ℚ := fun i =>
      if i ∈ C.pos then 1 / 2 + a else if i ∈ C.neg then 1 / 2 - a else 1 / 2
    if C.eval x then sqDistBoolRat x p < (n : ℚ) / 4
    else (n : ℚ) / 4 < sqDistBoolRat x p := by
  intro p
  rw [sqDistBoolRat_centered_shift C a x]
  have hcost_gt : -(a - a ^ 2) ≤ a + a ^ 2 := by
    have hnn : 0 ≤ 2 * a ^ 2 := by positivity
    linarith
  cases hCe : C.eval x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hbad : (∃ i ∈ C.pos, x i = false) ∨ (∃ i ∈ C.neg, x i = true) := by
      unfold LitClause.eval at hCe
      have hnot : ¬ ((∀ i ∈ C.pos, x i = true) ∧ (∀ i ∈ C.neg, x i = false)) := by simpa using hCe
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · left; push Not at h1; rcases h1 with ⟨i, hi, _⟩; exact ⟨i, hi, by cases hx : x i <;> simp_all⟩
      · right; push Not at h2; rcases h2 with ⟨i, hi, _⟩; exact ⟨i, hi, by cases hx : x i <;> simp_all⟩
    have hlo1 : ∀ s : Finset (Fin n),
        -((s.card : ℚ) * (a - a ^ 2)) ≤ ∑ i ∈ s, (if x i then -(a - a ^ 2) else a + a ^ 2) := fun s => calc
      -((s.card : ℚ) * (a - a ^ 2)) = ∑ _i ∈ s, -(a - a ^ 2) := by simp [Finset.sum_const]; ring
      _ ≤ ∑ i ∈ s, (if x i then -(a - a ^ 2) else a + a ^ 2) :=
          Finset.sum_le_sum (fun i _ => by split_ifs <;> linarith)
    have hlo2 : ∀ s : Finset (Fin n),
        -((s.card : ℚ) * (a - a ^ 2)) ≤ ∑ i ∈ s, (if !x i then -(a - a ^ 2) else a + a ^ 2) := fun s => calc
      -((s.card : ℚ) * (a - a ^ 2)) = ∑ _i ∈ s, -(a - a ^ 2) := by simp [Finset.sum_const]; ring
      _ ≤ ∑ i ∈ s, (if !x i then -(a - a ^ 2) else a + a ^ 2) :=
          Finset.sum_le_sum (fun i _ => by split_ifs <;> linarith)
    have hw_q : (C.width : ℚ) = (C.pos.card : ℚ) + (C.neg.card : ℚ) := by unfold LitClause.width; push_cast; ring
    rcases hbad with ⟨i₀, hi₀, hx0⟩ | ⟨i₀, hi₀, hx1⟩
    · have hps : (a + a ^ 2) - ((C.pos.card : ℚ) - 1) * (a - a ^ 2) ≤
          ∑ i ∈ C.pos, if x i then -(a - a ^ 2) else a + a ^ 2 := by
        rw [← Finset.add_sum_erase C.pos _ hi₀]
        have h0 : (if x i₀ then -(a - a ^ 2) else a + a ^ 2) = a + a ^ 2 := by simp [hx0]
        have hrest := hlo1 (C.pos.erase i₀)
        have hcard : ((C.pos.erase i₀).card : ℚ) = (C.pos.card : ℚ) - 1 := by
          rw [Finset.card_erase_of_mem hi₀]
          have : 1 ≤ C.pos.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
          exact_mod_cast (by omega : C.pos.card - 1 = C.pos.card - 1)
        rw [h0]; rw [hcard] at hrest; linarith
      have hcomb : ((C.pos.card : ℚ) - 1) * (a - a ^ 2) + (C.neg.card : ℚ) * (a - a ^ 2) =
          ((C.width : ℚ) - 1) * (a - a ^ 2) := by rw [hw_q]; ring
      linarith [hlo2 C.neg, hcomb]
    · have hns : (a + a ^ 2) - ((C.neg.card : ℚ) - 1) * (a - a ^ 2) ≤
          ∑ i ∈ C.neg, if !x i then -(a - a ^ 2) else a + a ^ 2 := by
        rw [← Finset.add_sum_erase C.neg _ hi₀]
        have h0 : (if !x i₀ then -(a - a ^ 2) else a + a ^ 2) = a + a ^ 2 := by simp [hx1]
        have hrest := hlo2 (C.neg.erase i₀)
        have hcard : ((C.neg.erase i₀).card : ℚ) = (C.neg.card : ℚ) - 1 := by
          rw [Finset.card_erase_of_mem hi₀]
          have : 1 ≤ C.neg.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
          exact_mod_cast (by omega : C.neg.card - 1 = C.neg.card - 1)
        rw [h0]; rw [hcard] at hrest; linarith
      have hcomb : ((C.neg.card : ℚ) - 1) * (a - a ^ 2) + (C.pos.card : ℚ) * (a - a ^ 2) =
          ((C.width : ℚ) - 1) * (a - a ^ 2) := by rw [hw_q]; ring
      linarith [hlo1 C.pos, hcomb]
  · simp only [↓reduceIte]
    have hgood : (∀ i ∈ C.pos, x i = true) ∧ (∀ i ∈ C.neg, x i = false) := by
      simpa [LitClause.eval] using hCe
    have hs1 : (∑ i ∈ C.pos, if x i then -(a - a ^ 2) else a + a ^ 2) =
        -((C.pos.card : ℚ) * (a - a ^ 2)) := calc
      ∑ i ∈ C.pos, (if x i then -(a - a ^ 2) else a + a ^ 2) = ∑ _i ∈ C.pos, -(a - a ^ 2) :=
        Finset.sum_congr rfl (fun i hi => by simp [hgood.1 i hi])
      _ = -((C.pos.card : ℚ) * (a - a ^ 2)) := by simp [Finset.sum_const]; ring
    have hs2 : (∑ i ∈ C.neg, if !x i then -(a - a ^ 2) else a + a ^ 2) =
        -((C.neg.card : ℚ) * (a - a ^ 2)) := calc
      ∑ i ∈ C.neg, (if !x i then -(a - a ^ 2) else a + a ^ 2) = ∑ _i ∈ C.neg, -(a - a ^ 2) :=
        Finset.sum_congr rfl (fun i hi => by simp [hgood.2 i hi])
      _ = -((C.neg.card : ℚ) * (a - a ^ 2)) := by simp [Finset.sum_const]; ring
    have hw_pos : 0 < (C.pos.card : ℚ) + (C.neg.card : ℚ) := by unfold LitClause.width at hw1; exact_mod_cast hw1
    rw [hs1, hs2]
    nlinarith

private lemma dnf_nnRat_of_center_anchors {n : ℕ} (cs : List (LitClause n))
    (anchorOf : LitClause n → Fin n → ℚ)
    (_hwidth : ∀ C ∈ cs, 1 ≤ C.width)
    (hsep : ∀ C ∈ cs, ∀ x : Fin n → Bool,
      if C.eval x then sqDistBoolRat x (anchorOf C) < (n : ℚ) / 4
      else (n : ℚ) / 4 < sqDistBoolRat x (anchorOf C))
    (hne : ∀ C ∈ cs, anchorOf C ≠ (fun _ => 1 / 2)) :
    let rep : NNRatRep n := ⟨cs.map anchorOf, [fun _ => 1 / 2], fun p hp hq => by
      rw [List.mem_map] at hp; rw [List.mem_singleton] at hq
      rcases hp with ⟨C, hC, rfl⟩; exact hne C hC hq⟩
    rep.size = cs.length + 1 ∧ rep.Computes (dnfEval cs) := by
  intro rep
  have hq_dist : ∀ x : Fin n → Bool, sqDistBoolRat x (fun _ => 1 / 2) = (n : ℚ) / 4 := fun x => by
    unfold sqDistBoolRat sqDistRat
    have : ∑ i : Fin n, (boolToRat (x i) - (1 / 2 : ℚ)) ^ 2 = ∑ _i : Fin n, (1 / 4 : ℚ) :=
      Finset.sum_congr rfl (fun i _ => by cases x i <;> norm_num [boolToRat])
    rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  refine ⟨by simp [rep, NNRatRep.size], fun x => ?_⟩
  by_cases hdnf : dnfEval cs x = true
  · simp only [hdnf, ↓reduceIte]
    rw [dnfEval, List.any_eq_true] at hdnf
    rcases hdnf with ⟨C, hC, hCe⟩
    refine ⟨anchorOf C, by simp only [rep]; exact List.mem_map_of_mem hC, ?_⟩
    intro r hr
    rw [List.mem_singleton] at hr; subst hr
    have hsep_C := hsep C hC x
    simp only [hCe, ↓reduceIte] at hsep_C
    rw [hq_dist x]; exact hsep_C
  · have hdnf_f : dnfEval cs x = false := by cases h : dnfEval cs x <;> simp_all
    simp only [hdnf_f, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ => 1 / 2, by simp [rep], ?_⟩
    intro p hp
    simp only [rep, List.mem_map] at hp
    rcases hp with ⟨C, hC, rfl⟩
    have hCe : C.eval x = false := by
      by_contra hCt
      have htrue : C.eval x = true := by cases hce : C.eval x <;> simp_all
      have hd_true : dnfEval cs x = true := List.any_eq_true.mpr (by exact ⟨C, hC, htrue⟩)
      simp [hd_true] at hdnf_f
    have hsep_C := hsep C hC x
    simp only [hCe, Bool.false_eq_true, ↓reduceIte] at hsep_C
    rw [hq_dist x]; exact hsep_C

/-- `Theorem 9` (width `1 ≤ k ≤ 7`, original DPR24 `{-1/4, 1/2, 5/4}` coordinates). -/
theorem thm9_dnf_width7_nnRat {n : ℕ} (cs : List (LitClause n))
    (hwidth : ∀ C ∈ cs, 1 ≤ C.width ∧ C.width ≤ 7) :
    ∃ r : NNRatRep n,
      r.size = cs.length + 1 ∧
      (∀ p ∈ r.pos ++ r.neg, ∀ i : Fin n, p i = -1 / 4 ∨ p i = 1 / 2 ∨ p i = 5 / 4) ∧
      r.Computes (dnfEval cs) := by
  let anchorOf : LitClause n → Fin n → ℚ := fun C i =>
    if i ∈ C.pos then 5 / 4 else if i ∈ C.neg then -1 / 4 else 1 / 2
  have hanc_eq : ∀ C i, anchorOf C i =
      if i ∈ C.pos then 1 / 2 + 3 / 4 else if i ∈ C.neg then 1 / 2 - 3 / 4 else 1 / 2 := fun C i => by
    unfold anchorOf; split_ifs <;> norm_num
  have hsep : ∀ C ∈ cs, ∀ x : Fin n → Bool,
      if C.eval x then sqDistBoolRat x (anchorOf C) < (n : ℚ) / 4
      else (n : ℚ) / 4 < sqDistBoolRat x (anchorOf C) := by
    intro C hC x
    have h1 := (hwidth C hC).1
    have h7 : (C.width : ℚ) ≤ 7 := by exact_mod_cast (hwidth C hC).2
    simpa [funext (hanc_eq C)] using
      litClause_centered_sep C (3 / 4) h1 (by norm_num) (by linarith) x
  have hne : ∀ C ∈ cs, anchorOf C ≠ (fun _ => 1 / 2) := by
    intro C hC heq
    have hw1 := (hwidth C hC).1
    rcases Nat.eq_zero_or_pos C.pos.card with hpc | hpc
    · have hnc_pos : 0 < C.neg.card := by unfold LitClause.width at hw1; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hnc_pos
      have hn : i ∉ C.pos := Finset.disjoint_right.mp C.disjoint hi
      have := congrFun heq i; simp [anchorOf, hn, hi] at this; norm_num at this
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp hpc
      have := congrFun heq i; simp [anchorOf, hi] at this; norm_num at this
  obtain ⟨hsz, hcomp⟩ := dnf_nnRat_of_center_anchors cs anchorOf (fun C hC => (hwidth C hC).1) hsep hne
  refine ⟨⟨cs.map anchorOf, [fun _ => 1 / 2], _⟩, hsz, ?_, hcomp⟩
  intro p hp i
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
  rcases hp with ⟨C, _, rfl⟩ | rfl
  · unfold anchorOf
    by_cases hp1 : i ∈ C.pos
    · simp [hp1]
    · by_cases hn1 : i ∈ C.neg
      · simp [hp1, hn1]
      · simp [hp1, hn1]
  · right; left; rfl

/-- Width-8 tie and width-9 counterexample to DPR24's literal `{-1/4, 1/2, 5/4}` `Theorem 9` choice. -/
theorem thm9_width8_counterexample :
    (let p8 : Fin 8 → ℚ := fun _ => 5 / 4
     let q8 : Fin 8 → ℚ := fun _ => 1 / 2
     let x8 : Fin 8 → Bool := fun i => decide (i.val < 7)
     sqDistBoolRat x8 p8 = sqDistBoolRat x8 q8) ∧
    (let C9 : LitClause 9 := ⟨Finset.univ, ∅, Finset.disjoint_empty_right _⟩
     let p9 : Fin 9 → ℚ := fun _ => 5 / 4
     let q9 : Fin 9 → ℚ := fun _ => 1 / 2
     let x9 : Fin 9 → Bool := fun i => decide (i.val < 8)
     C9.eval x9 = false ∧ sqDistBoolRat x9 p9 < sqDistBoolRat x9 q9) := by
  constructor
  · norm_num [sqDistBoolRat, sqDistRat, Fin.sum_univ_eight, boolToRat]
  · constructor
    · decide
    · norm_num [sqDistBoolRat, sqDistRat, Fin.sum_univ_succ, boolToRat]

/-- `Theorem 9` repair 1 (exact `n`-dimensional `NNRatRep` for arbitrary clause widths `k ≥ 0`):
for any `m`-clause DNF over `n` variables, `3/2 - 1/(2k)` / `-1/2 + 1/(2k)` yields `≤ m + 1` anchors. -/
theorem thm9_dnf_general_nnRat {n : ℕ} (cs : List (LitClause n)) :
    ∃ r : NNRatRep n, r.size ≤ cs.length + 1 ∧ r.Computes (dnfEval cs) := by
  by_cases hzero : ∃ C ∈ cs, C.width = 0
  · rcases hzero with ⟨C₀, hC₀, hw₀⟩
    have htrue : ∀ x, dnfEval cs x = true := fun x => List.any_eq_true.mpr ⟨C₀, hC₀, by
      have hp : C₀.pos = ∅ := Finset.card_eq_zero.mp (by unfold LitClause.width at hw₀; omega)
      have hn : C₀.neg = ∅ := Finset.card_eq_zero.mp (by unfold LitClause.width at hw₀; omega)
      simp [LitClause.eval, hp, hn]⟩
    exact ⟨⟨[fun _ => 0], [], by simp⟩, by simp [NNRatRep.size], fun x => by
      rw [htrue x]; exact ⟨fun _ => 0, by simp, by simp⟩⟩
  · push Not at hzero
    have hposw : ∀ C ∈ cs, 1 ≤ C.width := fun C hC => Nat.pos_of_ne_zero (hzero C hC)
    let anchorOf : LitClause n → Fin n → ℚ := fun C i =>
      let δ : ℚ := 1 / (2 * (C.width : ℚ))
      if i ∈ C.pos then 3 / 2 - δ else if i ∈ C.neg then -1 / 2 + δ else 1 / 2
    have hsep : ∀ C ∈ cs, ∀ x : Fin n → Bool,
        if C.eval x then sqDistBoolRat x (anchorOf C) < (n : ℚ) / 4
        else (n : ℚ) / 4 < sqDistBoolRat x (anchorOf C) := by
      intro C hC x
      have hk1 := hposw C hC
      have hk_pos : (0 : ℚ) < (C.width : ℚ) := by exact_mod_cast hk1
      let δ : ℚ := 1 / (2 * (C.width : ℚ))
      let a : ℚ := 1 - δ
      have hδ_le : δ ≤ 1 / 2 := by
        dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℚ) ≤ (C.width : ℚ) := by exact_mod_cast hk1
        linarith
      have hδ_pos : 0 < δ := by positivity
      have hsave : 0 < a - a ^ 2 := by
        rw [show a - a ^ 2 = δ - δ ^ 2 by dsimp [a]; ring]; nlinarith
      have hkδ : (C.width : ℚ) * δ = 1 / 2 := by dsimp [δ]; field_simp [hk_pos.ne']
      have hgap : 0 < (a + a ^ 2) - ((C.width : ℚ) - 1) * (a - a ^ 2) := by
        have hid2 : a + a ^ 2 = 2 - 3 * δ + δ ^ 2 := by dsimp [a]; ring
        have hid1 : a - a ^ 2 = δ - δ ^ 2 := by dsimp [a]; ring
        have hmul : (C.width : ℚ) * (δ - δ ^ 2) = 1 / 2 - (1 / 2) * δ := by
          calc (C.width : ℚ) * (δ - δ ^ 2) = ((C.width : ℚ) * δ) * (1 - δ) := by ring
          _ = 1 / 2 - (1 / 2) * δ := by rw [hkδ]; ring
        rw [hid2, hid1]; linarith [sq_nonneg δ]
      have hanc : anchorOf C = fun i =>
          if i ∈ C.pos then 1 / 2 + a else if i ∈ C.neg then 1 / 2 - a else 1 / 2 := by
        ext i; unfold anchorOf; dsimp [a, δ]; split_ifs <;> ring
      simpa [hanc] using litClause_centered_sep C a hk1 hsave hgap x
    have hne : ∀ C ∈ cs, anchorOf C ≠ (fun _ => 1 / 2) := by
      intro C hC heq
      have hw1 := hposw C hC
      have hk_pos : (0 : ℚ) < (C.width : ℚ) := by exact_mod_cast hw1
      have hδ_le' : 1 / (2 * (C.width : ℚ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℚ) ≤ C.width := by exact_mod_cast hw1
        linarith
      rcases Nat.eq_zero_or_pos C.pos.card with hpc | hpc
      · have hnc_pos : 0 < C.neg.card := by unfold LitClause.width at hw1; omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hnc_pos
        have hn : i ∉ C.pos := Finset.disjoint_right.mp C.disjoint hi
        have hcon := congrFun heq i
        dsimp [anchorOf] at hcon; simp only [hn, hi, ↓reduceIte] at hcon; linarith
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp hpc
        have hcon := congrFun heq i
        dsimp [anchorOf] at hcon; simp only [hi, ↓reduceIte] at hcon; linarith
    obtain ⟨hsz, hcomp⟩ := dnf_nnRat_of_center_anchors cs anchorOf hposw hsep hne
    exact ⟨⟨cs.map anchorOf, [fun _ => 1 / 2], _⟩, by omega, hcomp⟩

/-- `Theorem 9` repair 2 (constant bit-complexity `{-1/2, 0, 1/2, 1, 3/2}` for ANY width `k ≥ 0`
in `n + 1` dimensions): every `m`-clause DNF of arbitrary width is the `x_n = false` subfunction of
an `(m + 1)`-anchor `NNRatRep (n + 1)` with coordinates in `{-1/2, 0, 1/2, 1, 3/2}`. -/
theorem thm9_dnf_const_bits_nnRat {n : ℕ} (cs : List (LitClause n)) :
    ∃ (r : NNRatRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
      r.size = cs.length + 1 ∧
      (∀ p ∈ r.pos ++ r.neg, ∀ i : Fin (n + 1),
        p i = -1 / 2 ∨ p i = 0 ∨ p i = 1 / 2 ∨ p i = 1 ∨ p i = 3 / 2) ∧
      r.Computes g ∧
      (∀ x : Fin n → Bool, dnfEval cs x = g (evalSubst (appendFalseSubst n) x)) := by
  let q : Fin (n + 1) → ℚ := Fin.snoc (fun _ : Fin n => (1 / 2 : ℚ)) (1 : ℚ)
  let anchorOf : LitClause n → Fin (n + 1) → ℚ := fun C =>
    Fin.snoc (fun i : Fin n =>
      if i ∈ C.pos then (3 / 2 : ℚ) else if i ∈ C.neg then (-1 / 2 : ℚ) else (1 / 2 : ℚ)) (0 : ℚ)
  have hq_dist : ∀ (x : Fin n → Bool) (b : Bool),
      sqDistBoolRat (Fin.snoc x b) q = (n : ℚ) / 4 + (if b then 0 else 1) := by
    intro x b
    unfold sqDistBoolRat sqDistRat q
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    have hhead : ∑ i : Fin n, (boolToRat (x i) - (1 / 2 : ℚ)) ^ 2 = (n : ℚ) / 4 := by
      have : ∑ i : Fin n, (boolToRat (x i) - (1 / 2 : ℚ)) ^ 2 = ∑ _i : Fin n, (1 / 4 : ℚ) :=
        Finset.sum_congr rfl (fun i _ => by cases x i <;> norm_num [boolToRat])
      rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have htail : (boolToRat b - (1 : ℚ)) ^ 2 = if b then 0 else 1 := by
      cases b <;> norm_num [boolToRat]
    rw [hhead, htail]
  have hC_dist : ∀ (C : LitClause n) (x : Fin n → Bool) (b : Bool),
      let miss := (C.pos.filter (fun i => x i = false)).card + (C.neg.filter (fun i => x i = true)).card
      sqDistBoolRat (Fin.snoc x b) (anchorOf C) = (n : ℚ) / 4 + 2 * (miss : ℚ) + (if b then 1 else 0) := by
    intro C x b miss
    unfold sqDistBoolRat sqDistRat anchorOf
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    have htail : (boolToRat b - (0 : ℚ)) ^ 2 = if b then 1 else 0 := by cases b <;> norm_num [boolToRat]
    have hterm : ∀ i : Fin n, (boolToRat (x i) -
        (if i ∈ C.pos then (3 / 2 : ℚ) else if i ∈ C.neg then (-1 / 2 : ℚ) else (1 / 2 : ℚ))) ^ 2 =
        (1 / 4 : ℚ) + (if i ∈ C.pos ∧ x i = false then (2 : ℚ) else 0) +
          (if i ∈ C.neg ∧ x i = true then (2 : ℚ) else 0) := by
      intro i
      by_cases hp : i ∈ C.pos
      · have hn : i ∉ C.neg := Finset.disjoint_left.mp C.disjoint hp
        simp only [hp, hn, ↓reduceIte, true_and, false_and, add_zero]
        cases hx : x i <;> norm_num [boolToRat, hx]
      · by_cases hn : i ∈ C.neg
        · simp only [hp, hn, ↓reduceIte, false_and, true_and, add_zero]
          cases hx : x i <;> norm_num [boolToRat, hx]
        · simp [hp, hn]; cases hx : x i <;> norm_num [boolToRat, hx]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ _i : Fin n, (1 / 4 : ℚ)) = (n : ℚ) / 4 := by simp [Finset.sum_const]; ring
    have h2 : (∑ i : Fin n, if i ∈ C.pos ∧ x i = false then (2 : ℚ) else 0) =
        2 * ((C.pos.filter (fun i => x i = false)).card : ℚ) := by
      have hf : Finset.univ.filter (fun i => i ∈ C.pos ∧ x i = false) = C.pos.filter (fun i => x i = false) := by
        ext i; simp
      rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h3 : (∑ i : Fin n, if i ∈ C.neg ∧ x i = true then (2 : ℚ) else 0) =
        2 * ((C.neg.filter (fun i => x i = true)).card : ℚ) := by
      have hf : Finset.univ.filter (fun i => i ∈ C.neg ∧ x i = true) = C.neg.filter (fun i => x i = true) := by
        ext i; simp
      rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, h2, h3, htail]; push_cast [miss]; ring
  have hdisj : ∀ p ∈ cs.map anchorOf, p ∉ [q] := by
    intro p hp hq
    rw [List.mem_map] at hp; rw [List.mem_singleton] at hq
    rcases hp with ⟨C, _, rfl⟩
    have := congrFun hq (Fin.last n); simp [anchorOf, q] at this
  let rep : NNRatRep (n + 1) := ⟨cs.map anchorOf, [q], hdisj⟩
  let g : (Fin (n + 1) → Bool) → Bool := fun y => !(y (Fin.last n)) && dnfEval cs (Fin.init y)
  refine ⟨rep, g, by simp [rep, NNRatRep.size], ?_, ?_, ?_⟩
  · intro p hp i
    simp only [rep, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨C, _, rfl⟩ | rfl
    · refine Fin.lastCases (by simp [anchorOf]) (fun j => by
        simp only [anchorOf, Fin.snoc_castSucc]; split_ifs
        · right; right; right; right; rfl
        · left; rfl
        · right; right; left; rfl) i
    · refine Fin.lastCases (by simp [q]) (fun j => by simp [q]) i
  · intro y
    have hy_split : ∃ (x : Fin n → Bool) (b : Bool), y = Fin.snoc x b :=
      ⟨Fin.init y, y (Fin.last n), (Fin.snoc_init_self y).symm⟩
    rcases hy_split with ⟨x, b, rfl⟩
    cases b
    · simp only [g, Fin.snoc_last, Fin.init_snoc, Bool.not_false, Bool.true_and]
      by_cases hdnf : dnfEval cs x = true
      · simp only [hdnf, ↓reduceIte]
        rw [dnfEval, List.any_eq_true] at hdnf
        rcases hdnf with ⟨C, hC, hCe⟩
        refine ⟨anchorOf C, List.mem_map_of_mem hC, fun r hr => ?_⟩
        rw [List.mem_singleton] at hr; subst hr
        have hgood : (∀ i ∈ C.pos, x i = true) ∧ (∀ i ∈ C.neg, x i = false) := by
          simpa [LitClause.eval] using hCe
        have hmiss0 : (C.pos.filter (fun i => x i = false)).card +
            (C.neg.filter (fun i => x i = true)).card = 0 := by
          have hp0 : C.pos.filter (fun i => x i = false) = ∅ :=
            Finset.filter_eq_empty_iff.mpr (fun i hi => by simp [hgood.1 i hi])
          have hn0 : C.neg.filter (fun i => x i = true) = ∅ :=
            Finset.filter_eq_empty_iff.mpr (fun i hi => by simp [hgood.2 i hi])
          rw [hp0, hn0]; simp
        rw [hC_dist C x false, hq_dist x false, hmiss0]; norm_num
      · have hdnf_f : dnfEval cs x = false := by cases h : dnfEval cs x <;> simp_all
        simp only [hdnf_f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨q, List.mem_singleton.mpr rfl, fun p hp => ?_⟩
        rw [List.mem_map] at hp; rcases hp with ⟨C, hC, rfl⟩
        have hCe : C.eval x = false := by
          by_contra hCt
          have htrue : C.eval x = true := Bool.eq_true_of_not_eq_false hCt
          have hd_true : dnfEval cs x = true := List.any_eq_true.mpr ⟨C, hC, htrue⟩
          rw [hd_true] at hdnf_f
          exact Bool.noConfusion hdnf_f
        have hmiss_pos : 1 ≤ (C.pos.filter (fun i => x i = false)).card +
            (C.neg.filter (fun i => x i = true)).card := by
          unfold LitClause.eval at hCe
          have hnot : ¬ ((∀ i ∈ C.pos, x i = true) ∧ (∀ i ∈ C.neg, x i = false)) := by simpa using hCe
          rw [not_and_or] at hnot
          rcases hnot with h1 | h2
          · push Not at h1; rcases h1 with ⟨i, hi, _⟩
            exact le_trans (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
              ⟨hi, by cases hx : x i <;> simp_all⟩⟩) (Nat.le_add_right _ _)
          · push Not at h2; rcases h2 with ⟨i, hi, _⟩
            exact le_trans (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
              ⟨hi, by cases hx : x i <;> simp_all⟩⟩) (Nat.le_add_left _ _)
        rw [hq_dist x false, hC_dist C x false]
        have hmiss_q : (1 : ℚ) ≤ (((C.pos.filter (fun i => x i = false)).card +
            (C.neg.filter (fun i => x i = true)).card : ℕ) : ℚ) := by exact_mod_cast hmiss_pos
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add] at *; linarith
    · simp only [g, Fin.snoc_last, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨q, List.mem_singleton.mpr rfl, fun p hp => ?_⟩
      rw [List.mem_map] at hp; rcases hp with ⟨C, _, rfl⟩
      rw [hq_dist x true, hC_dist C x true]
      simp only [↓reduceIte]
      have hnn : (0 : ℚ) ≤ ((C.pos.filter (fun i => x i = false)).card +
          (C.neg.filter (fun i => x i = true)).card : ℚ) := by positivity
      linarith
  · intro x; rw [evalSubst_appendFalse]; simp [g, Fin.init_snoc]

/-- `Theorem 9` CNF corollaries (De Morgan dual via `NNRatRep.negate`). -/
theorem thm9_cnf_corollaries {n : ℕ} (cs : List (LitClause n)) :
    (∃ r : NNRatRep n, r.size ≤ cs.length + 1 ∧ r.Computes (cnfEval cs)) ∧
    (∃ (r : NNRatRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
      r.size = cs.length + 1 ∧
      (∀ p ∈ r.pos ++ r.neg, ∀ i : Fin (n + 1),
        p i = -1 / 2 ∨ p i = 0 ∨ p i = 1 / 2 ∨ p i = 1 ∨ p i = 3 / 2) ∧
      r.Computes g ∧
      (∀ x : Fin n → Bool, cnfEval cs x = g (evalSubst (appendFalseSubst n) x))) := by
  constructor
  · obtain ⟨r, hsz, hr⟩ := thm9_dnf_general_nnRat (cs.map LitClause.negate)
    refine ⟨r.negate, by rw [r.negate_size]; simpa using hsz, ?_⟩
    rw [show cnfEval cs = fun x => !(dnfEval (cs.map LitClause.negate) x) from
      funext (cnfEval_eq_not_dnfEval_negate cs)]
    exact r.negate_computes hr
  · obtain ⟨r, g, hsz, hbits, hg, hsub⟩ := thm9_dnf_const_bits_nnRat (cs.map LitClause.negate)
    refine ⟨r.negate, fun y => !(g y), by rw [r.negate_size, hsz, List.length_map], ?_,
      r.negate_computes hg, fun x => by rw [cnfEval_eq_not_dnfEval_negate cs x, hsub x]⟩
    intro p hp i
    simp only [NNRatRep.negate, List.mem_append] at hp
    exact hbits p (by simpa [List.mem_append, or_comm] using hp) i

/-! ## Section 4: Disjointness, Hamming Components, `k`-CNFs, and Even Majority -/

/-- Disjointness function `DISJ_n(x, y) = 1[⟨x, y⟩ = 0]` on `Fin (2 * n) → Bool`. -/
def disjBool (n : ℕ) (z : Fin (2 * n) → Bool) : Bool :=
  decide (∀ i : Fin n, !(z ⟨i.val, by omega⟩ && z ⟨n + i.val, by omega⟩))

/-- `Theorem 10` (`DISJ_n ∈ HNN` with `3n` anchors, `P`/`N` corrected):
For `n ≥ 1`, `P = {e_0, ..., e_{2n-1}}` and `N = {(e_0, e_0), ..., (e_{n-1}, e_{n-1})}` compute `DISJ_n`. -/
theorem thm10_disj_hnn (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : HNNRep (2 * n), r.size = 3 * n ∧ r.Computes (disjBool n) := by
  let pairAnchor : Fin n → Fin (2 * n) → Bool := fun i j =>
    decide (j.val = i.val ∨ j.val = n + i.val)
  let posList : List (Fin (2 * n) → Bool) := List.ofFn (fun j : Fin (2 * n) => unitBoolVec j)
  let negList : List (Fin (2 * n) → Bool) := List.ofFn pairAnchor
  have hwt_pair : ∀ i : Fin n, hammingWeight (pairAnchor i) = 2 := by
    intro i; unfold hammingWeight pairAnchor
    have heq : (∑ j : Fin (2 * n), boolToNat (decide (j.val = i.val ∨ j.val = n + i.val))) =
        (∑ j : Fin (2 * n), if j = ⟨i.val, by omega⟩ then 1 else 0) +
          ∑ j : Fin (2 * n), if j = ⟨n + i.val, by omega⟩ then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h1 : j.val = i.val
      · have h2 : j.val ≠ n + i.val := by omega
        simp [h1, Fin.ext_iff]; omega
      · by_cases h2 : j.val = n + i.val
        · simp [h2, Fin.ext_iff]; omega
        · simp [h1, h2, Fin.ext_iff]
    rw [heq, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
  have hdisj : ∀ p ∈ posList, p ∉ negList := by
    intro p hp hq
    rw [List.mem_ofFn] at hp hq
    rcases hp with ⟨j, rfl⟩; rcases hq with ⟨i, hi⟩
    have hw1 := hammingWeight_unitBoolVec j
    have hw2 := hwt_pair i; rw [hi] at hw2; omega
  have hdist_unit : ∀ (z : Fin (2 * n) → Bool) (j : Fin (2 * n)),
      hammingDist z (unitBoolVec j) = hammingWeight z + 1 - 2 * boolToNat (z j) := by
    intro z j; unfold hammingDist hammingWeight unitBoolVec
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * n))) _ (Finset.mem_univ j)]
    have hrest : ∑ k ∈ Finset.univ.erase j, (if z k != decide (k = j) then 1 else 0) =
        ∑ k ∈ Finset.univ.erase j, boolToNat (z k) :=
      Finset.sum_congr rfl (fun k hk => by cases z k <;> simp [(Finset.mem_erase.mp hk).1])
    rw [hrest]
    cases z j
    · simp [Nat.add_comm]
    · simp
  have hdist_pair : ∀ (z : Fin (2 * n) → Bool) (i : Fin n),
      hammingDist z (pairAnchor i) = hammingWeight z + 2 -
        2 * (boolToNat (z ⟨i.val, by omega⟩) + boolToNat (z ⟨n + i.val, by omega⟩)) := by
    intro z i
    let i1 : Fin (2 * n) := ⟨i.val, by omega⟩
    let i2 : Fin (2 * n) := ⟨n + i.val, by omega⟩
    have hi12 : i2 ≠ i1 := fun h => by have : n + i.val = i.val := congrArg Fin.val h; omega
    have hi2_mem : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ _⟩
    unfold hammingDist hammingWeight pairAnchor
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1), ← Finset.add_sum_erase _ _ hi2_mem,
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * n))) _ (Finset.mem_univ i1),
      ← Finset.add_sum_erase _ _ hi2_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i1).erase i2,
        (if z k != decide (k.val = i.val ∨ k.val = n + i.val) then 1 else 0) =
        ∑ k ∈ (Finset.univ.erase i1).erase i2, boolToNat (z k) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk2 : k ≠ i2 := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      cases z k <;> simp [show k.val ≠ i.val from fun h => hk1 (Fin.ext h),
        show k.val ≠ n + i.val from fun h => hk2 (Fin.ext h)]
    rw [hrest, show (if z i1 != decide (i1.val = i.val ∨ i1.val = n + i.val) then 1 else 0) =
        1 - boolToNat (z i1) by cases z i1 <;> simp [i1],
      show (if z i2 != decide (i2.val = i.val ∨ i2.val = n + i.val) then 1 else 0) =
        1 - boolToNat (z i2) by cases z i2 <;> simp [i2]]
    have hle1 : boolToNat (z i1) ≤ 1 := by cases z i1 <;> simp
    have hle2 : boolToNat (z i2) ≤ 1 := by cases z i2 <;> simp
    dsimp only [i1, i2] at hle1 hle2 ⊢
    omega
  refine ⟨⟨posList, negList, hdisj⟩, by simp [HNNRep.size, posList, negList]; ring, fun z => ?_⟩
  by_cases hdisj_z : disjBool n z = true
  · simp only [hdisj_z, ↓reduceIte]
    have hall : ∀ i : Fin n, ¬(z ⟨i.val, by omega⟩ = true ∧ z ⟨n + i.val, by omega⟩ = true) :=
      fun i ⟨h1, h2⟩ => by have hz := of_decide_eq_true hdisj_z i; simp [h1, h2] at hz
    by_cases hzero : ∃ j : Fin (2 * n), z j = true
    · rcases hzero with ⟨j₀, hj₀⟩
      refine ⟨unitBoolVec j₀, by simp only [posList]; rw [List.mem_ofFn]; exact ⟨j₀, rfl⟩, ?_⟩
      intro q hq
      simp only [negList, List.mem_ofFn] at hq
      rcases hq with ⟨i, rfl⟩
      rw [hdist_unit z j₀, hdist_pair z i]
      have hle_sum : boolToNat (z ⟨i.val, by omega⟩) + boolToNat (z ⟨n + i.val, by omega⟩) ≤ 1 := by
        cases h1 : z ⟨i.val, by omega⟩ <;> cases h2 : z ⟨n + i.val, by omega⟩ <;>
          simp_all [boolToNat]
      have hwt_pos : 1 ≤ hammingWeight z := by
        unfold hammingWeight; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; simp [hj₀]
      have hzt : boolToNat (z j₀) = 1 := by simp [hj₀]
      omega
    · have hall0 : ∀ j : Fin (2 * n), z j = false := fun j => by cases hj : z j <;> simp_all
      have hwt0 : hammingWeight z = 0 := by simp [hammingWeight, hall0]
      let j₀ : Fin (2 * n) := ⟨0, by omega⟩
      refine ⟨unitBoolVec j₀, by simp only [posList]; rw [List.mem_ofFn]; exact ⟨j₀, rfl⟩, ?_⟩
      intro q hq
      simp only [negList, List.mem_ofFn] at hq
      rcases hq with ⟨i, rfl⟩
      rw [hdist_unit z j₀, hdist_pair z i, hwt0, hall0 j₀, hall0 _, hall0 _]; simp
  · have hfalse : disjBool n z = false := by cases h : disjBool n z <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hex : ∃ i : Fin n, z ⟨i.val, by omega⟩ = true ∧ z ⟨n + i.val, by omega⟩ = true := by
      unfold disjBool at hfalse
      have hnot : ¬ ∀ i : Fin n, !(z ⟨i.val, by omega⟩ && z ⟨n + i.val, by omega⟩) = true := by
        simpa using hfalse
      push Not at hnot; rcases hnot with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      cases h1 : z ⟨i.val, by omega⟩ <;> cases h2 : z ⟨n + i.val, by omega⟩ <;> simp_all
    rcases hex with ⟨i₀, h1, h2⟩
    refine ⟨pairAnchor i₀, by simp only [negList]; rw [List.mem_ofFn]; exact ⟨i₀, rfl⟩, ?_⟩
    intro p hp
    simp only [posList, List.mem_ofFn] at hp
    rcases hp with ⟨j, rfl⟩
    rw [hdist_pair z i₀, hdist_unit z j]
    have hwt2 : 2 ≤ hammingWeight z := by
      let i1 : Fin (2 * n) := ⟨i₀.val, by omega⟩
      let i2 : Fin (2 * n) := ⟨n + i₀.val, by omega⟩
      have hi12 : i2 ≠ i1 := fun h => by have : n + i₀.val = i₀.val := congrArg Fin.val h; omega
      unfold hammingWeight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ _⟩)]
      have h1' : boolToNat (z i1) = 1 := by simp [i1, h1]
      have h2' : boolToNat (z i2) = 1 := by simp [i2, h2]
      omega
    have hzb : boolToNat (z j) ≤ 1 := by cases z j <;> simp
    simp [h1, h2]; omega

/-- Witness showing DPR24's literal anchor swap computes `¬DISJ_n` rather than `DISJ_n`. -/
theorem thm10_paper_swap_computes_not_disj (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : HNNRep (2 * n), r.size = 3 * n ∧
      r.Computes (fun z => !(disjBool n z)) ∧ ¬ r.Computes (disjBool n) := by
  obtain ⟨r, hsz, hcomp⟩ := thm10_disj_hnn n hn
  let rSwap : HNNRep (2 * n) := ⟨r.neg, r.pos, fun q hq hp => r.disjoint q hp hq⟩
  have hcomp_not : rSwap.Computes (fun z => !(disjBool n z)) := fun z => by
    have hz := hcomp z; cases hdz : disjBool n z <;> simp [rSwap, hdz] at hz ⊢ <;> exact hz
  refine ⟨rSwap, by simpa [rSwap, HNNRep.size, Nat.add_comm] using hsz, hcomp_not, fun hbad => ?_⟩
  have h1 := hbad (allFalseVec (2 * n))
  have h2 := hcomp_not (allFalseVec (2 * n))
  have hd : disjBool n (allFalseVec (2 * n)) = true := by simp [disjBool, allFalseVec]
  simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2
  rcases h1 with ⟨p, hp, hlt⟩; rcases h2 with ⟨q, hq, hgt⟩
  exact absurd (hlt q hq) (not_lt_of_gt (hgt p hp))

/-- A Hamming-cube connected (boundary-closed) positive component `C ⊆ f⁻¹(1)` (`DPR24 Def 13`). -/
def IsBoundaryClosedComp {n : ℕ} (f : (Fin n → Bool) → Bool) (C : Finset (Fin n → Bool)) : Prop :=
  C.Nonempty ∧ (∀ x ∈ C, f x = true) ∧
    (∀ x ∈ C, ∀ y : Fin n → Bool, hammingDist x y = 1 → f y = true → y ∈ C)

private def flipBit {n : ℕ} (j : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = j then !x i else x i

private lemma hammingDist_flipBit_self {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    hammingDist x (flipBit j x) = 1 := by
  unfold hammingDist flipBit
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h1 : (if x j != (if j = j then !x j else x j) then 1 else 0) = 1 := by cases x j <;> simp
  have h2 : ∑ i ∈ Finset.univ.erase j, (if x i != (if i = j then !x i else x i) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
  rw [h1, h2]

private lemma hammingDist_flipBit_towards {n : ℕ} {j : Fin n} {x p : Fin n → Bool} (hne : x j ≠ p j) :
    hammingDist x p = 1 + hammingDist (flipBit j x) p := by
  unfold hammingDist
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, (if x i != p i then 1 else 0) =
      ∑ i ∈ Finset.univ.erase j, (if flipBit j x i != p i then 1 else 0) :=
    Finset.sum_congr rfl (fun i hi => by simp [flipBit, (Finset.mem_erase.mp hi).1])
  rw [hrest]
  have hj : (if x j != p j then 1 else 0) = 1 + (if flipBit j x j != p j then 1 else 0) := by
    cases hx : x j <;> cases hp : p j <;> simp [flipBit, hx, hp] at hne ⊢
  omega

private lemma shortest_path_exit_false {n : ℕ} {f : (Fin n → Bool) → Bool}
    {C : Finset (Fin n → Bool)} (hC : IsBoundaryClosedComp f C) :
    ∀ (d : ℕ) (x p : Fin n → Bool), hammingDist x p = d → x ∈ C → p ∉ C →
      ∃ y : Fin n → Bool, hammingDist x y + hammingDist y p ≤ hammingDist x p ∧ f y = false := by
  intro d
  induction d with
  | zero =>
    intro x p h0 hx hp; rw [hammingDist_eq_zero_iff] at h0; subst h0; exact absurd hx hp
  | succ d ih =>
    intro x p hd hx hp
    have hne : x ≠ p := fun h => by subst h; rw [(hammingDist_eq_zero_iff x x).mpr rfl] at hd; omega
    have hcoord : ∃ j : Fin n, x j ≠ p j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hcoord with ⟨j, hj⟩
    have hstep := hammingDist_flipBit_towards hj
    by_cases hfz : f (flipBit j x) = false
    · exact ⟨flipBit j x, by rw [hammingDist_flipBit_self j x]; omega, hfz⟩
    · have hfzt : f (flipBit j x) = true := by cases h : f (flipBit j x) <;> simp_all
      obtain ⟨y, hy_dist, hy_false⟩ :=
        ih (flipBit j x) p (by omega) (hC.2.2 x hx (flipBit j x) (hammingDist_flipBit_self j x) hfzt) hp
      have htri := hammingDist_triangle x (flipBit j x) y
      rw [hammingDist_flipBit_self j x] at htri
      exact ⟨y, by omega, hy_false⟩

/-- `Lemma 3`: every boundary-closed positive component `C` of `f` contains at least one positive
anchor of any `HNNRep n` computing `f`; hence `HNNRep.size ≥` number of pairwise disjoint components. -/
theorem lemma3_hnn_anchors_ge_components {n : ℕ} (f : (Fin n → Bool) → Bool)
    (r : HNNRep n) (hr : r.Computes f)
    (cs : List (Finset (Fin n → Bool)))
    (hcomps : ∀ C ∈ cs, IsBoundaryClosedComp f C)
    (hdisj : cs.Pairwise Disjoint) :
    cs.length ≤ r.pos.length ∧ cs.length ≤ r.size := by
  have hcomp_has_anchor : ∀ C ∈ cs, ∃ p ∈ r.pos, p ∈ C := by
    intro C hCmem
    have hC := hcomps C hCmem
    rcases hC.1 with ⟨x, hxC⟩
    have hx := hr x; rw [hC.2.1 x hxC] at hx; simp only [↓reduceIte] at hx
    rcases hx with ⟨p, hp_pos, hp_wins⟩
    refine ⟨p, hp_pos, ?_⟩
    by_contra hp_notin
    obtain ⟨y, hy_path, hy_false⟩ := shortest_path_exit_false hC (hammingDist x p) x p rfl hxC hp_notin
    have hy := hr y; simp only [hy_false, Bool.false_eq_true, ↓reduceIte] at hy
    rcases hy with ⟨q, hq_neg, hq_wins⟩
    have htri := hammingDist_triangle x y q
    have hlt_yq := hq_wins p hp_pos
    have hlt_xp := hp_wins q hq_neg
    omega
  have hcard_disj : ∀ (l : List (Finset (Fin n → Bool))) (P : List (Fin n → Bool)),
      (∀ C ∈ l, ∃ p ∈ P, p ∈ C) → l.Pairwise Disjoint → l.length ≤ P.length := by
    intro l
    induction l with
    | nil => intro _ _ _; simp
    | cons C tl ih =>
      intro P hanc hpw
      obtain ⟨p, hp_P, hp_C⟩ := hanc C (by simp)
      have hC_disj_tl := (List.pairwise_cons.mp hpw).1
      have hP_len : (P.erase p).length + 1 = P.length := List.length_erase_add_one hp_P
      have htl_le := ih (P.erase p) (fun D hD => by
        obtain ⟨q, hq_P, hq_D⟩ := hanc D (List.mem_cons_of_mem C hD)
        have hqp : q ≠ p := fun heq => by subst heq; exact Finset.disjoint_left.mp (hC_disj_tl D hD) hp_C hq_D
        exact ⟨q, (List.mem_erase_of_ne hqp).mpr hq_P, hq_D⟩) (List.pairwise_cons.mp hpw).2
      simp only [List.length_cons]; omega
  have hle_len : cs.length ≤ r.pos.length := hcard_disj cs r.pos hcomp_has_anchor hdisj
  exact ⟨hle_len, le_trans hle_len (by simp [HNNRep.size])⟩

private lemma hammingDist_mod2_eq_weights {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y % 2 = (hammingWeight x + hammingWeight y) % 2 := by
  unfold hammingDist hammingWeight
  have hpar : ∀ s : Finset (Fin n), (∑ i ∈ s, if x i != y i then 1 else 0) % 2 =
      ((∑ i ∈ s, boolToNat (x i)) + ∑ i ∈ s, boolToNat (y i)) % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      cases x i <;> cases y i <;> simp [Nat.add_mod] at ih ⊢ <;> omega
  exact hpar Finset.univ

private lemma two_le_hammingDist_of_eq_weight_ne {n : ℕ} {x y : Fin n → Bool}
    (hw : hammingWeight x = hammingWeight y) (hne : x ≠ y) : 2 ≤ hammingDist x y := by
  have hd_pos : 0 < hammingDist x y := Nat.pos_of_ne_zero (fun h => hne ((hammingDist_eq_zero_iff x y).mp h))
  have hd_even : hammingDist x y % 2 = 0 := by rw [hammingDist_mod2_eq_weights, hw]; omega
  omega

private lemma choose_central_ge_pow2 (h : ℕ) : 2 ^ h ≤ Nat.choose (2 * h) h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hsym : Nat.choose (2 * h + 1) (h + 1) = Nat.choose (2 * h + 1) h := by
      rw [← Nat.choose_symm (by omega : h + 1 ≤ 2 * h + 1)]; congr 1; omega
    have hid : Nat.choose (2 * (h + 1)) (h + 1) = 2 * Nat.choose (2 * h + 1) h := by
      rw [show 2 * (h + 1) = (2 * h + 1) + 1 by ring, Nat.choose_succ_succ, hsym]; ring
    calc 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    _ ≤ 2 * Nat.choose (2 * h) h := Nat.mul_le_mul_left 2 ih
    _ ≤ 2 * Nat.choose (2 * h + 1) h := Nat.mul_le_mul_left 2 (Nat.choose_le_succ (2 * h) h)
    _ = Nat.choose (2 * (h + 1)) (h + 1) := hid.symm

private lemma choose_central_ge_four_pow_div (h : ℕ) :
    (4 : ℝ) ^ h / (2 * h + 1) ≤ (Nat.choose (2 * h) h : ℝ) := by
  have hmax : ∀ j ∈ Finset.range (2 * h + 1), Nat.choose (2 * h) j ≤ Nat.choose (2 * h) h :=
    fun j _ => (Nat.choose_le_middle j (2 * h)).trans (by rw [show (2 * h) / 2 = h by omega])
  have hsum : 4 ^ h ≤ (2 * h + 1) * Nat.choose (2 * h) h := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← Nat.sum_range_choose (2 * h)]
    calc ∑ j ∈ Finset.range (2 * h + 1), Nat.choose (2 * h) j
        ≤ ∑ _j ∈ Finset.range (2 * h + 1), Nat.choose (2 * h) h := Finset.sum_le_sum hmax
      _ = (2 * h + 1) * Nat.choose (2 * h) h := by simp [Finset.sum_const]
  have hsum_r : (4 : ℝ) ^ h ≤ (2 * (h : ℝ) + 1) * (Nat.choose (2 * h) h : ℝ) := by exact_mod_cast hsum
  rw [div_le_iff₀ (by positivity)]; linarith

private def blockEquiv (h t : ℕ) : Fin t × Fin (2 * h) ≃ Fin (2 * h * t) :=
  (finProdFinEquiv).trans (Fin.castOrderIso (by ring)).symm.toEquiv

private def blockEmb (h t : ℕ) (b : Fin t) : Fin (2 * h) ↪ Fin (2 * h * t) :=
  ⟨fun j => blockEquiv h t (b, j), fun _ _ eq => (Prod.ext_iff.mp ((blockEquiv h t).injective eq)).2⟩

private def blockNegClause (h t : ℕ) (b : Fin t) (S : Finset (Fin (2 * h))) : LitClause (2 * h * t) where
  pos := ∅
  neg := S.map (blockEmb h t b)
  disjoint := Finset.disjoint_empty_left _

private def blockPosClause (h t : ℕ) (b : Fin t) (T : Finset (Fin (2 * h))) : LitClause (2 * h * t) where
  pos := T.map (blockEmb h t b)
  neg := ∅
  disjoint := Finset.disjoint_empty_right _

/-- Exact `2*h`-CNF on `t` disjoint blocks of `2*h` variables forcing `hammingWeight = h` on every block. -/
noncomputable def balancedBlockCNF (h t : ℕ) : List (LitClause (2 * h * t)) :=
  (List.finRange t).flatMap fun b =>
    let subsets := ((Finset.univ : Finset (Fin (2 * h))).powersetCard (h + 1)).toList
    (subsets.map (blockNegClause h t b)) ++ (subsets.map (blockPosClause h t b))

private lemma choose_le_two_pow {n k : ℕ} : Nat.choose n k ≤ 2 ^ n := by
  by_cases hkn : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hkn)]; exact Nat.zero_le _

/-- `Lemma 7`: `balancedBlockCNF h t` (`h ≥ 1`, `n = 2*h*t`) is a `(h+1)`-CNF with `≤ t * 2^{2h+1}`
clauses whose `C(2h, h)^t ≥ 2^{n/2}` satisfying assignments are isolated singleton Hamming components. -/
theorem lemma7_kcnf_many_components (h t : ℕ) (hh : 1 ≤ h) :
    let n := 2 * h * t
    let cs := balancedBlockCNF h t
    (∀ C ∈ cs, C.width = h + 1 ∧ C.width ≤ 2 * h) ∧
    cs.length ≤ t * 2 ^ (2 * h + 1) ∧
    (∃ comps : List (Finset (Fin n → Bool)),
      (∀ C ∈ comps, IsBoundaryClosedComp (cnfEval cs) C) ∧
      comps.Pairwise Disjoint ∧
      comps.length = (Nat.choose (2 * h) h) ^ t ∧
      2 ^ (h * t) ≤ comps.length ∧
      ((4 : ℝ) ^ h / (2 * h + 1)) ^ t ≤ (comps.length : ℝ)) := by
  classical
  intro n cs
  let subsets := ((Finset.univ : Finset (Fin (2 * h))).powersetCard (h + 1)).toList
  have hwidth : ∀ C ∈ cs, C.width = h + 1 ∧ C.width ≤ 2 * h := by
    intro C hC
    simp only [cs, balancedBlockCNF, List.mem_flatMap, List.mem_append, List.mem_map,
      Finset.mem_toList, Finset.mem_powersetCard] at hC
    rcases hC with ⟨b, _, ⟨S, ⟨_, hSc⟩, rfl⟩ | ⟨T, ⟨_, hTc⟩, rfl⟩⟩
    · exact ⟨by simp [blockNegClause, LitClause.width, Finset.card_map, hSc],
        by simp [blockNegClause, LitClause.width, Finset.card_map, hSc]; omega⟩
    · exact ⟨by simp [blockPosClause, LitClause.width, Finset.card_map, hTc],
        by simp [blockPosClause, LitClause.width, Finset.card_map, hTc]; omega⟩
  have hlen : cs.length ≤ t * 2 ^ (2 * h + 1) := by
    have hsub_len : subsets.length ≤ 2 ^ (2 * h) := by
      have hc : subsets.length = ((Finset.univ : Finset (Fin (2 * h))).powersetCard (h + 1)).card := by
        simp [subsets]
      rw [hc, Finset.card_powersetCard, Finset.card_fin]
      exact choose_le_two_pow
    have hflat : cs.length ≤ t * (2 * subsets.length) := by
      have hsum_len : cs.length = ((List.finRange t).map (fun b =>
          ((subsets.map (blockNegClause h t b)) ++ (subsets.map (blockPosClause h t b))).length)).sum := by
        dsimp only [cs, balancedBlockCNF]
        rw [List.length_flatMap]
      rw [hsum_len]
      have hrow_le : ∀ b : Fin t,
          (subsets.map (blockNegClause h t b) ++ subsets.map (blockPosClause h t b)).length ≤
            2 * subsets.length := fun b => by simp [List.length_append, List.length_map]; omega
      calc ((List.finRange t).map _).sum
          ≤ ((List.finRange t).map (fun _ => 2 * subsets.length)).sum := by
            clear hwidth hsub_len
            induction (List.finRange t) with
            | nil => simp
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (hrow_le a) ih
          _ = t * (2 * subsets.length) := by simp [List.map_const', List.length_finRange, List.sum_replicate]
    calc cs.length ≤ t * (2 * subsets.length) := hflat
    _ ≤ t * (2 * 2 ^ (2 * h)) := by gcongr
    _ = t * 2 ^ (2 * h + 1) := by ring
  let slice : Fin t → (Fin n → Bool) → (Fin (2 * h) → Bool) := fun b x j => x (blockEquiv h t (b, j))
  have hcnf_iff : ∀ x : Fin n → Bool,
      cnfEval cs x = true ↔ ∀ b : Fin t, hammingWeight (slice b x) = h := by
    intro x; unfold cnfEval; rw [List.all_eq_true]
    constructor
    · intro hall b
      let trueIdx := (Finset.univ : Finset (Fin (2 * h))).filter (fun j => slice b x j = true)
      let falseIdx := (Finset.univ : Finset (Fin (2 * h))).filter (fun j => slice b x j = false)
      have hwt_true : hammingWeight (slice b x) = trueIdx.card := by
        unfold hammingWeight trueIdx; rw [Finset.card_filter]
        exact Finset.sum_congr rfl (fun j _ => by cases slice b x j <;> simp)
      have hpart : trueIdx.card + falseIdx.card = 2 * h := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        calc ∑ j : Fin (2 * h), ((if slice b x j = true then 1 else 0) +
              (if slice b x j = false then 1 else 0)) = ∑ _j : Fin (2 * h), 1 :=
            Finset.sum_congr rfl (fun j _ => by cases slice b x j <;> simp)
          _ = 2 * h := by simp [Finset.sum_const]
      have hnot_gt : ¬ (h + 1 ≤ trueIdx.card) := by
        intro hge
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
        have hCmem : blockNegClause h t b S ∈ cs := by
          simp only [cs, balancedBlockCNF, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_append, List.mem_map]
          exact ⟨b, Or.inl ⟨S, by
            rw [Finset.mem_toList, Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, hScard⟩, rfl⟩⟩
        rcases of_decide_eq_true (hall _ hCmem) with ⟨_, hi, _⟩ | ⟨i, hi, hxf⟩
        · simp [blockNegClause] at hi
        · simp only [blockNegClause, Finset.mem_map, blockEmb] at hi
          rcases hi with ⟨j, hj, rfl⟩
          have : slice b x j = true := (Finset.mem_filter.mp (hSsub hj)).2
          change slice b x j = false at hxf; rw [this] at hxf; exact Bool.noConfusion hxf
      have hnot_lt : ¬ (h + 1 ≤ falseIdx.card) := by
        intro hge
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
        have hCmem : blockPosClause h t b T ∈ cs := by
          simp only [cs, balancedBlockCNF, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_append, List.mem_map]
          exact ⟨b, Or.inr ⟨T, by
            rw [Finset.mem_toList, Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, hTcard⟩, rfl⟩⟩
        rcases of_decide_eq_true (hall _ hCmem) with ⟨i, hi, hxt⟩ | ⟨_, hi, _⟩
        · simp only [blockPosClause, Finset.mem_map, blockEmb] at hi
          rcases hi with ⟨j, hj, rfl⟩
          have : slice b x j = false := (Finset.mem_filter.mp (hTsub hj)).2
          change slice b x j = true at hxt; rw [this] at hxt; exact Bool.noConfusion hxt
        · simp [blockPosClause] at hi
      omega
    · intro hwt C hCmem
      simp only [cs, balancedBlockCNF, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
        List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hCmem
      rcases hCmem with ⟨b, ⟨S, ⟨_, hSc⟩, rfl⟩ | ⟨T, ⟨_, hTc⟩, rfl⟩⟩
      · unfold LitClause.evalDisj; apply decide_eq_true; right
        by_contra hnone; push Not at hnone
        have hall_true : ∀ j ∈ S, slice b x j = true := fun j hj => by
          have hmem : blockEmb h t b j ∈ (blockNegClause h t b S).neg := Finset.mem_map_of_mem _ hj
          have hn := hnone (blockEmb h t b j) hmem
          cases hxj : slice b x j
          · change x (blockEmb h t b j) = false at hxj
            exact absurd hxj hn
          · rfl
        have hle : S.card ≤ hammingWeight (slice b x) := calc
          S.card = ∑ _j ∈ S, 1 := by simp
          _ = ∑ j ∈ S, boolToNat (slice b x j) := Finset.sum_congr rfl (fun j hj => by simp [hall_true j hj])
          _ ≤ ∑ j : Fin (2 * h), boolToNat (slice b x j) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have := hwt b; omega
      · unfold LitClause.evalDisj; apply decide_eq_true; left
        by_contra hnone; push Not at hnone
        have hall_false : ∀ j ∈ T, slice b x j = false := fun j hj => by
          have hmem : blockEmb h t b j ∈ (blockPosClause h t b T).pos := Finset.mem_map_of_mem _ hj
          have hn := hnone (blockEmb h t b j) hmem
          cases hxj : slice b x j
          · rfl
          · change x (blockEmb h t b j) = true at hxj
            exact absurd hxj hn
        have hsub : 2 * h - hammingWeight (slice b x) = ∑ j : Fin (2 * h), boolToNat (!(slice b x j)) := by
          unfold hammingWeight
          have hadd : (∑ j : Fin (2 * h), boolToNat (slice b x j)) +
              ∑ j : Fin (2 * h), boolToNat (!(slice b x j)) = 2 * h := by
            rw [← Finset.sum_add_distrib]
            calc ∑ j : Fin (2 * h), (boolToNat (slice b x j) + boolToNat (!(slice b x j)))
                = ∑ _j : Fin (2 * h), 1 := Finset.sum_congr rfl (fun j _ => by cases slice b x j <;> simp)
              _ = 2 * h := by simp [Finset.sum_const]
          omega
        have hle : T.card ≤ 2 * h - hammingWeight (slice b x) := by
          rw [hsub]
          calc T.card = ∑ _j ∈ T, 1 := by simp
          _ = ∑ j ∈ T, boolToNat (!(slice b x j)) := Finset.sum_congr rfl (fun j hj => by simp [hall_false j hj])
          _ ≤ ∑ j : Fin (2 * h), boolToNat (!(slice b x j)) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have := hwt b; omega
  have hiso_comp : ∀ x : Fin n → Bool, cnfEval cs x = true →
      IsBoundaryClosedComp (cnfEval cs) ({x} : Finset (Fin n → Bool)) := fun x hxt =>
    ⟨Finset.singleton_nonempty x, fun z hz => by simp_all, fun z hz y hdist hy => by
      rw [Finset.mem_singleton] at hz ⊢; subst hz; by_contra hyne
      have hwt_fn : ∀ u : Fin n → Bool, cnfEval cs u = true → hammingWeight u = h * t := fun u hu => by
        unfold hammingWeight; rw [← Equiv.sum_comp (blockEquiv h t), Fintype.sum_prod_type]
        have hslice : ∀ b : Fin t, ∑ j : Fin (2 * h), boolToNat (u (blockEquiv h t (b, j))) = h :=
          fun b => (hcnf_iff u).mp hu b
        simp only [hslice, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm t h]
      have h2 := two_le_hammingDist_of_eq_weight_ne ((hwt_fn z hxt).trans (hwt_fn y hy).symm) (Ne.symm hyne)
      omega⟩
  let satSet : Finset (Fin n → Bool) := Finset.univ.filter (fun x => cnfEval cs x = true)
  let comps := satSet.toList.map (fun x => ({x} : Finset (Fin n → Bool)))
  have hsat_card : satSet.card = (Nat.choose (2 * h) h) ^ t := by
    let balBlock := (Finset.univ : Finset (Fin (2 * h))).powersetCard h
    let vecOfBlock : Finset (Fin (2 * h)) → (Fin (2 * h) → Bool) := fun S j => decide (j ∈ S)
    have hbal_card : ((Finset.univ : Finset (Fin (2 * h) → Bool)).filter
        (fun u => hammingWeight u = h)).card = Nat.choose (2 * h) h := by
      have h_eq : ((Finset.univ : Finset (Fin (2 * h) → Bool)).filter
          (fun u => hammingWeight u = h)) = balBlock.image vecOfBlock := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, balBlock, Finset.mem_powersetCard]
        constructor
        · intro hu
          let S := (Finset.univ : Finset (Fin (2 * h))).filter (fun j => u j = true)
          refine ⟨S, ⟨Finset.subset_univ _, ?_⟩, funext (fun j => by simp [vecOfBlock, S])⟩
          have hcard_eq : S.card = hammingWeight u := by
            unfold S hammingWeight; rw [Finset.card_filter]
            exact Finset.sum_congr rfl (fun j _ => by cases u j <;> simp)
          rw [hcard_eq, hu]
        · rintro ⟨S, ⟨_, hSc⟩, rfl⟩
          unfold hammingWeight vecOfBlock
          have hf : (∑ j : Fin (2 * h), boolToNat (decide (j ∈ S))) = S.card := by
            rw [show (∑ j : Fin (2 * h), boolToNat (decide (j ∈ S))) =
                ∑ j : Fin (2 * h), if j ∈ S then 1 else 0 from
              Finset.sum_congr rfl (fun j _ => by by_cases hj : j ∈ S <;> simp [hj]),
              Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hf, hSc]
      rw [h_eq, Finset.card_image_of_injective _ (fun _ _ h =>
          Finset.ext (fun j => by simpa [vecOfBlock] using congrFun h j))]
      simp [balBlock, Finset.card_powersetCard]
    let prodEquiv : (Fin n → Bool) ≃ (Fin t → (Fin (2 * h) → Bool)) :=
      { toFun := fun x b => slice b x
        invFun := fun g idx => g ((blockEquiv h t).symm idx).1 ((blockEquiv h t).symm idx).2
        left_inv := fun x => funext (fun idx => by
          dsimp only [slice]; rw [Prod.mk.eta, Equiv.apply_symm_apply])
        right_inv := fun g => funext (fun b => funext (fun j => by
          dsimp only [slice]; rw [Equiv.symm_apply_apply])) }
    have hsat_img : satSet = (Fintype.piFinset (fun _ : Fin t =>
        ((Finset.univ : Finset (Fin (2 * h) → Bool)).filter (fun u => hammingWeight u = h)))).map
        prodEquiv.symm.toEmbedding := by
      ext x
      simp only [satSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Fintype.mem_piFinset]
      refine ⟨fun hx => ⟨prodEquiv x, fun b => (hcnf_iff x).mp hx b, prodEquiv.symm_apply_apply x⟩,
        fun ⟨g, hg, heq⟩ => ?_⟩
      rw [← heq, hcnf_iff]; intro b
      have hgb : slice b (prodEquiv.symm g) = g b := congrFun (prodEquiv.apply_symm_apply g) b
      rw [hgb]; exact hg b
    rw [hsat_img, Finset.card_map, Fintype.card_piFinset, hbal_card]; simp [Finset.prod_const]
  refine ⟨hwidth, hlen, comps, ?_, ?_, by simp [comps, hsat_card], ?_, ?_⟩
  · intro C hC
    simp only [comps, List.mem_map, Finset.mem_toList, satSet, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨x, hx, rfl⟩; exact hiso_comp x hx
  · rw [List.pairwise_map]
    exact satSet.nodup_toList.imp (fun {a b} hab => Finset.disjoint_singleton.mpr hab)
  · simp only [comps, List.length_map, Finset.length_toList, hsat_card]
    rw [pow_mul]; exact Nat.pow_le_pow_left (choose_central_ge_pow2 h) t
  · simp only [comps, List.length_map, Finset.length_toList, hsat_card]
    push_cast; exact pow_le_pow_left₀ (by positivity) (choose_central_ge_four_pow_div h) t

/-- `Theorem 11` (`HNN ⊊ NN`): for any `h ≥ 1`, `balancedBlockCNF h t` is a `(2*h)`-CNF over
`n = 2*h*t` variables with `O(t)` clauses (`NNRatRep (n + 1)` size `≤ t * 2^{2h+1} + 1` and
constant half-integer coordinates), yet every `HNNRep n` computing it needs `≥ C(2h, h)^t ≥ 2^{n/2}` anchors. -/
theorem thm11_kcnf_separates_hnn_from_nn (h t : ℕ) (hh : 1 ≤ h) :
    let n := 2 * h * t
    let cs := balancedBlockCNF h t
    (∀ C ∈ cs, C.width ≤ 2 * h) ∧
    (∃ (rNN : NNRatRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
      rNN.size ≤ t * 2 ^ (2 * h + 1) + 1 ∧
      (∀ p ∈ rNN.pos ++ rNN.neg, ∀ i : Fin (n + 1),
        p i = -1 / 2 ∨ p i = 0 ∨ p i = 1 / 2 ∨ p i = 1 ∨ p i = 3 / 2) ∧
      rNN.Computes g ∧
      (∀ x : Fin n → Bool, cnfEval cs x = g (evalSubst (appendFalseSubst n) x))) ∧
    (∀ rHNN : HNNRep n, rHNN.Computes (cnfEval cs) →
      2 ^ (h * t) ≤ rHNN.size ∧ ((4 : ℝ) ^ h / (2 * h + 1)) ^ t ≤ (rHNN.size : ℝ)) := by
  intro n cs
  obtain ⟨hwidth, hlen, comps, hcomps, hdisj, hcompLen, hpow2, hpow4⟩ :=
    lemma7_kcnf_many_components h t hh
  refine ⟨fun C hC => (hwidth C hC).2, ?_, fun rHNN hrHNN => ?_⟩
  · obtain ⟨r, g, hsz, hbits, hg, hsub⟩ := (thm9_cnf_corollaries cs).2
    dsimp only [cs] at hsz
    exact ⟨r, g, by omega, hbits, hg, hsub⟩
  · have hge := (lemma3_hnn_anchors_ge_components (cnfEval cs) rHNN hrHNN comps hcomps hdisj).2
    rw [hcompLen] at hpow2 hpow4 hge
    exact ⟨le_trans hpow2 hge, le_trans hpow4 (by exact_mod_cast hge)⟩

/-- Majority function `MAJ_n(x) = 1[hammingWeight x ≥ n / 2]` (`DPR24 Def 6`, for even `n = 2*m`). -/
def majBool (n : ℕ) (x : Fin n → Bool) : Bool := decide (n ≤ 2 * hammingWeight x)

/-- For `n = 2 * m`, `majBool (2 * m) x = true ↔ m ≤ hammingWeight x`. -/
lemma majBool_even_iff {m : ℕ} (x : Fin (2 * m) → Bool) :
    majBool (2 * m) x = true ↔ m ≤ hammingWeight x := by
  unfold majBool; simp only [decide_eq_true_eq]; omega

private def boolLe {n : ℕ} (x p : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → p i = true

private lemma hammingDist_of_boolLe {n : ℕ} {x p : Fin n → Bool} (hle : boolLe x p) :
    hammingDist x p + hammingWeight x = hammingWeight p := by
  unfold hammingDist hammingWeight; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by
    cases hx : x i
    · cases p i <;> simp
    · simp [hle i hx])

private lemma hammingWeight_flipBit {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (if x i then hammingWeight (flipBit i x) + 1 = hammingWeight x
     else hammingWeight (flipBit i x) = hammingWeight x + 1) := by
  unfold hammingWeight flipBit
  have h1 : ∑ j : Fin n, boolToNat (if j = i then !x j else x j) =
      boolToNat (!x i) + ∑ j ∈ Finset.univ.erase i, boolToNat (x j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp only [↓reduceIte]; congr 1
    exact Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
  have h2 : ∑ j : Fin n, boolToNat (x j) = boolToNat (x i) + ∑ j ∈ Finset.univ.erase i, boolToNat (x j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  cases hx : x i <;> simp [hx] at h1 h2 ⊢ <;> omega

private lemma exists_false_coord_of_ne_allTrue {n : ℕ} {p : Fin n → Bool}
    (hne : p ≠ allTrueVec n) : ∃ i : Fin n, p i = false := by
  by_contra hall; push Not at hall
  exact hne (funext fun i => by cases hi : p i <;> simp_all [allTrueVec])

private def vecOfFinset {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ S)

private lemma hammingWeight_vecOfFinset {n : ℕ} (S : Finset (Fin n)) :
    hammingWeight (vecOfFinset S) = S.card := by
  unfold hammingWeight vecOfFinset
  rw [show (∑ i : Fin n, boolToNat (decide (i ∈ S))) = ∑ i : Fin n, if i ∈ S then 1 else 0 from
    Finset.sum_congr rfl (fun i _ => by by_cases hi : i ∈ S <;> simp [hi]),
    Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `Theorem 12`: for every positive even integer `n = 2 * m` (`m ≥ 1`), any `HNNRep (2 * m)`
computing `MAJ_{2m}` requires at least `m + 2 = n / 2 + 2` anchors. -/
theorem thm12_even_maj_hnn_lb {m : ℕ} (hm : 1 ≤ m) (r : HNNRep (2 * m))
    (hr : r.Computes (majBool (2 * m))) :
    m + 2 ≤ r.size := by
  classical
  have hneg_ne : r.neg ≠ [] := by
    have h0 := hr (allFalseVec (2 * m))
    have hmaj0 : majBool (2 * m) (allFalseVec (2 * m)) = false := by
      unfold majBool; rw [hammingWeight_allFalseVec]; simp only [Nat.mul_zero, decide_eq_false_iff_not]; omega
    simp only [hmaj0, Bool.false_eq_true, ↓reduceIte] at h0
    rcases h0 with ⟨q, hq, _⟩; exact List.ne_nil_of_mem hq
  have hwitness : ∀ x : Fin (2 * m) → Bool, hammingWeight x = m →
      ∃ p ∈ r.pos, p ≠ allTrueVec (2 * m) ∧ boolLe x p := by
    intro x hwx
    have hx := hr x
    have hmajx : majBool (2 * m) x = true := (majBool_even_iff x).mpr hwx.ge
    simp only [hmajx, ↓reduceIte] at hx
    rcases hx with ⟨p, hp_pos, hp_wins⟩
    have hxp : boolLe x p := by
      intro i hxi; by_contra hpi_ne
      have hpi : p i = false := by cases hp : p i <;> simp_all
      have hwy : hammingWeight (flipBit i x) = m - 1 := by
        have hfl := hammingWeight_flipBit i x; simp only [hxi, ↓reduceIte] at hfl; omega
      have hmajy : majBool (2 * m) (flipBit i x) = false := by
        unfold majBool; simp only [decide_eq_false_iff_not]; omega
      have hy := hr (flipBit i x); simp only [hmajy, Bool.false_eq_true, ↓reduceIte] at hy
      rcases hy with ⟨q, hq_neg, hq_wins⟩
      have hdp : hammingDist x p = 1 + hammingDist (flipBit i x) p :=
        hammingDist_flipBit_towards (x := x) (p := p) (j := i) (by simp [hxi, hpi])
      have hdq : hammingDist x q ≤ hammingDist (flipBit i x) q + 1 := by
        have := hammingDist_triangle x (flipBit i x) q
        rw [hammingDist_flipBit_self i x] at this; omega
      have hlt_yq := hq_wins p hp_pos; have hlt_xp := hp_wins q hq_neg; omega
    have hex_true : ∃ i : Fin (2 * m), x i = true := by
      by_contra hall; push Not at hall
      have hxf : ∀ i : Fin (2 * m), x i = false := fun i => by cases hx : x i; rfl; exact absurd hx (hall i)
      have hw0 : hammingWeight x = 0 := by simp [hammingWeight, hxf]
      omega
    rcases hex_true with ⟨i₀, hi₀⟩
    have hwy : hammingWeight (flipBit i₀ x) = m - 1 := by
      have hfl := hammingWeight_flipBit i₀ x; simp only [hi₀, ↓reduceIte] at hfl; omega
    have hmajy : majBool (2 * m) (flipBit i₀ x) = false := by
      unfold majBool; simp only [decide_eq_false_iff_not]; omega
    have hy := hr (flipBit i₀ x); simp only [hmajy, Bool.false_eq_true, ↓reduceIte] at hy
    rcases hy with ⟨q, hq_neg, hq_wins⟩
    have hqy : boolLe q (flipBit i₀ x) := by
      intro j hqj; by_contra hyj_ne
      have hyj : flipBit i₀ x j = false := by cases hy' : flipBit i₀ x j <;> simp_all
      have hwz : hammingWeight (flipBit j (flipBit i₀ x)) = m := by
        have hfl := hammingWeight_flipBit j (flipBit i₀ x)
        simp only [hyj, Bool.false_eq_true, ↓reduceIte] at hfl; omega
      have hmajz : majBool (2 * m) (flipBit j (flipBit i₀ x)) = true := (majBool_even_iff _).mpr hwz.ge
      have hz := hr (flipBit j (flipBit i₀ x)); simp only [hmajz, ↓reduceIte] at hz
      rcases hz with ⟨p', hp'_pos, hp'_wins⟩
      have hdq_yz : hammingDist (flipBit i₀ x) q = 1 + hammingDist (flipBit j (flipBit i₀ x)) q :=
        hammingDist_flipBit_towards (x := flipBit i₀ x) (p := q) (j := j) (by simp [hyj, hqj])
      have hdp_yz : hammingDist (flipBit i₀ x) p' ≤ hammingDist (flipBit j (flipBit i₀ x)) p' + 1 := by
        have := hammingDist_triangle (flipBit i₀ x) (flipBit j (flipBit i₀ x)) p'
        rw [hammingDist_flipBit_self j (flipBit i₀ x)] at this; omega
      have hlt_zp := hp'_wins q hq_neg; have hlt_yq := hq_wins p' hp'_pos; omega
    have hdyq_eq : hammingDist (flipBit i₀ x) q + hammingWeight q = hammingWeight (flipBit i₀ x) := by
      rw [hammingDist_symm]; exact hammingDist_of_boolLe hqy
    have hdxq_le : hammingDist x q ≤ m := by
      have := hammingDist_triangle x (flipBit i₀ x) q
      rw [hammingDist_flipBit_self i₀ x] at this; omega
    have hdxp_eq : hammingDist x p + hammingWeight x = hammingWeight p := hammingDist_of_boolLe hxp
    have hlt_xp := hp_wins q hq_neg
    have hwp_lt : hammingWeight p < 2 * m := by omega
    exact ⟨p, hp_pos, fun heq => by subst heq; rw [hammingWeight_allTrueVec] at hwp_lt; omega, hxp⟩
  by_contra hlt
  have hneg_pos : 1 ≤ r.neg.length := List.length_pos_of_ne_nil hneg_ne
  have hpos_le : r.pos.length ≤ m := by unfold HNNRep.size at hlt; omega
  let posStrict := r.pos.toFinset.filter (fun p => p ≠ allTrueVec (2 * m))
  let S : Finset (Fin (2 * m)) := posStrict.image (fun p =>
    if h : p = allTrueVec (2 * m) then ⟨0, by omega⟩
    else Classical.choose (exists_false_coord_of_ne_allTrue h))
  have hS_card : S.card ≤ m :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ((List.toFinset_card_le r.pos).trans hpos_le))
  obtain ⟨T, hST, hT_card⟩ := Finset.exists_superset_card_eq hS_card (by rw [Fintype.card_fin]; omega)
  let x := vecOfFinset T
  obtain ⟨p, hp_pos, hp_ne, hxp⟩ := hwitness x (by rw [hammingWeight_vecOfFinset, hT_card])
  have hp_in : p ∈ posStrict := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp_pos, hp_ne⟩
  let i₀ := Classical.choose (exists_false_coord_of_ne_allTrue hp_ne)
  have hi₀_false : p i₀ = false := Classical.choose_spec (exists_false_coord_of_ne_allTrue hp_ne)
  have hi₀_S : i₀ ∈ S := Finset.mem_image.mpr ⟨p, hp_in, by simp [hp_ne, i₀]⟩
  have hp_i₀ : p i₀ = true := hxp i₀ (by simp [x, vecOfFinset, hST hi₀_S])
  rw [hi₀_false] at hp_i₀
  exact Bool.noConfusion hp_i₀

end PNP.DPR24NearestNeighborCore
