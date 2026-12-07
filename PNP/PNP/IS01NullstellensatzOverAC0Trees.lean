/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0FregeWithCountingAxiomsCore
import PNP.AlgebraicProofSimulations
import PNP.RazborovPCPHPLowerBound
import PNP.BIKPPAllPrimeAlgebraicIncomparability
import PNP.NullstellensatzInductionDegreeLB

/-!
# Impagliazzo–Segerlind (2001) Decision-Tree Compilation to Nullstellensatz & Pyramid Pebbling

This module formalizes the decision-tree-to-Nullstellensatz compilation core of
Impagliazzo & Segerlind (*FOCS 2001*, pp. 200–209, `doi:10.1109/SFCS.2001.959894`) and
Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (*Proc. LMS* 73(1):1–26, 1996), together with a
degree-preserving algebraic bridge and Cook's (1974) / Buss–Pitassi's (1998) Pyramid Pebbling
principle separating static Nullstellensatz (and decision-tree `Count_p` refutations) from
dynamic Polynomial Calculus over every nontrivial commutative ring `R` (in particular over every
prime field `ZMod p`):

1. **Boolean & Labeled Decision Trees (`BTree`, `LTree`) and Exact Forcing Ideals (`Section 1`):**
   - Defines Boolean decision trees `BTree n` and labeled decision trees `LTree n α`, their
     exact multilinear polynomial representations `bTreeToPoly R` and `pathPoly R`, partition of
     unity `lTree_sum_pathPoly_eq_one`, and oracle-free combinatorial forcing lemmas:
     `pathPoly_contradictory_ideal`, `pathPoly_falsified_clause_ideal` (exact degree `π.length`,
     independent of `cnfWidth`), and `pathPoly_mul_bTree_ideal_of_unsat`.
2. **`Count_p` Axiom Compilation over Decision Trees & `IS01TreeRefutation` (`Section 2`):**
   - Defines `CountPAxTreeWitness p cnf h π` and proves `is01_countP_axiom_over_trees_to_ideal`:
     any `UniformCountSpec p` (`p` prime, `¬ (p ∣ S.numV)`) witnessed over height-`≤ h` Boolean
     decision trees along path `π` yields `IdealDegLe (ZMod p) (cnf.map (clausePoly (ZMod p)))
     (5 * h + 2) (pathPoly (ZMod p) π)` — degree `O(h)` completely independent of `S.numV`,
     `S.numE`, and `cnfWidth`.
   - Defines the purely combinatorial tree-refutation calculus `IS01TreeRefutation p cnf h`,
     proves compilation to `AlgNSRefutation (ZMod p)` of degree `≤ 5 * h + 2`
     (`is01TreeRefutation_compiles_to_algNS`), soundness (`is01TreeRefutation_sound`), constant
     height completeness on bounded-degree `Count_p` (`countCNF_is01TreeRefutation_const_height`,
     giving constant height `max 2 p` on `countCycleCNF p N`), and the direct `k`-evaluation bridge
     `AC0CountKEval` (`ac0CountFrege_with_keval_compiles_to_algNS`) from syntactic
     `AC0CountFregeRefutation` proofs admitting a height-`≤ h` `k`-evaluation.
3. **Degree-Preserving Algebraic Bridge (`Section 3`):**
   - Compiles any `AlgNSRefutation R (cnf.map (clausePoly R))` directly into an
     `IdealProofSystem.NSProof R (cnfToPolySystem R cnf)` preserving exact degree
     `(algNS_to_nsProof_direct π).degree ≤ π.deg`, transferring Razborov's arbitrary-field
     `NS` degree lower bound `n / 2 < deg` on non-onto `phpCNFM (n + 1) n` directly to `AlgNS`
     and `IS01TreeRefutation`.
4. **Cook (1974) / Buss–Pitassi (1998) Pyramid Pebbling `pyramidCNF k` (`Section 4`):**
   - Defines the triangular pyramid `3`-CNF `pyramidCNF k` on `pyrNumVars k = k * (k + 1) / 2`
     variables, proves unsatisfiability, width `≤ 3`, and `O(k²)` CNF size.
   - Proves Cook's (1974) reversible pyramid pebbling lower bound `k ≤ q`
     (`cook_reversible_pyramid_pebbling_lb`) via an elementary non-inductive surjection onto
     `Fin k` along left columns and right anti-diagonals around the first blocking transition.
   - Builds `PyramidNSDesign R k d` (`d < k`) yielding the exact unconditional linear lower bound
     `k ≤ π.deg` (`= Ω(√N)`) over EVERY `[CommRing R] [Nontrivial R]` (`pyramid_ns_linear_deg_lb`),
     matched by an explicit degree-`≤ 3`, linear-size `PCProof R` (`pyramid_pc_deg3_linear_size`).

## Attribution

Builds on `cslib-community/cslib-frontier`, `open-goat/pequalnp-proofs`, and the published modules
`PNP.AlgebraicProofCore`, `PNP.AlgebraicProofSimulations`, `PNP.ModularCountingPrinciplesCore`,
`PNP.AC0ModPFregeCountingCore`, `PNP.RazborovPCPHPLowerBound`,
`PNP.BIKPPAllPrimeAlgebraicIncomparability`, `PNP.NullstellensatzInductionDegreeLB`, and
`PNP.AC0FregeWithCountingAxiomsCore`.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IS01NullstellensatzOverAC0Trees

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.ModularCountingPrinciplesCore
open PNP.AC0ModPFregeCountingCore
open PNP.AC0FregeWithCountingAxiomsCore

/-! ## Section 1: Boolean & Labeled Decision Trees (`BTree`, `LTree`) and Forcing Ideals -/

/-- Boolean decision tree over `Fin n` variables. -/
inductive BTree (n : Nat) : Type where
  | leaf (val : Bool) : BTree n
  | branch (v : Fin n) (tTrue tFalse : BTree n) : BTree n

/-- Query height (maximum root-to-leaf depth) of a Boolean decision tree. -/
def BTree.height {n : Nat} : BTree n → Nat
  | .leaf _ => 0
  | .branch _ t1 t0 => max t1.height t0.height + 1

/-- Number of leaves of a Boolean decision tree (`≥ 1`). -/
def BTree.size {n : Nat} : BTree n → Nat
  | .leaf _ => 1
  | .branch _ t1 t0 => t1.size + t0.size

/-- Leaf-level negation of a Boolean decision tree. -/
def BTree.neg {n : Nat} : BTree n → BTree n
  | .leaf b => .leaf (!b)
  | .branch v t1 t0 => .branch v t1.neg t0.neg

/-- Sequential conjunction `t1.and t2`: replaces every `true` leaf of `t1` by `t2`. -/
def BTree.and {n : Nat} : BTree n → BTree n → BTree n
  | .leaf true, t2 => t2
  | .leaf false, _ => .leaf false
  | .branch v a b, t2 => .branch v (a.and t2) (b.and t2)

/-- Semantic evaluation of a Boolean decision tree under assignment `α : Fin n → Bool`. -/
def BTree.eval {n : Nat} (α : Fin n → Bool) : BTree n → Bool
  | .leaf b => b
  | .branch v t1 t0 => if α v then t1.eval α else t0.eval α

/-- Single-variable decision tree of height `1`. -/
def BTree.ofVar {n : Nat} (v : Fin n) : BTree n :=
  .branch v (.leaf true) (.leaf false)

/-- Single-literal decision tree of height `1`. -/
def BTree.ofLit {n : Nat} (l : Lit n) : BTree n :=
  if l.sign then .branch l.var (.leaf true) (.leaf false)
  else .branch l.var (.leaf false) (.leaf true)

/-- Negation preserves `BTree.height`. -/
@[simp] theorem BTree.height_neg {n : Nat} (T : BTree n) : T.neg.height = T.height := by
  induction T with
  | leaf _ => rfl
  | branch v t1 t0 ih1 ih0 => simp [BTree.neg, BTree.height, ih1, ih0]

/-- Conjunction height is bounded by the sum of operand heights. -/
theorem BTree.height_and_le {n : Nat} (T₁ T₂ : BTree n) :
    (T₁.and T₂).height ≤ T₁.height + T₂.height := by
  induction T₁ with
  | leaf b => cases b <;> simp [BTree.and, BTree.height]
  | branch v a b iha ihb =>
      simp only [BTree.and, BTree.height]
      omega

/-- Negation flips semantic evaluation. -/
@[simp] theorem BTree.eval_neg {n : Nat} (α : Fin n → Bool) (T : BTree n) :
    T.neg.eval α = !(T.eval α) := by
  induction T with
  | leaf _ => rfl
  | branch v t1 t0 ih1 ih0 =>
      dsimp only [BTree.neg, BTree.eval]
      cases α v <;> simp [ih1, ih0]

/-- Conjunction computes Boolean `&&`. -/
@[simp] theorem BTree.eval_and {n : Nat} (α : Fin n → Bool) (T₁ T₂ : BTree n) :
    (T₁.and T₂).eval α = (T₁.eval α && T₂.eval α) := by
  induction T₁ with
  | leaf b => cases b <;> simp [BTree.and, BTree.eval]
  | branch v a b iha ihb =>
      dsimp only [BTree.and, BTree.eval]
      cases α v <;> simp [iha, ihb]

/-- Exact multilinear polynomial representation `bTreeToPoly R T` over any commutative ring `R`. -/
noncomputable def bTreeToPoly (R : Type) [CommRing R] {n : Nat} :
    BTree n → MvPolynomial (Fin n) R
  | .leaf true => 1
  | .leaf false => 0
  | .branch v t1 t0 =>
      MvPolynomial.X v * bTreeToPoly R t1 + (1 - MvPolynomial.X v) * bTreeToPoly R t0

private theorem polyDeg_one_sub_X_le_loc {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polyDeg (1 - MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1 := by
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add 1 (-MvPolynomial.X v)) (max_le ?_ ?_)
  · simp [polyDeg]
  · change polyDeg (-MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1
    rw [show polyDeg (-MvPolynomial.X v : MvPolynomial (Fin n) R) =
      polyDeg (MvPolynomial.X v : MvPolynomial (Fin n) R) by
        dsimp only [polyDeg, MvPolynomial.totalDegree]
        have hs : (-MvPolynomial.X v : MvPolynomial (Fin n) R).support =
            (MvPolynomial.X v : MvPolynomial (Fin n) R).support := by
          ext m; simp [MvPolynomial.mem_support_iff]
        rw [hs]]
    exact polyDeg_X_le v

/-- Degree bound: `polyDeg (bTreeToPoly R T) ≤ T.height`. -/
theorem polyDeg_bTreeToPoly_le (R : Type) [CommRing R] {n : Nat} :
    ∀ T : BTree n, polyDeg (bTreeToPoly R T) ≤ T.height
  | .leaf true => by simp [bTreeToPoly, polyDeg, BTree.height]
  | .leaf false => by simp [bTreeToPoly, polyDeg, BTree.height]
  | .branch v t1 t0 => by
      dsimp only [bTreeToPoly, BTree.height]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R)
          (bTreeToPoly R t1)
        have hx := polyDeg_X_le (R := R) v
        have ih := polyDeg_bTreeToPoly_le R t1
        dsimp only [polyDeg] at hm hx ih ⊢; omega
      · have hm := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X v : MvPolynomial (Fin n) R)
          (bTreeToPoly R t0)
        have hx := polyDeg_one_sub_X_le_loc (R := R) v
        have ih := polyDeg_bTreeToPoly_le R t0
        dsimp only [polyDeg] at hm hx ih ⊢; omega

/-- Evaluation of `bTreeToPoly R T` at `boolAssign R α` agrees with `T.eval α`. -/
theorem bTreeToPoly_eval_boolAssign (R : Type) [CommRing R] {n : Nat}
    (α : Fin n → Bool) :
    ∀ T : BTree n, MvPolynomial.eval (boolAssign R α) (bTreeToPoly R T) =
      if T.eval α then 1 else 0
  | .leaf true => by simp [bTreeToPoly, BTree.eval]
  | .leaf false => by simp [bTreeToPoly, BTree.eval]
  | .branch v t1 t0 => by
      dsimp only [bTreeToPoly, BTree.eval]
      rw [map_add, map_mul, map_mul, map_sub, map_one, MvPolynomial.eval_X,
        bTreeToPoly_eval_boolAssign R α t1, bTreeToPoly_eval_boolAssign R α t0]
      by_cases h : α v = true <;> simp [boolAssign, h]

/-- Exact ring identity: `bTreeToPoly R T.neg = 1 - bTreeToPoly R T`. -/
theorem bTreeToPoly_neg (R : Type) [CommRing R] {n : Nat} :
    ∀ T : BTree n, bTreeToPoly R T.neg = 1 - bTreeToPoly R T
  | .leaf true => by simp [BTree.neg, bTreeToPoly]
  | .leaf false => by simp [BTree.neg, bTreeToPoly]
  | .branch v t1 t0 => by
      dsimp only [BTree.neg, bTreeToPoly]
      rw [bTreeToPoly_neg R t1, bTreeToPoly_neg R t0]
      ring

/-- Exact ring identity: `bTreeToPoly R (T₁.and T₂) = bTreeToPoly R T₁ * bTreeToPoly R T₂`. -/
theorem bTreeToPoly_and (R : Type) [CommRing R] {n : Nat} :
    ∀ T₁ T₂ : BTree n, bTreeToPoly R (T₁.and T₂) = bTreeToPoly R T₁ * bTreeToPoly R T₂
  | .leaf true, T₂ => by simp [BTree.and, bTreeToPoly]
  | .leaf false, _ => by simp [BTree.and, bTreeToPoly]
  | .branch v a b, T₂ => by
      dsimp only [BTree.and, bTreeToPoly]
      rw [bTreeToPoly_and R a T₂, bTreeToPoly_and R b T₂]
      ring

/-- Root-to-leaf query path recording variable/value pairs `(v, b)`. -/
abbrev LPath (n : Nat) := List (Fin n × Bool)

/-- Whether truth assignment `α` satisfies every query along path `π`. -/
def pathSat {n : Nat} (π : LPath n) (α : Fin n → Bool) : Bool :=
  π.all fun pr => decide (α pr.1 = pr.2)

/-- Path satisfaction distributes over path append. -/
theorem pathSat_append {n : Nat} (p₁ p₂ : LPath n) (α : Fin n → Bool) :
    pathSat (p₁ ++ p₂) α = (pathSat p₁ α && pathSat p₂ α) := by
  dsimp only [pathSat]; rw [List.all_append]

/-- Polynomial factor for a single path query `(v, b)`: `X v` for `true`, `1 - X v` for `false`. -/
noncomputable def queryPoly (R : Type) [CommRing R] {n : Nat} (pr : Fin n × Bool) :
    MvPolynomial (Fin n) R :=
  if pr.2 then MvPolynomial.X pr.1 else 1 - MvPolynomial.X pr.1

/-- Path indicator polynomial `pathPoly R π`: product of `queryPoly R` along `π`. -/
noncomputable def pathPoly (R : Type) [CommRing R] {n : Nat} (π : LPath n) :
    MvPolynomial (Fin n) R :=
  (π.map (queryPoly R)).prod

/-- `pathPoly R [] = 1`. -/
@[simp] theorem pathPoly_nil (R : Type) [CommRing R] {n : Nat} :
    pathPoly R ([] : LPath n) = 1 := rfl

/-- `pathPoly R (pr :: π) = queryPoly R pr * pathPoly R π`. -/
@[simp] theorem pathPoly_cons (R : Type) [CommRing R] {n : Nat} (pr : Fin n × Bool) (π : LPath n) :
    pathPoly R (pr :: π) = queryPoly R pr * pathPoly R π := rfl

/-- `pathPoly R (p₁ ++ p₂) = pathPoly R p₁ * pathPoly R p₂`. -/
theorem pathPoly_append (R : Type) [CommRing R] {n : Nat} (p₁ p₂ : LPath n) :
    pathPoly R (p₁ ++ p₂) = pathPoly R p₁ * pathPoly R p₂ := by
  dsimp only [pathPoly]; rw [List.map_append, List.prod_append]

/-- Degree bound: `polyDeg (pathPoly R π) ≤ π.length`. -/
theorem polyDeg_pathPoly_le (R : Type) [CommRing R] {n : Nat} :
    ∀ π : LPath n, polyDeg (pathPoly R π) ≤ π.length
  | [] => by simp [pathPoly, polyDeg]
  | pr :: rest => by
      rw [pathPoly_cons, List.length_cons]
      have hm := MvPolynomial.totalDegree_mul (queryPoly R pr) (pathPoly R rest)
      have hq : polyDeg (queryPoly R pr) ≤ 1 := by
        dsimp only [queryPoly]; cases pr.2
        · exact polyDeg_one_sub_X_le_loc pr.1
        · exact polyDeg_X_le pr.1
      have ih := polyDeg_pathPoly_le R rest
      dsimp only [polyDeg] at hm hq ih ⊢; omega

/-- Evaluation of `pathPoly R π` at `boolAssign R α` equals `1` if `pathSat π α`, else `0`. -/
theorem eval_pathPoly (R : Type) [CommRing R] {n : Nat} (α : Fin n → Bool) :
    ∀ π : LPath n, MvPolynomial.eval (boolAssign R α) (pathPoly R π) =
      if pathSat π α then 1 else 0
  | [] => by simp [pathPoly, pathSat]
  | pr :: rest => by
      rw [pathPoly_cons, map_mul, eval_pathPoly R α rest]
      by_cases hb : pr.2 = true <;> by_cases ha : α pr.1 = true <;>
        simp [queryPoly, pathSat, boolAssign, hb, ha]

/-- Generic decision tree over `Fin n` with leaf payloads in `α`. -/
inductive LTree (n : Nat) (α : Type) : Type where
  | leaf (a : α) : LTree n α
  | branch (v : Fin n) (tTrue tFalse : LTree n α) : LTree n α

/-- Query height of a labeled decision tree. -/
def LTree.height {n : Nat} {α : Type} : LTree n α → Nat
  | .leaf _ => 0
  | .branch _ t1 t0 => max t1.height t0.height + 1

/-- Number of leaves of a labeled decision tree. -/
def LTree.size {n : Nat} {α : Type} : LTree n α → Nat
  | .leaf _ => 1
  | .branch _ t1 t0 => t1.size + t0.size

/-- List of all root-to-leaf `(path, payload)` pairs of a labeled decision tree. -/
def LTree.leaves {n : Nat} {α : Type} : LTree n α → List (LPath n × α)
  | .leaf a => [([], a)]
  | .branch v t1 t0 =>
      t1.leaves.map (fun pr => ((v, true) :: pr.1, pr.2)) ++
      t0.leaves.map (fun pr => ((v, false) :: pr.1, pr.2))

/-- Every root-to-leaf path in `T.leaves` has length at most `T.height`. -/
theorem lTree_leaves_len_le {n : Nat} {α : Type} :
    ∀ (T : LTree n α) (pr : LPath n × α), pr ∈ T.leaves → pr.1.length ≤ T.height
  | .leaf _, pr, hpr => by
      rcases List.mem_singleton.mp hpr with rfl; exact Nat.le_refl 0
  | .branch v t1 t0, pr, hpr => by
      dsimp only [LTree.leaves, LTree.height] at hpr ⊢
      rcases List.mem_append.mp hpr with h1 | h0
      · obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp h1
        have := lTree_leaves_len_le t1 p1 hp1
        simp only [List.length_cons]; omega
      · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp h0
        have := lTree_leaves_len_le t0 p0 hp0
        simp only [List.length_cons]; omega

private theorem list_sum_map_mul_left_mv {R : Type} [CommRing R] {n : Nat} {β : Type}
    (c : MvPolynomial (Fin n) R) (f : β → MvPolynomial (Fin n) R) :
    ∀ xs : List β, (xs.map fun x => c * f x).sum = c * (xs.map f).sum
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_mul_left_mv c f xs, mul_add]

/-- **Partition of Unity for Labeled Decision Trees:** the sum of `pathPoly R π` across all leaves
of `T : LTree n α` equals `1` identically in `MvPolynomial (Fin n) R`. -/
theorem lTree_sum_pathPoly_eq_one (R : Type) [CommRing R] {n : Nat} {α : Type} :
    ∀ T : LTree n α, (T.leaves.map fun pr => pathPoly R pr.1).sum = 1
  | .leaf _ => by simp [LTree.leaves]
  | .branch v t1 t0 => by
      dsimp only [LTree.leaves]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have h1 : (t1.leaves.map ((fun pr => pathPoly R pr.1) ∘ fun pr => ((v, true) :: pr.1, pr.2))).sum =
          MvPolynomial.X v * (t1.leaves.map fun pr => pathPoly R pr.1).sum := by
        simpa [Function.comp_def, pathPoly_cons, queryPoly] using
          list_sum_map_mul_left_mv (MvPolynomial.X v : MvPolynomial (Fin n) R)
            (fun pr : LPath n × α => pathPoly R pr.1) t1.leaves
      have h0 : (t0.leaves.map ((fun pr => pathPoly R pr.1) ∘ fun pr => ((v, false) :: pr.1, pr.2))).sum =
          (1 - MvPolynomial.X v) * (t0.leaves.map fun pr => pathPoly R pr.1).sum := by
        simpa [Function.comp_def, pathPoly_cons, queryPoly] using
          list_sum_map_mul_left_mv (1 - MvPolynomial.X v : MvPolynomial (Fin n) R)
            (fun pr : LPath n × α => pathPoly R pr.1) t0.leaves
      rw [h1, h0, lTree_sum_pathPoly_eq_one R t1, lTree_sum_pathPoly_eq_one R t0]
      ring

/-- Every `List.map` sum of `IdealDegLe R sys D` elements stays in `IdealDegLe R sys D`. -/
theorem idealDegLe_list_sum {R : Type} [CommRing R] {n : Nat} {β : Type}
    {sys : List (MvPolynomial (Fin n) R)} {D : Nat} (f : β → MvPolynomial (Fin n) R) :
    ∀ xs : List β, (∀ x ∈ xs, IdealDegLe R sys D (f x)) →
      IdealDegLe R sys D (xs.map f).sum
  | [], _ => by simpa using IdealDegLe.zero R sys D
  | x :: xs, hx => by
      simp only [List.map_cons, List.sum_cons]
      exact IdealDegLe.add (hx x List.mem_cons_self)
        (idealDegLe_list_sum f xs fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-- Every `Finset.sum` of `IdealDegLe R sys D` elements stays in `IdealDegLe R sys D`. -/
theorem idealDegLe_finset_sum {R : Type} [CommRing R] {n : Nat} {ι : Type*}
    {sys : List (MvPolynomial (Fin n) R)} {D : Nat} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) R) (hf : ∀ i ∈ s, IdealDegLe R sys D (f i)) :
    IdealDegLe R sys D (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using IdealDegLe.zero R sys D
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact IdealDegLe.add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem pathPoly_perm_eq {R : Type} [CommRing R] {n : Nat} {p₁ p₂ : LPath n}
    (h : p₁.Perm p₂) : pathPoly R p₁ = pathPoly R p₂ :=
  (h.map (queryPoly R)).prod_eq

private theorem idealDegLe_bool_mul {R : Type} [CommRing R] {n : Nat}
    (sys : List (MvPolynomial (Fin n) R)) (v : Fin n) (Q : MvPolynomial (Fin n) R) :
    IdealDegLe R sys (polyDeg Q + 2) (Q * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) := by
  refine ⟨List.replicate sys.length 0, fun i => if i = v then Q else 0,
    List.length_replicate, ?_, ?_, ?_⟩
  · have hax0 : (∑ j : Fin sys.length,
        (List.replicate sys.length (0 : MvPolynomial (Fin n) R)).getD j.val 0 * sys[j.val]) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hax0, zero_add, Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  · intro j; left; simp [List.getD_eq_getElem?_getD, j.isLt]
  · intro i
    by_cases hi : i = v
    · right; simp [hi]
    · left; simp [hi]

/-- **Contradictory Path Ideal Membership (`pathPoly_contradictory_ideal`):**
if a path `π` queries some variable `v` both `true` and `false`, then `pathPoly R π` belongs to
`IdealDegLe R sys π.length` using only the Boolean axiom `X v ^ 2 - X v`. -/
theorem pathPoly_contradictory_ideal (R : Type) [CommRing R] {n : Nat}
    (sys : List (MvPolynomial (Fin n) R)) {π : LPath n} {v : Fin n}
    (ht : (v, true) ∈ π) (hf : (v, false) ∈ π) :
    IdealDegLe R sys π.length (pathPoly R π) := by
  have hp1 : π.Perm ((v, true) :: π.erase (v, true)) := List.perm_cons_erase ht
  have hf' : (v, false) ∈ π.erase (v, true) := by
    have hne : (v, false) ≠ (v, true) := by simp
    exact (List.mem_erase_of_ne hne).mpr hf
  have hp2 : (π.erase (v, true)).Perm ((v, false) :: (π.erase (v, true)).erase (v, false)) :=
    List.perm_cons_erase hf'
  let rest := (π.erase (v, true)).erase (v, false)
  have hperm : π.Perm ((v, true) :: (v, false) :: rest) := hp1.trans (hp2.cons (v, true))
  have hlen : rest.length + 2 = π.length := by
    have := hperm.length_eq; simp only [List.length_cons] at this; omega
  have hpoly : pathPoly R π = (-pathPoly R rest) * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
    rw [pathPoly_perm_eq hperm, pathPoly_cons, pathPoly_cons]
    dsimp only [queryPoly]; simp only [↓reduceIte, Bool.false_eq_true]; ring
  rw [hpoly]
  refine (idealDegLe_bool_mul sys v (-pathPoly R rest)).mono ?_
  have hneg : polyDeg (-pathPoly R rest) = polyDeg (pathPoly R rest) := by
    dsimp only [polyDeg, MvPolynomial.totalDegree]
    have hs : (-pathPoly R rest).support = (pathPoly R rest).support := by
      ext m; simp [MvPolynomial.mem_support_iff]
    rw [hs]
  have hr := polyDeg_pathPoly_le R rest
  omega

/-- **Oracle-Free Semantic Forcing Ideal Lemma (`pathPoly_mul_bTree_ideal_of_unsat`):**
for ANY commutative ring `R`, ANY polynomial system `sys`, ANY path `π`, and ANY Boolean decision
tree `T : BTree n`, if every Boolean assignment `α` satisfying `π` evaluates `T.eval α = false`,
then `pathPoly R π * bTreeToPoly R T ∈ IdealDegLe R sys (π.length + T.height)`. -/
theorem pathPoly_mul_bTree_ideal_of_unsat (R : Type) [CommRing R] {n : Nat}
    (sys : List (MvPolynomial (Fin n) R)) :
    ∀ (T : BTree n) (π : LPath n),
      (∀ α : Fin n → Bool, pathSat π α = true → T.eval α = false) →
      IdealDegLe R sys (π.length + T.height) (pathPoly R π * bTreeToPoly R T)
  | .leaf false, π, _ => by
      rw [bTreeToPoly, mul_zero]; exact IdealDegLe.zero R sys _
  | .leaf true, π, hunsat => by
      rw [bTreeToPoly, mul_one, BTree.height, Nat.add_zero]
      by_cases hcon : ∃ v : Fin n, (v, true) ∈ π ∧ (v, false) ∈ π
      · obtain ⟨v, ht, hf⟩ := hcon
        exact pathPoly_contradictory_ideal R sys ht hf
      · exfalso
        let α : Fin n → Bool := fun v => decide ((v, true) ∈ π)
        have hsat : pathSat π α = true := by
          dsimp only [pathSat]; rw [List.all_eq_true]
          intro pr hpr
          rcases pr with ⟨v, b⟩
          cases b with
          | true => simp [α, hpr]
          | false =>
              have hnt : (v, true) ∉ π := fun ht => hcon ⟨v, ht, hpr⟩
              simp [α, hnt]
        have hf := hunsat α hsat
        cases hf
  | .branch v t1 t0, π, hunsat => by
      have hsplit : pathPoly R π * bTreeToPoly R (.branch v t1 t0) =
          pathPoly R ((v, true) :: π) * bTreeToPoly R t1 +
          pathPoly R ((v, false) :: π) * bTreeToPoly R t0 := by
        dsimp only [bTreeToPoly, pathPoly_cons, queryPoly]
        simp only [↓reduceIte, Bool.false_eq_true]; ring
      rw [hsplit]
      have h1 : ∀ α, pathSat ((v, true) :: π) α = true → t1.eval α = false := fun α hα => by
        dsimp only [pathSat] at hα; rw [List.all_cons, Bool.and_eq_true] at hα
        have hv : α v = true := of_decide_eq_true hα.1
        have hev := hunsat α hα.2
        simpa [BTree.eval, hv] using hev
      have h0 : ∀ α, pathSat ((v, false) :: π) α = true → t0.eval α = false := fun α hα => by
        dsimp only [pathSat] at hα; rw [List.all_cons, Bool.and_eq_true] at hα
        have hv : α v = false := of_decide_eq_true hα.1
        have hev := hunsat α hα.2
        simpa [BTree.eval, hv] using hev
      have ih1 := pathPoly_mul_bTree_ideal_of_unsat R sys t1 ((v, true) :: π) h1
      have ih0 := pathPoly_mul_bTree_ideal_of_unsat R sys t0 ((v, false) :: π) h0
      refine IdealDegLe.add (ih1.mono ?_) (ih0.mono ?_) <;>
        (simp only [List.length_cons, BTree.height]; omega)

private theorem lit_neg_pair_inj {n : Nat} :
    Function.Injective (fun l : Lit n => (l.var, !l.sign)) := by
  intro l₁ l₂ h
  cases l₁ with
  | mk v1 s1 =>
      cases l₂ with
      | mk v2 s2 =>
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, hs⟩
          cases s1 <;> cases s2 <;> simp at hs <;> rfl

private theorem perm_clause_extract {n : Nat} :
    ∀ (c : Clause n) (π : LPath n), c.Nodup → (∀ l ∈ c, (l.var, !l.sign) ∈ π) →
      ∃ rest : LPath n, π.Perm (c.map (fun l => (l.var, !l.sign)) ++ rest)
  | [], π, _, _ => ⟨π, List.Perm.refl π⟩
  | l :: ls, π, hnd, hcov => by
      rw [List.nodup_cons] at hnd
      obtain ⟨rest₁, hperm₁⟩ := perm_clause_extract ls π hnd.2
        (fun x hx => hcov x (List.mem_cons_of_mem _ hx))
      have hmem : (l.var, !l.sign) ∈ ls.map (fun x => (x.var, !x.sign)) ++ rest₁ :=
        hperm₁.mem_iff.mp (hcov l List.mem_cons_self)
      have hnot_ls : (l.var, !l.sign) ∉ ls.map (fun x => (x.var, !x.sign)) := by
        intro hm
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
        exact hnd.1 ((lit_neg_pair_inj heq) ▸ hx)
      have hmem_r : (l.var, !l.sign) ∈ rest₁ := by
        rcases List.mem_append.mp hmem with h1 | h2
        · exact absurd h1 hnot_ls
        · exact h2
      have hpr : rest₁.Perm ((l.var, !l.sign) :: rest₁.erase (l.var, !l.sign)) :=
        List.perm_cons_erase hmem_r
      refine ⟨rest₁.erase (l.var, !l.sign), ?_⟩
      have h1 : π.Perm (ls.map (fun x => (x.var, !x.sign)) ++
          ((l.var, !l.sign) :: rest₁.erase (l.var, !l.sign))) :=
        hperm₁.trans (List.Perm.append_left _ hpr)
      exact h1.trans List.perm_middle

private theorem pathPoly_map_lit_eq_clausePoly (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    pathPoly R (c.map fun l => (l.var, !l.sign)) = clausePoly R c := by
  dsimp only [pathPoly, clausePoly]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  dsimp only [Function.comp_def, queryPoly, litPoly]
  cases l.sign <;> rfl

/-- **Exact Falsified-Clause Ideal Membership (`pathPoly_falsified_clause_ideal`):**
if a duplicate-free clause `c ∈ cnf` has every literal falsified along path `π`, then
`pathPoly R π ∈ IdealDegLe R (cnf.map (clausePoly R)) π.length` — with degree strictly bounded by
`π.length` and completely independent of `cnfWidth cnf`. -/
theorem pathPoly_falsified_clause_ideal (R : Type) [CommRing R] {n : Nat}
    {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) (hnd : c.Nodup) {π : LPath n}
    (hcov : ∀ l ∈ c, (l.var, !l.sign) ∈ π) :
    IdealDegLe R (cnf.map (clausePoly R)) π.length (pathPoly R π) := by
  obtain ⟨rest, hperm⟩ := perm_clause_extract c π hnd hcov
  have hlen : c.length + rest.length = π.length := by
    have := hperm.length_eq; simp only [List.length_append, List.length_map] at this; omega
  have hpoly : pathPoly R π = pathPoly R rest * clausePoly R c := by
    rw [pathPoly_perm_eq hperm, pathPoly_append, pathPoly_map_lit_eq_clausePoly, mul_comm]
  rw [hpoly]
  have hmem : clausePoly R c ∈ cnf.map (clausePoly R) := List.mem_map.mpr ⟨c, hc, rfl⟩
  refine (IdealDegLe.mul_left (pathPoly R rest) (IdealDegLe.mem_sys hmem)).mono ?_
  have h1 := polyDeg_pathPoly_le R rest
  have h2 := polyDeg_clausePoly_le R c
  omega

/-! ## Section 2: Impagliazzo–Segerlind (2001) `Count_p` Axiom Compilation & `IS01TreeRefutation` -/

/-- Leaf outcome of a vertex-cover witness tree `W v` inside a `Count_p` axiom leaf: either names
an incident hyperedge `e ∈ S.inc v` forced to `true`, or exhibits a falsified CNF clause. -/
inductive CoverOutcome {p n : Nat} (S : UniformCountSpec p) (cnf : CNF n) (v : Fin S.numV) : Type where
  | edge (e : Fin S.numE) (he : e ∈ S.inc v) : CoverOutcome S cnf v
  | falsifiedClause (c : Clause n) (hc : c ∈ cnf) (hnd : c.Nodup) : CoverOutcome S cnf v

/-- Leaf outcome of a pairwise-overlap witness tree inside a `Count_p` axiom leaf: either certifies
that `edgeTree e₁` and `edgeTree e₂` cannot both be `true`, or exhibits a falsified CNF clause. -/
inductive OverlapOutcome {n : Nat} (cnf : CNF n) : Type where
  | disjoint : OverlapOutcome cnf
  | falsifiedClause (c : Clause n) (hc : c ∈ cnf) (hnd : c.Nodup) : OverlapOutcome cnf

/-- **Purely Combinatorial `Count_p` Axiom Witness over Height-`≤ h` Decision Trees:**
along prefix path `π`, equips a `p`-uniform hypergraph `S` (`¬ (p ∣ S.numV)`) with height-`≤ h`
edge decision trees `edgeTree e`, height-`≤ h` cover witness trees `coverTree v`, and height-`≤ h`
pairwise-disjointness witness trees `overlapTree v e₁ e₂`, with zero polynomial oracles. -/
structure CountPAxTreeWitness (p : Nat) {n : Nat} (cnf : CNF n) (h : Nat) (π : LPath n) where
  S : UniformCountSpec p
  hndiv : ¬ (p ∣ S.numV)
  edgeTree : Fin S.numE → BTree n
  edgeTree_height : ∀ e : Fin S.numE, (edgeTree e).height ≤ h
  coverTree : ∀ v : Fin S.numV, LTree n (CoverOutcome S cnf v)
  coverTree_height : ∀ v : Fin S.numV, (coverTree v).height ≤ h
  coverTree_ok : ∀ (v : Fin S.numV) (π_v : LPath n) (out : CoverOutcome S cnf v),
    (π_v, out) ∈ (coverTree v).leaves →
    match out with
    | .edge e _ => ∀ α : Fin n → Bool, pathSat (π ++ π_v) α = true → (edgeTree e).eval α = true
    | .falsifiedClause c _ _ => ∀ l ∈ c, (l.var, !l.sign) ∈ π ++ π_v
  overlapTree : ∀ (v : Fin S.numV) (e₁ e₂ : Fin S.numE),
    e₁ ∈ S.inc v → e₂ ∈ S.inc v → e₁ ≠ e₂ → LTree n (OverlapOutcome cnf)
  overlapTree_height : ∀ (v : Fin S.numV) (e₁ e₂ : Fin S.numE)
    (h1 : e₁ ∈ S.inc v) (h2 : e₂ ∈ S.inc v) (hne : e₁ ≠ e₂),
    (overlapTree v e₁ e₂ h1 h2 hne).height ≤ h
  overlapTree_ok : ∀ (v : Fin S.numV) (e₁ e₂ : Fin S.numE)
    (h1 : e₁ ∈ S.inc v) (h2 : e₂ ∈ S.inc v) (hne : e₁ ≠ e₂)
    (π_o : LPath n) (out : OverlapOutcome cnf),
    (π_o, out) ∈ (overlapTree v e₁ e₂ h1 h2 hne).leaves →
    match out with
    | .disjoint => ∀ α : Fin n → Bool, pathSat (π ++ π_o) α = true →
        ¬ ((edgeTree e₁).eval α = true ∧ (edgeTree e₂).eval α = true)
    | .falsifiedClause c _ _ => ∀ l ∈ c, (l.var, !l.sign) ∈ π ++ π_o

/-- **Impagliazzo–Segerlind (2001) Core `Count_p` Axiom Compilation over Decision Trees
(`is01_countP_axiom_over_trees_to_ideal`):**
any `CountPAxTreeWitness p cnf h π` along a path `π` of length `≤ h` (for prime `p`) certifies
`pathPoly (ZMod p) π ∈ IdealDegLe (ZMod p) (cnf.map (clausePoly (ZMod p))) (5 * h)` — with degree
`≤ 5 * h` completely independent of `S.numV`, `S.numE`, and `cnfWidth cnf`. -/
theorem is01_countP_axiom_over_trees_to_ideal {p n h : Nat} [Fact p.Prime]
    {cnf : CNF n} {π : LPath n} (hπ : π.length ≤ h)
    (W : CountPAxTreeWitness p cnf h π) :
    IdealDegLe (ZMod p) (cnf.map (clausePoly (ZMod p))) (5 * h) (pathPoly (ZMod p) π) := by
  let sys := cnf.map (clausePoly (ZMod p))
  let Q : Fin W.S.numE → MvPolynomial (Fin n) (ZMod p) := fun e => bTreeToPoly (ZMod p) (W.edgeTree e)
  have hQdeg : ∀ e : Fin W.S.numE, polyDeg (Q e) ≤ h := fun e =>
    le_trans (polyDeg_bTreeToPoly_le (ZMod p) (W.edgeTree e)) (W.edgeTree_height e)
  -- Step 1: Pairwise disjointness `pathPoly π * (Q e₁ * Q e₂) ∈ IdealDegLe (4 * h)`
  have hoverlap : ∀ (v : Fin W.S.numV) (e₁ e₂ : Fin W.S.numE),
      e₁ ∈ W.S.inc v → e₂ ∈ W.S.inc v → e₁ ≠ e₂ →
      IdealDegLe (ZMod p) sys (4 * h) (pathPoly (ZMod p) π * (Q e₁ * Q e₂)) := by
    intro v e₁ e₂ h1 h2 hne
    let OT := W.overlapTree v e₁ e₂ h1 h2 hne
    have hsum1 := lTree_sum_pathPoly_eq_one (ZMod p) OT
    have hrew : pathPoly (ZMod p) π * (Q e₁ * Q e₂) =
        (OT.leaves.map fun pr => pathPoly (ZMod p) (π ++ pr.1) * (Q e₁ * Q e₂)).sum := by
      have hmul : (OT.leaves.map fun pr => pathPoly (ZMod p) (π ++ pr.1) * (Q e₁ * Q e₂)).sum =
          (pathPoly (ZMod p) π * (Q e₁ * Q e₂)) *
            (OT.leaves.map fun pr => pathPoly (ZMod p) pr.1).sum := by
        rw [← list_sum_map_mul_left_mv]
        congr 1; refine List.map_congr_left fun pr _ => ?_
        rw [pathPoly_append]; ring
      rw [hmul, hsum1, mul_one]
    rw [hrew]
    refine idealDegLe_list_sum _ OT.leaves fun pr hpr => ?_
    have hlen_o : pr.1.length ≤ h := le_trans (lTree_leaves_len_le OT pr hpr)
      (W.overlapTree_height v e₁ e₂ h1 h2 hne)
    have hok := W.overlapTree_ok v e₁ e₂ h1 h2 hne pr.1 pr.2 hpr
    cases hout : pr.2 with
    | disjoint =>
        rw [hout] at hok
        have hand : Q e₁ * Q e₂ = bTreeToPoly (ZMod p) ((W.edgeTree e₁).and (W.edgeTree e₂)) :=
          (bTreeToPoly_and (ZMod p) (W.edgeTree e₁) (W.edgeTree e₂)).symm
        rw [hand]
        refine (pathPoly_mul_bTree_ideal_of_unsat (ZMod p) sys
          ((W.edgeTree e₁).and (W.edgeTree e₂)) (π ++ pr.1) fun α hα => ?_).mono ?_
        · rw [BTree.eval_and]
          cases h1' : (W.edgeTree e₁).eval α <;> cases h2' : (W.edgeTree e₂).eval α
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨h1', h2'⟩ (hok α hα)
        · have hh := BTree.height_and_le (W.edgeTree e₁) (W.edgeTree e₂)
          have he1 := W.edgeTree_height e₁; have he2 := W.edgeTree_height e₂
          rw [List.length_append]; omega
    | falsifiedClause c hc hnd =>
        rw [hout] at hok
        have hid := pathPoly_falsified_clause_ideal (ZMod p) hc hnd hok
        rw [mul_comm (pathPoly (ZMod p) (π ++ pr.1))]
        refine (IdealDegLe.mul_left (Q e₁ * Q e₂) hid).mono ?_
        have hmd := MvPolynomial.totalDegree_mul (Q e₁) (Q e₂)
        have hd1 := hQdeg e₁; have hd2 := hQdeg e₂
        dsimp only [polyDeg] at hmd hd1 hd2 ⊢
        rw [List.length_append]; omega
  -- Step 2: Per-vertex cover `pathPoly π * (∑ e ∈ (W.S.inc v).toFinset, Q e - 1) ∈ IdealDegLe (5 * h)`
  have hvertex : ∀ v : Fin W.S.numV,
      IdealDegLe (ZMod p) sys (5 * h)
        (pathPoly (ZMod p) π * ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1)) := by
    intro v
    let CT := W.coverTree v
    have hsum1 := lTree_sum_pathPoly_eq_one (ZMod p) CT
    have hrew : pathPoly (ZMod p) π * ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1) =
        (CT.leaves.map fun pr =>
          pathPoly (ZMod p) (π ++ pr.1) * ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1)).sum := by
      have hmul : (CT.leaves.map fun pr =>
          pathPoly (ZMod p) (π ++ pr.1) * ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1)).sum =
          (pathPoly (ZMod p) π * ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1)) *
            (CT.leaves.map fun pr => pathPoly (ZMod p) pr.1).sum := by
        rw [← list_sum_map_mul_left_mv]
        congr 1; refine List.map_congr_left fun pr _ => ?_
        rw [pathPoly_append]; ring
      rw [hmul, hsum1, mul_one]
    rw [hrew]
    refine idealDegLe_list_sum _ CT.leaves fun pr hpr => ?_
    have hlen_v : pr.1.length ≤ h := le_trans (lTree_leaves_len_le CT pr hpr) (W.coverTree_height v)
    have hok := W.coverTree_ok v pr.1 pr.2 hpr
    cases hout : pr.2 with
    | falsifiedClause c hc hnd =>
        rw [hout] at hok
        have hid := pathPoly_falsified_clause_ideal (ZMod p) hc hnd hok
        rw [mul_comm (pathPoly (ZMod p) (π ++ pr.1))]
        refine (IdealDegLe.mul_left ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1) hid).mono ?_
        have hsd : polyDeg ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1) ≤ h := by
          rw [sub_eq_add_neg]
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · exact le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun e _ => hQdeg e)
          · change polyDeg (-1 : MvPolynomial (Fin n) (ZMod p)) ≤ h
            have h1 : polyDeg (-1 : MvPolynomial (Fin n) (ZMod p)) = 0 := by
              rw [show (-1 : MvPolynomial (Fin n) (ZMod p)) = MvPolynomial.C (-1) by simp]
              exact MvPolynomial.totalDegree_C (-1)
            omega
        rw [List.length_append]; omega
    | edge eStar heStar =>
        rw [hout] at hok
        have h1m : IdealDegLe (ZMod p) sys (3 * h) (pathPoly (ZMod p) (π ++ pr.1) * (1 - Q eStar)) := by
          rw [← bTreeToPoly_neg (ZMod p) (W.edgeTree eStar)]
          refine (pathPoly_mul_bTree_ideal_of_unsat (ZMod p) sys
            (W.edgeTree eStar).neg (π ++ pr.1) fun α hα => ?_).mono ?_
          · rw [BTree.eval_neg, hok α hα]; rfl
          · rw [BTree.height_neg, List.length_append]
            have := W.edgeTree_height eStar; omega
        have heStar_fin : eStar ∈ (W.S.inc v).toFinset := List.mem_toFinset.mpr heStar
        have hdecomp : pathPoly (ZMod p) (π ++ pr.1) * ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1) =
            -(pathPoly (ZMod p) (π ++ pr.1) * (1 - Q eStar)) +
            ∑ e ∈ (W.S.inc v).toFinset.erase eStar, pathPoly (ZMod p) (π ++ pr.1) * Q e := by
          rw [← Finset.add_sum_erase _ Q heStar_fin, ← Finset.mul_sum]
          ring
        rw [hdecomp]
        refine IdealDegLe.add (h1m.neg.mono (by omega)) ?_
        refine idealDegLe_finset_sum _ _ fun e he => ?_
        have he_ne : eStar ≠ e := (Finset.mem_erase.mp he).1.symm
        have he_inc : e ∈ W.S.inc v := List.mem_toFinset.mp (Finset.mem_erase.mp he).2
        have hterm : pathPoly (ZMod p) (π ++ pr.1) * Q e =
            Q e * (pathPoly (ZMod p) (π ++ pr.1) * (1 - Q eStar)) +
            pathPoly (ZMod p) pr.1 * (pathPoly (ZMod p) π * (Q eStar * Q e)) := by
          rw [pathPoly_append]; ring
        rw [hterm]
        refine IdealDegLe.add ?_ ?_
        · refine (IdealDegLe.mul_left (Q e) h1m).mono ?_
          have := hQdeg e; omega
        · refine (IdealDegLe.mul_left (pathPoly (ZMod p) pr.1)
            (hoverlap v eStar e heStar he_inc he_ne)).mono ?_
          have := polyDeg_pathPoly_le (ZMod p) pr.1; omega
  -- Step 3: Double-count over `v : Fin W.S.numV` in `ZMod p`
  have hsum_all : IdealDegLe (ZMod p) sys (5 * h)
      (∑ v : Fin W.S.numV, pathPoly (ZMod p) π * ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1)) :=
    idealDegLe_finset_sum Finset.univ _ fun v _ => hvertex v
  have hdc : (∑ v : Fin W.S.numV, pathPoly (ZMod p) π * ((∑ e ∈ (W.S.inc v).toFinset, Q e) - 1)) =
      MvPolynomial.C (-(W.S.numV : ZMod p)) * pathPoly (ZMod p) π := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hsm := W.S.sum_inc_eq_nsmul Q
    rw [hsm, nsmul_eq_mul, ← map_natCast MvPolynomial.C p]
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    rw [hp0, map_zero, zero_mul, zero_sub, nsmul_eq_mul, mul_one,
      ← map_natCast MvPolynomial.C W.S.numV, ← map_neg, mul_comm]
  rw [hdc] at hsum_all
  have hNV : (W.S.numV : ZMod p) ≠ 0 := fun h0 =>
    W.hndiv ((ZMod.natCast_eq_zero_iff W.S.numV p).mp h0)
  let c : ZMod p := -((W.S.numV : ZMod p)⁻¹)
  have hc_mul : MvPolynomial.C c * (MvPolynomial.C (-(W.S.numV : ZMod p)) * pathPoly (ZMod p) π) =
      pathPoly (ZMod p) π := by
    rw [← mul_assoc, ← map_mul]
    have h1 : c * -(W.S.numV : ZMod p) = 1 := by
      dsimp only [c]; rw [neg_mul_neg, inv_mul_cancel₀ hNV]
    rw [h1, map_one, one_mul]
  rw [← hc_mul]
  refine (IdealDegLe.mul_left (MvPolynomial.C c) hsum_all).mono ?_
  have hcdeg : polyDeg (MvPolynomial.C c : MvPolynomial (Fin n) (ZMod p)) = 0 := by simp [polyDeg]
  omega

/-- Leaf justification inside an `IS01TreeRefutation p cnf h`: either a directly falsified
duplicate-free CNF clause or a combinatorial `Count_p` axiom witness over height-`≤ h` trees. -/
inductive IS01Leaf (p : Nat) {n : Nat} (cnf : CNF n) (h : Nat) (π : LPath n) : Type where
  | clauseLeaf (c : Clause n) (hc : c ∈ cnf) (hnd : c.Nodup)
      (hcov : ∀ l ∈ c, (l.var, !l.sign) ∈ π) : IS01Leaf p cnf h π
  | countPAxLeaf (W : CountPAxTreeWitness p cnf h π) : IS01Leaf p cnf h π

/-- **Impagliazzo–Segerlind (2001) Purely Combinatorial `Count_p` Decision-Tree Refutation
(`IS01TreeRefutation p cnf h`):** a height-`≤ h` decision tree whose every leaf either falsifies
a clause of `cnf` or witnesses an impossible `Count_p` instance over height-`≤ h` Boolean trees. -/
structure IS01TreeRefutation (p : Nat) {n : Nat} (cnf : CNF n) (h : Nat) where
  root : LTree n Unit
  root_height : root.height ≤ h
  leafWitness : ∀ π : LPath n, (π, ()) ∈ root.leaves → IS01Leaf p cnf h π

/-- **Exact Compilation of `IS01TreeRefutation` to `AlgNSRefutation (ZMod p)`:**
every `IS01TreeRefutation p cnf h` (for prime `p`) compiles constructively to an explicit
`AlgNSRefutation (ZMod p) (cnf.map (clausePoly (ZMod p)))` of degree `≤ 5 * h`. -/
theorem is01TreeRefutation_compiles_to_algNS {p n h : Nat} [Fact p.Prime] {cnf : CNF n}
    (R : IS01TreeRefutation p cnf h) :
    ∃ ref : AlgNSRefutation (ZMod p) (cnf.map (clausePoly (ZMod p))), ref.deg ≤ 5 * h := by
  let sys := cnf.map (clausePoly (ZMod p))
  have h1 : IdealDegLe (ZMod p) sys (5 * h) 1 := by
    rw [← lTree_sum_pathPoly_eq_one (ZMod p) R.root]
    refine idealDegLe_list_sum _ R.root.leaves fun pr hpr => ?_
    rcases pr with ⟨π, ⟨⟩⟩
    have hπ : π.length ≤ h := le_trans (lTree_leaves_len_le R.root (π, ()) hpr) R.root_height
    cases R.leafWitness π hpr with
    | clauseLeaf c hc hnd hcov =>
        exact (pathPoly_falsified_clause_ideal (ZMod p) hc hnd hcov).mono (by omega)
    | countPAxLeaf W =>
        exact is01_countP_axiom_over_trees_to_ideal hπ W
  exact IdealDegLe.toAlgNS h1

/-- **Soundness of `IS01TreeRefutation`:** any `IS01TreeRefutation p cnf h` (`p` prime) certifies
`cnf.Unsatisfiable`. -/
theorem is01TreeRefutation_sound {p n h : Nat} [Fact p.Prime] {cnf : CNF n}
    (R : IS01TreeRefutation p cnf h) : cnf.Unsatisfiable := by
  obtain ⟨ref, _⟩ := is01TreeRefutation_compiles_to_algNS R
  intro α
  cases ha : cnf.eval α with
  | false => rfl
  | true =>
      exfalso
      have hev := congrArg (MvPolynomial.eval (boolAssign (ZMod p) α)) ref.sum_eq_one
      rw [map_one, map_add, map_sum, map_sum] at hev
      let sys := cnf.map (clausePoly (ZMod p))
      have hs1 : (∑ j : Fin sys.length,
          MvPolynomial.eval (boolAssign (ZMod p) α)
            ((ref.axPolys[j.val]'(by rw [ref.axLen]; exact j.isLt)) * sys[j.val])) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        dsimp only [sys]
        rw [map_mul, List.getElem_map, eval_clausePoly]
        have hc : (cnf[j.val]'(by simpa [sys] using j.isLt)).eval α = true :=
          (CNF.eval_eq_true_iff cnf α).mp ha _ (List.getElem_mem _)
        simp [hc]
      have hs2 : (∑ i : Fin n, MvPolynomial.eval (boolAssign (ZMod p) α)
          (ref.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_mul, eval_boolAxiom, mul_zero]
      rw [hs1, hs2, add_zero] at hev
      exact zero_ne_one hev

/-- Cover-search tree scanning incident edges `es` of vertex `v` in `countCNF S`: branches on each
`e ∈ es`, returning `.edge e` on `true` and `.falsifiedClause` on all-`false`. -/
private def buildCoverTree {p : Nat} (S : UniformCountSpec p) (v : Fin S.numV)
    (covClause : Clause S.numE) (hcov : covClause ∈ countCNF S) (hnd : covClause.Nodup) :
    ∀ (es : List (Fin S.numE)), (∀ e ∈ es, e ∈ S.inc v) →
      LTree S.numE (CoverOutcome S (countCNF S) v)
  | [], _ => .leaf (.falsifiedClause covClause hcov hnd)
  | e :: rest, hsub =>
      .branch e (.leaf (.edge e (hsub e List.mem_cons_self)))
        (buildCoverTree S v covClause hcov hnd rest fun e' he' => hsub e' (List.mem_cons_of_mem _ he'))

private theorem buildCoverTree_height {p : Nat} (S : UniformCountSpec p) (v : Fin S.numV)
    (covClause : Clause S.numE) (hcov : covClause ∈ countCNF S) (hnd : covClause.Nodup) :
    ∀ (es : List (Fin S.numE)) (hsub : ∀ e ∈ es, e ∈ S.inc v),
      (buildCoverTree S v covClause hcov hnd es hsub).height ≤ es.length
  | [], _ => Nat.le_refl 0
  | e :: rest, hsub => by
      dsimp only [buildCoverTree, LTree.height, List.length_cons]
      have ih := buildCoverTree_height S v covClause hcov hnd rest
        (fun e' he' => hsub e' (List.mem_cons_of_mem _ he'))
      omega

private theorem buildCoverTree_leaves {p : Nat} (S : UniformCountSpec p) (v : Fin S.numV)
    (covClause : Clause S.numE) (hcov : covClause ∈ countCNF S) (hnd : covClause.Nodup) :
    ∀ (es : List (Fin S.numE)) (hsub : ∀ e ∈ es, e ∈ S.inc v)
      (π : LPath S.numE) (out : CoverOutcome S (countCNF S) v),
      (π, out) ∈ (buildCoverTree S v covClause hcov hnd es hsub).leaves →
      match out with
      | .edge e _ => (e, true) ∈ π
      | .falsifiedClause c _ _ => c = covClause ∧ ∀ e ∈ es, (e, false) ∈ π
  | [], _, π, out, hmem => by
      rcases List.mem_singleton.mp hmem with h
      cases h
      exact ⟨rfl, fun _ he => by cases he⟩
  | e :: rest, hsub, π, out, hmem => by
      dsimp only [buildCoverTree, LTree.leaves] at hmem
      rcases List.mem_append.mp hmem with h1 | h0
      · obtain ⟨p1, hp1, heq⟩ := List.mem_map.mp h1
        rcases List.mem_singleton.mp hp1 with rfl
        cases heq
        exact List.mem_cons_self
      · obtain ⟨p0, hp0, heq⟩ := List.mem_map.mp h0
        cases heq
        have ih := buildCoverTree_leaves S v covClause hcov hnd rest _ p0.1 p0.2 hp0
        cases h2 : p0.2 with
        | edge e' he' =>
            rw [h2] at ih; exact List.mem_cons_of_mem _ ih
        | falsifiedClause c hc hnd' =>
            rw [h2] at ih
            refine ⟨ih.1, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih.2 x hrest)

/-- **Constant-Height `IS01TreeRefutation` Completeness on Bounded-Degree `Count_p`
(`countCNF_is01TreeRefutation_const_height`):**
for every `p ≥ 2`, `S : UniformCountSpec p` with `¬ (p ∣ S.numV)` and vertex degree `≤ Δ`,
`countCNF S` admits an explicit `IS01TreeRefutation p (countCNF S) (max 2 Δ)` — giving constant
height `max 2 p` (independent of `N`) on `countCycleCNF p N`. -/
noncomputable def countCNF_is01TreeRefutation_const_height {p Δ : Nat} (S : UniformCountSpec p)
    (hndiv : ¬ (p ∣ S.numV)) (hdeg : ∀ v : Fin S.numV, (S.inc v).length ≤ Δ) :
    IS01TreeRefutation p (countCNF S) (max 2 Δ) := by
  let h := max 2 Δ
  have hcov_mem : ∀ v : Fin S.numV, (S.inc v).map (fun e => (⟨e, true⟩ : Lit S.numE)) ∈ countCNF S :=
    fun v => List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_self⟩
  have hcov_nd : ∀ v : Fin S.numV, ((S.inc v).map (fun e => (⟨e, true⟩ : Lit S.numE))).Nodup :=
    fun v => (S.inc_nodup v).map fun e₁ e₂ he => by cases he; rfl
  have hov_mem : ∀ (v : Fin S.numV) (e₁ e₂ : Fin S.numE),
      e₁ ∈ S.inc v → e₂ ∈ S.inc v → e₁ ≠ e₂ →
      ∃ c ∈ countCNF S, c.Nodup ∧ ∀ l ∈ c, l = ⟨e₁, false⟩ ∨ l = ⟨e₂, false⟩ := by
    intro v e₁ e₂ h1 h2 hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
    have hij : i ≠ j := fun heq => hne (by subst heq; rfl)
    have hlt_or : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
    rcases hlt_or with hlt | hgt
    · let c : Clause S.numE := [⟨(S.inc v).get ⟨i, hi⟩, false⟩, ⟨(S.inc v).get ⟨j, hj⟩, false⟩]
      have hcmem : c ∈ countCNF S := by
        dsimp only [countCNF, PNP.ModularFregeRefutations.modPPartitionCNF,
          PNP.ModularFregeRefutations.modPExactlyOneClauses, UniformCountSpec.toModPPartitionSpec]
        refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_of_mem _ ?_⟩
        refine List.mem_flatMap.mpr ⟨⟨i, hi⟩, List.mem_finRange _, List.mem_filterMap.mpr
          ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩⟩
        simp [hlt, c]
      have hcnd : c.Nodup := by
        dsimp only [c]
        rw [List.nodup_cons, List.mem_singleton]
        exact ⟨fun heq => hne (congrArg Lit.var heq), List.nodup_singleton _⟩
      exact ⟨c, hcmem, hcnd, fun l hl => by
        rcases List.mem_cons.mp hl with rfl | hrest
        · exact Or.inl rfl
        · rcases List.mem_singleton.mp hrest with rfl; exact Or.inr rfl⟩
    · let c : Clause S.numE := [⟨(S.inc v).get ⟨j, hj⟩, false⟩, ⟨(S.inc v).get ⟨i, hi⟩, false⟩]
      have hcmem : c ∈ countCNF S := by
        dsimp only [countCNF, PNP.ModularFregeRefutations.modPPartitionCNF,
          PNP.ModularFregeRefutations.modPExactlyOneClauses, UniformCountSpec.toModPPartitionSpec]
        refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_of_mem _ ?_⟩
        refine List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_finRange _, List.mem_filterMap.mpr
          ⟨⟨i, hi⟩, List.mem_finRange _, ?_⟩⟩
        simp [hgt, c]
      have hcnd : c.Nodup := by
        dsimp only [c]
        rw [List.nodup_cons, List.mem_singleton]
        exact ⟨fun heq => hne (congrArg Lit.var heq).symm, List.nodup_singleton _⟩
      exact ⟨c, hcmem, hcnd, fun l hl => by
        rcases List.mem_cons.mp hl with rfl | hrest
        · exact Or.inr rfl
        · rcases List.mem_singleton.mp hrest with rfl; exact Or.inl rfl⟩
  let W : CountPAxTreeWitness p (countCNF S) h [] :=
    { S := S
      hndiv := hndiv
      edgeTree := fun e => BTree.ofVar e
      edgeTree_height := fun _ => by dsimp only [BTree.ofVar, BTree.height, h]; omega
      coverTree := fun v => buildCoverTree S v _ (hcov_mem v) (hcov_nd v) (S.inc v) (fun _ hx => hx)
      coverTree_height := fun v =>
        le_trans (buildCoverTree_height S v _ (hcov_mem v) (hcov_nd v) (S.inc v) _)
          (le_trans (hdeg v) (le_max_right 2 Δ))
      coverTree_ok := fun v π_v out hmem => by
        have hl := buildCoverTree_leaves S v _ (hcov_mem v) (hcov_nd v) (S.inc v) _ π_v out hmem
        cases out with
        | edge e he =>
            intro α hα
            rw [List.nil_append] at hα
            have h1 := List.all_eq_true.mp hα (e, true) hl
            have hev : α e = true := of_decide_eq_true h1
            simp [BTree.ofVar, BTree.eval, hev]
        | falsifiedClause c hc hnd =>
            intro l hl_mem
            rw [hl.1] at hl_mem
            rw [List.nil_append]
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl_mem
            exact hl.2 e he
      overlapTree := fun v e₁ e₂ h1 h2 hne =>
        let hex := hov_mem v e₁ e₂ h1 h2 hne
        .branch e₁
          (.branch e₂ (.leaf (.falsifiedClause hex.choose hex.choose_spec.1 hex.choose_spec.2.1))
            (.leaf .disjoint))
          (.leaf .disjoint)
      overlapTree_height := fun _ _ _ _ _ _ => by dsimp only [LTree.height, h]; omega
      overlapTree_ok := fun v e₁ e₂ h1 h2 hne π_o out hmem => by
        let hex := hov_mem v e₁ e₂ h1 h2 hne
        dsimp only [LTree.leaves] at hmem
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · cases h
          intro l hl
          rw [List.nil_append]
          rcases hex.choose_spec.2.2 l hl with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        · cases h
          intro α hα ⟨h1', h2'⟩
          rw [List.nil_append] at hα
          simp only [pathSat, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq] at hα
          simp [BTree.ofVar, BTree.eval, hα.2] at h2'
        · cases h
          intro α hα ⟨h1', _⟩
          rw [List.nil_append] at hα
          simp only [pathSat, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hα
          simp [BTree.ofVar, BTree.eval, hα] at h1' }
  exact
    { root := .leaf ()
      root_height := Nat.zero_le h
      leafWitness := fun π hπ => by
        rcases List.mem_singleton.mp hπ with h
        cases h
        exact .countPAxLeaf W }

/-- **Explicit `k`-Evaluation Interface for Syntactic `AC⁰_d-Frege + Count_p` Proofs
(`AC0CountKEval`):** attaches height-`≤ h` Boolean decision trees to every formula of a syntactic
`AC0CountFregeRefutation p cnf d` together with a height-`≤ h` proof-search tree whose leaves hit
either a falsified clause of `cnf` or a `.countAx S hndiv σ` step of `π` whose edge trees agree
with the `k`-evaluation `evalFormula (σ e)`. -/
structure AC0CountKEval (p : Nat) {n : Nat} (cnf : CNF n) (d : Nat)
    (π : AC0CountFregeRefutation p cnf d) (h : Nat) where
  evalFormula : AC02Formula n → BTree n
  evalFormula_height : ∀ φ : AC02Formula n, (evalFormula φ).height ≤ h
  root : LTree n Unit
  root_height : root.height ≤ h
  leafMatch : ∀ path : LPath n, (path, ()) ∈ root.leaves →
    (∃ c : Clause n, c ∈ cnf ∧ c.Nodup ∧ ∀ l ∈ c, (l.var, !l.sign) ∈ path) ∨
    (∃ (W : CountPAxTreeWitness p cnf h path) (σ : Fin W.S.numE → AC02Formula n),
      AC0CountFregeStep.countAx W.S W.hndiv σ ∈ π.steps ∧
      ∀ e : Fin W.S.numE, W.edgeTree e = evalFormula (σ e))

/-- **Direct Compilation of Any `k`-Evaluated `AC⁰_d-Frege + Count_p` Proof to `AlgNS (ZMod p)`
(`ac0CountFrege_with_keval_compiles_to_algNS`):**
any syntactic `π : AC0CountFregeRefutation p cnf d` admitting a height-`≤ h` `k`-evaluation `K`
compiles directly into an `IS01TreeRefutation p cnf h` and an `AlgNSRefutation (ZMod p)` of degree
`≤ 5 * h`. -/
theorem ac0CountFrege_with_keval_compiles_to_algNS {p n d h : Nat} [Fact p.Prime] {cnf : CNF n}
    (π : AC0CountFregeRefutation p cnf d) (K : AC0CountKEval p cnf d π h) :
    Nonempty (IS01TreeRefutation p cnf h) ∧
    ∃ ref : AlgNSRefutation (ZMod p) (cnf.map (clausePoly (ZMod p))), ref.deg ≤ 5 * h := by
  let R : IS01TreeRefutation p cnf h :=
    { root := K.root
      root_height := K.root_height
      leafWitness := fun path hpath => by
        have hm := K.leafMatch path hpath
        by_cases hcl : ∃ c : Clause n, c ∈ cnf ∧ c.Nodup ∧ ∀ l ∈ c, (l.var, !l.sign) ∈ path
        · exact .clauseLeaf hcl.choose hcl.choose_spec.1 hcl.choose_spec.2.1 hcl.choose_spec.2.2
        · have hax : ∃ (W : CountPAxTreeWitness p cnf h path) (σ : Fin W.S.numE → AC02Formula n),
              AC0CountFregeStep.countAx W.S W.hndiv σ ∈ π.steps ∧
              ∀ e : Fin W.S.numE, W.edgeTree e = K.evalFormula (σ e) :=
            hm.resolve_left hcl
          exact .countPAxLeaf hax.choose }
  exact ⟨⟨R⟩, is01TreeRefutation_compiles_to_algNS R⟩

/-! ## Section 3: Exact Degree-Preserving Bridge `AlgNSRefutation` → `NSProof` & `PHP` LB -/

private theorem eval₂Hom_C_X_id {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X p = p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add a b iha ihb => simp [iha, ihb]
  | mul_X a i iha => simp [iha]

private theorem sparsePolyToMvPoly_mvToSparsePoly {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (mvToSparsePoly p) = p := by
  have h1 := PNP.PolynomialCalculusPHP.eval₂Hom_sparsePolyToMvPoly
    (R := R) (S := MvPolynomial (Fin n) R) MvPolynomial.C (mvToSparsePoly p) MvPolynomial.X
  have h2 := evalHom_mvToSparsePoly (R := R) (S := MvPolynomial (Fin n) R)
    MvPolynomial.C MvPolynomial.X p
  have h3 := eval₂Hom_C_X_id p
  have h4 := eval₂Hom_C_X_id (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (mvToSparsePoly p))
  rw [h4] at h1
  exact h1.trans (h2.trans h3)

private theorem clauseToCircuit_toMvPoly_eq {R : Type} [CommRing R] {n : Nat} (c : Clause n) :
    (PNP.IdealProofSystem.clauseToCircuit R c).toMvPoly = clausePoly R c :=
  evalHom_clauseToCircuit_mv c

private theorem boolAxiomCircuit_toMvPoly_deg_le {R : Type} [CommRing R] {n : Nat} (i : Fin n) :
    (PNP.IdealProofSystem.boolAxiomCircuit R i).toMvPoly.totalDegree ≤ 2 := by
  have heq : (PNP.IdealProofSystem.boolAxiomCircuit R i).toMvPoly =
      MvPolynomial.X i ^ 2 - MvPolynomial.X i :=
    PNP.PolynomialCalculusPHP.toMvPoly_boolAxiomCircuit i
  rw [heq, sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_pow _ 2) ?_
    have := polyDeg_X_le (R := R) i; dsimp only [polyDeg] at this; omega
  · have hneg : (-MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree =
        (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree := by
      dsimp only [MvPolynomial.totalDegree]
      have hs : (-MvPolynomial.X i : MvPolynomial (Fin n) R).support =
          (MvPolynomial.X i : MvPolynomial (Fin n) R).support := by
        ext m; simp [MvPolynomial.mem_support_iff]
      rw [hs]
    rw [hneg]; exact le_trans (polyDeg_X_le (R := R) i) (by decide)

private theorem list_foldl_max_le_of_all (l : List Nat) (init B : Nat)
    (hi : init ≤ B) (hall : ∀ x ∈ l, x ≤ B) :
    l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons a rest ih =>
      exact ih (max init a) (max_le hi (hall a List.mem_cons_self))
        fun x hx => hall x (List.mem_cons_of_mem _ hx)

private theorem list_foldr_max_le_of_all (l : List Nat) (init B : Nat)
    (hi : init ≤ B) (hall : ∀ x ∈ l, x ≤ B) :
    l.foldr max init ≤ B := by
  induction l with
  | nil => exact hi
  | cons a rest ih =>
      exact max_le (hall a List.mem_cons_self)
        (ih fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- **Direct Degree-Preserving Compiler `AlgNSRefutation` → `IdealProofSystem.NSProof`:**
maps any `π : AlgNSRefutation R (cnf.map (clausePoly R))` directly to an
`IdealProofSystem.NSProof R (cnfToPolySystem R cnf)` without increasing Nullstellensatz degree. -/
noncomputable def algNS_to_nsProof_direct {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) :
    PNP.IdealProofSystem.NSProof R (PNP.IdealProofSystem.cnfToPolySystem R cnf) where
  axPolys := π.axPolys.map mvToSparsePoly
  axLen := by simp [π.axLen, PNP.IdealProofSystem.cnfToPolySystem]
  boolPolys i := mvToSparsePoly (π.boolPolys i)
  sum_eq_one := by
    intro S _ ι x
    have hev := congrArg (MvPolynomial.eval₂Hom ι x) π.sum_eq_one
    rw [map_one, map_add, map_sum, map_sum] at hev
    rw [← hev]
    congr 1
    · rw [Fin.sum_univ_def]
      congr 1
      refine List.ext_getElem (by simp [PNP.IdealProofSystem.cnfToPolySystem]) fun k hk1 hk2 => ?_
      have hkc : k < cnf.length := by simpa [PNP.IdealProofSystem.cnfToPolySystem] using hk1
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, map_mul]
      congr 1
      · exact evalHom_mvToSparsePoly ι x _
      · let sysCirc := PNP.IdealProofSystem.cnfToPolySystem R cnf
        have hsys : sysCirc[k]'(by
            rw [show sysCirc = cnf.map (PNP.IdealProofSystem.clauseToCircuit R) from rfl,
              List.length_map]; exact hkc) =
            PNP.IdealProofSystem.clauseToCircuit R (cnf[k]'hkc) := by
          simp only [sysCirc, PNP.IdealProofSystem.cnfToPolySystem, List.getElem_map]
        change (sysCirc[k]'(by
            rw [show sysCirc = cnf.map (PNP.IdealProofSystem.clauseToCircuit R) from rfl,
              List.length_map]; exact hkc)).evalHom ι x = _
        rw [hsys, PNP.IdealProofSystem.evalHom_clauseToCircuit]
        dsimp only [clausePoly]
        rw [map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun l _ => ?_
        simp only [Function.comp_def, litPoly]
        cases l.sign <;>
          simp only [↓reduceIte, Bool.false_eq_true, map_sub, map_one, MvPolynomial.eval₂Hom_X']
    · rw [Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [map_mul, map_sub, map_pow, evalHom_mvToSparsePoly, MvPolynomial.eval₂Hom_X']

/-- Exact degree preservation: `(algNS_to_nsProof_direct π).degree ≤ π.deg`. -/
theorem algNS_to_nsProof_direct_degree_le {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) :
    (algNS_to_nsProof_direct π).degree ≤ π.deg := by
  dsimp only [PNP.IdealProofSystem.NSProof.degree, algNS_to_nsProof_direct]
  refine max_le ?_ ?_
  · refine list_foldr_max_le_of_all _ 0 π.deg (Nat.zero_le _) fun d hd => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
    have hkc : j.val < cnf.length := by simpa [PNP.IdealProofSystem.cnfToPolySystem] using j.isLt
    let aps := π.axPolys.map mvToSparsePoly
    have hp_eq : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
        (aps[j.val]'(by simp [aps, π.axLen, hkc])) =
        π.axPolys[j.val]'(by rw [π.axLen]; simp [hkc]) := by
      dsimp only [aps]; simp only [List.getElem_map]
      exact sparsePolyToMvPoly_mvToSparsePoly _
    let sysCirc := PNP.IdealProofSystem.cnfToPolySystem R cnf
    let sysPoly := cnf.map (clausePoly R)
    have ha_eq : (sysCirc[j.val]'j.isLt).toMvPoly = sysPoly[j.val]'(by simp [sysPoly, hkc]) := by
      have h1 : sysCirc[j.val]'j.isLt = PNP.IdealProofSystem.clauseToCircuit R (cnf[j.val]'hkc) := by
        simp only [sysCirc, PNP.IdealProofSystem.cnfToPolySystem, List.getElem_map]
      have h2 : sysPoly[j.val]'(by simp [sysPoly, hkc]) = clausePoly R (cnf[j.val]'hkc) := by
        simp only [sysPoly, List.getElem_map]
      rw [h1, h2]
      exact clauseToCircuit_toMvPoly_eq (R := R) _
    split_ifs with h0
    · exact Nat.zero_le _
    · dsimp only [aps, sysCirc] at hp_eq ha_eq
      rw [hp_eq, ha_eq] at h0 ⊢
      let j' : Fin sysPoly.length := ⟨j.val, by simp [sysPoly, hkc]⟩
      have hsup := Finset.le_sup (f := fun k : Fin sysPoly.length =>
        let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
        if p = 0 ∨ sysPoly[k.val] = 0 then 0
        else polyDeg p + polyDeg sysPoly[k.val]) (Finset.mem_univ j')
      have hle : (if (π.axPolys[j.val]'(by rw [π.axLen]; exact j'.isLt)) = 0 ∨ sysPoly[j.val]'j'.isLt = 0
          then 0 else polyDeg (π.axPolys[j.val]'(by rw [π.axLen]; exact j'.isLt)) +
            polyDeg (sysPoly[j.val]'j'.isLt)) ≤ π.deg := le_trans hsup (le_max_left _ _)
      simpa [h0, polyDeg] using hle
  · refine list_foldr_max_le_of_all _ 0 π.deg (Nat.zero_le _) fun d hd => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    rw [sparsePolyToMvPoly_mvToSparsePoly]
    split_ifs with h0
    · exact Nat.zero_le _
    · have hq0 : π.boolPolys i ≠ 0 := fun h => h0 (Or.inl h)
      have hbd := boolAxiomCircuit_toMvPoly_deg_le (R := R) i
      have hsup : polyDeg (π.boolPolys i) + 2 ≤ π.deg := by
        dsimp only [AlgNSRefutation.deg]
        have hle := Finset.le_sup (f := fun k : Fin n =>
          if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2) (Finset.mem_univ i)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hq0)] at hle
        exact le_trans hle (le_max_right _ _)
      dsimp only [polyDeg] at hsup
      omega

/-- **Arbitrary-Field `AlgNS` Degree Lower Bound on Non-Onto `PHP_n^m` (`algNS_php_degree_lb`):**
transfers Razborov's arbitrary-field `NSProof` lower bound to `AlgNSRefutation` over every
`[Field F]` and `1 ≤ n`. -/
theorem algNS_php_degree_lb (F : Type) [Field F] {m n : Nat} (hn : 1 ≤ n)
    (π : AlgNSRefutation F ((PNP.PolynomialCalculusPHP.phpCNFM m n).map (clausePoly F))) :
    n / 2 < π.deg :=
  lt_of_lt_of_le
    (PNP.RazborovPCPHPLowerBound.ns_php_degree_lower_bound F hn (algNS_to_nsProof_direct π))
    (algNS_to_nsProof_direct_degree_le π)

/-- **Linear `Ω(n)` Height Lower Bound for `IS01TreeRefutation p` on Non-Onto `PHP_n^m` (All Primes `p`):**
for EVERY prime `p`, every `m : Nat`, every `n ≥ 1`, and every `IS01TreeRefutation p (phpCNFM m n) h`,
we have `n / 2 < 5 * h`. -/
theorem is01TreeRefutation_php_linear_height_lb (p : Nat) [Fact p.Prime] {m n h : Nat}
    (hn : 1 ≤ n) (R : IS01TreeRefutation p (PNP.PolynomialCalculusPHP.phpCNFM m n) h) :
    n / 2 < 5 * h := by
  obtain ⟨ref, hdeg⟩ := is01TreeRefutation_compiles_to_algNS R
  exact lt_of_lt_of_le (algNS_php_degree_lb (ZMod p) hn ref) hdeg

/-! ## Section 4: Cook (1974) / Buss–Pitassi (1998) Pyramid Pebbling `pyramidCNF k` -/

/-- Triangular start offset `r * (r + 1) / 2` of row `r` in a pyramid of height `k`. -/
def pyrRowStart (r : Nat) : Nat := r * (r + 1) / 2

/-- Number of variables `k * (k + 1) / 2` in the height-`k` pyramid graph `Pyr_k`. -/
def pyrNumVars (k : Nat) : Nat := pyrRowStart k

private theorem pyrRowStart_succ (r : Nat) : pyrRowStart (r + 1) = pyrRowStart r + (r + 1) := by
  dsimp only [pyrRowStart]
  have heq : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem pyrRowStart_mono {a b : Nat} (h : a ≤ b) : pyrRowStart a ≤ pyrRowStart b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => rw [pyrRowStart_succ]; omega

/-- Vertex `(r, c)` of the height-`k` pyramid graph `Pyr_k` (`0 ≤ r < k`, `0 ≤ c ≤ r`). -/
structure PyrNode (k : Nat) where
  r : Nat
  c : Nat
  hr : r < k
  hc : c ≤ r
  deriving DecidableEq

/-- Canonical triangular index `pyrIdx u : Fin (pyrNumVars k)` of pyramid vertex `u`. -/
def pyrIdx {k : Nat} (u : PyrNode k) : Fin (pyrNumVars k) :=
  ⟨pyrRowStart u.r + u.c, by
    have h1 : pyrRowStart u.r + u.c < pyrRowStart (u.r + 1) := by
      rw [pyrRowStart_succ]; have := u.hc; omega
    exact lt_of_lt_of_le h1 (pyrRowStart_mono u.hr)⟩

/-- Helper scanning downward from `m` to recover the row index of `idx`. -/
def pyrFindRow : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, idx => if pyrRowStart (m + 1) ≤ idx then m + 1 else pyrFindRow m idx

private theorem pyrFindRow_spec : ∀ (m idx : Nat), idx < pyrRowStart (m + 1) →
    pyrFindRow m idx ≤ m ∧ pyrRowStart (pyrFindRow m idx) ≤ idx ∧
    idx < pyrRowStart (pyrFindRow m idx + 1)
  | 0, idx, h => by
      dsimp only [pyrFindRow, pyrRowStart] at h ⊢; omega
  | m + 1, idx, h => by
      dsimp only [pyrFindRow]
      split_ifs with hge
      · exact ⟨Nat.le_refl _, hge, h⟩
      · have ih := pyrFindRow_spec m idx (Nat.lt_of_not_ge hge)
        exact ⟨Nat.le_succ_of_le ih.1, ih.2.1, ih.2.2⟩

/-- Inverse bijection recovering the `PyrNode k` corresponding to variable index `v`. -/
def pyrNodeOf {k : Nat} (v : Fin (pyrNumVars k)) : PyrNode k := by
  have hk : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; exact Fin.elim0 v
  have hv : v.val < pyrRowStart ((k - 1) + 1) := by
    rw [show k - 1 + 1 = k by omega]; exact v.isLt
  have hsp := pyrFindRow_spec (k - 1) v.val hv
  let r := pyrFindRow (k - 1) v.val
  have hsp1 : r ≤ k - 1 := hsp.1
  have hsp2 : pyrRowStart r ≤ v.val := hsp.2.1
  have hsp3 : v.val < pyrRowStart (r + 1) := hsp.2.2
  exact
    { r := r
      c := v.val - pyrRowStart r
      hr := by omega
      hc := by have hs := pyrRowStart_succ r; omega }

/-- `pyrIdx` is a left inverse of `pyrNodeOf`. -/
@[simp] theorem pyrIdx_pyrNodeOf {k : Nat} (v : Fin (pyrNumVars k)) :
    pyrIdx (pyrNodeOf v) = v := by
  have hk : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    exact Fin.elim0 (show Fin (pyrNumVars 0) from hk0 ▸ v)
  apply Fin.ext
  have hv : v.val < pyrRowStart ((k - 1) + 1) := by
    rw [show k - 1 + 1 = k by omega]; exact v.isLt
  have hsp := pyrFindRow_spec (k - 1) v.val hv
  dsimp only [pyrIdx, pyrNodeOf]
  have hsp2 : pyrRowStart (pyrFindRow (k - 1) v.val) ≤ v.val := hsp.2.1
  omega

/-- `pyrIdx` is injective. -/
theorem pyrIdx_injective {k : Nat} : Function.Injective (pyrIdx (k := k)) := by
  intro u₁ u₂ heq
  have hv : pyrRowStart u₁.r + u₁.c = pyrRowStart u₂.r + u₂.c := congrArg Fin.val heq
  have hr_eq : u₁.r = u₂.r := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : pyrRowStart u₁.r + u₁.c < pyrRowStart (u₁.r + 1) := by
        rw [pyrRowStart_succ]; have := u₁.hc; omega
      have h2 : pyrRowStart (u₁.r + 1) ≤ pyrRowStart u₂.r := pyrRowStart_mono hlt
      omega
    · have h1 : pyrRowStart u₂.r + u₂.c < pyrRowStart (u₂.r + 1) := by
        rw [pyrRowStart_succ]; have := u₂.hc; omega
      have h2 : pyrRowStart (u₂.r + 1) ≤ pyrRowStart u₁.r := pyrRowStart_mono hgt
      omega
  cases u₁ with
  | mk r₁ c₁ hr₁ hc₁ =>
      cases u₂ with
      | mk r₂ c₂ hr₂ hc₂ =>
          simp only at hr_eq hv
          subst hr_eq
          have hc_eq : c₁ = c₂ := by omega
          subst hc_eq; rfl

/-- `pyrNodeOf` is a left inverse of `pyrIdx`. -/
@[simp] theorem pyrNodeOf_pyrIdx {k : Nat} (u : PyrNode k) :
    pyrNodeOf (pyrIdx u) = u :=
  pyrIdx_injective (pyrIdx_pyrNodeOf (pyrIdx u))

/-- Left child `(r + 1, c)` of a non-base pyramid node `u`. -/
def pyrLeft {k : Nat} (u : PyrNode k) (h : u.r + 1 < k) : PyrNode k :=
  ⟨u.r + 1, u.c, h, Nat.le_succ_of_le u.hc⟩

/-- Right child `(r + 1, c + 1)` of a non-base pyramid node `u`. -/
def pyrRight {k : Nat} (u : PyrNode k) (h : u.r + 1 < k) : PyrNode k :=
  ⟨u.r + 1, u.c + 1, h, Nat.succ_le_succ u.hc⟩

/-- Apex node `(0, 0)` of `Pyr_k` (`1 ≤ k`). -/
def pyrApex {k : Nat} (hk : 1 ≤ k) : PyrNode k :=
  ⟨0, 0, hk, Nat.le_refl 0⟩

/-- Single clause associated with pyramid node `v`: unit source clause `[+v]` at base row `k - 1`,
or propagation 3-clause `[¬L, ¬R, +v]` for every internal node. -/
def pyrNodeClause {k : Nat} (v : Fin (pyrNumVars k)) : Clause (pyrNumVars k) :=
  let u := pyrNodeOf v
  if h : u.r + 1 < k then
    [⟨pyrIdx (pyrLeft u h), false⟩, ⟨pyrIdx (pyrRight u h), false⟩, ⟨v, true⟩]
  else
    [⟨v, true⟩]

/-- **Cook (1974) / Buss–Pitassi (1998) Pyramid Pebbling `3`-CNF (`pyramidCNF k`):**
for `k ≥ 1`, consists of one clause per node `v : Fin (pyrNumVars k)` (`pyrNodeClause v`) plus
the apex sink negation `[¬apex]`. For `k = 0`, returns `[[]]`. -/
def pyramidCNF (k : Nat) : CNF (pyrNumVars k) :=
  if hk : 1 ≤ k then
    (List.finRange (pyrNumVars k)).map pyrNodeClause ++ [[⟨pyrIdx (pyrApex hk), false⟩]]
  else [[]]

/-- Length of `pyramidCNF k` (`k ≥ 1`) is `pyrNumVars k + 1`. -/
theorem pyramidCNF_length {k : Nat} (hk : 1 ≤ k) :
    (pyramidCNF k).length = pyrNumVars k + 1 := by
  simp [pyramidCNF, hk]

/-- Every clause of `pyramidCNF k` has width at most `3`. -/
theorem pyramidCNF_width_le_3 (k : Nat) : ∀ c ∈ pyramidCNF k, c.length ≤ 3 := by
  intro c hc
  dsimp only [pyramidCNF] at hc
  split_ifs at hc with hk
  · rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
      dsimp only [pyrNodeClause]; split_ifs <;> simp
    · rcases List.mem_singleton.mp h2 with rfl; simp
  · rcases List.mem_singleton.mp hc with rfl; simp

/-- Linear CNF size bound: `cnfSize (pyramidCNF k) ≤ 4 * pyrNumVars k + 3`. -/
theorem cnfSize_pyramidCNF_le (k : Nat) :
    cnfSize (pyramidCNF k) ≤ 4 * pyrNumVars k + 3 := by
  have hlen : ∀ (cs : CNF (pyrNumVars k)), (∀ c ∈ cs, c.length ≤ 3) →
      cnfSize cs ≤ 4 * cs.length := by
    intro cs hcs
    induction cs with
    | nil => simp [cnfSize]
    | cons c rest ih =>
        simp only [cnfSize, List.length_cons]
        have h1 := hcs c List.mem_cons_self
        have h2 := ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
        omega
  have hcnf_app : ∀ (a b : CNF (pyrNumVars k)), cnfSize (a ++ b) = cnfSize a + cnfSize b := by
    intro a b
    induction a with
    | nil => simp [cnfSize]
    | cons c rest ih => simp only [List.cons_append, cnfSize]; omega
  dsimp only [pyramidCNF]
  split_ifs with hk
  · rw [hcnf_app]
    have hall : ∀ c ∈ (List.finRange (pyrNumVars k)).map pyrNodeClause, c.length ≤ 3 := by
      intro c hc
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [pyrNodeClause]; split_ifs <;> simp
    have h1 := hlen _ hall
    rw [List.length_map, List.length_finRange] at h1
    have h2 : cnfSize [[⟨pyrIdx (pyrApex hk), false⟩]] = 2 := by simp [cnfSize]
    omega
  · simp [cnfSize]

/-- **Unsatisfiability of `pyramidCNF k`:** every assignment satisfying all node clauses forces
every pyramid vertex to `true` by downward induction from the base, contradicting `[¬apex]`. -/
theorem pyramidCNF_unsat (k : Nat) : (pyramidCNF k).Unsatisfiable := by
  intro α
  cases ha : (pyramidCNF k).eval α with
  | false => rfl
  | true =>
      exfalso
      by_cases hk : 1 ≤ k
      · have hall := (CNF.eval_eq_true_iff (pyramidCNF k) α).mp ha
        have htrue : ∀ (d : Nat) (u : PyrNode k), k - 1 - u.r = d → α (pyrIdx u) = true := by
          intro d
          induction d with
          | zero =>
              intro u hd
              have hmem : pyrNodeClause (pyrIdx u) ∈ pyramidCNF k := by
                simp only [pyramidCNF, hk, ↓reduceDIte]
                exact List.mem_append_left _ (List.mem_map.mpr ⟨pyrIdx u, List.mem_finRange _, rfl⟩)
              have hev := hall _ hmem
              dsimp only [pyrNodeClause] at hev
              rw [pyrNodeOf_pyrIdx] at hev
              have hnot : ¬ (u.r + 1 < k) := by have := u.hr; omega
              simp only [hnot, ↓reduceDIte] at hev
              simpa [Clause.eval, Lit.eval] using hev
          | succ d ih =>
              intro u hd
              have hlt : u.r + 1 < k := by have := u.hr; omega
              have hmem : pyrNodeClause (pyrIdx u) ∈ pyramidCNF k := by
                simp only [pyramidCNF, hk, ↓reduceDIte]
                exact List.mem_append_left _ (List.mem_map.mpr ⟨pyrIdx u, List.mem_finRange _, rfl⟩)
              have hev := hall _ hmem
              dsimp only [pyrNodeClause] at hev
              rw [pyrNodeOf_pyrIdx] at hev
              simp only [hlt, ↓reduceDIte] at hev
              have hL := ih (pyrLeft u hlt) (by dsimp only [pyrLeft]; omega)
              have hR := ih (pyrRight u hlt) (by dsimp only [pyrRight]; omega)
              simpa [Clause.eval, Lit.eval, hL, hR] using hev
        have hapex := htrue (k - 1) (pyrApex hk) (by dsimp only [pyrApex]; omega)
        have hsink_mem : [⟨pyrIdx (pyrApex hk), false⟩] ∈ pyramidCNF k := by
          simp only [pyramidCNF, hk, ↓reduceDIte]
          exact List.mem_append_right _ List.mem_cons_self
        have hsink := hall _ hsink_mem
        simp [Clause.eval, Lit.eval, hapex] at hsink
      · simp [pyramidCNF, hk, CNF.eval, Clause.eval] at ha

/-! ### Reversible Pyramid Pebbling & Cook's (1974) Exact `k ≤ q` Lower Bound -/

/-- One symmetric reversible pebbling transition on `Pyr_k` with capacity `≤ q`:
place or remove a base vertex (`u.r = k - 1`) unconditionally, or place/remove an internal vertex
`u` (`u.r + 1 < k`) while both children `pyrLeft u` and `pyrRight u` carry pebbles. -/
def ValidPyrStep (k q : Nat) (A B : Finset (PyrNode k)) : Prop :=
  A.card ≤ q ∧ B.card ≤ q ∧
    ((∃ u : PyrNode k, ¬ (u.r + 1 < k) ∧ (B = insert u A ∨ A = insert u B)) ∨
     (∃ (u : PyrNode k) (h : u.r + 1 < k),
       (pyrLeft u h ∈ A ∧ pyrRight u h ∈ A ∧ B = insert u A) ∨
       (pyrLeft u h ∈ B ∧ pyrRight u h ∈ B ∧ A = insert u B)))

/-- Symmetry of `ValidPyrStep`. -/
theorem validPyrStep_symm {k q : Nat} {A B : Finset (PyrNode k)} (h : ValidPyrStep k q A B) :
    ValidPyrStep k q B A := by
  rcases h with ⟨hA, hB, ⟨u, hu, h1 | h1⟩ | ⟨u, hu, h1 | h1⟩⟩
  · exact ⟨hB, hA, Or.inl ⟨u, hu, Or.inr h1⟩⟩
  · exact ⟨hB, hA, Or.inl ⟨u, hu, Or.inl h1⟩⟩
  · exact ⟨hB, hA, Or.inr ⟨u, hu, Or.inr h1⟩⟩
  · exact ⟨hB, hA, Or.inr ⟨u, hu, Or.inl h1⟩⟩

/-- Reflexive-transitive closure of `ValidPyrStep k q` starting from `∅`. -/
inductive ReachPyr (k q : Nat) : Finset (PyrNode k) → Prop where
  | empty : ReachPyr k q ∅
  | step {A B : Finset (PyrNode k)} : ReachPyr k q A → ValidPyrStep k q A B → ReachPyr k q B

/-- Any `ValidPyrStep k q` preserves `ReachPyr k q` in both directions. -/
theorem reachPyr_iff_of_step {k q : Nat} {A B : Finset (PyrNode k)} (h : ValidPyrStep k q A B) :
    ReachPyr k q A ↔ ReachPyr k q B :=
  ⟨fun hA => ReachPyr.step hA h, fun hB => ReachPyr.step hB (validPyrStep_symm h)⟩

/-- A base-to-apex path in `Pyr_k`: specifies column `col r ≤ r` at each level `r < k` with
`col 0 = 0` and `col (r + 1) ∈ {col r, col r + 1}`. -/
structure PyrPath (k : Nat) where
  col : Nat → Nat
  col_zero : col 0 = 0
  step_valid : ∀ r : Nat, r + 1 < k → col (r + 1) = col r ∨ col (r + 1) = col r + 1

private theorem pyrPath_col_le {k : Nat} (g : PyrPath k) :
    ∀ r : Nat, r < k → g.col r ≤ r
  | 0, _ => by rw [g.col_zero]
  | r + 1, hr => by
      have ih := pyrPath_col_le g r (by omega)
      rcases g.step_valid r hr with h | h <;> omega

/-- Vertex at level `r < k` along pyramid path `g`. -/
def PyrPath.node {k : Nat} (g : PyrPath k) (r : Nat) (hr : r < k) : PyrNode k :=
  ⟨r, g.col r, hr, pyrPath_col_le g r hr⟩

/-- Configuration `S` blocks `Pyr_k` if every base-to-apex path intersects `S`. -/
def Blocks (k : Nat) (S : Finset (PyrNode k)) : Prop :=
  ∀ g : PyrPath k, ∃ (r : Nat) (hr : r < k), g.node r hr ∈ S

private theorem not_blocks_empty {k : Nat} (_hk : 1 ≤ k) : ¬ Blocks k ∅ := by
  intro hblk
  let g : PyrPath k := ⟨fun _ => 0, rfl, fun _ _ => Or.inl rfl⟩
  obtain ⟨r, hr, hmem⟩ := hblk g
  simp at hmem

private theorem blocks_of_mem_apex {k : Nat} (hk : 1 ≤ k) {S : Finset (PyrNode k)}
    (h : pyrApex hk ∈ S) : Blocks k S := by
  intro g
  refine ⟨0, hk, ?_⟩
  have heq : g.node 0 hk = pyrApex hk := by
    dsimp only [PyrPath.node, pyrApex]
    congr 1
    exact g.col_zero
  rwa [heq]

private theorem blocks_step_must_add_base {k q : Nat} {A B : Finset (PyrNode k)}
    (hs : ValidPyrStep k q A B) (hA : ¬ Blocks k A) (hB : Blocks k B) :
    ∃ u : PyrNode k, ¬ (u.r + 1 < k) ∧ B = insert u A := by
  have hsub_keep : ∀ (X Y : Finset (PyrNode k)), X ⊆ Y → ¬ Blocks k Y → ¬ Blocks k X :=
    fun X Y hsub hY hX => hY fun g => let ⟨r, hr, hm⟩ := hX g; ⟨r, hr, hsub hm⟩
  rcases hs.2.2 with ⟨u, hu, rfl | rfl⟩ | ⟨u, hu, ⟨hL, hR, rfl⟩ | ⟨_, _, rfl⟩⟩
  · exact ⟨u, hu, rfl⟩
  · exact absurd hB (hsub_keep B (insert u B) (Finset.subset_insert u B) hA)
  · exfalso
    apply hA
    intro g
    obtain ⟨r, hr, hmem⟩ := hB g
    rcases Finset.mem_insert.mp hmem with heq | hmemA
    · have hr_eq : r = u.r := by have := congrArg PyrNode.r heq; exact this
      have hc_eq : g.col r = u.c := by have := congrArg PyrNode.c heq; exact this
      have hr1 : r + 1 < k := hr_eq ▸ hu
      refine ⟨r + 1, hr1, ?_⟩
      rcases g.step_valid r hr1 with hstep | hstep
      · have hnode : g.node (r + 1) hr1 = pyrLeft u hu := by
          dsimp only [PyrPath.node, pyrLeft]
          cases u; simp only at hr_eq hc_eq; subst hr_eq; congr 1; rw [hstep, hc_eq]
        rw [hnode]; exact hL
      · have hnode : g.node (r + 1) hr1 = pyrRight u hu := by
          dsimp only [PyrPath.node, pyrRight]
          cases u; simp only at hr_eq hc_eq; subst hr_eq; congr 1; rw [hstep, hc_eq]
        rw [hnode]; exact hR
    · exact ⟨r, hr, hmemA⟩
  · exact absurd hB (hsub_keep B (insert u B) (Finset.subset_insert u B) hA)

private theorem first_blocking_card_ge {k : Nat} (hk : 1 ≤ k) {A : Finset (PyrNode k)}
    {u : PyrNode k} (hu_base : ¬ (u.r + 1 < k))
    (hA : ¬ Blocks k A) (hB : Blocks k (insert u A)) :
    k ≤ (insert u A).card := by
  have hu_r : u.r = k - 1 := by have := u.hr; omega
  have hex_g : ∃ g : PyrPath k, ∀ (r : Nat) (hr : r < k), g.node r hr ∉ A := by
    by_contra hall; apply hA; intro g
    by_contra hnone; apply hall; exact ⟨g, fun r hr hm => hnone ⟨r, hr, hm⟩⟩
  obtain ⟨g, hg⟩ := hex_g
  have hg_end : g.col (k - 1) = u.c := by
    obtain ⟨r, hr, hmem⟩ := hB g
    rcases Finset.mem_insert.mp hmem with heq | hmemA
    · have hr' : r = k - 1 := by
        have := congrArg PyrNode.r heq; dsimp only [PyrPath.node] at this; omega
      have hc' : g.col r = u.c := by
        have := congrArg PyrNode.c heq; exact this
      rw [← hr']; exact hc'
    · exact absurd hmemA (hg r hr)
  have hg_avoid : ∀ (r : Nat) (hr : r < k), r < k - 1 → g.node r hr ∉ insert u A := by
    intro r hr hlt hmem
    rcases Finset.mem_insert.mp hmem with heq | hmemA
    · have := congrArg PyrNode.r heq; dsimp only [PyrPath.node] at this; omega
    · exact hg r hr hmemA
  let B := insert u A
  let f : PyrNode k → Fin k := fun w =>
    if w.c < g.col w.r then ⟨w.c, lt_of_le_of_lt w.hc w.hr⟩
    else if g.col w.r < w.c then ⟨(k - 1) - (w.r - w.c), by omega⟩
    else ⟨u.c, lt_of_le_of_lt u.hc u.hr⟩
  have hsurj : ∀ c : Fin k, c ∈ B.image f := by
    intro c
    rw [Finset.mem_image]
    by_cases hlt : c.val < u.c
    · -- Left path: `h_r := min c.val (g.col r)`
      let hpath : PyrPath k :=
        { col := fun r => min c.val (g.col r)
          col_zero := by rw [g.col_zero]; simp
          step_valid := fun r hr => by
            rcases g.step_valid r hr with hs | hs <;> (rw [hs]; omega) }
      obtain ⟨r, hr, hmem⟩ := hB hpath
      refine ⟨hpath.node r hr, hmem, ?_⟩
      have hne_g : hpath.col r ≠ g.col r := by
        intro heq
        have hnode_eq : hpath.node r hr = g.node r hr := by
          dsimp only [PyrPath.node]; congr 1
        have hr_lt : r < k - 1 := by
          by_contra hge
          have hr' : r = k - 1 := by omega
          subst hr'
          dsimp only [hpath] at heq
          rw [hg_end] at heq; omega
        exact hg_avoid r hr hr_lt (hnode_eq ▸ hmem)
      have hmin : hpath.col r = c.val ∧ hpath.col r < g.col r := by
        dsimp only [hpath] at hne_g ⊢; omega
      apply Fin.ext
      dsimp only [f, PyrPath.node]
      simp only [hmin.2, ↓reduceIte]; exact hmin.1
    · by_cases hgt : u.c < c.val
      · -- Right path: `h_r := max (r - ((k - 1) - c.val)) (g.col r)`
        let d := (k - 1) - c.val
        let hpath : PyrPath k :=
          { col := fun r => max (r - d) (g.col r)
            col_zero := by rw [g.col_zero]; simp
            step_valid := fun r hr => by
              rcases g.step_valid r hr with hs | hs <;> (rw [hs]; omega) }
        obtain ⟨r, hr, hmem⟩ := hB hpath
        refine ⟨hpath.node r hr, hmem, ?_⟩
        have hne_g : hpath.col r ≠ g.col r := by
          intro heq
          have hnode_eq : hpath.node r hr = g.node r hr := by
            dsimp only [PyrPath.node]; congr 1
          have hr_lt : r < k - 1 := by
            by_contra hge
            have hr' : r = k - 1 := by omega
            subst hr'
            dsimp only [hpath, d] at heq
            rw [hg_end] at heq; omega
          exact hg_avoid r hr hr_lt (hnode_eq ▸ hmem)
        have hmax : g.col r < hpath.col r ∧ hpath.col r = r - d ∧ d < r := by
          dsimp only [hpath] at hne_g ⊢; omega
        apply Fin.ext
        dsimp only [f, PyrPath.node]
        have hnotlt : ¬ (hpath.col r < g.col r) := by omega
        simp only [hnotlt, hmax.1, ↓reduceIte]
        dsimp only [d] at hmax ⊢; omega
      · -- Center vertex `u` itself
        have hce : c.val = u.c := by omega
        refine ⟨u, Finset.mem_insert_self u A, ?_⟩
        apply Fin.ext
        dsimp only [f]
        have hnot1 : ¬ (u.c < g.col u.r) := by rw [hu_r, hg_end]; omega
        have hnot2 : ¬ (g.col u.r < u.c) := by rw [hu_r, hg_end]; omega
        simp only [hnot1, hnot2, ↓reduceIte, hce]
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ B.image f := fun c _ => hsurj c
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact le_trans hcard Finset.card_image_le

/-- **Cook (1974) Exact Reversible Pyramid Pebbling Lower Bound (`cook_reversible_pyramid_pebbling_lb`):**
for every `k ≥ 1`, any configuration `S` reachable from `∅` under `ReachPyr k q` that blocks
`Pyr_k` (in particular, any reachable configuration containing the apex `(0, 0)`) requires `k ≤ q`. -/
theorem cook_reversible_pyramid_pebbling_lb {k q : Nat} (hk : 1 ≤ k) {S : Finset (PyrNode k)}
    (hreach : ReachPyr k q S) (hblk : Blocks k S) : k ≤ q := by
  induction hreach with
  | empty => exact absurd hblk (not_blocks_empty hk)
  | @step A B hA hs ih =>
      by_cases hAblk : Blocks k A
      · exact ih hAblk
      · obtain ⟨u, hu, rfl⟩ := blocks_step_must_add_base hs hAblk hblk
        exact le_trans (first_blocking_card_ge hk hu hAblk hblk) hs.2.1

/-! ### Characteristic-Free Pyramid Nullstellensatz Design & Exact `k ≤ π.deg` Lower Bound -/

/-- Support set of pyramid vertices appearing in monomial `μ`. -/
noncomputable def pyrMonoSupp {k : Nat} (μ : Fin (pyrNumVars k) →₀ Nat) : Finset (PyrNode k) :=
  μ.support.image pyrNodeOf

private theorem pyrMonoSupp_card_le_sum {k : Nat} (μ : Fin (pyrNumVars k) →₀ Nat) :
    (pyrMonoSupp μ).card ≤ μ.sum (fun _ e => e) := by
  dsimp only [pyrMonoSupp]
  calc (μ.support.image pyrNodeOf).card
      ≤ μ.support.card := Finset.card_image_le
    _ = ∑ _ ∈ μ.support, (1 : Nat) := by simp
    _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
    _ = μ.sum (fun _ e => e) := rfl

private theorem pyrMonoSupp_add_single {k : Nat} (μ : Fin (pyrNumVars k) →₀ Nat)
    (v : Fin (pyrNumVars k)) :
    pyrMonoSupp (μ + Finsupp.single v 1) = insert (pyrNodeOf v) (pyrMonoSupp μ) := by
  dsimp only [pyrMonoSupp]
  ext u
  simp only [Finset.mem_image, Finset.mem_insert, Finsupp.mem_support_iff, Finsupp.add_apply,
    Finsupp.single_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    by_cases hwv : v = w
    · subst hwv; exact Or.inl rfl
    · simp only [hwv, ↓reduceIte, Nat.add_zero] at hw
      exact Or.inr ⟨w, hw, rfl⟩
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact ⟨v, by simp, rfl⟩
    · refine ⟨w, ?_, rfl⟩
      by_cases hwv : v = w <;> simp [hwv, hw]

/-- Indicator weight on monomials for the reversible pyramid pebbling design (`1` if `pyrMonoSupp μ`
is reachable with `d` pebbles, `0` otherwise). -/
noncomputable def pyrDesignWeight (R : Type) [CommRing R] (k d : Nat)
    (μ : Fin (pyrNumVars k) →₀ Nat) : R :=
  if ReachPyr k d (pyrMonoSupp μ) then 1 else 0

/-- `R`-linear Nullstellensatz design functional on `MvPolynomial (Fin (pyrNumVars k)) R`. -/
noncomputable def pyrDesignEval (R : Type) [CommRing R] (k d : Nat) :
    MvPolynomial (Fin (pyrNumVars k)) R →ₗ[R] R where
  toFun p := ∑ μ ∈ p.support, p.coeff μ * pyrDesignWeight R k d μ
  map_add' p q := by
    have hsub : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    have hp_sub : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq_sub : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have h1 : ∑ μ ∈ (p + q).support, (p + q).coeff μ * pyrDesignWeight R k d μ =
        ∑ μ ∈ p.support ∪ q.support, (p + q).coeff μ * pyrDesignWeight R k d μ :=
      Finset.sum_subset hsub fun μ _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    have h2 : ∑ μ ∈ p.support, p.coeff μ * pyrDesignWeight R k d μ =
        ∑ μ ∈ p.support ∪ q.support, p.coeff μ * pyrDesignWeight R k d μ :=
      Finset.sum_subset hp_sub fun μ _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    have h3 : ∑ μ ∈ q.support, q.coeff μ * pyrDesignWeight R k d μ =
        ∑ μ ∈ p.support ∪ q.support, q.coeff μ * pyrDesignWeight R k d μ :=
      Finset.sum_subset hq_sub fun μ _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
      add_mul]
  map_smul' r p := by
    simp only [RingHom.id_apply]
    have hsub : (r • p).support ⊆ p.support := fun μ hμ => by
      rw [MvPolynomial.mem_support_iff] at hμ ⊢
      intro hp0; apply hμ; rw [MvPolynomial.coeff_smul, hp0, smul_zero]
    have h1 : ∑ μ ∈ (r • p).support, (r • p).coeff μ * pyrDesignWeight R k d μ =
        ∑ μ ∈ p.support, (r • p).coeff μ * pyrDesignWeight R k d μ :=
      Finset.sum_subset hsub fun μ _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [h1, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem pyrDesignEval_monomial (R : Type) [CommRing R] (k d : Nat)
    (μ : Fin (pyrNumVars k) →₀ Nat) (c : R) :
    pyrDesignEval R k d (MvPolynomial.monomial μ c) = c * pyrDesignWeight R k d μ := by
  dsimp only [pyrDesignEval, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [MvPolynomial.support_monomial, hc, ↓reduceIte, Finset.sum_singleton,
      MvPolynomial.coeff_monomial]

private theorem pyrDesignEval_one (R : Type) [CommRing R] (k d : Nat) :
    pyrDesignEval R k d 1 = 1 := by
  have h1 : (1 : MvPolynomial (Fin (pyrNumVars k)) R) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, pyrDesignEval_monomial, one_mul]
  have h0 : pyrMonoSupp (0 : Fin (pyrNumVars k) →₀ Nat) = ∅ := by simp [pyrMonoSupp]
  simp only [pyrDesignWeight, h0, ReachPyr.empty, ↓reduceIte]

private theorem pyrDesignEval_bool_mul (R : Type) [CommRing R] (k d : Nat)
    (P : MvPolynomial (Fin (pyrNumVars k)) R) (v : Fin (pyrNumVars k)) :
    pyrDesignEval R k d (P * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 0 := by
  rw [MvPolynomial.as_sum P, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  have hX2 : (MvPolynomial.X v : MvPolynomial (Fin (pyrNumVars k)) R) ^ 2 =
      MvPolynomial.monomial (Finsupp.single v 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [mul_sub, hX2, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, map_sub,
    pyrDesignEval_monomial, pyrDesignEval_monomial]
  have hsupp : pyrMonoSupp (μ + Finsupp.single v 2) = pyrMonoSupp (μ + Finsupp.single v 1) := by
    dsimp only [pyrMonoSupp]; congr 1
    ext w; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hvw : v = w <;> simp [hvw]
  dsimp only [pyrDesignWeight]; rw [hsupp, sub_self]

private theorem pyrDesignEval_source_mul (R : Type) [CommRing R] {k d : Nat}
    (P : MvPolynomial (Fin (pyrNumVars k)) R) (v : Fin (pyrNumVars k))
    (hbase : ¬ ((pyrNodeOf v).r + 1 < k)) (hdeg : polyDeg P + 1 ≤ d) :
    pyrDesignEval R k d (P * (1 - MvPolynomial.X v)) = 0 := by
  rw [MvPolynomial.as_sum P, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hμd : (pyrMonoSupp μ).card ≤ polyDeg P :=
    le_trans (pyrMonoSupp_card_le_sum μ)
      (Finset.le_sup (f := fun s : Fin (pyrNumVars k) →₀ Nat => s.sum fun _ e => e) hμ)
  have hstep : ValidPyrStep k d (pyrMonoSupp μ) (pyrMonoSupp (μ + Finsupp.single v 1)) := by
    rw [pyrMonoSupp_add_single]
    refine ⟨by omega, le_trans (Finset.card_insert_le _ _) (by omega),
      Or.inl ⟨pyrNodeOf v, hbase, Or.inl rfl⟩⟩
  rw [mul_sub, mul_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, map_sub,
    pyrDesignEval_monomial, pyrDesignEval_monomial]
  dsimp only [pyrDesignWeight]
  rw [if_congr (reachPyr_iff_of_step hstep) rfl rfl, sub_self]

private theorem pyrDesignEval_step_mul (R : Type) [CommRing R] {k d : Nat}
    (P : MvPolynomial (Fin (pyrNumVars k)) R) (v : Fin (pyrNumVars k))
    (hlt : (pyrNodeOf v).r + 1 < k) (hdeg : polyDeg P + 3 ≤ d) :
    pyrDesignEval R k d
      (P * (MvPolynomial.X (pyrIdx (pyrLeft (pyrNodeOf v) hlt)) *
            MvPolynomial.X (pyrIdx (pyrRight (pyrNodeOf v) hlt)) *
            (1 - MvPolynomial.X v))) = 0 := by
  let vL := pyrIdx (pyrLeft (pyrNodeOf v) hlt)
  let vR := pyrIdx (pyrRight (pyrNodeOf v) hlt)
  rw [MvPolynomial.as_sum P, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hμd : (pyrMonoSupp μ).card ≤ polyDeg P :=
    le_trans (pyrMonoSupp_card_le_sum μ)
      (Finset.le_sup (f := fun s : Fin (pyrNumVars k) →₀ Nat => s.sum fun _ e => e) hμ)
  let ν := μ + Finsupp.single vL 1 + Finsupp.single vR 1
  have hν_supp : pyrMonoSupp ν =
      insert (pyrLeft (pyrNodeOf v) hlt) (insert (pyrRight (pyrNodeOf v) hlt) (pyrMonoSupp μ)) := by
    dsimp only [ν]
    rw [pyrMonoSupp_add_single, pyrMonoSupp_add_single, pyrNodeOf_pyrIdx, pyrNodeOf_pyrIdx,
      Finset.insert_comm]
  have hν_card : (pyrMonoSupp ν).card ≤ polyDeg P + 2 := by
    rw [hν_supp]
    have h1 := Finset.card_insert_le (pyrLeft (pyrNodeOf v) hlt)
      (insert (pyrRight (pyrNodeOf v) hlt) (pyrMonoSupp μ))
    have h2 := Finset.card_insert_le (pyrRight (pyrNodeOf v) hlt) (pyrMonoSupp μ)
    omega
  have hstep : ValidPyrStep k d (pyrMonoSupp ν) (pyrMonoSupp (ν + Finsupp.single v 1)) := by
    have hsupp_v : pyrMonoSupp (ν + Finsupp.single v 1) = insert (pyrNodeOf v) (pyrMonoSupp ν) :=
      pyrMonoSupp_add_single ν v
    rw [hsupp_v]
    have hcard_ins : (insert (pyrNodeOf v) (pyrMonoSupp ν)).card ≤ d :=
      le_trans (Finset.card_insert_le _ _) (by omega)
    refine ⟨by omega, hcard_ins, Or.inr ⟨pyrNodeOf v, hlt, Or.inl ⟨?_, ?_, rfl⟩⟩⟩
    · rw [hν_supp]; exact Finset.mem_insert_self _ _
    · rw [hν_supp]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hprod : MvPolynomial.monomial μ (P.coeff μ) *
      (MvPolynomial.X vL * MvPolynomial.X vR * (1 - MvPolynomial.X v)) =
      MvPolynomial.monomial ν (P.coeff μ) - MvPolynomial.monomial (ν + Finsupp.single v 1) (P.coeff μ) := by
    have hLR : MvPolynomial.monomial μ (P.coeff μ) * (MvPolynomial.X vL * MvPolynomial.X vR) =
        MvPolynomial.monomial ν (P.coeff μ) := by
      dsimp only [ν]
      rw [← mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
    calc MvPolynomial.monomial μ (P.coeff μ) * (MvPolynomial.X vL * MvPolynomial.X vR * (1 - MvPolynomial.X v))
        = (MvPolynomial.monomial μ (P.coeff μ) * (MvPolynomial.X vL * MvPolynomial.X vR)) * (1 - MvPolynomial.X v) := by
          ring
      _ = MvPolynomial.monomial ν (P.coeff μ) * (1 - MvPolynomial.X v) := by rw [hLR]
      _ = MvPolynomial.monomial ν (P.coeff μ) - MvPolynomial.monomial (ν + Finsupp.single v 1) (P.coeff μ) := by
          rw [mul_sub, mul_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hprod, map_sub, pyrDesignEval_monomial, pyrDesignEval_monomial]
  dsimp only [pyrDesignWeight]
  rw [if_congr (reachPyr_iff_of_step hstep) rfl rfl, sub_self]

private theorem pyrDesignEval_sink_mul (R : Type) [CommRing R] {k d : Nat} (hk : 1 ≤ k) (hd : d < k)
    (P : MvPolynomial (Fin (pyrNumVars k)) R) :
    pyrDesignEval R k d (P * MvPolynomial.X (pyrIdx (pyrApex hk))) = 0 := by
  rw [MvPolynomial.as_sum P, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, pyrDesignEval_monomial]
  dsimp only [pyrDesignWeight]
  have hnot : ¬ ReachPyr k d (pyrMonoSupp (μ + Finsupp.single (pyrIdx (pyrApex hk)) 1)) := by
    intro hreach
    rw [pyrMonoSupp_add_single, pyrNodeOf_pyrIdx] at hreach
    have hle := cook_reversible_pyramid_pebbling_lb hk hreach
      (blocks_of_mem_apex hk (Finset.mem_insert_self _ _))
    omega
  simp only [hnot, ↓reduceIte, mul_zero]

private theorem pyrNodeClause_poly_deg {R : Type} [CommRing R] [Nontrivial R] {k : Nat}
    (v : Fin (pyrNumVars k)) :
    (clausePoly R (pyrNodeClause v) ≠ 0) ∧
    (if (pyrNodeOf v).r + 1 < k then 3 else 1) ≤ polyDeg (clausePoly R (pyrNodeClause v)) := by
  dsimp only [pyrNodeClause]
  split_ifs with hlt
  · let vL := pyrIdx (pyrLeft (pyrNodeOf v) hlt)
    let vR := pyrIdx (pyrRight (pyrNodeOf v) hlt)
    have hLne : vL ≠ v := fun h => by
      have := congrArg (fun x => (pyrNodeOf x).r) h
      rw [pyrNodeOf_pyrIdx] at this; dsimp only [pyrLeft] at this; omega
    have hRne : vR ≠ v := fun h => by
      have := congrArg (fun x => (pyrNodeOf x).r) h
      rw [pyrNodeOf_pyrIdx] at this; dsimp only [pyrRight] at this; omega
    have hLRne : vL ≠ vR := fun h => by
      have := congrArg (fun x => (pyrNodeOf x).c) h
      rw [pyrNodeOf_pyrIdx, pyrNodeOf_pyrIdx] at this; dsimp only [pyrLeft, pyrRight] at this; omega
    let μ : Fin (pyrNumVars k) →₀ Nat :=
      Finsupp.single vL 1 + Finsupp.single vR 1 + Finsupp.single v 1
    have hpoly : clausePoly R [⟨vL, false⟩, ⟨vR, false⟩, ⟨v, true⟩] =
        MvPolynomial.monomial (Finsupp.single vL 1 + Finsupp.single vR 1) 1 -
        MvPolynomial.monomial μ 1 := by
      simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, litPoly, Bool.false_eq_true, ↓reduceIte]
      rw [← mul_assoc, mul_sub, mul_one, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
      simp only [mul_one, μ]
    have hcoeff : (clausePoly R [⟨vL, false⟩, ⟨vR, false⟩, ⟨v, true⟩]).coeff μ = -1 := by
      rw [hpoly, ← MvPolynomial.lcoeff_apply, map_sub, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single vL 1 + Finsupp.single vR 1 ≠ μ := fun h => by
        have hc := congrArg (fun f : Fin (pyrNumVars k) →₀ Nat => f v) h
        simp [μ, hLne, hRne] at hc
      simp [hne]
    have hmem : μ ∈ (clausePoly R [⟨vL, false⟩, ⟨vR, false⟩, ⟨v, true⟩]).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]; exact neg_ne_zero.mpr one_ne_zero
    refine ⟨fun hz => by rw [hz, MvPolynomial.support_zero] at hmem; simp at hmem, ?_⟩
    have hle := Finset.le_sup (f := fun s : Fin (pyrNumVars k) →₀ Nat => s.sum fun _ e => e) hmem
    have hsum3 : μ.sum (fun _ e => e) = 3 := by
      dsimp only [μ]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    have hge : 3 ≤ (clausePoly R [⟨vL, false⟩, ⟨vR, false⟩, ⟨v, true⟩]).totalDegree := by
      rw [← hsum3]; exact hle
    exact hge
  · have hpoly : clausePoly R [⟨v, true⟩] =
        (1 : MvPolynomial (Fin (pyrNumVars k)) R) - MvPolynomial.X v := by
      simp [clausePoly, litPoly]
    have hcoeff : (clausePoly R [⟨v, true⟩]).coeff (Finsupp.single v 1) = -1 := by
      rw [hpoly, ← MvPolynomial.lcoeff_apply, map_sub, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply, MvPolynomial.X, MvPolynomial.coeff_monomial, MvPolynomial.coeff_one]
      have hne : (0 : Fin (pyrNumVars k) →₀ Nat) ≠ Finsupp.single v 1 := by
        intro h; have := congrArg (fun f : Fin (pyrNumVars k) →₀ Nat => f v) h; simp at this
      simp [hne]
    have hmem : Finsupp.single v 1 ∈ (clausePoly R [⟨v, true⟩]).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]; exact neg_ne_zero.mpr one_ne_zero
    refine ⟨fun hz => by rw [hz, MvPolynomial.support_zero] at hmem; simp at hmem, ?_⟩
    have hle := Finset.le_sup (f := fun s : Fin (pyrNumVars k) →₀ Nat => s.sum fun _ e => e) hmem
    have hsum1 : (Finsupp.single v 1).sum (fun _ e => e) = 1 := by simp
    have hge : 1 ≤ (clausePoly R [⟨v, true⟩]).totalDegree := by
      rw [← hsum1]; exact hle
    exact hge

/-- **Unconditional Exact Linear `Ω(√N)` `AlgNS_R` Degree Lower Bound on `pyramidCNF k`
(`pyramid_ns_linear_deg_lb`):**
for EVERY `k ≥ 1`, EVERY nontrivial commutative ring `R` (in particular EVERY prime field `ZMod p`
and `ℚ`), and EVERY static Nullstellensatz refutation `π` of `pyramidCNF k`, we have `k ≤ π.deg`. -/
theorem pyramid_ns_linear_deg_lb (R : Type) [CommRing R] [Nontrivial R]
    {k : Nat} (hk : 1 ≤ k) (π : AlgNSRefutation R ((pyramidCNF k).map (clausePoly R))) :
    k ≤ π.deg := by
  by_contra hlt
  let d := k - 1
  have hdeg : π.deg ≤ d := by omega
  have hd_lt : d < k := by omega
  let axioms := (pyramidCNF k).map (clausePoly R)
  have hax_len : axioms.length = pyrNumVars k + 1 := by
    dsimp only [axioms]; rw [List.length_map, pyramidCNF_length hk]
  have hax_zero : ∀ j : Fin axioms.length,
      pyrDesignEval R k d ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) = 0 := by
    intro j
    set p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    by_cases hjn : j.val < pyrNumVars k
    · let v : Fin (pyrNumVars k) := ⟨j.val, hjn⟩
      have ha_eq : axioms[j.val] = clausePoly R (pyrNodeClause v) := by
        simp only [axioms, pyramidCNF, hk, ↓reduceDIte, List.getElem_map]
        rw [List.getElem_append_left (by simp [hjn])]
        simp [v]
      by_cases hp0 : p = 0
      · rw [hp0, zero_mul, map_zero]
      · obtain ⟨hne, hdeg_a⟩ := pyrNodeClause_poly_deg (R := R) v
        have hterm : polyDeg p + polyDeg axioms[j.val] ≤ π.deg := by
          have hsup := Finset.le_sup (f := fun m : Fin axioms.length =>
            let q := π.axPolys[m.val]'(by rw [π.axLen]; exact m.isLt)
            if q = 0 ∨ axioms[m.val] = 0 then 0 else polyDeg q + polyDeg axioms[m.val])
            (Finset.mem_univ j)
          have hcond : ¬ (p = 0 ∨ axioms[j.val] = 0) := by
            intro h; rcases h with h | h
            · exact hp0 h
            · exact hne (ha_eq ▸ h)
          have hle : (if p = 0 ∨ axioms[j.val] = 0 then 0
              else polyDeg p + polyDeg axioms[j.val]) ≤ π.deg :=
            le_trans hsup (le_max_left _ _)
          simpa [hcond] using hle
        rw [ha_eq] at hterm ⊢
        by_cases hlt_v : (pyrNodeOf v).r + 1 < k
        · simp only [hlt_v, ↓reduceIte] at hdeg_a
          have hcl : clausePoly R (pyrNodeClause v) =
              MvPolynomial.X (pyrIdx (pyrLeft (pyrNodeOf v) hlt_v)) *
              MvPolynomial.X (pyrIdx (pyrRight (pyrNodeOf v) hlt_v)) *
              (1 - MvPolynomial.X v) := by
            simp [pyrNodeClause, hlt_v, clausePoly, litPoly, mul_assoc]
          rw [hcl]
          exact pyrDesignEval_step_mul R p v hlt_v (by omega)
        · simp only [hlt_v, ↓reduceIte] at hdeg_a
          have hcl : clausePoly R (pyrNodeClause v) = 1 - MvPolynomial.X v := by
            simp [pyrNodeClause, hlt_v, clausePoly, litPoly]
          rw [hcl]
          exact pyrDesignEval_source_mul R p v hlt_v (by omega)
    · have hj_eq : j.val = pyrNumVars k := by omega
      have ha_eq : axioms[j.val] = MvPolynomial.X (pyrIdx (pyrApex hk)) := by
        simp only [axioms, pyramidCNF, hk, ↓reduceDIte, List.getElem_map]
        rw [List.getElem_append_right (by simp [hj_eq])]
        simp [hj_eq, clausePoly, litPoly]
      rw [ha_eq]
      exact pyrDesignEval_sink_mul R hk hd_lt p
  have h10 : (1 : R) = 0 := by
    calc (1 : R) = pyrDesignEval R k d 1 := (pyrDesignEval_one R k d).symm
      _ = pyrDesignEval R k d
            ((∑ j : Fin axioms.length,
                (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) +
             ∑ i : Fin (pyrNumVars k), π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
            rw [π.sum_eq_one]
      _ = 0 := by
            rw [map_add, map_sum, map_sum]
            simp only [hax_zero, pyrDesignEval_bool_mul, Finset.sum_const_zero, add_zero]
  exact one_ne_zero h10

/-- **Linear `Ω(√N)` Height Lower Bound for `IS01TreeRefutation p` on `pyramidCNF k` (All Primes `p`):**
for EVERY prime `p`, every `k ≥ 1`, and every `R : IS01TreeRefutation p (pyramidCNF k) h`,
we have `k ≤ 5 * h`. -/
theorem is01TreeRefutation_pyramid_linear_height_lb (p : Nat) [Fact p.Prime] {k h : Nat}
    (hk : 1 ≤ k) (R : IS01TreeRefutation p (pyramidCNF k) h) :
    k ≤ 5 * h := by
  obtain ⟨ref, hdeg⟩ := is01TreeRefutation_compiles_to_algNS R
  exact le_trans (pyramid_ns_linear_deg_lb (ZMod p) hk ref) hdeg

/-! ### Matching Degree-`≤ 3`, Linear-Size `PC_R` Refutation of `pyramidCNF k` -/

private theorem pcLinesAux_append_loc {R : Type} [CommRing R] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) R)) (s₁ s₂ : List (PCStep R n)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih => exact ih _

private theorem list_getD_append_left_mv {α : Type} (d : α) {xs ys : List α} {i : Nat}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

private theorem list_getD_append_eq_mv {α : Type} (d : α) (xs : List α) (y : α) :
    (xs ++ [y]).getD xs.length d = y := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

private theorem polySize_one_sub_X_le_loc {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polySize (1 - MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 2 := by
  rw [sub_eq_add_neg]
  refine le_trans (polySize_add_le 1 (-MvPolynomial.X v)) ?_
  rw [polySize_neg]
  have h1 : polySize (1 : MvPolynomial (Fin n) R) ≤ 1 := by
    dsimp only [polySize]
    have hs : (1 : MvPolynomial (Fin n) R).support ⊆ {0} := fun μ hμ =>
      Finset.mem_singleton.mpr (mem_support_one_eq_zero hμ)
    exact le_trans (Finset.card_le_card hs) (by simp)
  have hX : polySize (MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1 := by
    dsimp only [polySize, MvPolynomial.X]
    exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
  omega

private theorem polySize_X_mul_le_loc {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : MvPolynomial (Fin n) R) : polySize (MvPolynomial.X v * p) ≤ polySize p := by
  refine le_trans (polySize_mul_le _ _) ?_
  have hX : polySize (MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1 := by
    dsimp only [polySize, MvPolynomial.X]
    exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
  have hm := Nat.mul_le_mul_right (polySize p) hX
  simpa using hm

private structure PyrPCAcc (R : Type) [CommRing R] (k : Nat) (hk : 1 ≤ k) (m : Nat) where
  steps : List (PCStep R (pyrNumVars k))
  idxOf : Fin (pyrNumVars k) → Nat
  idx_lt : ∀ v : Fin (pyrNumVars k), pyrNumVars k - m ≤ v.val →
    idxOf v < (pcLines ((pyramidCNF k).map (clausePoly R)) steps).length
  idx_eq : ∀ v : Fin (pyrNumVars k), pyrNumVars k - m ≤ v.val →
    (pcLines ((pyramidCNF k).map (clausePoly R)) steps).getD (idxOf v) 0 = 1 - MvPolynomial.X v
  deg_le : ∀ p ∈ pcLines ((pyramidCNF k).map (clausePoly R)) steps, polyDeg p ≤ 3
  size_le : ((pcLines ((pyramidCNF k).map (clausePoly R)) steps).map polySize).sum ≤ 24 * m

private theorem pyrPCAcc_step (R : Type) [CommRing R] {k : Nat} (hk : 1 ≤ k) {m : Nat}
    (hm : m < pyrNumVars k) (acc : PyrPCAcc R k hk m) :
    Nonempty (PyrPCAcc R k hk (m + 1)) := by
  let N := pyrNumVars k
  let axioms := (pyramidCNF k).map (clausePoly R)
  let lines := pcLines axioms acc.steps
  let len := lines.length
  let v : Fin N := ⟨N - 1 - m, by omega⟩
  have hax_v : axioms.getD v.val 0 = clausePoly R (pyrNodeClause v) := by
    have hv_lt : v.val < axioms.length := by
      dsimp only [axioms]; rw [List.length_map, pyramidCNF_length hk]; exact Nat.lt_succ_of_lt v.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt, Option.getD_some]
    simp only [axioms, pyramidCNF, hk, ↓reduceDIte, List.getElem_map]
    have hv_ltN : v.val < pyrNumVars k := v.isLt
    rw [List.getElem_append_left (by simp [hv_ltN])]
    simp [hv_ltN]
  by_cases hlt : (pyrNodeOf v).r + 1 < k
  · let uL := pyrIdx (pyrLeft (pyrNodeOf v) hlt)
    let uR := pyrIdx (pyrRight (pyrNodeOf v) hlt)
    have hL_gt : v.val < uL.val := by
      have hv_eq : v.val = pyrRowStart (pyrNodeOf v).r + (pyrNodeOf v).c := by
        have := congrArg Fin.val (pyrIdx_pyrNodeOf v); exact this.symm
      have hL_eq : uL.val = pyrRowStart ((pyrNodeOf v).r + 1) + (pyrNodeOf v).c := rfl
      rw [hv_eq, hL_eq, pyrRowStart_succ]; omega
    have hR_gt : v.val < uR.val := by
      have hv_eq : v.val = pyrRowStart (pyrNodeOf v).r + (pyrNodeOf v).c := by
        have := congrArg Fin.val (pyrIdx_pyrNodeOf v); exact this.symm
      have hR_eq : uR.val = pyrRowStart ((pyrNodeOf v).r + 1) + ((pyrNodeOf v).c + 1) := rfl
      rw [hv_eq, hR_eq, pyrRowStart_succ]; omega
    have hv_val : v.val = pyrNumVars k - 1 - m := rfl
    have hL_lt := acc.idx_lt uL (by omega)
    have hR_lt := acc.idx_lt uR (by omega)
    have hL_eq := acc.idx_eq uL (by omega)
    have hR_eq := acc.idx_eq uR (by omega)
    let blk : List (PCStep R N) :=
      [.mulVar (acc.idxOf uR) uL,
       .lincomb 1 (acc.idxOf uL) 1 len,
       .mulVar (len + 1) v,
       .lincomb 1 (len + 1) (-1) (len + 2),
       .axiomStep v.val,
       .lincomb 1 (len + 3) 1 (len + 4)]
    let xL : MvPolynomial (Fin N) R := MvPolynomial.X uL
    let xR : MvPolynomial (Fin N) R := MvPolynomial.X uR
    let xv : MvPolynomial (Fin N) R := MvPolynomial.X v
    let p1 := xL * (1 - xR)
    let p2 := (1 - xL) + p1
    let p3 := xv * p2
    let p4 := p2 - p3
    let p5 := xL * xR * (1 - xv)
    let p6 := 1 - xv
    have hax_p5 : axioms.getD v.val 0 = p5 := by
      rw [hax_v]; simp [pyrNodeClause, hlt, clausePoly, litPoly, p5, xL, xR, xv, uL, uR, mul_assoc]
    have hlines' : pcLines axioms (acc.steps ++ blk) = lines ++ [p1, p2, p3, p4, p5, p6] := by
      dsimp only [pcLines] at lines ⊢
      rw [pcLinesAux_append_loc]
      change pcLinesAux axioms lines blk = _
      have he1 : pcEvalStep axioms lines (.mulVar (acc.idxOf uR) uL) = p1 := by
        dsimp only [pcEvalStep, lines, p1, xL, xR]; rw [hR_eq]
      let l1 := lines ++ [p1]
      have he2 : pcEvalStep axioms l1 (.lincomb 1 (acc.idxOf uL) 1 len) = p2 := by
        dsimp only [pcEvalStep, l1]
        rw [list_getD_append_left_mv 0 hL_lt, hL_eq, list_getD_append_eq_mv]
        simp [p2, xL]
      let l2 := l1 ++ [p2]
      have he3 : pcEvalStep axioms l2 (.mulVar (len + 1) v) = p3 := by
        dsimp only [pcEvalStep, l2]
        have hlen1 : len + 1 = l1.length := by simp [l1, len]
        rw [hlen1, list_getD_append_eq_mv]
      let l3 := l2 ++ [p3]
      have he4 : pcEvalStep axioms l3 (.lincomb 1 (len + 1) (-1) (len + 2)) = p4 := by
        dsimp only [pcEvalStep, l3]
        have hlen1 : len + 1 = l1.length := by simp [l1, len]
        have hlen2 : len + 2 = l2.length := by simp [l2, l1, len]
        rw [list_getD_append_left_mv 0 (by omega : len + 1 < l2.length), hlen1,
          list_getD_append_eq_mv, hlen2, list_getD_append_eq_mv]
        simp [p4, sub_eq_add_neg]
      let l4 := l3 ++ [p4]
      have he5 : pcEvalStep axioms l4 (.axiomStep v.val) = p5 := by
        dsimp only [pcEvalStep]; exact hax_p5
      let l5 := l4 ++ [p5]
      have he6 : pcEvalStep axioms l5 (.lincomb 1 (len + 3) 1 (len + 4)) = p6 := by
        dsimp only [pcEvalStep, l5]
        have hlen3 : len + 3 = l3.length := by simp [l3, l2, l1, len]
        have hlen4 : len + 4 = l4.length := by simp [l4, l3, l2, l1, len]
        rw [list_getD_append_left_mv 0 (by omega : len + 3 < l4.length), hlen3,
          list_getD_append_eq_mv, hlen4, list_getD_append_eq_mv]
        simp only [one_smul, p4, p3, p2, p1, p5, p6]; ring
      dsimp only [blk]
      rw [pcLinesAux, he1, pcLinesAux, he2, pcLinesAux, he3, pcLinesAux, he4,
        pcLinesAux, he5, pcLinesAux, he6, pcLinesAux]
      simp [l5, l4, l3, l2, l1]
    have hp1_d : polyDeg p1 ≤ 2 := by
      have := MvPolynomial.totalDegree_mul xL (1 - xR)
      have h1 := polyDeg_X_le (R := R) uL; have h2 := polyDeg_one_sub_X_le_loc (R := R) uR
      dsimp only [polyDeg, p1, xL, xR] at this h1 h2 ⊢; omega
    have hp2_d : polyDeg p2 ≤ 2 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ hp1_d)
      exact le_trans (polyDeg_one_sub_X_le_loc (R := R) uL) (by decide)
    have hp3_d : polyDeg p3 ≤ 3 := by
      have := MvPolynomial.totalDegree_mul xv p2
      have h1 := polyDeg_X_le (R := R) v
      dsimp only [polyDeg, p3, xv] at this h1 hp2_d ⊢; omega
    have hp4_d : polyDeg p4 ≤ 3 := by
      rw [show p4 = p2 + (-p3) from sub_eq_add_neg p2 p3]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (le_trans hp2_d (by decide)) ?_)
      have hneg : polyDeg (-p3) = polyDeg p3 := by
        dsimp only [polyDeg, MvPolynomial.totalDegree]
        have hs : (-p3).support = p3.support := by ext μ; simp [MvPolynomial.mem_support_iff]
        rw [hs]
      dsimp only [polyDeg] at hneg hp3_d ⊢; omega
    have hp5_d : polyDeg p5 ≤ 3 := by
      have h1 := MvPolynomial.totalDegree_mul (xL * xR) (1 - xv)
      have h2 := MvPolynomial.totalDegree_mul xL xR
      have ha := polyDeg_X_le (R := R) uL; have hb := polyDeg_X_le (R := R) uR
      have hc := polyDeg_one_sub_X_le_loc (R := R) v
      dsimp only [polyDeg, p5, xL, xR, xv] at h1 h2 ha hb hc ⊢; omega
    have hp6_d : polyDeg p6 ≤ 3 := le_trans (polyDeg_one_sub_X_le_loc (R := R) v) (by decide)
    have hp1_s : polySize p1 ≤ 2 := le_trans (polySize_X_mul_le_loc uL _) (polySize_one_sub_X_le_loc uR)
    have hp2_s : polySize p2 ≤ 4 := le_trans (polySize_add_le _ _)
      (Nat.add_le_add (polySize_one_sub_X_le_loc uL) hp1_s)
    have hp3_s : polySize p3 ≤ 4 := le_trans (polySize_X_mul_le_loc v p2) hp2_s
    have hp4_s : polySize p4 ≤ 8 := by
      rw [show p4 = p2 + (-p3) from sub_eq_add_neg p2 p3]
      refine le_trans (polySize_add_le _ _) ?_; rw [polySize_neg]; omega
    have hp5_s : polySize p5 ≤ 2 := by
      rw [show p5 = xL * (xR * (1 - xv)) by ring]
      exact le_trans (polySize_X_mul_le_loc uL _)
        (le_trans (polySize_X_mul_le_loc uR _) (polySize_one_sub_X_le_loc v))
    have hp6_s : polySize p6 ≤ 2 := polySize_one_sub_X_le_loc v
    refine ⟨{
      steps := acc.steps ++ blk
      idxOf := fun w => if w = v then len + 5 else acc.idxOf w
      idx_lt := fun w hw => by
        rw [hlines', List.length_append]; simp only [List.length_cons, List.length_nil]
        split_ifs with hwv
        · omega
        · have hw' : N - m ≤ w.val := by
            have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            dsimp only [v] at hne; omega
          have := acc.idx_lt w hw'
          dsimp only [lines, len, axioms] at *; omega
      idx_eq := fun w hw => by
        rw [hlines']
        split_ifs with hwv
        · subst hwv
          rw [show lines ++ [p1, p2, p3, p4, p5, p6] = (lines ++ [p1, p2, p3, p4, p5]) ++ [p6] by simp]
          have hlen5 : len + 5 = (lines ++ [p1, p2, p3, p4, p5]).length := by simp [len]
          rw [hlen5, list_getD_append_eq_mv]
        · have hw' : N - m ≤ w.val := by
            have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            dsimp only [v] at hne; omega
          rw [list_getD_append_left_mv 0 (acc.idx_lt w hw')]
          exact acc.idx_eq w hw'
      deg_le := fun p hp => by
        rw [hlines', List.mem_append] at hp
        rcases hp with h | h
        · exact acc.deg_le p h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      size_le := by
        rw [hlines', List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have := acc.size_le
        dsimp only [lines, axioms] at *; omega
    }⟩
  · -- Base vertex: 1 step `axiomStep v.val` gives `1 - X v` directly
    let p0 : MvPolynomial (Fin N) R := 1 - MvPolynomial.X v
    have hax_p0 : axioms.getD v.val 0 = p0 := by
      rw [hax_v]; simp [pyrNodeClause, hlt, clausePoly, litPoly, p0]
    have hlines' : pcLines axioms (acc.steps ++ [.axiomStep v.val]) = lines ++ [p0] := by
      dsimp only [pcLines] at lines ⊢
      rw [pcLinesAux_append_loc]
      change pcLinesAux axioms lines [.axiomStep v.val] = _
      rw [pcLinesAux, show pcEvalStep axioms lines (.axiomStep v.val) = p0 from hax_p0, pcLinesAux]
    refine ⟨{
      steps := acc.steps ++ [.axiomStep v.val]
      idxOf := fun w => if w = v then len else acc.idxOf w
      idx_lt := fun w hw => by
        rw [hlines', List.length_append, List.length_singleton]
        split_ifs with hwv
        · omega
        · have hw' : N - m ≤ w.val := by
            have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            dsimp only [v] at hne; omega
          have := acc.idx_lt w hw'
          dsimp only [lines, len, axioms] at *; omega
      idx_eq := fun w hw => by
        rw [hlines']
        split_ifs with hwv
        · subst hwv; rw [list_getD_append_eq_mv]
        · have hw' : N - m ≤ w.val := by
            have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            dsimp only [v] at hne; omega
          rw [list_getD_append_left_mv 0 (acc.idx_lt w hw')]
          exact acc.idx_eq w hw'
      deg_le := fun p hp => by
        rw [hlines', List.mem_append] at hp
        rcases hp with h | h
        · exact acc.deg_le p h
        · rcases List.mem_singleton.mp h with rfl
          exact le_trans (polyDeg_one_sub_X_le_loc (R := R) v) (by decide)
      size_le := by
        rw [hlines', List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have := acc.size_le; have hp0s := polySize_one_sub_X_le_loc (R := R) v
        dsimp only [lines, axioms, p0] at *; omega
    }⟩

/-- **Degree-`≤ 3`, Linear-Size `PC_R` Refutation of `pyramidCNF k` (`pyramid_pc_deg3_linear_size`):**
over EVERY commutative ring `R` and every `k ≥ 1`, `pyramidCNF k` has a dynamic Polynomial Calculus
refutation of constant degree `≤ 3` and linear monomial size `≤ 24 * pyrNumVars k + 4`. -/
theorem pyramid_pc_deg3_linear_size (R : Type) [CommRing R] {k : Nat} (hk : 1 ≤ k) :
    ∃ π : PCProof R ((pyramidCNF k).map (clausePoly R)),
      π.deg ≤ 3 ∧ π.size ≤ 24 * pyrNumVars k + 4 := by
  have hbuild : ∀ m : Nat, m ≤ pyrNumVars k → Nonempty (PyrPCAcc R k hk m) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨{
          steps := []
          idxOf := fun _ => 0
          idx_lt := fun v hv => by omega
          idx_eq := fun v hv => by omega
          deg_le := fun _ h => by cases h
          size_le := by simp [pcLines, pcLinesAux]
        }⟩
    | succ m ih =>
        intro hm
        obtain ⟨acc⟩ := ih (by omega)
        exact pyrPCAcc_step R hk (by omega) acc
  obtain ⟨acc⟩ := hbuild (pyrNumVars k) (Nat.le_refl _)
  let axioms := (pyramidCNF k).map (clausePoly R)
  let lines := pcLines axioms acc.steps
  let apexVar := pyrIdx (pyrApex hk)
  have hapex_lt : acc.idxOf apexVar < lines.length := acc.idx_lt apexVar (by omega)
  have hapex_eq : lines.getD (acc.idxOf apexVar) 0 = 1 - MvPolynomial.X apexVar :=
    acc.idx_eq apexVar (by omega)
  have hax_sink : axioms.getD (pyrNumVars k) 0 = MvPolynomial.X apexVar := by
    have hlt : pyrNumVars k < axioms.length := by
      dsimp only [axioms]; rw [List.length_map, pyramidCNF_length hk]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [axioms, pyramidCNF, hk, ↓reduceDIte, List.getElem_map]
    rw [List.getElem_append_right (by simp)]
    simp [clausePoly, litPoly, apexVar]
  let finSteps := acc.steps ++ [.axiomStep (pyrNumVars k), .lincomb 1 (acc.idxOf apexVar) 1 lines.length]
  have hlines_fin : pcLines axioms finSteps = lines ++ [MvPolynomial.X apexVar, 1] := by
    dsimp only [finSteps, pcLines] at lines ⊢
    rw [pcLinesAux_append_loc]
    change pcLinesAux axioms lines [.axiomStep (pyrNumVars k), .lincomb 1 (acc.idxOf apexVar) 1 lines.length] = _
    rw [pcLinesAux, show pcEvalStep axioms lines (.axiomStep (pyrNumVars k)) = MvPolynomial.X apexVar from hax_sink]
    rw [pcLinesAux, show pcEvalStep axioms (lines ++ [MvPolynomial.X apexVar])
        (.lincomb 1 (acc.idxOf apexVar) 1 lines.length) = 1 by
      dsimp only [pcEvalStep]
      rw [list_getD_append_left_mv 0 hapex_lt, hapex_eq, list_getD_append_eq_mv]
      simp only [one_smul]; ring]
    rw [pcLinesAux]; simp
  let π : PCProof R axioms :=
    { steps := finSteps
      last_one := by
        rw [hlines_fin, show lines ++ [MvPolynomial.X apexVar, 1] =
          (lines ++ [MvPolynomial.X apexVar]) ++ [1] by simp, List.getLast?_append_of_ne_nil]
        · rfl
        · simp }
  refine ⟨π, ?_, ?_⟩
  · dsimp only [PCProof.deg, π]
    rw [hlines_fin]
    refine list_foldl_max_le_of_all _ 0 3 (Nat.zero_le 3) fun d hd => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    rcases List.mem_append.mp hp with h1 | h2
    · exact acc.deg_le p h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact le_trans (polyDeg_X_le (R := R) apexVar) (by decide)
      · simp [polyDeg]
  · dsimp only [PCProof.size, π]
    rw [hlines_fin, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hX : polySize (MvPolynomial.X apexVar : MvPolynomial (Fin (pyrNumVars k)) R) ≤ 1 := by
      dsimp only [polySize, MvPolynomial.X]
      exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
    have h1 : polySize (1 : MvPolynomial (Fin (pyrNumVars k)) R) ≤ 1 := by
      dsimp only [polySize]
      have hs : (1 : MvPolynomial (Fin (pyrNumVars k)) R).support ⊆ {0} := fun μ hμ =>
        Finset.mem_singleton.mpr (mem_support_one_eq_zero hμ)
      exact le_trans (Finset.card_le_card hs) (by simp)
    have := acc.size_le
    dsimp only [lines, axioms] at *; omega

end PNP.IS01NullstellensatzOverAC0Trees
