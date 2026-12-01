/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import PNP.BoundedDepthFregeAndInterpolation
import PNP.PudlakRealMonotoneCore
import PNP.MonotoneUnsatCertificateCore
import PNP.CuttingPlanesRealInterpolationCore
import PNP.StabbingPlanesCore
import PNP.StabbingPlanesLowerBounds
import PNP.DisjunctiveCuttingPlanesCore

/-!
# Krajíček (1998) Feasible Interpolation for Disjunctive & Tree-Like Cutting Planes

This module formalizes feasible interpolation for bounded-width Disjunctive Cutting Planes
`R_k(CP)` and tree-like `Tree-R(CP)` over split CNFs `S : SplitCNF nA nB nZ`:

1. **Bounded-Width `R_k(CP)` Monotone Feasible Interpolation (Krajíček 1998):**
   Given a `BoundedWidthRCPProof k S.toCNF` with shared variables `Z` appearing monotonically
   (`S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S`), dynamic programming over bounded `X`-evaluation
   tuples `b ∈ [-W_X, W_X]^Γ` compiles the refutation into a well-formed monotone Boolean circuit
   `MonotoneCircuit nZ` — and via `monotoneCircuitToReal` into an `AllBinaryMRC`
   `MonotoneRealCircuit nZ` — of size
   `(max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 + 2 * (2 * W + 1) ^ (k + 1)) * L`
   (with `W := π.toRCPProof.unarySize`). Hence `Unary-R_k(CP)` admits polynomial-size monotone
   real (and Boolean) interpolants whenever `k = O(1)` (and subexponential / quasipolynomial
   interpolants for sublinear width `k`).

2. **`Tree-R(CP)` Communication & Split-Separated Monotone Real Interpolation:**
   By simulating `Tree-R(CP)` in Stabbing Planes (`treeRCPProofToSP`) — introduced by
   Beame–Fleming–Impagliazzo–Kolokolova–Pankratov–Pitassi–Robere (*ITCS 2018*) and
   Fleming–Pankratov–Pitassi–Robere (*J. ACM* 2022, `doi:10.1145/3486680`) — every
   `TreeRCPProof` yields a `RealCommProtocol`, a balanced `treeRCPMaxWidth π.tree * (2 * Nat.log2 π.size)`-depth
   communication protocol via `axCount`-centroid splitting, and (when split-separated) an
   arbitrary-weight `AllBinaryMRC` `MonotoneRealCircuit nZ` of size
   `≤ 8 * (4 + maxZLiterals S.clausesA) * π.size`.
-/

set_option autoImplicit false

namespace PNP.ResCPFeasibleInterpolationCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.CuttingPlanesRealInterpolationCore
open PNP.StabbingPlanes
open PNP.DisjunctiveCuttingPlanes

/-! ## Section 1: Krajíček (1998) Monotone Feasible Interpolation for Bounded-Width `R_k(CP)` -/

/-! ### Part 1A: Prefix `X`-Weight, Grid Encoding, and `lhsX`/`lhsY`/`lhsZ` Algebra -/

/-- Sum of absolute coefficients of `X`-block variables (`i < nA`) in `l`. -/
def lineqXWeight {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) : Nat :=
  (List.finRange nA).foldl (fun acc i => acc + (l.coeffs (splitVarX nA nB nZ i)).natAbs) 0

/-- Sum of absolute coefficients of `Y`-block variables (`nA ≤ v < nA + nB`) in `l`. -/
def lineqYWeight {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) : Nat :=
  (List.finRange nB).foldl (fun acc j => acc + (l.coeffs (splitVarY nA nB nZ j)).natAbs) 0

private theorem foldl_nat_add_init {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], _ => (Nat.add_zero _).symm
  | x :: xs, init => by
      dsimp only [List.foldl_cons]
      rw [foldl_nat_add_init f xs (init + f x), foldl_nat_add_init f xs (0 + f x),
        Nat.zero_add, Nat.add_assoc]

private theorem foldl_nat_add_le_base {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => acc + f x) init
  | [], _ => Nat.le_refl _
  | x :: xs, init =>
      Nat.le_trans (Nat.le_add_right _ _) (foldl_nat_add_le_base f xs (init + f x))

private theorem foldl_finRange_eq_range (g : Nat → Nat) :
    ∀ (m : Nat) (init : Nat),
      (List.finRange m).foldl (fun acc i => acc + g i.val) init =
      (List.range m).foldl (fun acc k => acc + g k) init := by
  intro m init
  induction m generalizing init with
  | zero => rfl
  | succ m ih =>
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hcast : (fun acc (i : Fin m) => acc + g (Fin.castSucc i).val) =
          (fun acc (i : Fin m) => acc + g i.val) := rfl
      rw [hcast, ih init]
      rfl

private theorem foldl_range_mono (g : Nat → Nat) (a b init : Nat) :
    (List.range a).foldl (fun acc k => acc + g k) init ≤
    (List.range (a + b)).foldl (fun acc k => acc + g k) init := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [← Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem foldl_finRange_shift {a b : Nat} (g : Nat → Nat) (init : Nat) :
    (List.finRange b).foldl (fun acc (j : Fin b) => acc + g (a + j.val)) init ≤
    (List.finRange (a + b)).foldl (fun acc (i : Fin (a + b)) => acc + g i.val) init := by
  induction b generalizing init with
  | zero => simp [foldl_nat_add_le_base]
  | succ b ih =>
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
      have hl := ih init
      rw [← Nat.add_assoc, List.finRange_succ_last, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.foldl_map]
      exact Nat.add_le_add hl (Nat.le_refl _)

/-- `lineqXWeight l` is at most `cplineqUnaryWeight l`. -/
theorem lineqXWeight_le_unaryWeight {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) :
    lineqXWeight l ≤ cplineqUnaryWeight l := by
  let g : Nat → Nat := fun k => if h : k < nA + nB + nZ then (l.coeffs ⟨k, h⟩).natAbs else 0
  have h1 : lineqXWeight l = (List.finRange nA).foldl (fun acc i => acc + g i.val) 0 := by
    dsimp only [lineqXWeight]
    congr 1; funext acc i
    dsimp only [g, splitVarX]
    have hi : i.val < nA + nB + nZ := by omega
    simp only [hi, ↓reduceDIte]
  have h2 : (List.finRange (nA + nB + nZ)).foldl (fun acc v => acc + (l.coeffs v).natAbs)
      (l.rhs.natAbs + 1) =
      (List.finRange (nA + nB + nZ)).foldl (fun acc v => acc + g v.val) (l.rhs.natAbs + 1) := by
    congr 1; funext acc v
    dsimp only [g]
    simp only [v.isLt, ↓reduceDIte, Fin.eta]
  rw [h1]
  dsimp only [cplineqUnaryWeight]
  rw [h2, foldl_finRange_eq_range g nA 0, foldl_finRange_eq_range g (nA + nB + nZ) (l.rhs.natAbs + 1),
    foldl_nat_add_init g (List.range (nA + nB + nZ)) (l.rhs.natAbs + 1)]
  have hmono := foldl_range_mono g nA (nB + nZ) 0
  rw [← Nat.add_assoc] at hmono
  exact Nat.le_trans hmono (Nat.le_add_left _ _)

/-- `lineqYWeight l` is at most `cplineqUnaryWeight l`. -/
theorem lineqYWeight_le_unaryWeight {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) :
    lineqYWeight l ≤ cplineqUnaryWeight l := by
  let g : Nat → Nat := fun k => if h : k < nA + nB + nZ then (l.coeffs ⟨k, h⟩).natAbs else 0
  have h1 : lineqYWeight l =
      (List.finRange nB).foldl (fun acc (j : Fin nB) => acc + g (nA + j.val)) 0 := by
    dsimp only [lineqYWeight]
    congr 1; funext acc j
    dsimp only [g, splitVarY]
    have hj : nA + j.val < nA + nB + nZ := by omega
    simp only [hj, ↓reduceDIte]
  have h2 : (List.finRange (nA + nB + nZ)).foldl (fun acc v => acc + (l.coeffs v).natAbs)
      (l.rhs.natAbs + 1) =
      (List.finRange (nA + nB + nZ)).foldl (fun acc v => acc + g v.val) (l.rhs.natAbs + 1) := by
    congr 1; funext acc v
    dsimp only [g]
    simp only [v.isLt, ↓reduceDIte, Fin.eta]
  rw [h1]
  dsimp only [cplineqUnaryWeight]
  rw [h2]
  have hshift := foldl_finRange_shift (a := nA) (b := nB) g 0
  rw [foldl_finRange_eq_range g (nA + nB) 0] at hshift
  rw [foldl_finRange_eq_range g (nA + nB + nZ) (l.rhs.natAbs + 1),
    foldl_nat_add_init g (List.range (nA + nB + nZ)) (l.rhs.natAbs + 1)]
  exact Nat.le_trans hshift (Nat.le_trans (foldl_range_mono g (nA + nB) nZ 0) (Nat.le_add_left _ _))

/-- Maximum unary weight among all `CPLineq`s appearing explicitly in an `RCPStep`. -/
def rcpStepMaxUnaryWeight {n : Nat} : RCPStep n → Nat
  | .axClause c => cplineqUnaryWeight (clauseToCPLineq c)
  | .axNonneg v => cplineqUnaryWeight (spBoxNonneg v)
  | .axUpper v => cplineqUnaryWeight (spBoxUpper v)
  | .axSplit q => max (cplineqUnaryWeight q) (cplineqUnaryWeight (negSlab q))
  | .weaken _ target => target.foldl (fun m l => max m (cplineqUnaryWeight l)) 0
  | .elimContra _ l target =>
      max (cplineqUnaryWeight l) (target.foldl (fun m r => max m (cplineqUnaryWeight r)) 0)
  | .add _ _ l₁ l₂ target =>
      max (cplineqUnaryWeight l₁) (max (cplineqUnaryWeight l₂)
        (max (cplineqUnaryWeight (l₁.add l₂))
          (target.foldl (fun m r => max m (cplineqUnaryWeight r)) 0)))
  | .scale k _ l target =>
      max (cplineqUnaryWeight l) (max (cplineqUnaryWeight (l.scale k))
        (target.foldl (fun m r => max m (cplineqUnaryWeight r)) 0))
  | .div d _ l target =>
      max (cplineqUnaryWeight l) (max (cplineqUnaryWeight (l.div d))
        (target.foldl (fun m r => max m (cplineqUnaryWeight r)) 0))
  | .cut _ _ q target =>
      max (cplineqUnaryWeight q) (max (cplineqUnaryWeight (negSlab q))
        (target.foldl (fun m r => max m (cplineqUnaryWeight r)) 0))

private theorem mem_foldl_max_le {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      init ≤ xs.foldl (fun m x => max m (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun m y => max m (f y)) init
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | x :: xs, init => by
      have ih := mem_foldl_max_le f xs (max init (f x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih.1
      · exact ih.2 y hmem

/-- Every step's `rcpStepMaxUnaryWeight` is bounded by `s.unarySize`. -/
theorem rcpStepMaxUnaryWeight_le_unarySize {n : Nat} (s : RCPStep n) :
    rcpStepMaxUnaryWeight s ≤ s.unarySize := by
  have hstep : ∀ (xs : List (CPLineq n)),
      xs.foldl (fun m l => max m (cplineqUnaryWeight l)) 0 ≤
      xs.foldl (fun acc l => acc + cplineqUnaryWeight l) 0 := by
    suffices ∀ (ys : List (CPLineq n)) (a b : Nat), a ≤ b →
        ys.foldl (fun m l => max m (cplineqUnaryWeight l)) a ≤
        ys.foldl (fun acc l => acc + cplineqUnaryWeight l) b from fun xs => this xs 0 0 (Nat.le_refl 0)
    intro ys; induction ys with
    | nil => exact fun _ _ h => h
    | cons y ys ih =>
        intro a b hab
        exact ih _ _ (max_le (Nat.le_trans hab (Nat.le_add_right _ _))
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.add_le_add_right hab _)))
  cases s with
  | axClause _ | axNonneg _ | axUpper _ | axSplit _ => dsimp [rcpStepMaxUnaryWeight, RCPStep.unarySize]; omega
  | weaken _ target => exact Nat.le_trans (hstep target) (Nat.le_add_left _ _)
  | elimContra _ _ target =>
      dsimp only [rcpStepMaxUnaryWeight, RCPStep.unarySize]
      exact max_le (by omega) (Nat.le_trans (hstep target) (Nat.le_add_left _ _))
  | add _ _ _ _ target =>
      dsimp only [rcpStepMaxUnaryWeight, RCPStep.unarySize]
      exact max_le (by omega)
        (max_le (by omega) (max_le (by omega) (Nat.le_trans (hstep target) (Nat.le_add_left _ _))))
  | scale _ _ _ target | div _ _ _ target | cut _ _ _ target =>
      dsimp only [rcpStepMaxUnaryWeight, RCPStep.unarySize]
      exact max_le (by omega) (max_le (by omega) (Nat.le_trans (hstep target) (Nat.le_add_left _ _)))

/-- Predicate stating that every inequality appearing in `s` (including cut/premise inequalities)
has unary weight at most `W`. -/
def rcpStepHasWeightBound {n : Nat} (W : Nat) (s : RCPStep n) : Prop :=
  rcpStepMaxUnaryWeight s ≤ W

/-- Predicate stating that every step in an `RCPProof` has unary weight at most `W`. -/
def rcpProofHasWeightBound {n : Nat} {cnf : CNF n} (W : Nat) (π : RCPProof cnf) : Prop :=
  ∀ s ∈ π.steps, rcpStepMaxUnaryWeight s ≤ W

/-- Every `RCPProof` trivially satisfies `rcpProofHasWeightBound π.unarySize`. -/
theorem rcpProof_hasWeightBound_unarySize {n : Nat} {cnf : CNF n} (π : RCPProof cnf) :
    rcpProofHasWeightBound π.unarySize π := by
  intro s hs
  suffices h : ∀ (xs : List (RCPStep n)) (init : Nat),
      s ∈ xs → rcpStepMaxUnaryWeight s ≤ xs.foldl (fun acc t => acc + t.unarySize) init from
    h π.steps 0 hs
  intro xs
  induction xs with
  | nil => intro _ hmem; cases hmem
  | cons t ts ih =>
      intro init hmem
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact Nat.le_trans (rcpStepMaxUnaryWeight_le_unarySize s)
          (Nat.le_trans (Nat.le_add_left _ _) (foldl_nat_add_le_base _ ts _))
      · exact ih (init + t.unarySize) hmem'

private theorem intSum_zero_local {α : Type} :
    ∀ {l : List α} {f : α → Int}, (∀ a ∈ l, f a = 0) → intSum l f = 0
  | [], _, _ => intSum_nil _
  | a :: xs, f, h => by
      rw [intSum_cons, h a List.mem_cons_self,
        intSum_zero_local (fun x hx => h x (List.mem_cons_of_mem _ hx)), Int.zero_add]

private theorem abs_intSum_bool_le {α : Type} (xs : List α) (p : α → Bool) (f : α → Int) :
    Int.natAbs (intSum xs (fun i => if p i then f i else 0)) ≤
      xs.foldl (fun acc i => acc + (f i).natAbs) 0 := by
  suffices ∀ (initSum : Int) (initNat : Nat),
      initSum.natAbs ≤ initNat →
      (xs.foldl (fun acc i => acc + if p i then f i else 0) initSum).natAbs ≤
      xs.foldl (fun acc i => acc + (f i).natAbs) initNat by
    exact this 0 0 (Nat.le_refl 0)
  induction xs with
  | nil => intro _ _ h; exact h
  | cons x xs ih =>
      intro initSum initNat h
      dsimp only [List.foldl_cons]
      apply ih
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega

/-- Absolute `lhsX l x` is bounded by `(lineqXWeight l : Int)`. -/
theorem lhsX_abs_le_lineqXWeight {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ))
    (x : Assignment nA) :
    -(lineqXWeight l : Int) ≤ lhsX l x ∧ lhsX l x ≤ (lineqXWeight l : Int) := by
  have h := abs_intSum_bool_le (List.finRange nA) x (fun i => l.coeffs (splitVarX nA nB nZ i))
  change (lhsX l x).natAbs ≤ lineqXWeight l at h
  omega

/-- Absolute `lhsY l y` is bounded by `(lineqYWeight l : Int)`. -/
theorem lhsY_abs_le_lineqYWeight {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ))
    (y : Assignment nB) :
    -(lineqYWeight l : Int) ≤ lhsY l y ∧ lhsY l y ≤ (lineqYWeight l : Int) := by
  have h := abs_intSum_bool_le (List.finRange nB) y (fun j => l.coeffs (splitVarY nA nB nZ j))
  change (lhsY l y).natAbs ≤ lineqYWeight l at h
  omega

private theorem lhsX_negSlab {nA nB nZ : Nat} (q : CPLineq (nA + nB + nZ)) (x : Assignment nA) :
    lhsX (negSlab q) x = -lhsX q x := by
  dsimp only [lhsX, negSlab]; rw [← intSum_neg]; exact intSum_congr fun i _ => by cases x i <;> simp

private theorem lhsY_negSlab {nA nB nZ : Nat} (q : CPLineq (nA + nB + nZ)) (y : Assignment nB) :
    lhsY (negSlab q) y = -lhsY q y := by
  dsimp only [lhsY, negSlab]; rw [← intSum_neg]; exact intSum_congr fun j _ => by cases y j <;> simp

private theorem lhsZ_negSlab {nA nB nZ : Nat} (q : CPLineq (nA + nB + nZ)) (z : Assignment nZ) :
    lhsZ (negSlab q) z = -lhsZ q z := by
  dsimp only [lhsZ, negSlab]; rw [← intSum_neg]; exact intSum_congr fun k _ => by cases z k <;> simp

private theorem lhsX_add {nA nB nZ : Nat} (l₁ l₂ : CPLineq (nA + nB + nZ)) (x : Assignment nA) :
    lhsX (l₁.add l₂) x = lhsX l₁ x + lhsX l₂ x := by
  dsimp only [lhsX, CPLineq.add]; rw [← intSum_add]; exact intSum_congr fun i _ => by cases x i <;> simp

private theorem lhsY_add {nA nB nZ : Nat} (l₁ l₂ : CPLineq (nA + nB + nZ)) (y : Assignment nB) :
    lhsY (l₁.add l₂) y = lhsY l₁ y + lhsY l₂ y := by
  dsimp only [lhsY, CPLineq.add]; rw [← intSum_add]; exact intSum_congr fun j _ => by cases y j <;> simp

private theorem lhsZ_add {nA nB nZ : Nat} (l₁ l₂ : CPLineq (nA + nB + nZ)) (z : Assignment nZ) :
    lhsZ (l₁.add l₂) z = lhsZ l₁ z + lhsZ l₂ z := by
  dsimp only [lhsZ, CPLineq.add]; rw [← intSum_add]; exact intSum_congr fun k _ => by cases z k <;> simp

private theorem lhsX_scale {nA nB nZ : Nat} (k : Nat) (l : CPLineq (nA + nB + nZ)) (x : Assignment nA) :
    lhsX (l.scale k) x = (k : Int) * lhsX l x := by
  dsimp only [lhsX, CPLineq.scale]; rw [intSum_mul_left]; exact intSum_congr fun i _ => by cases x i <;> simp

private theorem lhsY_scale {nA nB nZ : Nat} (k : Nat) (l : CPLineq (nA + nB + nZ)) (y : Assignment nB) :
    lhsY (l.scale k) y = (k : Int) * lhsY l y := by
  dsimp only [lhsY, CPLineq.scale]; rw [intSum_mul_left]; exact intSum_congr fun j _ => by cases y j <;> simp

private theorem lhsZ_scale {nA nB nZ : Nat} (k : Nat) (l : CPLineq (nA + nB + nZ)) (z : Assignment nZ) :
    lhsZ (l.scale k) z = (k : Int) * lhsZ l z := by
  dsimp only [lhsZ, CPLineq.scale]; rw [intSum_mul_left]; exact intSum_congr fun i _ => by cases z i <;> simp

private theorem lhsX_div_mul {nA nB nZ : Nat} {d : Nat} {l : CPLineq (nA + nB + nZ)}
    (hdiv : cplineqDivisible d l = true) (x : Assignment nA) :
    (d : Int) * lhsX (l.div d) x = lhsX l x := by
  dsimp only [lhsX, CPLineq.div]; rw [intSum_mul_left]
  exact intSum_congr fun i _ => by
    cases x i
    · simp
    · simp only [↓reduceIte]; have hm := (cplineqDivisible_iff d l).mp hdiv (splitVarX nA nB nZ i)
      have he := Int.mul_ediv_add_emod (l.coeffs (splitVarX nA nB nZ i)) (d : Int); omega

private theorem lhsY_div_mul {nA nB nZ : Nat} {d : Nat} {l : CPLineq (nA + nB + nZ)}
    (hdiv : cplineqDivisible d l = true) (y : Assignment nB) :
    (d : Int) * lhsY (l.div d) y = lhsY l y := by
  dsimp only [lhsY, CPLineq.div]; rw [intSum_mul_left]
  exact intSum_congr fun j _ => by
    cases y j
    · simp
    · simp only [↓reduceIte]; have hm := (cplineqDivisible_iff d l).mp hdiv (splitVarY nA nB nZ j)
      have he := Int.mul_ediv_add_emod (l.coeffs (splitVarY nA nB nZ j)) (d : Int); omega

private theorem lhsZ_div_mul {nA nB nZ : Nat} {d : Nat} {l : CPLineq (nA + nB + nZ)}
    (hdiv : cplineqDivisible d l = true) (z : Assignment nZ) :
    (d : Int) * lhsZ (l.div d) z = lhsZ l z := by
  dsimp only [lhsZ, CPLineq.div]; rw [intSum_mul_left]
  exact intSum_congr fun k _ => by
    cases z k
    · simp
    · simp only [↓reduceIte]; have hm := (cplineqDivisible_iff d l).mp hdiv (splitVarZ nA nB nZ k)
      have he := Int.mul_ediv_add_emod (l.coeffs (splitVarZ nA nB nZ k)) (d : Int); omega

private theorem mul_lt_of_lt_ceilDiv {m r : Int} {d : Nat} (hd : 0 < d)
    (hm : m < ceilDiv r d) : (d : Int) * m < r := by
  by_contra hge
  have hle : r ≤ (d : Int) * m := by omega
  have hneg : (d : Int) * (-m) ≤ -r := by
    have hmul : (d : Int) * (-m) = -((d : Int) * m) := Int.mul_neg (d : Int) m
    omega
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have hd0 : (d : Int) ≠ 0 := by omega
  have he : -m ≤ (-r) / (d : Int) := by
    have h1 := Int.ediv_le_ediv hd_pos hneg
    rwa [Int.mul_ediv_cancel_left _ hd0] at h1
  dsimp only [ceilDiv] at hm
  omega

private theorem lhsY_zero_of_isAClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hc : isAClause nA nB nZ c = true) (y : Assignment nB) :
    lhsY (clauseToCPLineq c) y = 0 := by
  dsimp only [lhsY, clauseToCPLineq]
  apply intSum_zero_local
  intro j _
  cases y j
  · rfl
  · simp only [↓reduceIte]
    apply intSum_zero_local
    intro l hl
    have hl' := List.all_eq_true.mp hc l hl
    dsimp only [isVarY] at hl'
    have hne : (l.var == splitVarY nA nB nZ j) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      rw [heq] at hl'
      dsimp only [splitVarY] at hl'
      have h1 : nA ≤ nA + j.val := Nat.le_add_right _ _
      have h2 : nA + j.val < nA + nB := Nat.add_lt_add_left j.isLt nA
      simp [h1, h2] at hl'
    simp [hne]

private theorem lhsX_zero_of_isBClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hc : isBClause nA nB nZ c = true) (x : Assignment nA) :
    lhsX (clauseToCPLineq c) x = 0 := by
  dsimp only [lhsX, clauseToCPLineq]
  apply intSum_zero_local
  intro i _
  cases x i
  · rfl
  · simp only [↓reduceIte]
    apply intSum_zero_local
    intro l hl
    have hl' := List.all_eq_true.mp hc l hl
    dsimp only [isVarX] at hl'
    have hne : (l.var == splitVarX nA nB nZ i) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      rw [heq] at hl'
      dsimp only [splitVarX] at hl'
      simp [i.isLt] at hl'
    simp [hne]

private theorem lhsY_zero_of_boxX {nA nB nZ : Nat} {v : Fin (nA + nB + nZ)}
    (hv : v.val < nA) (y : Assignment nB) :
    lhsY (spBoxNonneg v) y = 0 ∧ lhsY (spBoxUpper v) y = 0 := by
  have hne : ∀ j : Fin nB, (splitVarY nA nB nZ j == v) = false := fun j => by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg Fin.val heq
    dsimp [splitVarY] at this; omega
  refine ⟨?_, ?_⟩ <;>
  · dsimp only [lhsY, spBoxNonneg, spBoxUpper]
    apply intSum_zero_local; intro j _; cases y j <;> simp [hne j]

private theorem lhsZ_zero_of_boxX {nA nB nZ : Nat} {v : Fin (nA + nB + nZ)}
    (hv : v.val < nA) (z : Assignment nZ) :
    lhsZ (spBoxNonneg v) z = 0 ∧ lhsZ (spBoxUpper v) z = 0 := by
  have hne : ∀ k : Fin nZ, (splitVarZ nA nB nZ k == v) = false := fun k => by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg Fin.val heq
    dsimp [splitVarZ] at this; omega
  refine ⟨?_, ?_⟩ <;>
  · dsimp only [lhsZ, spBoxNonneg, spBoxUpper]
    apply intSum_zero_local; intro k _; cases z k <;> simp [hne k]

private theorem lhsX_zero_of_boxYZ {nA nB nZ : Nat} {v : Fin (nA + nB + nZ)}
    (hv : nA ≤ v.val) (x : Assignment nA) :
    lhsX (spBoxNonneg v) x = 0 ∧ lhsX (spBoxUpper v) x = 0 := by
  have hne : ∀ i : Fin nA, (splitVarX nA nB nZ i == v) = false := fun i => by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg Fin.val heq
    dsimp [splitVarX] at this; omega
  refine ⟨?_, ?_⟩ <;>
  · dsimp only [lhsX, spBoxNonneg, spBoxUpper]
    apply intSum_zero_local; intro i _; cases x i <;> simp [hne i]

/-! ### Part 1B: Grid Tuple Enumeration and Monotone Threshold DP for `Z`-Clauses -/

/-- Grid alphabet size `2 * W_X + 1` covering the integer interval `[-W_X, W_X]`. -/
def gridBase (W_X : Nat) : Nat := 2 * W_X + 1

/-- Map grid index `idx < 2 * W_X + 1` to integer `(idx : Int) - (W_X : Int)`. -/
def gridVal (W_X idx : Nat) : Int := (idx : Int) - (W_X : Int)

/-- Map integer `a` to grid index `(a + (W_X : Int)).toNat`. -/
def valToGrid (W_X : Nat) (a : Int) : Nat := (a + (W_X : Int)).toNat

/-- Predicate checking that every entry of `b : List Int` lies in `[-W_X, W_X]`. -/
def InGridRange (W_X : Nat) (b : List Int) : Prop :=
  ∀ a ∈ b, -(W_X : Int) ≤ a ∧ a ≤ (W_X : Int)

private theorem valToGrid_lt {W_X : Nat} {a : Int}
    (ha : -(W_X : Int) ≤ a ∧ a ≤ (W_X : Int)) : valToGrid W_X a < gridBase W_X := by
  dsimp only [valToGrid, gridBase]; omega

private theorem gridVal_valToGrid {W_X : Nat} {a : Int}
    (ha : -(W_X : Int) ≤ a ∧ a ≤ (W_X : Int)) : gridVal W_X (valToGrid W_X a) = a := by
  dsimp only [gridVal, valToGrid]; omega

private theorem gridVal_inRange {W_X idx : Nat} (hidx : idx < gridBase W_X) :
    -(W_X : Int) ≤ gridVal W_X idx ∧ gridVal W_X idx ≤ (W_X : Int) := by
  dsimp only [gridVal, gridBase] at hidx ⊢; omega

/-- Base-`(2 * W_X + 1)` index encoding of a tuple `b : List Int`. -/
def encodeTuple (W_X : Nat) : List Int → Nat
  | [] => 0
  | a :: rest => valToGrid W_X a + gridBase W_X * encodeTuple W_X rest

/-- Enumerate all tuples of length `r` over `[-W_X, W_X]`. -/
def allTuples (W_X : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | r + 1 =>
      (allTuples W_X r).flatMap fun rest =>
        (List.range (gridBase W_X)).map fun idx => gridVal W_X idx :: rest

private theorem getD_flatMap_const {α β : Type} (f : α → List β) (B : Nat) (dft : β)
    (hlen : ∀ x, (f x).length = B) :
    ∀ (xs : List α) (k j : Nat), j < B →
      (xs.flatMap f).getD (k * B + j) dft = match xs[k]? with | none => dft | some x => (f x).getD j dft
  | [], _, _, _ => by simp [List.flatMap_nil]
  | x :: xs, k, j, hj => by
      rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
      cases k with
      | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero]
          rw [List.getElem?_append_left (by rw [hlen x]; exact hj), List.getD_eq_getElem?_getD]
      | succ k' =>
          have hge : (f x).length ≤ (k' + 1) * B + j := by rw [hlen x, Nat.succ_mul]; omega
          rw [List.getElem?_append_right hge, hlen x,
            show (k' + 1) * B + j - B = k' * B + j by rw [Nat.succ_mul]; omega,
            List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
          exact getD_flatMap_const f B dft hlen xs k' j hj

private theorem length_flatMap_const {α β : Type} (f : α → List β) (B : Nat)
    (hlen : ∀ x, (f x).length = B) :
    ∀ (xs : List α), (xs.flatMap f).length = xs.length * B
  | [] => by simp
  | x :: xs => by
      rw [List.flatMap_cons, List.length_append, hlen x, length_flatMap_const f B hlen xs,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem allTuples_length (W_X r : Nat) :
    (allTuples W_X r).length = (gridBase W_X) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      dsimp only [allTuples]
      rw [length_flatMap_const _ (gridBase W_X) (fun rest => by rw [List.length_map, List.length_range])]
      rw [ih, Nat.pow_succ]

private theorem encodeTuple_lt {W_X r : Nat} {b : List Int}
    (hlen : b.length = r) (hr : InGridRange W_X b) :
    encodeTuple W_X b < (gridBase W_X) ^ r := by
  induction b generalizing r with
  | nil =>
      obtain rfl : r = 0 := hlen.symm
      dsimp only [encodeTuple, Nat.pow_zero]; omega
  | cons a rest ih =>
      cases r with
      | zero => simp at hlen
      | succ r' =>
          have ha := hr a List.mem_cons_self
          have hrest_r : InGridRange W_X rest := fun x hx => hr x (List.mem_cons_of_mem _ hx)
          have hva := valToGrid_lt ha
          have hrec := ih (Nat.succ.inj hlen) hrest_r
          dsimp only [encodeTuple]
          rw [Nat.pow_succ']
          have hpos : 0 < gridBase W_X := by dsimp [gridBase]; omega
          nlinarith

private theorem allTuples_getElem?_encodeTuple {W_X r : Nat} {b : List Int}
    (hlen : b.length = r) (hr : InGridRange W_X b) :
    (allTuples W_X r).getD (encodeTuple W_X b) [] = b ∧
    encodeTuple W_X b < (allTuples W_X r).length := by
  refine ⟨?_, ?_⟩
  · induction b generalizing r with
    | nil =>
        obtain rfl : r = 0 := hlen.symm
        rfl
    | cons a rest ih =>
        cases r with
        | zero => simp at hlen
        | succ r' =>
            have ha := hr a List.mem_cons_self
            have hrest_r : InGridRange W_X rest := fun x hx => hr x (List.mem_cons_of_mem _ hx)
            have hva := valToGrid_lt ha
            have hrest_lt := encodeTuple_lt (Nat.succ.inj hlen) hrest_r
            dsimp only [allTuples, encodeTuple]
            have hcomm : valToGrid W_X a + gridBase W_X * encodeTuple W_X rest =
                encodeTuple W_X rest * gridBase W_X + valToGrid W_X a := by
              rw [Nat.mul_comm, Nat.add_comm]
            rw [hcomm]
            let prev := allTuples W_X r'
            have hget : prev[encodeTuple W_X rest]? = some rest := by
              have hlt' : encodeTuple W_X rest < prev.length := by
                dsimp only [prev]; rw [allTuples_length]; exact hrest_lt
              rw [List.getElem?_eq_getElem hlt']
              congr 1
              have hih := ih (Nat.succ.inj hlen) hrest_r
              dsimp only [prev] at hlt' ⊢
              rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some] at hih
            change (prev.flatMap fun rest =>
              (List.range (gridBase W_X)).map fun idx => gridVal W_X idx :: rest).getD
              (encodeTuple W_X rest * gridBase W_X + valToGrid W_X a) [] = a :: rest
            rw [getD_flatMap_const _ (gridBase W_X) []
              (fun rest => by rw [List.length_map, List.length_range]) prev _ _ hva]
            rw [hget]
            dsimp only
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hva]
            dsimp only [Option.map_some, Option.getD_some]
            rw [gridVal_valToGrid ha]
  · rw [allTuples_length W_X r]
    exact encodeTuple_lt hlen hr

private theorem map_getD_of_allTuples {W_X r : Nat} {α : Type}
    (f : List Int → α) (dft : α) {b : List Int}
    (hlen : b.length = r) (hr : InGridRange W_X b) :
    ((allTuples W_X r).map f).getD (encodeTuple W_X b) dft = f b := by
  obtain ⟨hd, hlt⟩ := allTuples_getElem?_encodeTuple hlen hr
  have hlt' : encodeTuple W_X b < ((allTuples W_X r).map f).length := by
    rw [List.length_map]; exact hlt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  dsimp only [Option.map_some, Option.getD_some]
  congr 1
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hd

/-- Count how many literals in `zs : List (Fin nZ)` evaluate to `true` under `z`. -/
def countZTrue {nZ : Nat} (zs : List (Fin nZ)) (z : Assignment nZ) : Nat :=
  zs.foldl (fun acc k => if z k then acc + 1 else acc) 0

private theorem countZTrue_nil {nZ : Nat} (z : Assignment nZ) :
    countZTrue ([] : List (Fin nZ)) z = 0 := rfl

private theorem countZTrue_cons {nZ : Nat} (v : Fin nZ) (vs : List (Fin nZ)) (z : Assignment nZ) :
    countZTrue (v :: vs) z = (if z v then 1 else 0) + countZTrue vs z := by
  dsimp only [countZTrue, List.foldl_cons]
  suffices ∀ (xs : List (Fin nZ)) (init : Nat),
      xs.foldl (fun acc k => if z k then acc + 1 else acc) init =
      init + xs.foldl (fun acc k => if z k then acc + 1 else acc) 0 by
    cases z v
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · simp only [↓reduceIte]; rw [this vs 1, Nat.add_comm 1]
  intro xs
  induction xs with
  | nil => intro init; simp
  | cons x xs ih =>
      intro init
      dsimp only [List.foldl_cons]
      cases z x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
      · simp only [↓reduceIte]; rw [ih (init + 1), ih 1, Nat.add_assoc]

private theorem countZTrue_le_length {nZ : Nat} (zs : List (Fin nZ)) (z : Assignment nZ) :
    countZTrue zs z ≤ zs.length := by
  induction zs with
  | nil => exact Nat.le_refl 0
  | cons v vs ih => rw [countZTrue_cons, List.length_cons]; cases z v <;> simp <;> omega

private theorem lhsZ_eq_countZTrue_of_pos {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true) (z : Assignment nZ) :
    lhsZ (clauseToCPLineq c) z =
      (countZTrue (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c) z : Int) := by
  dsimp only [lhsZ, clauseToCPLineq]
  have hswap : ∀ cs : Clause (nA + nB + nZ),
      intSum (List.finRange nZ) (fun k => if z k then
        intSum cs (fun l => if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0) else 0) =
      intSum cs (fun l => intSum (List.finRange nZ) (fun k =>
        if z k then (if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0) else 0)) := by
    intro cs; induction cs with
    | nil => simp only [intSum_nil]; exact intSum_zero_local fun k _ => by cases z k <;> rfl
    | cons l ls ih =>
        rw [intSum_cons, ← ih, ← intSum_add]
        exact intSum_congr fun k _ => by cases z k <;> simp [intSum_cons]
  rw [hswap c]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rw [intSum_cons]
      have ih' := ih (fun l' hl' => hpos l' (List.mem_cons_of_mem _ hl'))
      dsimp only [zVarsOfClause]
      by_cases hZ : nA + nB ≤ l.var.val
      · simp only [hZ, ↓reduceDIte]
        rw [countZTrue_cons, Nat.cast_add, ih']
        have hsign : l.sign = true := hpos l List.mem_cons_self (decide_eq_true hZ)
        let k₀ : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
        have hsingle : intSum (List.finRange nZ) (fun k =>
            if z k then (if l.var == splitVarZ nA nB nZ k then (if l.sign then (1 : Int) else -1) else 0)
            else 0) = if z k₀ then 1 else 0 := by
          have hcongr : intSum (List.finRange nZ) (fun k =>
              if z k then (if l.var == splitVarZ nA nB nZ k then (if l.sign then (1 : Int) else -1) else 0)
              else 0) =
              intSum (List.finRange nZ) (fun k => if k = k₀ then (if z k₀ then 1 else 0) else 0) :=
            intSum_congr fun k _ => by
              by_cases hk : k = k₀
              · subst hk; have heq : (l.var == splitVarZ nA nB nZ k₀) = true :=
                  beq_iff_eq.mpr (Fin.ext (by dsimp [splitVarZ, k₀]; omega))
                simp [heq, hsign]
              · have hne : (l.var == splitVarZ nA nB nZ k) = false := beq_eq_false_iff_ne.mpr fun heq =>
                  hk (Fin.ext (by have := congrArg Fin.val heq; dsimp [splitVarZ, k₀] at this ⊢; omega))
                simp [hk, hne]
          rw [hcongr]
          have hgo : ∀ (ks : List (Fin nZ)), ks.Nodup → k₀ ∈ ks →
              intSum ks (fun k => if k = k₀ then (if z k₀ then (1 : Int) else 0) else 0) =
                if z k₀ then 1 else 0 := by
            intro ks; induction ks with
            | nil => intro _ hm; cases hm
            | cons a as iha =>
                intro hnd hm; obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd; rw [intSum_cons]
                rcases List.mem_cons.mp hm with rfl | hm'
                · have hz : intSum as (fun k => if k = k₀ then (if z k₀ then (1 : Int) else 0) else 0) = 0 :=
                    intSum_zero_local fun k hk => by
                      have hne : k ≠ k₀ := fun h => hnot (h ▸ hk)
                      simp only [hne, ↓reduceIte]
                  rw [hz, Int.add_zero]; simp only [↓reduceIte]
                · have hne : a ≠ k₀ := fun h => hnot (h ▸ hm')
                  simp only [hne, ↓reduceIte, Int.zero_add]; exact iha hnd' hm'
          exact hgo _ (List.nodup_finRange nZ) (List.mem_finRange k₀)
        rw [hsingle]; cases z k₀ <;> simp
      · simp only [hZ, ↓reduceDIte]
        have hz : intSum (List.finRange nZ) (fun k => if z k then
            (if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0) else 0) = 0 :=
          intSum_zero_local fun k _ => by
            have hne : (l.var == splitVarZ nA nB nZ k) = false := beq_eq_false_iff_ne.mpr fun heq =>
              hZ (by have := congrArg Fin.val heq; dsimp [splitVarZ] at this; omega)
            cases z k <;> simp [hne]
        rw [hz, Int.zero_add, ih']

/-- Structural well-formedness invariant on a prefix gate list `gs`. -/
def GatesWF {n : Nat} (gs : List (MonoGate n)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true

private theorem gatesWF_append {n : Nat} {gs₁ gs₂ : List (MonoGate n)}
    (h1 : GatesWF gs₁)
    (h2 : ∀ (j : Nat) (hj : j < gs₂.length), gs₂[j].valid (gs₁.length + j) = true) :
    GatesWF (gs₁ ++ gs₂) := by
  intro i hi
  by_cases hlt : i < gs₁.length
  · rw [List.getElem_append_left hlt]
    exact h1 i hlt
  · have hge : gs₁.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge]
    have hsub : i - gs₁.length < gs₂.length := by rw [List.length_append] at hi; omega
    have hv := h2 (i - gs₁.length) hsub
    have heq : gs₁.length + (i - gs₁.length) = i := by omega
    rwa [heq] at hv

private theorem gatesWF_snoc {n : Nat} {gs : List (MonoGate n)} {g : MonoGate n}
    (hwf : GatesWF gs) (hg : g.valid gs.length = true) :
    GatesWF (gs ++ [g]) :=
  gatesWF_append hwf fun j hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simpa using hg

private theorem evalMonoGates_snoc_getD {n : Nat} (z : Assignment n) (gs : List (MonoGate n))
    (g : MonoGate n) :
    (evalMonoGates z (gs ++ [g]) []).getD gs.length false = g.eval z (evalMonoGates z gs []) := by
  have hfold : evalMonoGates z (gs ++ [g]) [] =
      evalMonoGates z gs [] ++ [g.eval z (evalMonoGates z gs [])] := by
    rw [evalMonoGates_append]; rfl
  have hlen : (evalMonoGates z gs []).length = gs.length := by
    rw [evalMonoGates_length, List.length_nil, Nat.zero_add]
  rw [hfold, ← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Emit one new `MonoGate` at the end of `gs`, returning `(gs ++ [g], .gate gs.length)`. -/
def emitMonoGate {n : Nat} (gs : List (MonoGate n)) (g : MonoGate n) :
    List (MonoGate n) × MonoWire n :=
  (gs ++ [g], .gate gs.length)

private theorem emitMonoGate_spec {n : Nat} (gs : List (MonoGate n)) (g : MonoGate n)
    (hwf : GatesWF gs) (hg : g.valid gs.length = true) :
    let res := emitMonoGate gs g
    res.1.length = gs.length + 1 ∧
    GatesWF res.1 ∧
    res.2.valid res.1.length = true ∧
    (∀ z, res.2.eval z (evalMonoGates z res.1 []) = g.eval z (evalMonoGates z gs [])) := by
  refine ⟨by simp [emitMonoGate], gatesWF_snoc hwf hg, ?_, ?_⟩
  · dsimp only [emitMonoGate, MonoWire.valid]; rw [decide_eq_true_eq, List.length_append]; simp
  · intro z; dsimp only [emitMonoGate, MonoWire.eval]; exact evalMonoGates_snoc_getD z gs g

/-- Extend a threshold-indicator wire vector `prev` (`prev[t] = (t ≤ count)`) by one more Boolean
variable `v`, returning `(gs', next)` with `next.length = prev.length + 1`. -/
def zCounterExtend {nZ : Nat} (v : Fin nZ) (gs0 : List (MonoGate nZ))
    (prev : List (MonoWire nZ)) : List (MonoGate nZ) × List (MonoWire nZ) :=
  let rec go : Nat → MonoWire nZ → List (MonoWire nZ) → List (MonoGate nZ) →
      List (MonoGate nZ) × List (MonoWire nZ)
    | _, p_prev, [], gs =>
        let (gs', wLast) := emitMonoGate gs (.and (.var v) p_prev)
        (gs', [wLast])
    | _, p_prev, p_cur :: rest, gs =>
        let (gs1, wAnd) := emitMonoGate gs (.and (.var v) p_prev)
        let (gs2, wOr) := emitMonoGate gs1 (.or p_cur wAnd)
        let (gs3, tail) := go 0 p_cur rest gs2
        (gs3, wOr :: tail)
  match prev with
  | [] => (gs0, [.const true])
  | p0 :: rest =>
      let (gs1, tail) := go 0 p0 rest gs0
      (gs1, .const true :: tail)

private theorem zCounterExtend_go_spec {nZ : Nat} (v : Fin nZ) (cnt : Assignment nZ → Nat) :
    ∀ (rest : List (MonoWire nZ)) (p_prev : MonoWire nZ) (gs : List (MonoGate nZ)) (prevIdx : Nat),
      GatesWF gs → (∀ z, cnt z ≤ prevIdx + rest.length) →
      p_prev.valid gs.length = true → (∀ w ∈ rest, w.valid gs.length = true) →
      (∀ z, p_prev.eval z (evalMonoGates z gs []) = decide (prevIdx ≤ cnt z)) →
      (∀ (j : Nat) (hj : j < rest.length) (z : Assignment nZ),
        rest[j].eval z (evalMonoGates z gs []) = decide (prevIdx + 1 + j ≤ cnt z)) →
      let res := zCounterExtend.go v 0 p_prev rest gs
      res.2.length = rest.length + 1 ∧ res.1.length ≤ gs.length + 2 * rest.length + 1 ∧
      (∃ ext, res.1 = gs ++ ext) ∧ GatesWF res.1 ∧ (∀ w ∈ res.2, w.valid res.1.length = true) ∧
      (∀ (j : Nat) (hj : j < res.2.length) (z : Assignment nZ),
        res.2[j].eval z (evalMonoGates z res.1 []) =
          decide (prevIdx + 1 + j ≤ (if z v then 1 else 0) + cnt z)) := by
  intro rest; induction rest with
  | nil =>
      intro p_prev gs prevIdx hwf hbd hp _ hpe _
      dsimp only [zCounterExtend.go]
      have he := emitMonoGate_spec gs (.and (.var v) p_prev) hwf hp
      refine ⟨by simp, by rw [he.1]; omega, ⟨[_], rfl⟩, he.2.1,
        fun w hw => by rw [List.mem_singleton.mp hw]; exact he.2.2.1, fun j hj z => ?_⟩
      obtain rfl : j = 0 := by simp at hj; omega
      rw [List.getElem_cons_zero, he.2.2.2 z]
      change (z v && p_prev.eval z (evalMonoGates z gs [])) = _
      rw [hpe z]; have hle := hbd z; rw [List.length_nil, Nat.add_zero] at hle
      cases hv : z v
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Nat.zero_add]
        exact (decide_eq_false (by omega)).symm
      · simp only [↓reduceIte, Bool.true_and, Nat.add_zero]
        exact decide_eq_decide.mpr (by omega)
  | cons p_cur rest' ih =>
      intro p_prev gs prevIdx hwf hbd hp hrest hpe hreste
      dsimp only [zCounterExtend.go]
      have hcur_v : p_cur.valid gs.length = true := hrest p_cur List.mem_cons_self
      have he1 := emitMonoGate_spec gs (.and (.var v) p_prev) hwf hp
      set gs1 := (emitMonoGate gs (.and (.var v) p_prev)).1
      set wAnd := (emitMonoGate gs (.and (.var v) p_prev)).2
      have hcur_v1 : p_cur.valid gs1.length = true :=
        MonoWire.valid_mono (by rw [he1.1]; omega) hcur_v
      have hg2 : (MonoGate.or p_cur wAnd).valid gs1.length = true := by
        dsimp [MonoGate.valid]; rw [hcur_v1, he1.2.2.1]; rfl
      have he2 := emitMonoGate_spec gs1 (.or p_cur wAnd) he1.2.1 hg2
      set gs2 := (emitMonoGate gs1 (.or p_cur wAnd)).1
      set wOr := (emitMonoGate gs1 (.or p_cur wAnd)).2
      have hcur_v2 : p_cur.valid gs2.length = true :=
        MonoWire.valid_mono (by rw [he2.1]; omega) hcur_v1
      have hrest_v2 : ∀ w ∈ rest', w.valid gs2.length = true := fun w hw =>
        MonoWire.valid_mono (by rw [he2.1, he1.1]; omega) (hrest w (List.mem_cons_of_mem _ hw))
      have hsuf2 : gs2 = gs ++ [MonoGate.and (.var v) p_prev, MonoGate.or p_cur wAnd] := by
        simp [gs2, gs1, emitMonoGate]
      have hcur_e2 : ∀ z, p_cur.eval z (evalMonoGates z gs2 []) = decide (prevIdx + 1 ≤ cnt z) := fun z => by
        rw [hsuf2, MonoWire.eval_append z gs _ hcur_v]
        have h0 := hreste 0 (by simp) z
        rw [List.getElem_cons_zero] at h0; exact h0
      have hrest_e2 : ∀ (j : Nat) (hj : j < rest'.length) (z : Assignment nZ),
          rest'[j].eval z (evalMonoGates z gs2 []) = decide (prevIdx + 1 + 1 + j ≤ cnt z) := by
        intro j hj z
        have hv0 := hrest rest'[j] (List.mem_cons_of_mem _ (List.getElem_mem hj))
        rw [hsuf2, MonoWire.eval_append z gs _ hv0]
        have h1 := hreste (j + 1) (by simp; omega) z
        rw [List.getElem_cons_succ] at h1; rw [h1]; congr 1; apply propext; omega
      have hbd' : ∀ z, cnt z ≤ prevIdx + 1 + rest'.length := fun z => by
        have := hbd z; rw [List.length_cons] at this; omega
      have ihres := ih p_cur gs2 (prevIdx + 1) he2.2.1 hbd' hcur_v2 hrest_v2 hcur_e2 hrest_e2
      set gs3 := (zCounterExtend.go v 0 p_cur rest' gs2).1
      set tail := (zCounterExtend.go v 0 p_cur rest' gs2).2
      have hlen12 : gs2.length = gs.length + 2 := by rw [he2.1, he1.1]
      obtain ⟨ext3, hext3⟩ := ihres.2.2.1
      have hgs2_le_gs3 : gs2.length ≤ gs3.length := by
        change gs2.length ≤ (zCounterExtend.go v 0 p_cur rest' gs2).1.length
        rw [hext3, List.length_append]; omega
      have hwOr_v3 : wOr.valid gs3.length = true := MonoWire.valid_mono hgs2_le_gs3 he2.2.2.1
      have hlen3 : gs3.length ≤ gs.length + 2 * (p_cur :: rest').length + 1 := by
        have h3 := ihres.2.1
        change gs3.length ≤ gs2.length + 2 * rest'.length + 1 at h3
        rw [List.length_cons]; omega
      refine ⟨by dsimp [tail]; rw [ihres.1], hlen3,
        ⟨[MonoGate.and (.var v) p_prev, MonoGate.or p_cur wAnd] ++ ext3, by
          change (zCounterExtend.go v 0 p_cur rest' gs2).1 = _
          rw [hext3]; simp [gs2, gs1, emitMonoGate]⟩,
        ihres.2.2.2.1, fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hwOr_v3) (ihres.2.2.2.2.1 w),
        fun j hj z => ?_⟩
      cases j with
      | zero =>
          rw [List.getElem_cons_zero]
          have hgs3_eq : gs3 = gs2 ++ ext3 := hext3
          rw [hgs3_eq, MonoWire.eval_append z gs2 ext3 he2.2.2.1, he2.2.2.2 z]
          dsimp only [MonoGate.eval]
          have hwAnd_eval : wAnd.eval z (evalMonoGates z gs1 []) = ((z v) && decide (prevIdx ≤ cnt z)) := by
            rw [he1.2.2.2 z]; dsimp only [MonoGate.eval]
            change (z v && p_prev.eval z (evalMonoGates z gs [])) = _; rw [hpe z]
          have hcur_eval : p_cur.eval z (evalMonoGates z gs1 []) = decide (prevIdx + 1 ≤ cnt z) := by
            have hsuf1 : gs1 = gs ++ [MonoGate.and (.var v) p_prev] := by simp [gs1, emitMonoGate]
            rw [hsuf1, MonoWire.eval_append z gs _ hcur_v]
            have h0 := hreste 0 (by simp) z; rw [List.getElem_cons_zero] at h0; exact h0
          rw [hwAnd_eval, hcur_eval]
          cases z v
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.or_false, Nat.zero_add, Nat.add_zero]
          · simp only [↓reduceIte, Bool.true_and, Nat.add_zero]
            by_cases hc : prevIdx ≤ cnt z
            · rw [decide_eq_true hc, Bool.or_true, decide_eq_true (by omega)]
            · rw [decide_eq_false hc, decide_eq_false (by omega), decide_eq_false (by omega), Bool.or_false]
      | succ j' =>
          rw [List.getElem_cons_succ]
          have hres := ihres.2.2.2.2.2 j' (Nat.lt_of_succ_lt_succ hj) z
          rwa [show prevIdx + 1 + (j' + 1) = prevIdx + 1 + 1 + j' by omega]

/-- Build a threshold DP wire list `dp` of length `zs.length + 1` over `gs0` such that
`dp[t]` evaluates to `decide (t ≤ countZTrue zs z)`, adding at most `zs.length ^ 2` gates. -/
def buildZCounter {nZ : Nat} (gs0 : List (MonoGate nZ)) (zs : List (Fin nZ)) :
    List (MonoGate nZ) × List (MonoWire nZ) :=
  match zs with
  | [] => (gs0, [.const true])
  | v :: vs => let (gs1, dp1) := buildZCounter gs0 vs; zCounterExtend v gs1 dp1

private theorem buildZCounter_spec {nZ : Nat} (gs0 : List (MonoGate nZ)) (zs : List (Fin nZ))
    (hwf : GatesWF gs0) :
    let res := buildZCounter gs0 zs
    res.2.length = zs.length + 1 ∧ res.1.length ≤ gs0.length + zs.length ^ 2 ∧
    (∃ ext, res.1 = gs0 ++ ext) ∧ GatesWF res.1 ∧ (∀ w ∈ res.2, w.valid res.1.length = true) ∧
    (∀ (t : Nat) (ht : t < res.2.length) (z : Assignment nZ),
      res.2[t].eval z (evalMonoGates z res.1 []) = decide (t ≤ countZTrue zs z)) := by
  induction zs generalizing gs0 with
  | nil =>
      dsimp only [buildZCounter]
      refine ⟨rfl, by simp, ⟨[], by simp⟩, hwf, fun w hw => by rw [List.mem_singleton.mp hw]; rfl,
        fun t ht z => ?_⟩
      obtain rfl : t = 0 := by simp at ht; omega
      rw [countZTrue_nil]; rfl
  | cons v vs ih =>
      dsimp only [buildZCounter]
      have ih1 := ih gs0 hwf; dsimp only at ih1
      set gs1 := (buildZCounter gs0 vs).1
      have hdp1_len : 1 ≤ (buildZCounter gs0 vs).2.length := by rw [ih1.1]; omega
      cases hdp1 : (buildZCounter gs0 vs).2 with
      | nil => simp [hdp1] at hdp1_len
      | cons p0 rest =>
          have hrest_len : rest.length = vs.length := by have := ih1.1; rw [hdp1, List.length_cons] at this; omega
          have hgo := zCounterExtend_go_spec v (countZTrue vs) rest p0 gs1 0 ih1.2.2.2.1
            (fun z => by rw [hrest_len, Nat.zero_add]; exact countZTrue_le_length vs z)
            (ih1.2.2.2.2.1 p0 (by rw [hdp1]; exact List.mem_cons_self))
            (fun w hw => ih1.2.2.2.2.1 w (by rw [hdp1]; exact List.mem_cons_of_mem _ hw))
            (fun z => by
              have h0 := ih1.2.2.2.2.2 0 (by rw [ih1.1]; omega) z
              simp only [hdp1, List.getElem_cons_zero] at h0; exact h0)
            (fun j _ z => by
              have h1 := ih1.2.2.2.2.2 (j + 1) (by rw [ih1.1]; omega) z
              simp only [hdp1, List.getElem_cons_succ] at h1
              simpa [Nat.zero_add, Nat.add_comm] using h1)
          dsimp only [zCounterExtend]
          obtain ⟨ext1, hext1⟩ := ih1.2.2.1; obtain ⟨ext2, hext2⟩ := hgo.2.2.1
          have hsq : vs.length ^ 2 + (2 * vs.length + 1) = (vs.length + 1) ^ 2 := by ring
          refine ⟨by rw [List.length_cons, hgo.1, hrest_len, List.length_cons],
            by rw [hrest_len] at hgo; have := ih1.2.1; have := hgo.2.1; rw [List.length_cons, ← hsq]; omega,
            ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩, hgo.2.2.2.1,
            fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ rfl) (hgo.2.2.2.2.1 w), fun t ht z => ?_⟩
          cases t with
          | zero => rw [List.getElem_cons_zero]; change true = decide (0 ≤ countZTrue (v :: vs) z); simp
          | succ t' =>
              rw [List.getElem_cons_succ, countZTrue_cons]
              simpa [Nat.zero_add, Nat.add_comm] using
                hgo.2.2.2.2.2 t' (by rw [List.length_cons] at ht; omega) z

/-- Dualize a `MonoWire` by negating Boolean constants (`const b ↦ const !b`). -/
def dualMonoWire {n : Nat} : MonoWire n → MonoWire n
  | .const b => .const !b
  | .var v => .var v
  | .gate idx => .gate idx

/-- Dualize a `MonoGate` via De Morgan duality (`and ↔ or` over dualized wires). -/
def dualMonoGate {n : Nat} : MonoGate n → MonoGate n
  | .and l r => .or (dualMonoWire l) (dualMonoWire r)
  | .or l r => .and (dualMonoWire l) (dualMonoWire r)

/-- De Morgan dual of a monotone Boolean circuit (`dualMonoCircuit C` satisfies
`eval z = !(C.eval (flipAssign z))` whenever `C.WellFormed`). -/
def dualMonoCircuit {n : Nat} (C : MonotoneCircuit n) : MonotoneCircuit n :=
  { gates := C.gates.map dualMonoGate
    output := dualMonoWire C.output }

private theorem dualMonoWire_valid {n b : Nat} {w : MonoWire n}
    (hw : w.valid b = true) : (dualMonoWire w).valid b = true := by
  cases w with | const _ | var _ => rfl | gate _ => exact hw

private theorem dualMonoGate_valid {n b : Nat} {g : MonoGate n}
    (hg : g.valid b = true) : (dualMonoGate g).valid b = true := by
  cases g <;>
    (dsimp only [dualMonoGate, MonoGate.valid] at hg ⊢; simp only [Bool.and_eq_true] at hg ⊢;
      exact ⟨dualMonoWire_valid hg.1, dualMonoWire_valid hg.2⟩)

private theorem dualMonoWire_eval {n : Nat} (z : Assignment n) (bvals : List Bool)
    {w : MonoWire n} (hw : w.valid bvals.length = true) :
    (dualMonoWire w).eval z (bvals.map (!·)) = !(w.eval (flipAssign z) bvals) := by
  cases w with
  | const _ => rfl
  | var _ => dsimp only [dualMonoWire, MonoWire.eval, flipAssign]; simp
  | gate idx =>
      have hidx : idx < bvals.length := of_decide_eq_true hw
      have hidx' : idx < (bvals.map (!·)).length := by rw [List.length_map]; exact hidx
      dsimp only [dualMonoWire, MonoWire.eval]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hidx', List.getElem?_eq_getElem hidx,
        List.getElem_map, Option.getD_some, Option.getD_some]

private theorem evalMonoGates_dual_aux {n : Nat} (z : Assignment n) :
    ∀ (gs : List (MonoGate n)) (bvals : List Bool),
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid (bvals.length + i) = true) →
      evalMonoGates z (gs.map dualMonoGate) (bvals.map (!·)) =
        (evalMonoGates (flipAssign z) gs bvals).map (!·) := by
  intro gs; induction gs with
  | nil => intro bvals _; rfl
  | cons g gs ih =>
      intro bvals hwf
      have hg0 : g.valid bvals.length = true := by
        have h0 := hwf 0 (by simp); rw [List.getElem_cons_zero] at h0; simpa using h0
      have hgeval : (dualMonoGate g).eval z (bvals.map (!·)) = !(g.eval (flipAssign z) bvals) := by
        cases g with
        | and l r =>
            simp only [MonoGate.valid, Bool.and_eq_true] at hg0; dsimp only [dualMonoGate, MonoGate.eval]
            rw [dualMonoWire_eval z bvals hg0.1, dualMonoWire_eval z bvals hg0.2]
            cases l.eval (flipAssign z) bvals <;> cases r.eval (flipAssign z) bvals <;> rfl
        | or l r =>
            simp only [MonoGate.valid, Bool.and_eq_true] at hg0; dsimp only [dualMonoGate, MonoGate.eval]
            rw [dualMonoWire_eval z bvals hg0.1, dualMonoWire_eval z bvals hg0.2]
            cases l.eval (flipAssign z) bvals <;> cases r.eval (flipAssign z) bvals <;> rfl
      have h1 : evalMonoGates z ((g :: gs).map dualMonoGate) (bvals.map (!·)) =
          evalMonoGates z (gs.map dualMonoGate)
            (bvals.map (!·) ++ [(dualMonoGate g).eval z (bvals.map (!·))]) := rfl
      have h2 : evalMonoGates (flipAssign z) (g :: gs) bvals =
          evalMonoGates (flipAssign z) gs (bvals ++ [g.eval (flipAssign z) bvals]) := rfl
      rw [h1, h2, hgeval, ← List.map_singleton, ← List.map_append]
      exact ih _ fun i hi => by
        have := hwf (i + 1) (by simp; omega)
        rw [List.getElem_cons_succ] at this; rw [List.length_append, List.length_singleton]
        rwa [show bvals.length + 1 + i = bvals.length + (i + 1) by omega]

/-- Specification of `dualMonoCircuit`: preserves `size` and `WellFormed`, and flips output
Boolean value while complementing inputs (`eval z = !(C.eval (flipAssign z))`). -/
theorem dualMonoCircuit_spec {n : Nat} (C : MonotoneCircuit n) (hwf : C.WellFormed) :
    (dualMonoCircuit C).size = C.size ∧ (dualMonoCircuit C).WellFormed ∧
    ∀ z : Assignment n, (dualMonoCircuit C).eval z = !(C.eval (flipAssign z)) := by
  refine ⟨List.length_map _, ⟨by dsimp [dualMonoCircuit]; rw [List.length_map]; exact dualMonoWire_valid hwf.1,
    fun i hi => by dsimp [dualMonoCircuit] at hi ⊢; rw [List.length_map] at hi; rw [List.getElem_map]
                   exact dualMonoGate_valid (hwf.2 i hi)⟩, fun z => ?_⟩
  dsimp only [dualMonoCircuit, MonotoneCircuit.eval]
  have hev := evalMonoGates_dual_aux z C.gates [] (fun i hi => by simpa using hwf.2 i hi)
  have hlen : (evalMonoGates (flipAssign z) C.gates []).length = C.gates.length := by
    rw [evalMonoGates_length, List.length_nil, Nat.zero_add]
  exact (hev.symm ▸ dualMonoWire_eval z _ (hlen.symm ▸ hwf.1))

/-! ### Part 1C: Clause-Budget Tuple Invariants and Lookup Helpers -/

/-- Prover-`A` (`X`-side) invariant on budget tuple `b` for disjunction `Γ`:
`lhsX m x ≤ bi` componentwise across `Γ` and `b`. -/
def TuplePA {nA nB nZ : Nat} (x : Assignment nA) (Γ : CPClause (nA + nB + nZ))
    (b : List Int) : Prop :=
  List.Forall₂ (fun m bi => lhsX m x ≤ bi) Γ b

/-- Prover-`B` (`Y, Z`-side) invariant on budget tuple `b` for disjunction `Γ`:
`lhsY m y + lhsZ m z + bi < m.rhs` componentwise across `Γ` and `b`. -/
def TuplePB {nA nB nZ : Nat} (y : Assignment nB) (z : Assignment nZ)
    (Γ : CPClause (nA + nB + nZ)) (b : List Int) : Prop :=
  List.Forall₂ (fun m bi => lhsY m y + lhsZ m z + bi < m.rhs) Γ b

private theorem tuplePA_length {nA nB nZ : Nat} {x : Assignment nA}
    {Γ : CPClause (nA + nB + nZ)} {b : List Int} (h : TuplePA x Γ b) :
    Γ.length = b.length :=
  h.length_eq

private theorem tuplePB_length {nA nB nZ : Nat} {y : Assignment nB} {z : Assignment nZ}
    {Γ : CPClause (nA + nB + nZ)} {b : List Int} (h : TuplePB y z Γ b) :
    Γ.length = b.length :=
  h.length_eq

/-- Look up the integer budget assigned to inequality `m` inside `(target, b)`. -/
def lookupBudget {n : Nat} : CPClause n → List Int → CPLineq n → Int
  | t :: ts, b₀ :: bs, m => if cplineqBeq t m then b₀ else lookupBudget ts bs m
  | _, _, _ => 0

private theorem lookupBudget_inGridRange {n W_X : Nat} :
    ∀ (target : CPClause n) (b : List Int) (m : CPLineq n),
      b.length = target.length → InGridRange W_X b → m ∈ target →
      -(W_X : Int) ≤ lookupBudget target b m ∧ lookupBudget target b m ≤ (W_X : Int)
  | [], _, _, _, _, hm => by cases hm
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | t :: ts, b₀ :: bs, m, hlen, hr, hm => by
      dsimp only [lookupBudget]
      have hb0 := hr b₀ List.mem_cons_self
      have hbs : InGridRange W_X bs := fun a ha => hr a (List.mem_cons_of_mem _ ha)
      by_cases hbeq : cplineqBeq t m = true
      · simp only [hbeq, ↓reduceIte]; exact hb0
      · have hbf : cplineqBeq t m = false := Bool.eq_false_iff.mpr hbeq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hm' : m ∈ ts := by
          rcases List.mem_cons.mp hm with rfl | hrest
          · rw [cplineqBeq_refl] at hbeq; exact False.elim (hbeq rfl)
          · exact hrest
        exact lookupBudget_inGridRange ts bs m (Nat.succ.inj hlen) hbs hm'

private theorem lookupBudget_tuplePA {nA nB nZ : Nat} {x : Assignment nA} :
    ∀ {target : CPClause (nA + nB + nZ)} {b : List Int} {m : CPLineq (nA + nB + nZ)},
      TuplePA x target b → m ∈ target → lhsX m x ≤ lookupBudget target b m
  | [], _, _, _, hm => by cases hm
  | _ :: _, [], _, h, _ => by cases h
  | t :: ts, b₀ :: bs, m, h, hm => by
      dsimp only [lookupBudget]
      obtain ⟨ht, hts⟩ := List.forall₂_cons.mp h
      by_cases hbeq : cplineqBeq t m = true
      · simp only [hbeq, ↓reduceIte]
        have htm : t = m := cplineqBeq_eq hbeq
        rwa [← htm]
      · have hbf : cplineqBeq t m = false := Bool.eq_false_iff.mpr hbeq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hm' : m ∈ ts := by
          rcases List.mem_cons.mp hm with rfl | hrest
          · rw [cplineqBeq_refl] at hbeq; exact False.elim (hbeq rfl)
          · exact hrest
        exact lookupBudget_tuplePA hts hm'

private theorem lookupBudget_tuplePB {nA nB nZ : Nat} {y : Assignment nB} {z : Assignment nZ} :
    ∀ {target : CPClause (nA + nB + nZ)} {b : List Int} {m : CPLineq (nA + nB + nZ)},
      TuplePB y z target b → m ∈ target → lhsY m y + lhsZ m z + lookupBudget target b m < m.rhs
  | [], _, _, _, hm => by cases hm
  | _ :: _, [], _, h, _ => by cases h
  | t :: ts, b₀ :: bs, m, h, hm => by
      dsimp only [lookupBudget]
      obtain ⟨ht, hts⟩ := List.forall₂_cons.mp h
      by_cases hbeq : cplineqBeq t m = true
      · simp only [hbeq, ↓reduceIte]
        have htm : t = m := cplineqBeq_eq hbeq
        rwa [← htm]
      · have hbf : cplineqBeq t m = false := Bool.eq_false_iff.mpr hbeq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hm' : m ∈ ts := by
          rcases List.mem_cons.mp hm with rfl | hrest
          · rw [cplineqBeq_refl] at hbeq; exact False.elim (hbeq rfl)
          · exact hrest
        exact lookupBudget_tuplePB hts hm'

/-- Map a target budget tuple `(target, b)` back to a weakening premise `G ⊆ target`. -/
def mapWeakenTuple {n : Nat} (G target : CPClause n) (b : List Int) : List Int :=
  G.map (fun m => lookupBudget target b m)

private theorem mapWeakenTuple_spec {nA nB nZ W_X : Nat}
    {G target : CPClause (nA + nB + nZ)} {b : List Int}
    (hsub : cpClauseSubset G target = true) (hlen : b.length = target.length)
    (hr : InGridRange W_X b) :
    (mapWeakenTuple G target b).length = G.length ∧
    InGridRange W_X (mapWeakenTuple G target b) ∧
    (∀ x : Assignment nA, TuplePA x target b → TuplePA x G (mapWeakenTuple G target b)) ∧
    (∀ (y : Assignment nB) (z : Assignment nZ),
      TuplePB y z target b → TuplePB y z G (mapWeakenTuple G target b)) := by
  refine ⟨List.length_map _, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨m, hmG, rfl⟩ := List.mem_map.mp ha
    exact lookupBudget_inGridRange target b m hlen hr ((cpClauseSubset_iff G target).mp hsub m hmG)
  · intro x hpa
    dsimp only [TuplePA, mapWeakenTuple]
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_iff_get.mpr ⟨rfl, fun i hi1 _ =>
      lookupBudget_tuplePA hpa ((cpClauseSubset_iff G target).mp hsub G[i] (List.getElem_mem hi1))⟩
  · intro y z hpb
    dsimp only [TuplePB, mapWeakenTuple]
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_iff_get.mpr ⟨rfl, fun i hi1 _ =>
      lookupBudget_tuplePB hpb ((cpClauseSubset_iff G target).mp hsub G[i] (List.getElem_mem hi1))⟩

/-- Map a target budget `(target, bRest)` plus active-inequality budget `a` back to a split
premise `G ⊆ {l} ∪ target`, preferring `target` when `l ∈ target` to avoid duplicate clashes. -/
def mapSplitTuple {n : Nat} (G target : CPClause n) (a : Int) (bRest : List Int) : List Int :=
  G.map (fun m => if cpClauseMem m target then lookupBudget target bRest m else a)

private theorem mapSplitTuple_spec {nA nB nZ W_X : Nat}
    {G target : CPClause (nA + nB + nZ)} {l : CPLineq (nA + nB + nZ)}
    {a : Int} {bRest : List Int}
    (hsplit : cpClauseSplitCheck G l target = true)
    (hlen : bRest.length = target.length)
    (hr : InGridRange W_X bRest)
    (ha : -(W_X : Int) ≤ a ∧ a ≤ (W_X : Int)) :
    (mapSplitTuple G target a bRest).length = G.length ∧
    InGridRange W_X (mapSplitTuple G target a bRest) ∧
    (∀ x : Assignment nA, lhsX l x ≤ a → TuplePA x target bRest →
      TuplePA x G (mapSplitTuple G target a bRest)) ∧
    (∀ (y : Assignment nB) (z : Assignment nZ),
      lhsY l y + lhsZ l z + a < l.rhs → TuplePB y z target bRest →
      TuplePB y z G (mapSplitTuple G target a bRest)) := by
  refine ⟨List.length_map _, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨m, hmG, rfl⟩ := List.mem_map.mp hv
    by_cases hmem : cpClauseMem m target = true
    · simp only [hmem, ↓reduceIte]
      exact lookupBudget_inGridRange target bRest m hlen hr ((cpClauseMem_iff m target).mp hmem)
    · have hf : cpClauseMem m target = false := Bool.eq_false_iff.mpr hmem
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ha
  · intro x hla hpa
    dsimp only [TuplePA, mapSplitTuple]
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi1 _ => ?_⟩
    have hmG : G[i] ∈ G := List.getElem_mem hi1
    change lhsX G[i] x ≤ if cpClauseMem G[i] target then lookupBudget target bRest G[i] else a
    by_cases hmem : cpClauseMem G[i] target = true
    · simp only [hmem, ↓reduceIte]
      exact lookupBudget_tuplePA hpa ((cpClauseMem_iff G[i] target).mp hmem)
    · have hf : cpClauseMem G[i] target = false := Bool.eq_false_iff.mpr hmem
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rcases (cpClauseSplitCheck_iff G l target).mp hsplit G[i] hmG with heq | ht
      · rwa [heq]
      · exact False.elim (hmem ((cpClauseMem_iff G[i] target).mpr ht))
  · intro y z hlb hpb
    dsimp only [TuplePB, mapSplitTuple]
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi1 _ => ?_⟩
    have hmG : G[i] ∈ G := List.getElem_mem hi1
    change lhsY G[i] y + lhsZ G[i] z +
      (if cpClauseMem G[i] target then lookupBudget target bRest G[i] else a) < G[i].rhs
    by_cases hmem : cpClauseMem G[i] target = true
    · simp only [hmem, ↓reduceIte]
      exact lookupBudget_tuplePB hpb ((cpClauseMem_iff G[i] target).mp hmem)
    · have hf : cpClauseMem G[i] target = false := Bool.eq_false_iff.mpr hmem
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rcases (cpClauseSplitCheck_iff G l target).mp hsplit G[i] hmG with heq | ht
      · rwa [heq]
      · exact False.elim (hmem ((cpClauseMem_iff G[i] target).mpr ht))

/-! ### Part 1D: Monotone Circuit Disjunction Gadgets & `emitAnyAndPair` -/

/-- Emit a disjunction `w₁ || ... || w_m` over `gs`, adding at most `ws.length` `or` gates. -/
def emitOrList {nZ : Nat} (gs : List (MonoGate nZ)) :
    List (MonoWire nZ) → List (MonoGate nZ) × MonoWire nZ
  | [] => (gs, .const false)
  | [w] => (gs, w)
  | w :: w2 :: ws =>
      let (gs1, wTail) := emitOrList gs (w2 :: ws)
      emitMonoGate gs1 (.or w wTail)

private theorem emitOrList_spec {nZ : Nat} (gs : List (MonoGate nZ)) (ws : List (MonoWire nZ))
    (hwf : GatesWF gs) (hvalid : ∀ w ∈ ws, w.valid gs.length = true) :
    let res := emitOrList gs ws
    res.1.length ≤ gs.length + ws.length ∧ (∃ ext, res.1 = gs ++ ext) ∧ GatesWF res.1 ∧
    res.2.valid res.1.length = true ∧
    (∀ z, res.2.eval z (evalMonoGates z res.1 []) = ws.any (fun w => w.eval z (evalMonoGates z gs []))) := by
  induction ws generalizing gs with
  | nil => dsimp only [emitOrList]; exact ⟨Nat.le_refl _, ⟨[], by simp⟩, hwf, rfl, fun _ => rfl⟩
  | cons w rest ih =>
      cases rest with
      | nil => dsimp only [emitOrList]; exact ⟨Nat.le_add_right _ _, ⟨[], by simp⟩, hwf,
          hvalid w List.mem_cons_self, fun z => by simp⟩
      | cons w2 rest2 =>
          dsimp only [emitOrList]
          have iht := ih gs hwf fun u hu => hvalid u (List.mem_cons_of_mem _ hu)
          dsimp only at iht
          set gs1 := (emitOrList gs (w2 :: rest2)).1; set wTail := (emitOrList gs (w2 :: rest2)).2
          obtain ⟨ext1, hext1⟩ := iht.2.1
          have hw_v1 : w.valid gs1.length = true :=
            MonoWire.valid_mono (by rw [hext1, List.length_append]; omega) (hvalid w List.mem_cons_self)
          have hg : (MonoGate.or w wTail).valid gs1.length = true := by
            dsimp [MonoGate.valid]; rw [hw_v1, iht.2.2.2.1]; rfl
          have he := emitMonoGate_spec gs1 (.or w wTail) iht.2.2.1 hg
          have hlen_gt : (emitMonoGate gs1 (.or w wTail)).1.length ≤ gs.length + (w :: w2 :: rest2).length := by
            have h1 := iht.1; have h2 := he.1; change gs1.length ≤ gs.length + (w2 :: rest2).length at h1
            change (emitMonoGate gs1 (.or w wTail)).1.length = gs1.length + 1 at h2
            rw [List.length_cons] at h1 ⊢; omega
          refine ⟨hlen_gt, ⟨ext1 ++ [MonoGate.or w wTail], by dsimp [emitMonoGate]; rw [hext1, List.append_assoc]⟩,
            he.2.1, he.2.2.1, fun z => ?_⟩
          rw [he.2.2.2 z]; dsimp only [MonoGate.eval]
          rw [hext1, MonoWire.eval_append z gs ext1 (hvalid w List.mem_cons_self),
            ← hext1, iht.2.2.2.2 z]; simp [List.any_cons]

private def buildAndPairs {nZ : Nat} (accGs : List (MonoGate nZ)) :
    List (MonoWire nZ × MonoWire nZ) → List (MonoGate nZ) × List (MonoWire nZ)
  | [] => (accGs, [])
  | (w₁, w₂) :: rest =>
      let (gs1, wAnd) := emitMonoGate accGs (.and w₁ w₂)
      let (gs2, tail) := buildAndPairs gs1 rest
      (gs2, wAnd :: tail)

/-- Emit `⋁_{(w₁, w₂) ∈ pairs} (w₁ && w₂)`, adding at most `2 * pairs.length` gates. -/
def emitAnyAndPair {nZ : Nat} (gs : List (MonoGate nZ))
    (pairs : List (MonoWire nZ × MonoWire nZ)) :
    List (MonoGate nZ) × MonoWire nZ :=
  let (gs1, andWires) := buildAndPairs gs pairs
  emitOrList gs1 andWires

private theorem buildAndPairs_spec {nZ : Nat} (gs0 : List (MonoGate nZ)) :
    ∀ (pairs : List (MonoWire nZ × MonoWire nZ)) (gs : List (MonoGate nZ)),
      GatesWF gs → (∃ ext0, gs = gs0 ++ ext0) →
      (∀ p ∈ pairs, p.1.valid gs0.length = true ∧ p.2.valid gs0.length = true) →
      let res := buildAndPairs gs pairs
      res.2.length = pairs.length ∧ res.1.length ≤ gs.length + pairs.length ∧
      (∃ ext, res.1 = gs ++ ext) ∧ GatesWF res.1 ∧ (∀ w ∈ res.2, w.valid res.1.length = true) ∧
      (∀ z, res.2.any (fun w => w.eval z (evalMonoGates z res.1 [])) =
        pairs.any (fun p => p.1.eval z (evalMonoGates z gs0 []) && p.2.eval z (evalMonoGates z gs0 []))) := by
  intro pairs; induction pairs with
  | nil => intro gs hwf _ _; exact ⟨rfl, Nat.le_refl _, ⟨[], by dsimp [buildAndPairs]; simp⟩, hwf,
      (fun _ h => by cases h), fun _ => rfl⟩
  | cons p rest ih =>
      intro gs hwf ⟨ext0, hext0⟩ hp
      dsimp only [buildAndPairs]
      have hp0 := hp p List.mem_cons_self
      have hlen0 : gs0.length ≤ gs.length := by rw [hext0, List.length_append]; omega
      have hv1 := MonoWire.valid_mono hlen0 hp0.1; have hv2 := MonoWire.valid_mono hlen0 hp0.2
      have hg : (MonoGate.and p.1 p.2).valid gs.length = true := by dsimp [MonoGate.valid]; rw [hv1, hv2]; rfl
      have he := emitMonoGate_spec gs (.and p.1 p.2) hwf hg
      set gs1 := (emitMonoGate gs (.and p.1 p.2)).1; set wAnd := (emitMonoGate gs (.and p.1 p.2)).2
      have ih1 := ih gs1 he.2.1
        ⟨ext0 ++ [MonoGate.and p.1 p.2], by dsimp [gs1, emitMonoGate]; rw [hext0, List.append_assoc]⟩
        (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      dsimp only at ih1; obtain ⟨ext2, hext2⟩ := ih1.2.2.1
      have hv0 : wAnd.valid gs1.length = true := he.2.2.1
      have hwAnd_v : wAnd.valid (buildAndPairs gs1 rest).1.length = true :=
        MonoWire.valid_mono (by rw [hext2, List.length_append]; omega) hv0
      have hlen_res : (buildAndPairs gs1 rest).1.length ≤ gs.length + (p :: rest).length := by
        have h1 := ih1.2.1; have h2 := he.1
        change (buildAndPairs gs1 rest).1.length ≤ gs1.length + rest.length at h1
        change gs1.length = gs.length + 1 at h2; rw [List.length_cons]; omega
      refine ⟨by rw [List.length_cons, ih1.1, List.length_cons], hlen_res,
        ⟨[MonoGate.and p.1 p.2] ++ ext2, by rw [hext2]; simp [gs1, emitMonoGate]⟩,
        ih1.2.2.2.1, fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hwAnd_v) (ih1.2.2.2.2.1 w), fun z => ?_⟩
      rw [List.any_cons, List.any_cons, ih1.2.2.2.2.2 z]; congr 1
      rw [hext2, MonoWire.eval_append z gs1 ext2 he.2.2.1, he.2.2.2 z]; dsimp only [MonoGate.eval]
      rw [hext0, MonoWire.eval_append z gs0 ext0 hp0.1, MonoWire.eval_append z gs0 ext0 hp0.2]

private theorem emitAnyAndPair_spec {nZ : Nat} (gs : List (MonoGate nZ))
    (pairs : List (MonoWire nZ × MonoWire nZ)) (hwf : GatesWF gs)
    (hp : ∀ p ∈ pairs, p.1.valid gs.length = true ∧ p.2.valid gs.length = true) :
    let res := emitAnyAndPair gs pairs
    res.1.length ≤ gs.length + 2 * pairs.length ∧ (∃ ext, res.1 = gs ++ ext) ∧ GatesWF res.1 ∧
    res.2.valid res.1.length = true ∧
    (∀ z, res.2.eval z (evalMonoGates z res.1 []) =
      pairs.any (fun p => p.1.eval z (evalMonoGates z gs []) && p.2.eval z (evalMonoGates z gs []))) := by
  dsimp only [emitAnyAndPair]
  have h1 := buildAndPairs_spec gs pairs gs hwf ⟨[], by simp⟩ hp; dsimp only at h1
  have h2 := emitOrList_spec _ _ h1.2.2.2.1 h1.2.2.2.2.1; dsimp only at h2
  obtain ⟨ext1, hext1⟩ := h1.2.2.1; obtain ⟨ext2, hext2⟩ := h2.2.1
  refine ⟨by rw [h1.1] at h2; omega, ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩,
    h2.2.2.1, h2.2.2.2.1, fun z => by rw [h2.2.2.2.2 z, h1.2.2.2.2.2 z]⟩

/-- Map `mk b` sequentially over `tuples`, threading gate list `gs` and collecting result wires. -/
def buildTupleTable {nZ : Nat} (gs : List (MonoGate nZ))
    (mk : List (MonoGate nZ) → List Int → List (MonoGate nZ) × MonoWire nZ) :
    List (List Int) → List (MonoGate nZ) × List (MonoWire nZ)
  | [] => (gs, [])
  | b :: bs => let (gs1, w) := mk gs b; let (gs2, ws) := buildTupleTable gs1 mk bs; (gs2, w :: ws)

private theorem buildTupleTable_spec {nZ : Nat} (gs0 : List (MonoGate nZ))
    (mk : List (MonoGate nZ) → List Int → List (MonoGate nZ) × MonoWire nZ)
    (perTupleBudget : Nat) (spec : List Int → Assignment nZ → Bool)
    (tuples : List (List Int)) (hwf0 : GatesWF gs0)
    (hmk : ∀ (gs : List (MonoGate nZ)) (b : List Int),
      GatesWF gs → (∃ ext0, gs = gs0 ++ ext0) → b ∈ tuples →
      (mk gs b).1.length ≤ gs.length + perTupleBudget ∧ (∃ ext, (mk gs b).1 = gs ++ ext) ∧
      GatesWF (mk gs b).1 ∧ (mk gs b).2.valid (mk gs b).1.length = true ∧
      (∀ z, (mk gs b).2.eval z (evalMonoGates z (mk gs b).1 []) = spec b z)) :
    let res := buildTupleTable gs0 mk tuples
    res.2.length = tuples.length ∧ res.1.length ≤ gs0.length + perTupleBudget * tuples.length ∧
    (∃ ext, res.1 = gs0 ++ ext) ∧ GatesWF res.1 ∧ (∀ w ∈ res.2, w.valid res.1.length = true) ∧
    (∀ (idx : Nat) (hidx : idx < tuples.length) (z : Assignment nZ),
      (res.2.getD idx (.const false)).eval z (evalMonoGates z res.1 []) = spec (tuples[idx]'hidx) z) := by
  suffices hgen : ∀ (ts : List (List Int)) (gs : List (MonoGate nZ)),
      (∀ b ∈ ts, b ∈ tuples) → GatesWF gs → (∃ ext0, gs = gs0 ++ ext0) →
      let res := buildTupleTable gs mk ts
      res.2.length = ts.length ∧ res.1.length ≤ gs.length + perTupleBudget * ts.length ∧
      (∃ ext, res.1 = gs ++ ext) ∧ GatesWF res.1 ∧ (∀ w ∈ res.2, w.valid res.1.length = true) ∧
      (∀ (idx : Nat) (hidx : idx < ts.length) (z : Assignment nZ),
        (res.2.getD idx (.const false)).eval z (evalMonoGates z res.1 []) = spec (ts[idx]'hidx) z) from
    hgen tuples gs0 (fun _ h => h) hwf0 ⟨[], by simp⟩
  intro ts; induction ts with
  | nil => intro gs _ hwf _; exact ⟨rfl, Nat.le_refl _, ⟨[], by dsimp [buildTupleTable]; simp⟩, hwf,
      (fun _ h => by cases h), fun idx h _ => False.elim (Nat.not_lt_zero idx h)⟩
  | cons b bs ih =>
      intro gs hsub hwf ⟨ext0, hext0⟩; dsimp only [buildTupleTable]
      have hm := hmk gs b hwf ⟨ext0, hext0⟩ (hsub b List.mem_cons_self)
      set gs1 := (mk gs b).1; set w := (mk gs b).2; obtain ⟨ext1, hext1⟩ := hm.2.1
      have hih := ih gs1 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        hm.2.2.1 ⟨ext0 ++ ext1, by rw [hext1, hext0, List.append_assoc]⟩
      dsimp only at hih; obtain ⟨ext2, hext2⟩ := hih.2.2.1
      have hw_v : w.valid (buildTupleTable gs1 mk bs).1.length = true :=
        MonoWire.valid_mono (by rw [hext2, List.length_append]; omega) hm.2.2.2.1
      have hlen_mul : gs1.length + perTupleBudget * bs.length ≤ gs.length + perTupleBudget * (b :: bs).length := by
        have h1 := hm.1; rw [List.length_cons, Nat.mul_succ]; omega
      refine ⟨by rw [List.length_cons, hih.1, List.length_cons], Nat.le_trans hih.2.1 hlen_mul,
        ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩, hih.2.2.2.1,
        fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ hw_v) (hih.2.2.2.2.1 u), fun idx hidx z => ?_⟩
      cases idx with
      | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, List.getElem_cons_zero]
          rw [hext2, MonoWire.eval_append z gs1 ext2 hm.2.2.2.1, hm.2.2.2.2 z]
      | succ idx' =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem_cons_succ]
          rw [← List.getD_eq_getElem?_getD]; exact hih.2.2.2.2.2 idx' (Nat.lt_of_succ_lt_succ hidx) z

/-! ### Part 1E: `R_k(CP)` Dynamic-Programming Compiler (`zPosOnlyInA`) -/

private theorem mem_allTuples_spec {W_X : Nat} :
    ∀ {r : Nat} {b : List Int}, b ∈ allTuples W_X r → b.length = r ∧ InGridRange W_X b
  | 0, b, hb => by
      simp only [allTuples, List.mem_singleton] at hb
      subst hb
      exact ⟨rfl, fun _ h => by cases h⟩
  | r + 1, b, hb => by
      dsimp only [allTuples] at hb
      obtain ⟨rest, hrest, hb'⟩ := List.mem_flatMap.mp hb
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hb'
      have hidx_lt : idx < gridBase W_X := List.mem_range.mp hidx
      obtain ⟨hlen_r, hr_r⟩ := mem_allTuples_spec hrest
      refine ⟨by simp [hlen_r], fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact gridVal_inRange hidx_lt
      · exact hr_r a hmem

/-- Maximum `X`-block coefficient sum among all `CPLineq`s occurring in an `RCPStep`. -/
def rcpStepMaxXWeight {nA nB nZ : Nat} : RCPStep (nA + nB + nZ) → Nat
  | .axClause c => lineqXWeight (clauseToCPLineq c)
  | .axNonneg v => lineqXWeight (spBoxNonneg v)
  | .axUpper v => lineqXWeight (spBoxUpper v)
  | .axSplit q => max (lineqXWeight q) (lineqXWeight (negSlab q))
  | .weaken _ target => target.foldl (fun m l => max m (lineqXWeight l)) 0
  | .elimContra _ l target =>
      max (lineqXWeight l) (target.foldl (fun m r => max m (lineqXWeight r)) 0)
  | .add _ _ l₁ l₂ target =>
      max (lineqXWeight l₁) (max (lineqXWeight l₂)
        (max (lineqXWeight (l₁.add l₂))
          (target.foldl (fun m r => max m (lineqXWeight r)) 0)))
  | .scale k _ l target =>
      max (lineqXWeight l) (max (lineqXWeight (l.scale k))
        (target.foldl (fun m r => max m (lineqXWeight r)) 0))
  | .div d _ l target =>
      max (lineqXWeight l) (max (lineqXWeight (l.div d))
        (target.foldl (fun m r => max m (lineqXWeight r)) 0))
  | .cut _ _ q target =>
      max (lineqXWeight q) (max (lineqXWeight (negSlab q))
        (target.foldl (fun m r => max m (lineqXWeight r)) 0))

/-- Maximum `Y`-block coefficient sum among all `CPLineq`s occurring in an `RCPStep`. -/
def rcpStepMaxYWeight {nA nB nZ : Nat} : RCPStep (nA + nB + nZ) → Nat
  | .axClause c => lineqYWeight (clauseToCPLineq c)
  | .axNonneg v => lineqYWeight (spBoxNonneg v)
  | .axUpper v => lineqYWeight (spBoxUpper v)
  | .axSplit q => max (lineqYWeight q) (lineqYWeight (negSlab q))
  | .weaken _ target => target.foldl (fun m l => max m (lineqYWeight l)) 0
  | .elimContra _ l target =>
      max (lineqYWeight l) (target.foldl (fun m r => max m (lineqYWeight r)) 0)
  | .add _ _ l₁ l₂ target =>
      max (lineqYWeight l₁) (max (lineqYWeight l₂)
        (max (lineqYWeight (l₁.add l₂))
          (target.foldl (fun m r => max m (lineqYWeight r)) 0)))
  | .scale k _ l target =>
      max (lineqYWeight l) (max (lineqYWeight (l.scale k))
        (target.foldl (fun m r => max m (lineqYWeight r)) 0))
  | .div d _ l target =>
      max (lineqYWeight l) (max (lineqYWeight (l.div d))
        (target.foldl (fun m r => max m (lineqYWeight r)) 0))
  | .cut _ _ q target =>
      max (lineqYWeight q) (max (lineqYWeight (negSlab q))
        (target.foldl (fun m r => max m (lineqYWeight r)) 0))

private theorem foldl_max_mono_fn {α : Type} (f g : α → Nat) (hfg : ∀ x, f x ≤ g x) :
    ∀ (xs : List α) (a b : Nat), a ≤ b →
      xs.foldl (fun m x => max m (f x)) a ≤ xs.foldl (fun m x => max m (g x)) b
  | [], _, _, hab => hab
  | x :: xs, a, b, hab =>
      foldl_max_mono_fn f g hfg xs (max a (f x)) (max b (g x))
        (max_le (Nat.le_trans hab (Nat.le_max_left _ _))
          (Nat.le_trans (hfg x) (Nat.le_max_right _ _)))

private theorem max4_le_max4 {a b c d a' b' c' d' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    max a (max b (max c d)) ≤ max a' (max b' (max c' d')) :=
  max_le (le_trans ha (le_max_left _ _))
    (le_trans (max_le (le_trans hb (le_max_left _ _))
      (le_trans (max_le (le_trans hc (le_max_left _ _)) (le_trans hd (le_max_right _ _)))
        (le_max_right _ _))) (le_max_right _ _))

private theorem max3_le_max3 {a b c a' b' c' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    max a (max b c) ≤ max a' (max b' c') :=
  max_le (le_trans ha (le_max_left _ _))
    (le_trans (max_le (le_trans hb (le_max_left _ _)) (le_trans hc (le_max_right _ _)))
      (le_max_right _ _))

/-- `rcpStepMaxXWeight s` is at most `rcpStepMaxUnaryWeight s`. -/
theorem rcpStepMaxXWeight_le_maxUnaryWeight {nA nB nZ : Nat} (s : RCPStep (nA + nB + nZ)) :
    rcpStepMaxXWeight s ≤ rcpStepMaxUnaryWeight s := by
  have hf : ∀ target : CPClause (nA + nB + nZ),
      target.foldl (fun m l => max m (lineqXWeight l)) 0 ≤
      target.foldl (fun m l => max m (cplineqUnaryWeight l)) 0 := fun target =>
    foldl_max_mono_fn lineqXWeight cplineqUnaryWeight lineqXWeight_le_unaryWeight target 0 0 (Nat.le_refl 0)
  have hl := lineqXWeight_le_unaryWeight (nA := nA) (nB := nB) (nZ := nZ)
  cases s with
  | axClause _ | axNonneg _ | axUpper _ => exact hl _
  | axSplit _ => exact max_le (le_trans (hl _) (le_max_left _ _)) (le_trans (hl _) (le_max_right _ _))
  | weaken _ _ => exact hf _
  | elimContra _ _ _ => exact max_le (le_trans (hl _) (le_max_left _ _)) (le_trans (hf _) (le_max_right _ _))
  | add _ _ _ _ _ => exact max4_le_max4 (hl _) (hl _) (hl _) (hf _)
  | scale _ _ _ _ | div _ _ _ _ | cut _ _ _ _ => exact max3_le_max3 (hl _) (hl _) (hf _)

/-- `rcpStepMaxYWeight s` is at most `rcpStepMaxUnaryWeight s`. -/
theorem rcpStepMaxYWeight_le_maxUnaryWeight {nA nB nZ : Nat} (s : RCPStep (nA + nB + nZ)) :
    rcpStepMaxYWeight s ≤ rcpStepMaxUnaryWeight s := by
  have hf : ∀ target : CPClause (nA + nB + nZ),
      target.foldl (fun m l => max m (lineqYWeight l)) 0 ≤
      target.foldl (fun m l => max m (cplineqUnaryWeight l)) 0 := fun target =>
    foldl_max_mono_fn lineqYWeight cplineqUnaryWeight lineqYWeight_le_unaryWeight target 0 0 (Nat.le_refl 0)
  have hl := lineqYWeight_le_unaryWeight (nA := nA) (nB := nB) (nZ := nZ)
  cases s with
  | axClause _ | axNonneg _ | axUpper _ => exact hl _
  | axSplit _ => exact max_le (le_trans (hl _) (le_max_left _ _)) (le_trans (hl _) (le_max_right _ _))
  | weaken _ _ => exact hf _
  | elimContra _ _ _ => exact max_le (le_trans (hl _) (le_max_left _ _)) (le_trans (hf _) (le_max_right _ _))
  | add _ _ _ _ _ => exact max4_le_max4 (hl _) (hl _) (hl _) (hf _)
  | scale _ _ _ _ | div _ _ _ _ | cut _ _ _ _ => exact max3_le_max3 (hl _) (hl _) (hf _)

/-- Predicate bounding `X`-block coefficient weights across all steps of an `RCPProof`. -/
def rcpProofHasXWeightBound {nA nB nZ : Nat} {cnf : CNF (nA + nB + nZ)} (W_X : Nat)
    (π : RCPProof cnf) : Prop :=
  ∀ s ∈ π.steps, rcpStepMaxXWeight s ≤ W_X

/-- Any unary weight bound `W` implies the `X`-block weight bound `W`. -/
theorem rcpProof_hasXWeightBound_of_hasWeightBound {nA nB nZ : Nat} {cnf : CNF (nA + nB + nZ)}
    {W : Nat} {π : RCPProof cnf} (hW : rcpProofHasWeightBound W π) :
    rcpProofHasXWeightBound W π :=
  fun s hs => Nat.le_trans (rcpStepMaxXWeight_le_maxUnaryWeight s) (hW s hs)

/-- Compiler state invariant linking prefix gate list `gs` with derived clause list `prev` and
compiled tuple wire tables `prevTables`. -/
def TableInv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (W_X : Nat)
    (gs : List (MonoGate nZ)) (prev : List (CPClause (nA + nB + nZ)))
    (prevTables : List (List (MonoWire nZ))) : Prop :=
  GatesWF gs ∧
  prevTables.length = prev.length ∧
  ∀ (idx : Nat) (hidx : idx < prev.length) (b : List Int),
    b.length = prev[idx].length → InGridRange W_X b →
    let w := (prevTables.getD idx []).getD (encodeTuple W_X b) (.const false)
    w.valid gs.length = true ∧
    (∀ (x : Assignment nA) (z : Assignment nZ),
      S.evalA x z = true → TuplePA x prev[idx] b →
      w.eval z (evalMonoGates z gs []) = true) ∧
    (∀ (y : Assignment nB) (z : Assignment nZ),
      S.evalB y z = true → TuplePB y z prev[idx] b →
      w.eval z (evalMonoGates z gs []) = false)

private theorem tableInv_empty {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (W_X : Nat) :
    TableInv S W_X [] [] [] :=
  ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), rfl, fun idx h => False.elim (Nat.not_lt_zero idx h)⟩

private theorem tableInv_append_gates {nA nB nZ : Nat} {S : SplitCNF nA nB nZ} {W_X : Nat}
    {gs ext : List (MonoGate nZ)} {prev : List (CPClause (nA + nB + nZ))}
    {prevTables : List (List (MonoWire nZ))}
    (hinv : TableInv S W_X gs prev prevTables) (hwf : GatesWF (gs ++ ext)) :
    TableInv S W_X (gs ++ ext) prev prevTables := by
  refine ⟨hwf, hinv.2.1, fun idx hidx b hlen hr => ?_⟩
  have h := hinv.2.2 idx hidx b hlen hr
  dsimp only at h ⊢
  refine ⟨MonoWire.valid_mono (by rw [List.length_append]; omega) h.1, fun x z hx hpa => ?_,
    fun y z hy hpb => ?_⟩
  · rw [MonoWire.eval_append z gs ext h.1]; exact h.2.1 x z hx hpa
  · rw [MonoWire.eval_append z gs ext h.1]; exact h.2.2 y z hy hpb

private theorem tableInv_snoc {nA nB nZ : Nat} {S : SplitCNF nA nB nZ} {W_X : Nat}
    {gs gs' : List (MonoGate nZ)} {prev : List (CPClause (nA + nB + nZ))}
    {prevTables : List (List (MonoWire nZ))} {Γ : CPClause (nA + nB + nZ)}
    {tbl : List (MonoWire nZ)}
    (hinv : TableInv S W_X gs prev prevTables)
    (hext : ∃ ext, gs' = gs ++ ext) (hwf : GatesWF gs')
    (hnew : ∀ (b : List Int), b.length = Γ.length → InGridRange W_X b →
      let w := tbl.getD (encodeTuple W_X b) (.const false)
      w.valid gs'.length = true ∧
      (∀ (x : Assignment nA) (z : Assignment nZ),
        S.evalA x z = true → TuplePA x Γ b → w.eval z (evalMonoGates z gs' []) = true) ∧
      (∀ (y : Assignment nB) (z : Assignment nZ),
        S.evalB y z = true → TuplePB y z Γ b → w.eval z (evalMonoGates z gs' []) = false)) :
    TableInv S W_X gs' (prev ++ [Γ]) (prevTables ++ [tbl]) := by
  obtain ⟨ext, rfl⟩ := hext
  have hpref := tableInv_append_gates hinv hwf
  refine ⟨hwf, by simp [hinv.2.1], fun idx hidx b hlen hr => ?_⟩
  by_cases hlt : idx < prev.length
  · have hlt' : idx < prevTables.length := hinv.2.1.symm ▸ hlt
    have hget_prev : (prevTables ++ [tbl]).getD idx [] = prevTables.getD idx [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
    simp only [List.getElem_append_left hlt] at hlen ⊢
    have h := hpref.2.2 idx hlt b hlen hr
    dsimp only at h ⊢
    rw [hget_prev]
    exact h
  · have hlen_app : (prev ++ [Γ]).length = prev.length + 1 := by simp
    have hidx_eq : idx = prev.length := by rw [hlen_app] at hidx; omega
    subst hidx_eq
    have hprev_eq : prevTables.length = prev.length := hinv.2.1
    have hget_last : (prevTables ++ [tbl]).getD prev.length [] = tbl := by
      simp [List.getD_eq_getElem?_getD, ← hprev_eq]
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero] at hlen ⊢
    rw [hget_last]
    exact hnew b hlen hr

/-- Compile one `RCPStep` over `prev`, `prevTables` into `(gs', stepTable)` by dynamic
programming over `b ∈ [-W_X, W_X]^Γ`. -/
def compileRCPStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (W_X : Nat)
    (gs : List (MonoGate nZ)) (prev : List (CPClause (nA + nB + nZ)))
    (prevTables : List (List (MonoWire nZ))) (s : RCPStep (nA + nB + nZ)) :
    List (MonoGate nZ) × List (MonoWire nZ) :=
  match s with
  | .axClause c =>
      if cnfMemBool c S.clausesA then
        let zs := zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c
        let (gs1, dp) := buildZCounter gs zs
        let m := clauseToCPLineq c
        let tbl := (allTuples W_X 1).map fun b =>
          let b0 := b.headD 0
          let thr := m.rhs - b0
          if thr ≤ 0 then .const true
          else if thr.toNat ≤ zs.length then dp.getD thr.toNat (.const false)
          else .const false
        (gs1, tbl)
      else
        (gs, (allTuples W_X 1).map fun b => .const (decide (0 ≤ b.headD 0)))
  | .axNonneg v =>
      if v.val < nA then
        (gs, (allTuples W_X 1).map fun b => .const (decide ((spBoxNonneg v).rhs ≤ b.headD 0)))
      else
        (gs, (allTuples W_X 1).map fun b => .const (decide (0 ≤ b.headD 0)))
  | .axUpper v =>
      if v.val < nA then
        (gs, (allTuples W_X 1).map fun b => .const (decide ((spBoxUpper v).rhs ≤ b.headD 0)))
      else
        (gs, (allTuples W_X 1).map fun b => .const (decide (0 ≤ b.headD 0)))
  | .axSplit _ =>
      (gs, (allTuples W_X 2).map fun b => .const (decide (0 ≤ b.getD 0 0 + b.getD 1 0)))
  | .weaken idx target =>
      let G := prev.getD idx []
      let tblG := prevTables.getD idx []
      (gs, (allTuples W_X target.length).map fun b =>
        tblG.getD (encodeTuple W_X (mapWeakenTuple G target b)) (.const false))
  | .elimContra idx _ target =>
      let G := prev.getD idx []
      let tblG := prevTables.getD idx []
      (gs, (allTuples W_X target.length).map fun b =>
        tblG.getD (encodeTuple W_X (mapSplitTuple G target 0 b)) (.const false))
  | .scale k idx _ target =>
      if k = 0 then
        (gs, (allTuples W_X (target.length + 1)).map fun b => .const (decide (0 ≤ b.headD 0)))
      else
        let G := prev.getD idx []
        let tblG := prevTables.getD idx []
        (gs, (allTuples W_X (target.length + 1)).map fun b =>
          let b0 := b.headD 0
          let bRest := b.tail
          tblG.getD (encodeTuple W_X (mapSplitTuple G target (b0 / (k : Int)) bRest)) (.const false))
  | .div d idx _ target =>
      let G := prev.getD idx []
      let tblG := prevTables.getD idx []
      (gs, (allTuples W_X (target.length + 1)).map fun b =>
        let b0 := b.headD 0
        let bRest := b.tail
        let aRaw := (d : Int) * b0
        if aRaw < -(W_X : Int) then .const false
        else tblG.getD (encodeTuple W_X (mapSplitTuple G target (min (W_X : Int) aRaw) bRest))
          (.const false))
  | .add i₁ i₂ _ _ target =>
      let G₁ := prev.getD i₁ []
      let G₂ := prev.getD i₂ []
      let tbl₁ := prevTables.getD i₁ []
      let tbl₂ := prevTables.getD i₂ []
      buildTupleTable gs (fun gsCur b =>
        let b0 := b.headD 0
        let bRest := b.tail
        let pairs := (List.range (gridBase W_X)).map fun idx =>
          let a := gridVal W_X idx
          if -(W_X : Int) ≤ b0 - a then
            (tbl₁.getD (encodeTuple W_X (mapSplitTuple G₁ target a bRest)) (.const false),
             tbl₂.getD (encodeTuple W_X (mapSplitTuple G₂ target (min (W_X : Int) (b0 - a)) bRest))
               (.const false))
          else
            (.const false, .const false)
        emitAnyAndPair gsCur pairs) (allTuples W_X (target.length + 1))
  | .cut i₁ i₂ _ target =>
      let G₁ := prev.getD i₁ []
      let G₂ := prev.getD i₂ []
      let tbl₁ := prevTables.getD i₁ []
      let tbl₂ := prevTables.getD i₂ []
      buildTupleTable gs (fun gsCur b =>
        let pairs := (List.range (gridBase W_X)).map fun idx =>
          let a := gridVal W_X idx
          (tbl₁.getD (encodeTuple W_X (mapSplitTuple G₁ target a b)) (.const false),
           tbl₂.getD (encodeTuple W_X (mapSplitTuple G₂ target (-a) b)) (.const false))
        emitAnyAndPair gsCur pairs) (allTuples W_X target.length)

private theorem gridBase_pos (W_X : Nat) : 1 ≤ gridBase W_X := by
  dsimp only [gridBase]; omega

private theorem ediv_inGridRange {W_X k : Nat} {b0 : Int} (hk : 0 < k)
    (hb : -(W_X : Int) ≤ b0 ∧ b0 ≤ (W_X : Int)) :
    -(W_X : Int) ≤ b0 / (k : Int) ∧ b0 / (k : Int) ≤ (W_X : Int) := by
  have hk_pos : (0 : Int) < (k : Int) := by omega
  have h1 : -(W_X : Int) * (k : Int) ≤ -(W_X : Int) := by nlinarith
  have h2 : (W_X : Int) ≤ (W_X : Int) * (k : Int) := by nlinarith
  exact ⟨Int.le_ediv_of_mul_le hk_pos (by linarith), Int.ediv_le_of_le_mul hk_pos (by linarith)⟩

private theorem isContradiction_lhs_zero {nA nB nZ : Nat} {l : CPLineq (nA + nB + nZ)}
    (hc : l.isContradiction = true) :
    1 ≤ l.rhs ∧
    (∀ x : Assignment nA, lhsX l x = 0) ∧
    (∀ y : Assignment nB, lhsY l y = 0) ∧
    (∀ z : Assignment nZ, lhsZ l z = 0) := by
  dsimp only [CPLineq.isContradiction] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  refine ⟨hc.2, fun x => ?_, fun y => ?_, fun z => ?_⟩
  · dsimp only [lhsX]; apply intSum_zero_local; intro i _; rw [hc.1 _ (List.mem_finRange _)]; simp
  · dsimp only [lhsY]; apply intSum_zero_local; intro j _; rw [hc.1 _ (List.mem_finRange _)]; simp
  · dsimp only [lhsZ]; apply intSum_zero_local; intro k _; rw [hc.1 _ (List.mem_finRange _)]; simp

private theorem evalA_clause_eval {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    {x : Assignment nA} {z : Assignment nZ} (hx : S.evalA x z = true)
    {c : Clause (nA + nB + nZ)} (hc : c ∈ S.clausesA) :
    (clauseToCPLineq c).rhs ≤ lhsX (clauseToCPLineq c) x + lhsZ (clauseToCPLineq c) z := by
  have hce : c.eval (splitAssign x (fun _ => false) z) = true :=
    (CNF.eval_eq_true_iff S.clausesA _).mp hx c hc
  have hle := (CPLineq.eval_eq_true_iff _ _).mp (clauseToCPLineq_sound c _ hce)
  rw [cpLineq_lhs_split, lhsY_zero_of_isAClause (S.onlyXZ c hc)] at hle
  omega

private theorem evalB_clause_eval {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    {y : Assignment nB} {z : Assignment nZ} (hy : S.evalB y z = true)
    {c : Clause (nA + nB + nZ)} (hc : c ∈ S.clausesB) :
    (clauseToCPLineq c).rhs ≤ lhsY (clauseToCPLineq c) y + lhsZ (clauseToCPLineq c) z := by
  have hce : c.eval (splitAssign (fun _ => false) y z) = true :=
    (CNF.eval_eq_true_iff S.clausesB _).mp hy c hc
  have hle := (CPLineq.eval_eq_true_iff _ _).mp (clauseToCPLineq_sound c _ hce)
  rw [cpLineq_lhs_split, lhsX_zero_of_isBClause (S.onlyYZ c hc)] at hle
  omega

private theorem prev_getElem?_data {α : Type} {xs : List α} {i : Nat} {g : α} (d : α)
    (h : xs[i]? = some g) : ∃ hlt : i < xs.length, xs.getD i d = g ∧ xs[i] = g := by
  have hlt : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  refine ⟨hlt, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
  · have := List.getElem?_eq_getElem hlt; rw [h] at this; exact Option.some.inj this.symm

private theorem boxAxiom_tableInv {nA nB nZ W_X : Nat} {S : SplitCNF nA nB nZ}
    {gs : List (MonoGate nZ)} {prev : List (CPClause (nA + nB + nZ))}
    {prevTables : List (List (MonoWire nZ))} (hinv : TableInv S W_X gs prev prevTables)
    (q : CPLineq (nA + nB + nZ)) (hsound : ∀ a, q.eval a = true) (isX : Bool)
    (hX : if isX then (∀ y z, lhsY q y = 0 ∧ lhsZ q z = 0) else (∀ x, lhsX q x = 0)) :
    let tbl := (allTuples W_X 1).map fun b => MonoWire.const (decide ((if isX then q.rhs else 0) ≤ b.headD 0))
    TableInv S W_X gs (prev ++ [q :: []]) (prevTables ++ [tbl]) := by
  refine tableInv_snoc hinv ⟨[], by simp⟩ hinv.1 fun b hlen hr => ?_
  rw [List.length_singleton] at hlen; rw [map_getD_of_allTuples _ (.const false : MonoWire nZ) hlen hr]
  rcases b with _ | ⟨b0, btail⟩
  · simp at hlen
  · have hnil : btail = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst hnil; dsimp only [List.headD]; cases isX
    · simp only [Bool.false_eq_true, ↓reduceIte] at hX ⊢
      refine ⟨rfl, fun x z _ hpa => ?_, fun y z _ hpb => ?_⟩
      · have h0 := (List.forall₂_cons.mp hpa).1; rw [hX x] at h0; exact decide_eq_true h0
      · have hev := (CPLineq.eval_eq_true_iff q (splitAssign (fun _ => false) y z)).mp (hsound _)
        rw [cpLineq_lhs_split, hX _] at hev; have h0 := (List.forall₂_cons.mp hpb).1; exact decide_eq_false (by omega)
    · simp only [↓reduceIte] at hX ⊢
      refine ⟨rfl, fun x z _ hpa => ?_, fun y z _ hpb => ?_⟩
      · have hev := (CPLineq.eval_eq_true_iff q (splitAssign x (fun _ => false) z)).mp (hsound _)
        rw [cpLineq_lhs_split, (hX (fun _ => false) z).1, (hX (fun _ => false) z).2] at hev
        have h0 := (List.forall₂_cons.mp hpa).1; exact decide_eq_true (by omega)
      · have h0 := (List.forall₂_cons.mp hpb).1; rw [(hX y z).1, (hX y z).2] at h0; exact decide_eq_false (by omega)

private theorem buildTupleTable_pairs_spec {nA nB nZ W_X r : Nat}
    {S : SplitCNF nA nB nZ} {gs : List (MonoGate nZ)}
    {prev : List (CPClause (nA + nB + nZ))} {prevTables : List (List (MonoWire nZ))}
    {target : CPClause (nA + nB + nZ)} (htlen : target.length = r)
    (hinv : TableInv S W_X gs prev prevTables)
    (pairsOf : List Int → List (MonoWire nZ × MonoWire nZ)) (hplen : ∀ b, (pairsOf b).length = gridBase W_X)
    (hpValid : ∀ b : List Int, b.length = r → InGridRange W_X b →
      ∀ p ∈ pairsOf b, p.1.valid gs.length = true ∧ p.2.valid gs.length = true)
    (hnew : ∀ b : List Int, b.length = r → InGridRange W_X b →
      (∀ x z, S.evalA x z = true → TuplePA x target b →
        (pairsOf b).any (fun p => p.1.eval z (evalMonoGates z gs []) && p.2.eval z (evalMonoGates z gs [])) = true) ∧
      (∀ y z, S.evalB y z = true → TuplePB y z target b →
        (pairsOf b).any (fun p => p.1.eval z (evalMonoGates z gs []) && p.2.eval z (evalMonoGates z gs [])) = false)) :
    let res := buildTupleTable gs (fun gsCur b => emitAnyAndPair gsCur (pairsOf b)) (allTuples W_X r)
    res.1.length ≤ gs.length + 2 * (gridBase W_X) ^ (r + 1) ∧
    TableInv S W_X res.1 (prev ++ [target]) (prevTables ++ [res.2]) := by
  set tuples := allTuples W_X r
  let spec : List Int → Assignment nZ → Bool := fun b z =>
    (pairsOf b).any fun p => p.1.eval z (evalMonoGates z gs []) && p.2.eval z (evalMonoGates z gs [])
  have hpv_tup : ∀ b ∈ tuples, ∀ p ∈ pairsOf b, p.1.valid gs.length = true ∧ p.2.valid gs.length = true :=
    fun b hb => let h := mem_allTuples_spec hb; hpValid b h.1 h.2
  have htb := buildTupleTable_spec gs (fun gsCur b => emitAnyAndPair gsCur (pairsOf b))
    (2 * gridBase W_X) spec tuples hinv.1 fun gsCur b hwf ⟨ext0, hext0⟩ hb => by
    have hea := emitAnyAndPair_spec gsCur (pairsOf b) hwf fun p hp =>
      let hpair := hpv_tup b hb p hp
      ⟨MonoWire.valid_mono (by rw [hext0, List.length_append]; omega) hpair.1,
       MonoWire.valid_mono (by rw [hext0, List.length_append]; omega) hpair.2⟩
    dsimp only at hea
    refine ⟨by rw [hplen b] at hea; exact hea.1, hea.2.1, hea.2.2.1, hea.2.2.2.1, fun z => ?_⟩
    rw [hea.2.2.2.2 z]; apply Bool.eq_iff_iff.mpr; simp only [spec, List.any_eq_true, Bool.and_eq_true]
    constructor <;> rintro ⟨p, hpm, hp1, hp2⟩ <;> have hp0 := hpv_tup b hb p hpm <;> refine ⟨p, hpm, ?_, ?_⟩
    · rwa [hext0, MonoWire.eval_append z gs ext0 hp0.1] at hp1
    · rwa [hext0, MonoWire.eval_append z gs ext0 hp0.2] at hp2
    · rwa [hext0, MonoWire.eval_append z gs ext0 hp0.1]
    · rwa [hext0, MonoWire.eval_append z gs ext0 hp0.2]
  dsimp only at htb
  have hsz : (buildTupleTable gs (fun gsCur b => emitAnyAndPair gsCur (pairsOf b)) tuples).1.length ≤
      gs.length + 2 * (gridBase W_X) ^ (r + 1) := by
    have h2 := htb.2.1; rw [allTuples_length] at h2
    have hpow : 2 * gridBase W_X * (gridBase W_X) ^ r = 2 * (gridBase W_X) ^ (r + 1) := by rw [Nat.pow_succ]; ring
    omega
  refine ⟨hsz, tableInv_snoc hinv htb.2.2.1 htb.2.2.2.1 fun b hlen hr => ?_⟩
  rw [htlen] at hlen; obtain ⟨hgetb, hidx_lt⟩ := allTuples_getElem?_encodeTuple hlen hr
  have hlt2 : encodeTuple W_X b <
      (buildTupleTable gs (fun gsCur b => emitAnyAndPair gsCur (pairsOf b)) tuples).2.length := by
    rw [htb.1]; exact hidx_lt
  have hw_mem : (buildTupleTable gs (fun gsCur b => emitAnyAndPair gsCur (pairsOf b)) tuples).2.getD
      (encodeTuple W_X b) (.const false) ∈
      (buildTupleTable gs (fun gsCur b => emitAnyAndPair gsCur (pairsOf b)) tuples).2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]; exact List.getElem_mem hlt2
  have hev := htb.2.2.2.2.2 (encodeTuple W_X b) hidx_lt
  rw [show tuples[encodeTuple W_X b] = b by
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hgetb] at hev
  obtain ⟨ha, hb⟩ := hnew b hlen hr
  exact ⟨htb.2.2.2.2.1 _ hw_mem, fun x z hx hpa => by rw [hev z]; exact ha x z hx hpa,
    fun y z hy hpb => by rw [hev z]; exact hb y z hy hpb⟩

private theorem compileRCPStep_spec {nA nB nZ W_X : Nat}
    {S : SplitCNF nA nB nZ} (hpos : S.zPosOnlyInA)
    {gs : List (MonoGate nZ)} {prev : List (CPClause (nA + nB + nZ))}
    {prevTables : List (List (MonoWire nZ))} {s : RCPStep (nA + nB + nZ)}
    (hinv : TableInv S W_X gs prev prevTables)
    (hs : s.isValid S.toCNF prev = true)
    (hweight : rcpStepMaxXWeight s ≤ W_X) :
    let res := compileRCPStep S W_X gs prev prevTables s
    res.1.length ≤ gs.length + (maxZLiterals S.clausesA) ^ 2 + 2 * (gridBase W_X) ^ (s.clause.length + 1) ∧
    TableInv S W_X res.1 (prev ++ [s.clause]) (prevTables ++ [res.2]) := by
  cases s with
  | axClause c =>
      have hcMem : c ∈ S.toCNF := (cnfMemBool_iff c S.toCNF).mp hs
      dsimp only [compileRCPStep, RCPStep.clause]
      by_cases hcA : cnfMemBool c S.clausesA = true
      · simp only [hcA, ↓reduceIte]
        set zs := zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c
        have hcA' : c ∈ S.clausesA := (cnfMemBool_iff c S.clausesA).mp hcA
        have hzs_le := length_zVarsOfClause_le_maxZLiterals hcA'
        have hzc := buildZCounter_spec gs zs hinv.1; dsimp only at hzc
        set gs1 := (buildZCounter gs zs).1; set dp := (buildZCounter gs zs).2
        have hsq : zs.length ^ 2 ≤ (maxZLiterals S.clausesA) ^ 2 := Nat.pow_le_pow_left hzs_le 2
        have hlen_c : gs1.length ≤ gs.length + (maxZLiterals S.clausesA) ^ 2 +
            2 * (gridBase W_X) ^ ([clauseToCPLineq c].length + 1) := by have h1 := hzc.2.1; omega
        refine ⟨hlen_c, tableInv_snoc hinv hzc.2.2.1 hzc.2.2.2.1 fun b hlen hr => ?_⟩
        rw [List.length_singleton] at hlen; rw [map_getD_of_allTuples _ (.const false : MonoWire nZ) hlen hr]
        rcases b with _ | ⟨b0, btail⟩
        · simp at hlen
        · have hnil : btail = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
          subst hnil; dsimp only [List.headD]
          have hz_eq : ∀ z, lhsZ (clauseToCPLineq c) z = (countZTrue zs z : Int) :=
            fun z => lhsZ_eq_countZTrue_of_pos (hpos c hcA') z
          refine ⟨?_, fun x z hx hpa => ?_, fun y z hy hpb => ?_⟩
          · by_cases h1 : (clauseToCPLineq c).rhs - b0 ≤ 0
            · simp only [h1, ↓reduceIte]; rfl
            · by_cases h2 : ((clauseToCPLineq c).rhs - b0).toNat ≤ zs.length
              · have hlt : ((clauseToCPLineq c).rhs - b0).toNat < dp.length := by rw [hzc.1]; omega
                simp only [h1, h2, ↓reduceIte]
                have hm : dp[((clauseToCPLineq c).rhs - b0).toNat] ∈ dp := List.getElem_mem hlt
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                exact hzc.2.2.2.2.1 _ hm
              · simp only [h1, h2, ↓reduceIte]; rfl
          · have hax := evalA_clause_eval hx hcA'; rw [hz_eq] at hax
            have hb0 : lhsX (clauseToCPLineq c) x ≤ b0 := (List.forall₂_cons.mp hpa).1
            by_cases h1 : (clauseToCPLineq c).rhs - b0 ≤ 0
            · simp only [h1, ↓reduceIte]; rfl
            · by_cases h2 : ((clauseToCPLineq c).rhs - b0).toNat ≤ zs.length
              · have hlt : ((clauseToCPLineq c).rhs - b0).toNat < dp.length := by rw [hzc.1]; omega
                simp only [h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hlt, Option.getD_some, hzc.2.2.2.2.2 _ hlt z]
                exact decide_eq_true (by omega)
              · exfalso; have hcnt := countZTrue_le_length zs z; omega
          · have hby : lhsY (clauseToCPLineq c) y + lhsZ (clauseToCPLineq c) z + b0 <
                (clauseToCPLineq c).rhs := (List.forall₂_cons.mp hpb).1
            rw [lhsY_zero_of_isAClause (S.onlyXZ c hcA'), hz_eq] at hby
            have hpos_thr : ¬ ((clauseToCPLineq c).rhs - b0 ≤ 0) := by omega
            simp only [hpos_thr, ↓reduceIte]
            by_cases h2 : ((clauseToCPLineq c).rhs - b0).toNat ≤ zs.length
            · have hlt : ((clauseToCPLineq c).rhs - b0).toNat < dp.length := by rw [hzc.1]; omega
              simp only [h2, ↓reduceIte, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hlt, Option.getD_some, hzc.2.2.2.2.2 _ hlt z]
              exact decide_eq_false (by omega)
            · simp only [h2, ↓reduceIte]; rfl
      · have hcAf : cnfMemBool c S.clausesA = false := Bool.eq_false_iff.mpr hcA
        simp only [hcAf, Bool.false_eq_true, ↓reduceIte]
        have hcB' : c ∈ S.clausesB := by
          rcases List.mem_append.mp hcMem with ha | hb
          · exact False.elim (hcA ((cnfMemBool_iff c S.clausesA).mpr ha))
          · exact hb
        refine ⟨by omega, tableInv_snoc hinv ⟨[], by simp⟩ hinv.1 fun b hlen hr => ?_⟩
        rw [List.length_singleton] at hlen; rw [map_getD_of_allTuples _ (.const false : MonoWire nZ) hlen hr]
        rcases b with _ | ⟨b0, btail⟩
        · simp at hlen
        · have hnil : btail = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
          subst hnil; dsimp only [List.headD]
          refine ⟨rfl, fun x z _ hpa => ?_, fun y z hy hpb => ?_⟩
          · have hb0 := (List.forall₂_cons.mp hpa).1
            rw [lhsX_zero_of_isBClause (S.onlyYZ c hcB')] at hb0; exact decide_eq_true hb0
          · have hby := evalB_clause_eval hy hcB'
            have hb0 := (List.forall₂_cons.mp hpb).1; exact decide_eq_false (by omega)
  | axNonneg v =>
      dsimp only [compileRCPStep, RCPStep.clause]
      by_cases hv : v.val < nA
      · simp only [hv, ↓reduceIte]
        exact ⟨by omega, boxAxiom_tableInv hinv (spBoxNonneg v) (spBoxNonneg_eval v) true
          (fun y z => ⟨(lhsY_zero_of_boxX hv y).1, (lhsZ_zero_of_boxX hv z).1⟩)⟩
      · simp only [hv, ↓reduceIte]
        have hge : nA ≤ v.val := Nat.le_of_not_lt hv
        exact ⟨by omega, boxAxiom_tableInv hinv (spBoxNonneg v) (spBoxNonneg_eval v) false
          (fun x => (lhsX_zero_of_boxYZ hge x).1)⟩
  | axUpper v =>
      dsimp only [compileRCPStep, RCPStep.clause]
      by_cases hv : v.val < nA
      · simp only [hv, ↓reduceIte]
        exact ⟨by omega, boxAxiom_tableInv hinv (spBoxUpper v) (spBoxUpper_eval v) true
          (fun y z => ⟨(lhsY_zero_of_boxX hv y).2, (lhsZ_zero_of_boxX hv z).2⟩)⟩
      · simp only [hv, ↓reduceIte]
        have hge : nA ≤ v.val := Nat.le_of_not_lt hv
        exact ⟨by omega, boxAxiom_tableInv hinv (spBoxUpper v) (spBoxUpper_eval v) false
          (fun x => (lhsX_zero_of_boxYZ hge x).2)⟩
  | axSplit q =>
      dsimp only [compileRCPStep, RCPStep.clause]
      refine ⟨by omega, tableInv_snoc hinv ⟨[], by simp⟩ hinv.1 fun b hlen hr => ?_⟩
      dsimp only [List.length_cons, List.length_nil] at hlen
      rw [map_getD_of_allTuples _ (.const false : MonoWire nZ) hlen hr]
      rcases b with _ | ⟨b0, brest⟩
      · simp at hlen
      · rcases brest with _ | ⟨b1, btail⟩
        · simp at hlen
        · have hnil : btail = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
          subst hnil
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          refine ⟨rfl, fun x z _ hpa => ?_, fun y z _ hpb => ?_⟩
          · obtain ⟨h0, h1⟩ := List.forall₂_cons.mp hpa
            have h1' := (List.forall₂_cons.mp h1).1
            rw [lhsX_negSlab] at h1'
            exact decide_eq_true (by omega)
          · obtain ⟨h0, h1⟩ := List.forall₂_cons.mp hpb
            have h1' := (List.forall₂_cons.mp h1).1
            rw [lhsY_negSlab, lhsZ_negSlab] at h1'
            dsimp only [negSlab] at h1'
            exact decide_eq_false (by omega)
  | weaken idx target =>
      dsimp only [RCPStep.isValid] at hs
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some G =>
          rw [hget] at hs
          obtain ⟨hlt, hGeq, hGidx⟩ := prev_getElem?_data [] hget
          dsimp only [compileRCPStep, RCPStep.clause]
          refine ⟨by omega, tableInv_snoc hinv ⟨[], by simp⟩ hinv.1 fun b hlen hr => ?_⟩
          rw [map_getD_of_allTuples _ (.const false : MonoWire nZ) hlen hr, hGeq]
          obtain ⟨hwlen, hwr, hwa, hwb⟩ := mapWeakenTuple_spec hs hlen hr
          have hrec := hinv.2.2 idx hlt (mapWeakenTuple G target b) (hGidx ▸ hwlen) hwr
          dsimp only at hrec
          rw [hGidx] at hrec
          exact ⟨hrec.1, fun x z hx hpa => hrec.2.1 x z hx (hwa x hpa),
            fun y z hy hpb => hrec.2.2 y z hy (hwb y z hpb)⟩
  | elimContra idx l target =>
      dsimp only [RCPStep.isValid] at hs
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some G =>
          rw [hget] at hs
          simp only [Bool.and_eq_true] at hs
          obtain ⟨hlt, hGeq, hGidx⟩ := prev_getElem?_data [] hget
          obtain ⟨hrhs, hx0, hy0, hz0⟩ := isContradiction_lhs_zero hs.1
          dsimp only [compileRCPStep, RCPStep.clause]
          refine ⟨by omega, tableInv_snoc hinv ⟨[], by simp⟩ hinv.1 fun b hlen hr => ?_⟩
          rw [map_getD_of_allTuples _ (.const false : MonoWire nZ) hlen hr, hGeq]
          obtain ⟨hslen, hsr, hsa, hsb⟩ :=
            mapSplitTuple_spec (a := (0 : Int)) hs.2 hlen hr ⟨by omega, by omega⟩
          have hrec := hinv.2.2 idx hlt (mapSplitTuple G target 0 b) (hGidx ▸ hslen) hsr
          dsimp only at hrec
          rw [hGidx] at hrec
          exact ⟨hrec.1,
            fun x z hx hpa => hrec.2.1 x z hx (hsa x (by rw [hx0 x]) hpa),
            fun y z hy hpb => hrec.2.2 y z hy (hsb y z (by rw [hy0 y, hz0 z]; omega) hpb)⟩
  | scale k idx l target =>
      dsimp only [RCPStep.isValid] at hs
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some G =>
          rw [hget] at hs
          obtain ⟨hlt, hGeq, hGidx⟩ := prev_getElem?_data [] hget
          dsimp only [compileRCPStep, RCPStep.clause]
          by_cases hk0 : k = 0
          · subst hk0
            simp only [↓reduceIte]
            refine ⟨by omega, tableInv_snoc hinv ⟨[], by simp⟩ hinv.1 fun b hlen hr => ?_⟩
            rw [List.length_cons] at hlen
            rw [map_getD_of_allTuples _ (.const false : MonoWire nZ) hlen hr]
            rcases b with _ | ⟨b0, bRest⟩
            · simp at hlen
            · dsimp only [List.headD]
              refine ⟨rfl, fun x z _ hpa => ?_, fun y z _ hpb => ?_⟩
              · have hb0 := (List.forall₂_cons.mp hpa).1
                rw [lhsX_scale] at hb0
                simp only [Nat.cast_zero, Int.zero_mul] at hb0
                exact decide_eq_true hb0
              · have hb0 := (List.forall₂_cons.mp hpb).1
                rw [lhsY_scale, lhsZ_scale] at hb0
                dsimp only [CPLineq.scale] at hb0
                simp only [Nat.cast_zero, Int.zero_mul, Int.add_zero, Int.zero_add] at hb0
                exact decide_eq_false (by omega)
          · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
            simp only [hk0, ↓reduceIte]
            refine ⟨by omega, tableInv_snoc hinv ⟨[], by simp⟩ hinv.1 fun b hlen hr => ?_⟩
            rw [List.length_cons] at hlen
            rw [map_getD_of_allTuples _ (.const false : MonoWire nZ) hlen hr, hGeq]
            rcases b with _ | ⟨b0, bRest⟩
            · simp at hlen
            · dsimp only [List.headD, List.tail]
              have hlenR : bRest.length = target.length := by simp at hlen; omega
              have hr0 := hr b0 List.mem_cons_self
              have hrR : InGridRange W_X bRest := fun a ha => hr a (List.mem_cons_of_mem _ ha)
              have ha := ediv_inGridRange hk_pos hr0
              obtain ⟨hslen, hsr, hsa, hsb⟩ := mapSplitTuple_spec hs hlenR hrR ha
              have hrec := hinv.2.2 idx hlt (mapSplitTuple G target (b0 / (k : Int)) bRest)
                (hGidx ▸ hslen) hsr
              dsimp only at hrec
              rw [hGidx] at hrec
              refine ⟨hrec.1, fun x z hx hpa => ?_, fun y z hy hpb => ?_⟩
              · obtain ⟨hb0, hpR⟩ := List.forall₂_cons.mp hpa
                rw [lhsX_scale] at hb0
                have hdiv : lhsX l x ≤ b0 / (k : Int) :=
                  Int.le_ediv_of_mul_le (by omega) (by rw [Int.mul_comm]; exact hb0)
                exact hrec.2.1 x z hx (hsa x hdiv hpR)
              · obtain ⟨hb0, hpR⟩ := List.forall₂_cons.mp hpb
                rw [lhsY_scale, lhsZ_scale] at hb0
                dsimp only [CPLineq.scale] at hb0
                have hmod := Int.mul_ediv_add_emod b0 (k : Int)
                have hm0 : 0 ≤ b0 % (k : Int) := Int.emod_nonneg b0 (by omega)
                have hmul_lt : (k : Int) * (lhsY l y + lhsZ l z + b0 / (k : Int)) < (k : Int) * l.rhs := by
                  nlinarith
                have hlt_rhs : lhsY l y + lhsZ l z + b0 / (k : Int) < l.rhs := by nlinarith
                exact hrec.2.2 y z hy (hsb y z hlt_rhs hpR)
  | div d idx l target =>
      dsimp only [RCPStep.isValid] at hs
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some G =>
          rw [hget] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          have hd_pos : 0 < d := hs.1.1
          have hdiv : cplineqDivisible d l = true := hs.1.2
          have hsplit : cpClauseSplitCheck G l target = true := hs.2
          have hl_wt : lineqXWeight l ≤ W_X := by
            dsimp only [rcpStepMaxXWeight] at hweight
            exact Nat.le_trans (Nat.le_max_left _ _) hweight
          obtain ⟨hlt, hGeq, hGidx⟩ := prev_getElem?_data [] hget
          dsimp only [compileRCPStep, RCPStep.clause]
          refine ⟨by omega, tableInv_snoc hinv ⟨[], by simp⟩ hinv.1 fun b hlen hr => ?_⟩
          rw [List.length_cons] at hlen
          rw [map_getD_of_allTuples _ (.const false : MonoWire nZ) hlen hr, hGeq]
          rcases b with _ | ⟨b0, bRest⟩
          · simp at hlen
          · dsimp only [List.headD, List.tail]
            have hlenR : bRest.length = target.length := by simp at hlen; omega
            have hrR : InGridRange W_X bRest := fun a ha => hr a (List.mem_cons_of_mem _ ha)
            by_cases hlow : (d : Int) * b0 < -(W_X : Int)
            · simp only [hlow, ↓reduceIte]
              refine ⟨rfl, fun x z _ hpa => ?_, fun _ _ _ _ => rfl⟩
              exfalso
              have hb0 := (List.forall₂_cons.mp hpa).1
              have hxbd := lhsX_abs_le_lineqXWeight l x
              have hmul := lhsX_div_mul hdiv x
              have hd_ge : (0 : Int) < (d : Int) := by omega
              nlinarith
            · simp only [hlow, ↓reduceIte]
              have ha_range : -(W_X : Int) ≤ min (W_X : Int) ((d : Int) * b0) ∧
                  min (W_X : Int) ((d : Int) * b0) ≤ (W_X : Int) := ⟨by omega, min_le_left _ _⟩
              obtain ⟨hslen, hsr, hsa, hsb⟩ := mapSplitTuple_spec hsplit hlenR hrR ha_range
              have hrec := hinv.2.2 idx hlt
                (mapSplitTuple G target (min (W_X : Int) ((d : Int) * b0)) bRest)
                (hGidx ▸ hslen) hsr
              dsimp only at hrec
              rw [hGidx] at hrec
              refine ⟨hrec.1, fun x z hx hpa => ?_, fun y z hy hpb => ?_⟩
              · obtain ⟨hb0, hpR⟩ := List.forall₂_cons.mp hpa
                have hxbd := lhsX_abs_le_lineqXWeight l x
                have hmul := lhsX_div_mul hdiv x
                have hle1 : lhsX l x ≤ (W_X : Int) := by omega
                have hle2 : lhsX l x ≤ (d : Int) * b0 := by nlinarith
                exact hrec.2.1 x z hx (hsa x (le_min hle1 hle2) hpR)
              · obtain ⟨hb0, hpR⟩ := List.forall₂_cons.mp hpb
                change lhsY (l.div d) y + lhsZ (l.div d) z + b0 < ceilDiv l.rhs d at hb0
                have hmul_lt := mul_lt_of_lt_ceilDiv hd_pos hb0
                rw [mul_add, mul_add, lhsY_div_mul hdiv y, lhsZ_div_mul hdiv z] at hmul_lt
                have hlt_min : lhsY l y + lhsZ l z + min (W_X : Int) ((d : Int) * b0) < l.rhs :=
                  lt_of_le_of_lt (by linarith [min_le_right (W_X : Int) ((d : Int) * b0)]) hmul_lt
                exact hrec.2.2 y z hy (hsb y z hlt_min hpR)
  | add i₁ i₂ l₁ l₂ target =>
      dsimp only [RCPStep.isValid] at hs
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hs; cases hs
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hs; cases hs
          | some G₂ =>
              rw [h1, h2] at hs; simp only [Bool.and_eq_true] at hs
              obtain ⟨hlt1, hG1eq, hG1idx⟩ := prev_getElem?_data [] h1
              obtain ⟨hlt2, hG2eq, hG2idx⟩ := prev_getElem?_data [] h2
              have hl1_wt : lineqXWeight l₁ ≤ W_X := by
                dsimp only [rcpStepMaxXWeight] at hweight; exact Nat.le_trans (Nat.le_max_left _ _) hweight
              have hl2_wt : lineqXWeight l₂ ≤ W_X := by
                dsimp only [rcpStepMaxXWeight] at hweight
                exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hweight
              dsimp only [compileRCPStep, RCPStep.clause]; rw [hG1eq, hG2eq]
              let pairsOf : List Int → List (MonoWire nZ × MonoWire nZ) := fun b =>
                (List.range (gridBase W_X)).map fun idx =>
                  let a := gridVal W_X idx
                  if -(W_X : Int) ≤ b.headD 0 - a then
                    ((prevTables.getD i₁ []).getD (encodeTuple W_X (mapSplitTuple G₁ target a b.tail))
                        (.const false),
                     (prevTables.getD i₂ []).getD
                        (encodeTuple W_X (mapSplitTuple G₂ target (min (W_X : Int) (b.headD 0 - a)) b.tail))
                        (.const false))
                  else (.const false, .const false)
              have hres := buildTupleTable_pairs_spec (r := target.length + 1)
                (target := l₁.add l₂ :: target) (List.length_cons) hinv pairsOf
                (fun b => by dsimp only [pairsOf]; rw [List.length_map, List.length_range])
                (fun b hlenb hrb p hp => by
                  rcases b with _ | ⟨b0, bRest⟩
                  · simp at hlenb
                  · have hlenR : bRest.length = target.length := by simp at hlenb; omega
                    have hrR : InGridRange W_X bRest := fun a ha => hrb a (List.mem_cons_of_mem _ ha)
                    dsimp only [pairsOf, List.headD, List.tail] at hp
                    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hp
                    have hidx_lt := List.mem_range.mp hidx
                    by_cases hok : -(W_X : Int) ≤ b0 - gridVal W_X idx
                    · simp only [hok, ↓reduceIte]
                      obtain ⟨hsl1, hsr1, _, _⟩ := mapSplitTuple_spec hs.1 hlenR hrR (gridVal_inRange hidx_lt)
                      obtain ⟨hsl2, hsr2, _, _⟩ :=
                        mapSplitTuple_spec (a := min (W_X : Int) (b0 - gridVal W_X idx)) hs.2 hlenR hrR
                          ⟨by omega, min_le_left _ _⟩
                      exact ⟨(hinv.2.2 i₁ hlt1 _ (hG1idx ▸ hsl1) hsr1).1,
                        (hinv.2.2 i₂ hlt2 _ (hG2idx ▸ hsl2) hsr2).1⟩
                    · simp only [hok, ↓reduceIte]; exact ⟨rfl, rfl⟩)
                (fun b hlen hrb => by
                  rcases b with _ | ⟨b0, bRest⟩
                  · simp at hlen
                  · have hlenR : bRest.length = target.length := by simp at hlen; omega
                    have hrR : InGridRange W_X bRest := fun a ha => hrb a (List.mem_cons_of_mem _ ha)
                    refine ⟨fun x z hx hpa => ?_, fun y z hy hpb => ?_⟩
                    · obtain ⟨hb0, hpR⟩ := List.forall₂_cons.mp hpa
                      rw [lhsX_add] at hb0
                      set a := lhsX l₁ x
                      have ha_bd := lhsX_abs_le_lineqXWeight l₁ x
                      have ha_rg : -(W_X : Int) ≤ a ∧ a ≤ (W_X : Int) := ⟨by omega, by omega⟩
                      have hl2_bd := lhsX_abs_le_lineqXWeight l₂ x
                      have hok : -(W_X : Int) ≤ b0 - a := by omega
                      obtain ⟨hsl1, hsr1, hsa1, _⟩ := mapSplitTuple_spec hs.1 hlenR hrR ha_rg
                      obtain ⟨hsl2, hsr2, hsa2, _⟩ :=
                        mapSplitTuple_spec (a := min (W_X : Int) (b0 - a)) hs.2 hlenR hrR
                          ⟨by omega, min_le_left _ _⟩
                      have hrec1 := hinv.2.2 i₁ hlt1 _ (hG1idx ▸ hsl1) hsr1
                      have hrec2 := hinv.2.2 i₂ hlt2 _ (hG2idx ▸ hsl2) hsr2
                      dsimp only at hrec1 hrec2; rw [hG1idx] at hrec1; rw [hG2idx] at hrec2
                      dsimp only [pairsOf, List.headD, List.tail]; rw [List.any_eq_true]
                      refine ⟨_, List.mem_map.mpr ⟨valToGrid W_X a,
                        List.mem_range.mpr (valToGrid_lt ha_rg), rfl⟩, ?_⟩
                      rw [gridVal_valToGrid ha_rg]
                      simp only [hok, ↓reduceIte, Bool.and_eq_true]
                      exact ⟨hrec1.2.1 x z hx (hsa1 x (le_refl _) hpR),
                        hrec2.2.1 x z hx (hsa2 x (le_min (by omega) (by omega)) hpR)⟩
                    · obtain ⟨hb0, hpR⟩ := List.forall₂_cons.mp hpb
                      rw [lhsY_add, lhsZ_add] at hb0; dsimp only [CPLineq.add] at hb0
                      dsimp only [pairsOf, List.headD, List.tail]; rw [List.any_eq_false]
                      intro p hp; obtain ⟨idx_g, hidx_g, rfl⟩ := List.mem_map.mp hp
                      set a := gridVal W_X idx_g
                      by_cases hok : -(W_X : Int) ≤ b0 - a
                      · simp only [hok, ↓reduceIte]
                        obtain ⟨hsl1, hsr1, _, hsb1⟩ := mapSplitTuple_spec hs.1 hlenR hrR
                          (gridVal_inRange (List.mem_range.mp hidx_g))
                        obtain ⟨hsl2, hsr2, _, hsb2⟩ :=
                          mapSplitTuple_spec (a := min (W_X : Int) (b0 - a)) hs.2 hlenR hrR
                            ⟨by omega, min_le_left _ _⟩
                        have hmin := min_le_right (W_X : Int) (b0 - a)
                        by_cases hleft : lhsY l₁ y + lhsZ l₁ z + a < l₁.rhs
                        · have hrec1 := hinv.2.2 i₁ hlt1 _ (hG1idx ▸ hsl1) hsr1
                          dsimp only at hrec1; rw [hG1idx] at hrec1
                          have hw1 := hrec1.2.2 y z hy (hsb1 y z hleft hpR)
                          simp only [Bool.and_eq_true, not_and]; intro h1
                          exact False.elim (Bool.false_ne_true (hw1.symm.trans h1))
                        · have hright : lhsY l₂ y + lhsZ l₂ z + min (W_X : Int) (b0 - a) < l₂.rhs := by omega
                          have hrec2 := hinv.2.2 i₂ hlt2 _ (hG2idx ▸ hsl2) hsr2
                          dsimp only at hrec2; rw [hG2idx] at hrec2
                          have hw2 := hrec2.2.2 y z hy (hsb2 y z hright hpR)
                          simp only [Bool.and_eq_true, not_and]; intro _ h2
                          exact False.elim (Bool.false_ne_true (hw2.symm.trans h2))
                      · simp only [hok, ↓reduceIte]; simp [MonoWire.eval])
              exact ⟨Nat.le_trans hres.1 (by rw [List.length_cons]; omega), hres.2⟩
  | cut i₁ i₂ q target =>
      dsimp only [RCPStep.isValid] at hs
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hs; cases hs
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hs; cases hs
          | some G₂ =>
              rw [h1, h2] at hs; simp only [Bool.and_eq_true] at hs
              obtain ⟨hlt1, hG1eq, hG1idx⟩ := prev_getElem?_data [] h1
              obtain ⟨hlt2, hG2eq, hG2idx⟩ := prev_getElem?_data [] h2
              have hq_wt : lineqXWeight q ≤ W_X := by
                dsimp only [rcpStepMaxXWeight] at hweight; exact Nat.le_trans (Nat.le_max_left _ _) hweight
              dsimp only [compileRCPStep, RCPStep.clause]; rw [hG1eq, hG2eq]
              let pairsOf : List Int → List (MonoWire nZ × MonoWire nZ) := fun b =>
                (List.range (gridBase W_X)).map fun idx =>
                  let a := gridVal W_X idx
                  ((prevTables.getD i₁ []).getD (encodeTuple W_X (mapSplitTuple G₁ target a b)) (.const false),
                   (prevTables.getD i₂ []).getD (encodeTuple W_X (mapSplitTuple G₂ target (-a) b)) (.const false))
              have hres := buildTupleTable_pairs_spec (r := target.length)
                (target := target) rfl hinv pairsOf
                (fun b => by dsimp only [pairsOf]; rw [List.length_map, List.length_range])
                (fun b hlenb hrb p hp => by
                  dsimp only [pairsOf] at hp
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hp
                  have ha1 := gridVal_inRange (List.mem_range.mp hidx)
                  obtain ⟨hsl1, hsr1, _, _⟩ := mapSplitTuple_spec hs.1 hlenb hrb ha1
                  obtain ⟨hsl2, hsr2, _, _⟩ :=
                    mapSplitTuple_spec (a := -gridVal W_X idx) hs.2 hlenb hrb ⟨by omega, by omega⟩
                  exact ⟨(hinv.2.2 i₁ hlt1 _ (hG1idx ▸ hsl1) hsr1).1,
                    (hinv.2.2 i₂ hlt2 _ (hG2idx ▸ hsl2) hsr2).1⟩)
                (fun b hlen hrb => by
                  refine ⟨fun x z hx hpa => ?_, fun y z hy hpb => ?_⟩
                  · set a := lhsX q x
                    have ha_bd := lhsX_abs_le_lineqXWeight q x
                    have ha_rg : -(W_X : Int) ≤ a ∧ a ≤ (W_X : Int) := ⟨by omega, by omega⟩
                    obtain ⟨hsl1, hsr1, hsa1, _⟩ := mapSplitTuple_spec hs.1 hlen hrb ha_rg
                    obtain ⟨hsl2, hsr2, hsa2, _⟩ :=
                      mapSplitTuple_spec (a := -a) hs.2 hlen hrb ⟨by omega, by omega⟩
                    have hrec1 := hinv.2.2 i₁ hlt1 _ (hG1idx ▸ hsl1) hsr1
                    have hrec2 := hinv.2.2 i₂ hlt2 _ (hG2idx ▸ hsl2) hsr2
                    dsimp only at hrec1 hrec2; rw [hG1idx] at hrec1; rw [hG2idx] at hrec2
                    dsimp only [pairsOf]; rw [List.any_eq_true]
                    refine ⟨_, List.mem_map.mpr ⟨valToGrid W_X a,
                      List.mem_range.mpr (valToGrid_lt ha_rg), rfl⟩, ?_⟩
                    rw [gridVal_valToGrid ha_rg]; simp only [Bool.and_eq_true]
                    exact ⟨hrec1.2.1 x z hx (hsa1 x (le_refl _) hpa),
                      hrec2.2.1 x z hx (hsa2 x (by rw [lhsX_negSlab]) hpa)⟩
                  · dsimp only [pairsOf]; rw [List.any_eq_false]
                    intro p hp; obtain ⟨idx_g, hidx_g, rfl⟩ := List.mem_map.mp hp
                    have ha1 := gridVal_inRange (List.mem_range.mp hidx_g)
                    obtain ⟨hsl1, hsr1, _, hsb1⟩ := mapSplitTuple_spec hs.1 hlen hrb ha1
                    obtain ⟨hsl2, hsr2, _, hsb2⟩ :=
                      mapSplitTuple_spec (a := -gridVal W_X idx_g) hs.2 hlen hrb
                        ⟨by linarith [ha1.2], by linarith [ha1.1]⟩
                    by_cases hleft : lhsY q y + lhsZ q z + gridVal W_X idx_g < q.rhs
                    · have hrec1 := hinv.2.2 i₁ hlt1 _ (hG1idx ▸ hsl1) hsr1
                      dsimp only at hrec1; rw [hG1idx] at hrec1
                      have hw1 := hrec1.2.2 y z hy (hsb1 y z hleft hpb)
                      simp only [Bool.and_eq_true, not_and]; intro h1
                      exact False.elim (Bool.false_ne_true (hw1.symm.trans h1))
                    · have hright : lhsY (negSlab q) y + lhsZ (negSlab q) z + (-gridVal W_X idx_g) <
                          (negSlab q).rhs := by rw [lhsY_negSlab, lhsZ_negSlab]; dsimp only [negSlab]; omega
                      have hrec2 := hinv.2.2 i₂ hlt2 _ (hG2idx ▸ hsl2) hsr2
                      dsimp only at hrec2; rw [hG2idx] at hrec2
                      have hw2 := hrec2.2.2 y z hy (hsb2 y z hright hpb)
                      simp only [Bool.and_eq_true, not_and]; intro _ h2
                      exact False.elim (Bool.false_ne_true (hw2.symm.trans h2)))
              exact ⟨Nat.le_trans hres.1 (by omega), hres.2⟩

/-! ### Part 1F: `zNegOnlyInB` Dualization and Unified `R_k(CP)` Interpolation Theorems -/

private theorem cplineq_ext_local {n : Nat} {l₁ l₂ : CPLineq n}
    (hc : ∀ v, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂; congr; funext v; exact hc v

private theorem flipDualVar_invol {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    flipDualVar (nA := nB) (nB := nA) (nZ := nZ) (flipDualVar v) = v := by
  dsimp only [flipDualVar]
  by_cases h1 : v.val < nA
  · have h1b : ¬ (nB + v.val < nB) := by omega
    have h2b : nB + v.val < nB + nA := by omega
    ext; simp only [h1, h1b, h2b, ↓reduceDIte]; omega
  · by_cases h2 : v.val < nA + nB
    · have h1b : v.val - nA < nB := by omega
      ext; simp only [h1, h2, h1b, ↓reduceDIte]; omega
    · have h1b : ¬ (v.val < nB) := by omega
      have h2b : ¬ (v.val < nB + nA) := by omega
      ext; simp only [h1, h2, h1b, h2b, ↓reduceDIte]

private theorem isVarZ_flipDualVar {nA nB nZ : Nat} (w : Fin (nB + nA + nZ)) :
    isVarZ nA nB nZ (flipDualVar w) = isVarZ nB nA nZ w := by
  dsimp only [isVarZ, flipDualVar]
  by_cases h1 : w.val < nB
  · simp only [h1, ↓reduceDIte]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  · by_cases h2 : w.val < nB + nA
    · simp only [h1, h2, ↓reduceDIte]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    · simp only [h1, h2, ↓reduceDIte]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

private theorem flipDualVar_beq_iff {nA nB nZ : Nat} (w : Fin (nB + nA + nZ))
    (v : Fin (nA + nB + nZ)) : (flipDualVar w == v) = (w == flipDualVar v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [← h, flipDualVar_invol], fun h => by rw [h, flipDualVar_invol]⟩

private theorem intSum_single_finRange_val {n : Nat} (k₀ : Fin n) (val : Int) :
    intSum (List.finRange n) (fun k => if k = k₀ then val else 0) = val := by
  have hgo : ∀ (l : List (Fin n)), l.Nodup → k₀ ∈ l →
      intSum l (fun k => if k = k₀ then val else 0) = val := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a xs ih =>
        intro hnd hmem
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        rw [intSum_cons]
        rcases List.mem_cons.mp hmem with rfl | hxs
        · rw [intSum_zero_local fun w hw => by
            have hne : w ≠ k₀ := fun h => hnot (h ▸ hw)
            simp [hne], Int.add_zero]
          simp only [↓reduceIte]
        · have hne : a ≠ k₀ := fun h => hnot (h ▸ hxs)
          simp only [hne, ↓reduceIte, Int.zero_add]
          exact ih hnd' hxs
  exact hgo (List.finRange n) (List.nodup_finRange n) (List.mem_finRange k₀)

private theorem intSum_z_of_splitVar {nA nB nZ : Nat} (f : Fin (nA + nB + nZ) → Int)
    (v : Fin (nA + nB + nZ)) (hf : ∀ u, u ≠ v → f u = 0) :
    intSum (List.finRange nZ) (fun k => f (splitVarZ nA nB nZ k)) =
      if isVarZ nA nB nZ v then f v else 0 := by
  by_cases hZ : isVarZ nA nB nZ v = true
  · simp only [hZ, ↓reduceIte]
    have hge : nA + nB ≤ v.val := of_decide_eq_true hZ
    let k₀ : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
    have hcongr : intSum (List.finRange nZ) (fun k => f (splitVarZ nA nB nZ k)) =
        intSum (List.finRange nZ) (fun k => if k = k₀ then f v else 0) := by
      refine intSum_congr fun k _ => ?_
      by_cases hk : k = k₀
      · subst hk
        have hsv : splitVarZ nA nB nZ k₀ = v := by ext; dsimp only [splitVarZ, k₀]; omega
        simp only [↓reduceIte, hsv]
      · have hne : splitVarZ nA nB nZ k ≠ v := fun heq => hk (by
          ext; have := congrArg Fin.val heq; dsimp only [splitVarZ, k₀] at this ⊢; omega)
        simp only [hk, ↓reduceIte, hf _ hne]
    rw [hcongr, intSum_single_finRange_val]
  · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
    refine intSum_zero_local fun k _ => hf _ fun heq => hZ (by
      rw [← heq]; dsimp only [isVarZ, splitVarZ]; exact decide_eq_true (by omega))

private theorem flipDualLineq_negSlab {nA nB nZ : Nat} (q : CPLineq (nA + nB + nZ)) :
    flipDualLineq (negSlab q) = negSlab (flipDualLineq q) := by
  apply cplineq_ext_local
  · intro w; dsimp only [flipDualLineq, negSlab]; split_ifs <;> omega
  · dsimp only [flipDualLineq, negSlab]; rw [intSum_neg]; omega

private theorem flipDualLineq_add {nA nB nZ : Nat} (l₁ l₂ : CPLineq (nA + nB + nZ)) :
    flipDualLineq (l₁.add l₂) = (flipDualLineq l₁).add (flipDualLineq l₂) := by
  apply cplineq_ext_local
  · intro w; dsimp only [flipDualLineq, CPLineq.add]; split_ifs <;> omega
  · dsimp only [flipDualLineq, CPLineq.add]; rw [intSum_add]; omega

private theorem flipDualLineq_scale {nA nB nZ : Nat} (c : Nat) (l : CPLineq (nA + nB + nZ)) :
    flipDualLineq (l.scale c) = (flipDualLineq l).scale c := by
  apply cplineq_ext_local
  · intro w; dsimp only [flipDualLineq, CPLineq.scale]; split_ifs with hz
    · rw [Int.mul_neg]
    · rfl
  · dsimp only [flipDualLineq, CPLineq.scale]; rw [← intSum_mul_left, Int.mul_sub]

private theorem flipDualLineq_div {nA nB nZ : Nat} (d : Nat) (hd : 0 < d)
    (l : CPLineq (nA + nB + nZ)) (hdiv : ∀ v, l.coeffs v % (d : Int) = 0) :
    flipDualLineq (l.div d) = (flipDualLineq l).div d := by
  have hneg_div : ∀ a : Int, a % (d : Int) = 0 → (-a) / (d : Int) = -(a / (d : Int)) := by
    intro a ha
    have haq : a = (d : Int) * (a / (d : Int)) := by have := Int.mul_ediv_add_emod a (d : Int); omega
    have hna : -a = (d : Int) * (-(a / (d : Int))) := by rw [Int.mul_neg, ← haq]
    rw [hna, Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr (by omega))]
  apply cplineq_ext_local
  · intro w; dsimp only [flipDualLineq, CPLineq.div]; split_ifs
    · exact (hneg_div _ (hdiv (flipDualVar w))).symm
    · rfl
  · dsimp only [flipDualLineq, CPLineq.div]
    have hsum : intSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k)) =
        (d : Int) * intSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k) / (d : Int)) := by
      rw [intSum_mul_left]
      exact intSum_congr fun k _ => by
        have hm := hdiv (splitVarZ nA nB nZ k)
        have h := Int.mul_ediv_add_emod (l.coeffs (splitVarZ nA nB nZ k)) (d : Int)
        omega
    dsimp only [ceilDiv]
    have hd0 : (d : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
    have hsub : -(l.rhs - (d : Int) * intSum (List.finRange nZ)
        (fun k => l.coeffs (splitVarZ nA nB nZ k) / (d : Int))) =
        (-l.rhs) + (d : Int) * intSum (List.finRange nZ)
        (fun k => l.coeffs (splitVarZ nA nB nZ k) / (d : Int)) := by omega
    rw [hsum, hsub, Int.add_mul_ediv_left (-l.rhs) _ hd0]; omega

private theorem flipDualLineq_unit {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (c rhs0 : Int) :
    flipDualLineq ⟨fun w => if w == v then c else 0, rhs0⟩ =
      ⟨fun w => if w == flipDualVar v then (if isVarZ nA nB nZ v then -c else c) else 0,
       rhs0 - (if isVarZ nA nB nZ v then c else 0)⟩ := by
  apply cplineq_ext_local
  · intro w
    dsimp only [flipDualLineq]; rw [flipDualVar_beq_iff]
    by_cases hwf : w = flipDualVar v
    · subst hwf
      have hZiff : isVarZ nB nA nZ (flipDualVar v) = isVarZ nA nB nZ v := by
        rw [← isVarZ_flipDualVar, flipDualVar_invol]
      simp [hZiff]
    · have hne : (w == flipDualVar v) = false := beq_false_of_ne hwf
      simp [hne]
  · dsimp only [flipDualLineq]
    have hz := intSum_z_of_splitVar (fun u => if u == v then c else 0) v
      (fun u hu => by have hne : (u == v) = false := beq_false_of_ne hu; simp [hne])
    simp only [beq_self_eq_true, ↓reduceIte] at hz; rw [hz]

private theorem flipDualLineq_nonneg {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    flipDualLineq (spBoxNonneg v) =
      if isVarZ nA nB nZ v then spBoxUpper (flipDualVar v) else spBoxNonneg (flipDualVar v) := by
  have h := flipDualLineq_unit v 1 0
  by_cases hZv : isVarZ nA nB nZ v = true <;>
    [simp only [hZv, ↓reduceIte] at h ⊢; simp only [hZv, Bool.false_eq_true, ↓reduceIte] at h ⊢] <;> exact h

private theorem flipDualLineq_upper {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    flipDualLineq (spBoxUpper v) =
      if isVarZ nA nB nZ v then spBoxNonneg (flipDualVar v) else spBoxUpper (flipDualVar v) := by
  have h := flipDualLineq_unit v (-1) (-1); change flipDualLineq (spBoxUpper v) = _ at h
  by_cases hZv : isVarZ nA nB nZ v = true
  · simp only [hZv, ↓reduceIte] at h ⊢; rw [h]; apply cplineq_ext_local <;> simp [spBoxNonneg]
  · simp only [hZv, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [h]; apply cplineq_ext_local <;> simp [spBoxUpper]

private theorem flipDualLineq_clause {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) :
    flipDualLineq (clauseToCPLineq c) = clauseToCPLineq (flipDualClause c) := by
  apply cplineq_ext_local
  · intro w
    dsimp only [flipDualLineq, clauseToCPLineq, flipDualClause]; rw [intSum_map]
    have hcoeff : ∀ l : Lit (nA + nB + nZ),
        (if isVarZ nB nA nZ w then -(if l.var == flipDualVar w then (if l.sign then 1 else -1) else 0)
         else (if l.var == flipDualVar w then (if l.sign then 1 else -1) else 0)) =
        (if (flipDualLit l).var == w then (if (flipDualLit l).sign then 1 else -1) else 0) := by
      intro l
      have heq : (l.var == flipDualVar w) = (flipDualVar l.var == w) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        exact ⟨fun h => by rw [h, flipDualVar_invol], fun h => by rw [← h, flipDualVar_invol]⟩
      rw [heq]
      by_cases hvar : flipDualVar l.var = w
      · have hZl : isVarZ nA nB nZ l.var = isVarZ nB nA nZ w := by
          have : flipDualVar w = l.var := by rw [← hvar, flipDualVar_invol]
          rw [← this, isVarZ_flipDualVar]
        dsimp only [flipDualLit]; simp only [hvar, beq_self_eq_true, ↓reduceIte, hZl]
        by_cases hZ : isVarZ nB nA nZ w = true <;> cases l.sign <;> simp [hZ]
      · have hne : (flipDualVar l.var == w) = false := beq_false_of_ne hvar
        dsimp only [flipDualLit]; simp [hne]
    by_cases hZ : isVarZ nB nA nZ w = true
    · simp only [hZ, ↓reduceIte, ← intSum_neg]
      exact intSum_congr fun l _ => by have := hcoeff l; simp only [hZ, ↓reduceIte] at this; exact this
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      exact intSum_congr fun l _ => by
        have hZf : isVarZ nB nA nZ w = false := Bool.eq_false_iff.mpr hZ
        have := hcoeff l; simp only [hZf, Bool.false_eq_true, ↓reduceIte] at this; exact this
  · dsimp only [flipDualLineq, clauseToCPLineq, flipDualClause]; rw [intSum_map]
    have hswap : intSum (List.finRange nZ) (fun k => intSum c (fun l =>
          if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0)) =
        intSum c (fun l => intSum (List.finRange nZ) (fun k =>
          if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0)) := by
      induction c with
      | nil => exact intSum_zero_local fun _ _ => rfl
      | cons _ _ ih => simp only [intSum_cons, intSum_add]; rw [ih]
    rw [hswap]
    have hinner : intSum c (fun l => intSum (List.finRange nZ) (fun k =>
          if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0)) =
        intSum c (fun l => if isVarZ nA nB nZ l.var then (if l.sign then 1 else -1) else 0) :=
      intSum_congr fun l _ => by
        rw [intSum_z_of_splitVar (fun u => if l.var == u then (if l.sign then 1 else -1) else 0)
          l.var (fun u hu => by have hne : (l.var == u) = false := beq_false_of_ne hu.symm; simp [hne])]
        simp only [beq_self_eq_true, ↓reduceIte]
    rw [hinner]
    have hcomb : intSum c (fun l => if (flipDualLit l).sign then 0 else 1) =
        intSum c (fun l => if l.sign then 0 else 1) +
        intSum c (fun l => if isVarZ nA nB nZ l.var then (if l.sign then 1 else -1) else 0) := by
      rw [← intSum_add]; refine intSum_congr fun ⟨v, s⟩ _ => ?_
      dsimp only [flipDualLit]; by_cases hZl : isVarZ nA nB nZ v = true <;> cases s <;> simp [hZl]
    omega

private theorem flipDualLineq_isContradiction {nA nB nZ : Nat} {l : CPLineq (nA + nB + nZ)}
    (hl : l.isContradiction = true) : (flipDualLineq l).isContradiction = true := by
  simp only [CPLineq.isContradiction, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl ⊢
  refine ⟨fun w _ => ?_, ?_⟩
  · have hw := hl.1 (flipDualVar w) (List.mem_finRange _)
    dsimp only [flipDualLineq]; split_ifs <;> simp [hw]
  · dsimp only [flipDualLineq]
    rw [intSum_zero_local fun k _ => hl.1 _ (List.mem_finRange _), Int.sub_zero]; exact hl.2

private theorem lineqXWeight_flipDualLineq {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) :
    lineqXWeight (flipDualLineq l) = lineqYWeight l := by
  dsimp only [lineqXWeight, lineqYWeight]
  suffices hs : ∀ (js : List (Fin nB)) (init : Nat),
      js.foldl (fun acc i => acc + ((flipDualLineq l).coeffs (splitVarX nB nA nZ i)).natAbs) init =
      js.foldl (fun acc j => acc + (l.coeffs (splitVarY nA nB nZ j)).natAbs) init from hs _ 0
  intro js; induction js with
  | nil => intro init; rfl
  | cons j rest ih =>
      intro init; simp only [List.foldl_cons]
      have hc : ((flipDualLineq l).coeffs (splitVarX nB nA nZ j)).natAbs =
          (l.coeffs (splitVarY nA nB nZ j)).natAbs := by
        dsimp only [flipDualLineq, isVarZ, flipDualVar, splitVarX, splitVarY]
        have h1 : ¬ (nB + nA ≤ j.val) := by omega
        have h3 : (⟨j.val, by omega⟩ : Fin (nB + nA + nZ)).val < nB := j.isLt
        simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, h3, ↓reduceDIte]
      rw [hc]; exact ih _

/-- Dualize one `RCPStep (nA + nB + nZ)` along `X ↔ Y` and `z_k ↦ 1 - z'_k`. -/
def flipDualRCPStep {nA nB nZ : Nat} : RCPStep (nA + nB + nZ) → RCPStep (nB + nA + nZ)
  | .axClause c => .axClause (flipDualClause c)
  | .axNonneg v =>
      if isVarZ nA nB nZ v then .axUpper (flipDualVar v) else .axNonneg (flipDualVar v)
  | .axUpper v =>
      if isVarZ nA nB nZ v then .axNonneg (flipDualVar v) else .axUpper (flipDualVar v)
  | .axSplit q => .axSplit (flipDualLineq q)
  | .weaken idx target => .weaken idx (target.map flipDualLineq)
  | .elimContra idx l target => .elimContra idx (flipDualLineq l) (target.map flipDualLineq)
  | .add i₁ i₂ l₁ l₂ target =>
      .add i₁ i₂ (flipDualLineq l₁) (flipDualLineq l₂) (target.map flipDualLineq)
  | .scale k idx l target => .scale k idx (flipDualLineq l) (target.map flipDualLineq)
  | .div d idx l target => .div d idx (flipDualLineq l) (target.map flipDualLineq)
  | .cut i₁ i₂ q target => .cut i₁ i₂ (flipDualLineq q) (target.map flipDualLineq)

private theorem cpClauseSubset_map_flipDual {nA nB nZ : Nat}
    {xs ys : CPClause (nA + nB + nZ)} (h : cpClauseSubset xs ys = true) :
    cpClauseSubset (xs.map flipDualLineq) (ys.map flipDualLineq) = true := by
  rw [cpClauseSubset_iff] at h ⊢
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  exact List.mem_map.mpr ⟨l₀, h l₀ hl₀, rfl⟩

private theorem cpClauseSplitCheck_map_flipDual {nA nB nZ : Nat}
    {xs target : CPClause (nA + nB + nZ)} {q : CPLineq (nA + nB + nZ)}
    (h : cpClauseSplitCheck xs q target = true) :
    cpClauseSplitCheck (xs.map flipDualLineq) (flipDualLineq q) (target.map flipDualLineq) = true := by
  rw [cpClauseSplitCheck_iff] at h ⊢
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  rcases h l₀ hl₀ with rfl | ht
  · exact Or.inl rfl
  · exact Or.inr (List.mem_map.mpr ⟨l₀, ht, rfl⟩)

private theorem flipDualRCPStep_valid_clause {nA nB nZ : Nat}
    (S : SplitCNF nA nB nZ) (prev : List (CPClause (nA + nB + nZ)))
    (s : RCPStep (nA + nB + nZ)) (hs : s.isValid S.toCNF prev = true) :
    (flipDualRCPStep s).isValid (flipDualSplitCNF S).toCNF (prev.map (List.map flipDualLineq)) = true ∧
    (flipDualRCPStep s).clause = s.clause.map flipDualLineq := by
  cases s with
  | axClause c =>
      have hcMem := (cnfMemBool_iff c S.toCNF).mp hs
      have hcDual : flipDualClause c ∈ (flipDualSplitCNF S).toCNF := by
        dsimp only [SplitCNF.toCNF, flipDualSplitCNF] at hcMem ⊢
        rcases List.mem_append.mp hcMem with ha | hb
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, ha, rfl⟩)
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hb, rfl⟩)
      exact ⟨(cnfMemBool_iff _ _).mpr hcDual, by simp [flipDualRCPStep, RCPStep.clause, flipDualLineq_clause]⟩
  | axNonneg v =>
      exact ⟨by dsimp only [flipDualRCPStep]; split_ifs <;> rfl,
        by dsimp only [flipDualRCPStep]; split_ifs with h <;> simp [RCPStep.clause, flipDualLineq_nonneg, h]⟩
  | axUpper v =>
      exact ⟨by dsimp only [flipDualRCPStep]; split_ifs <;> rfl,
        by dsimp only [flipDualRCPStep]; split_ifs with h <;> simp [RCPStep.clause, flipDualLineq_upper, h]⟩
  | axSplit q => exact ⟨rfl, by simp [flipDualRCPStep, RCPStep.clause, flipDualLineq_negSlab]⟩
  | weaken idx _ =>
      dsimp only [RCPStep.isValid, flipDualRCPStep, RCPStep.clause] at hs ⊢
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some G =>
          rw [hget] at hs; rw [List.getElem?_map, hget, Option.map_some]; exact ⟨cpClauseSubset_map_flipDual hs, rfl⟩
  | elimContra idx _ _ =>
      dsimp only [RCPStep.isValid, flipDualRCPStep, RCPStep.clause] at hs ⊢
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some G =>
          rw [hget] at hs; simp only [Bool.and_eq_true] at hs; rw [List.getElem?_map, hget, Option.map_some]
          exact ⟨by simp only [Bool.and_eq_true]; exact ⟨flipDualLineq_isContradiction hs.1,
            cpClauseSplitCheck_map_flipDual hs.2⟩, rfl⟩
  | add i₁ i₂ _ _ _ =>
      dsimp only [RCPStep.isValid, flipDualRCPStep, RCPStep.clause] at hs ⊢
      cases hg1 : prev[i₁]? <;> cases hg2 : prev[i₂]? <;> rw [hg1, hg2] at hs <;> try cases hs
      simp only [Bool.and_eq_true] at hs
      rw [List.getElem?_map, hg1, Option.map_some, List.getElem?_map, hg2, Option.map_some]
      exact ⟨by simp only [Bool.and_eq_true]; exact ⟨cpClauseSplitCheck_map_flipDual hs.1,
        cpClauseSplitCheck_map_flipDual hs.2⟩, by simp [flipDualLineq_add]⟩
  | scale _ idx _ _ =>
      dsimp only [RCPStep.isValid, flipDualRCPStep, RCPStep.clause] at hs ⊢
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some G => rw [hget] at hs; rw [List.getElem?_map, hget, Option.map_some]
                  exact ⟨cpClauseSplitCheck_map_flipDual hs, by simp [flipDualLineq_scale]⟩
  | div d idx l _ =>
      dsimp only [RCPStep.isValid, flipDualRCPStep, RCPStep.clause] at hs ⊢
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some G =>
          rw [hget] at hs; simp only [Bool.and_eq_true] at hs
          have hd : 0 < d := of_decide_eq_true hs.1.1
          have hdiv : ∀ v, l.coeffs v % (d : Int) = 0 := (cplineqDivisible_iff d l).mp hs.1.2
          rw [List.getElem?_map, hget, Option.map_some]
          have hdiv' : cplineqDivisible d (flipDualLineq l) = true := by
            rw [cplineqDivisible_iff]; intro w; dsimp only [flipDualLineq]; have hw := hdiv (flipDualVar w)
            split_ifs
            · have ha := Int.mul_ediv_add_emod (l.coeffs (flipDualVar w)) (d : Int)
              have hna : -(l.coeffs (flipDualVar w)) = (d : Int) * (-(l.coeffs (flipDualVar w) / (d : Int))) := by
                rw [Int.mul_neg]; omega
              rw [hna, Int.mul_emod_right]
            · exact hw
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨hs.1.1, hdiv'⟩, cpClauseSplitCheck_map_flipDual hs.2⟩, by simp [flipDualLineq_div d hd l hdiv]⟩
  | cut i₁ i₂ _ _ =>
      dsimp only [RCPStep.isValid, flipDualRCPStep, RCPStep.clause] at hs ⊢
      cases hg1 : prev[i₁]? <;> cases hg2 : prev[i₂]? <;> rw [hg1, hg2] at hs <;> try cases hs
      simp only [Bool.and_eq_true] at hs
      rw [List.getElem?_map, hg1, Option.map_some, List.getElem?_map, hg2, Option.map_some]
      refine ⟨by simp only [Bool.and_eq_true]; refine ⟨cpClauseSplitCheck_map_flipDual hs.1, ?_⟩;
                  rw [← flipDualLineq_negSlab]; exact cpClauseSplitCheck_map_flipDual hs.2, rfl⟩

private theorem rcpStepMaxXWeight_flipDual_le {nA nB nZ : Nat}
    {cnf : CNF (nA + nB + nZ)} {prev : List (CPClause (nA + nB + nZ))}
    {s : RCPStep (nA + nB + nZ)} (hs : s.isValid cnf prev = true) :
    rcpStepMaxXWeight (flipDualRCPStep s) ≤ rcpStepMaxYWeight s := by
  have hfold : ∀ target : CPClause (nA + nB + nZ),
      (target.map flipDualLineq).foldl (fun m l => max m (lineqXWeight l)) 0 =
      target.foldl (fun m l => max m (lineqYWeight l)) 0 := fun target => by
    rw [List.foldl_map]
    suffices hs' : ∀ (init : Nat), target.foldl (fun m l => max m (lineqXWeight (flipDualLineq l))) init =
        target.foldl (fun m l => max m (lineqYWeight l)) init from hs' 0
    induction target with | nil => intro _; rfl | cons _ _ ih =>
      intro _; rw [List.foldl_cons, List.foldl_cons, lineqXWeight_flipDualLineq, ih]
  cases s with
  | axClause _ =>
      simp [flipDualRCPStep, rcpStepMaxXWeight, rcpStepMaxYWeight, ← flipDualLineq_clause,
        lineqXWeight_flipDualLineq]
  | axNonneg v =>
      dsimp only [flipDualRCPStep]
      split_ifs with h <;> simp [rcpStepMaxXWeight, rcpStepMaxYWeight,
        ← lineqXWeight_flipDualLineq, flipDualLineq_nonneg, h]
  | axUpper v =>
      dsimp only [flipDualRCPStep]
      split_ifs with h <;> simp [rcpStepMaxXWeight, rcpStepMaxYWeight,
        ← lineqXWeight_flipDualLineq, flipDualLineq_upper, h]
  | axSplit _ =>
      simp [flipDualRCPStep, rcpStepMaxXWeight, rcpStepMaxYWeight, ← flipDualLineq_negSlab,
        lineqXWeight_flipDualLineq]
  | weaken _ _ => simp [flipDualRCPStep, rcpStepMaxXWeight, rcpStepMaxYWeight, hfold]
  | elimContra _ _ _ =>
      simp [flipDualRCPStep, rcpStepMaxXWeight, rcpStepMaxYWeight,
        lineqXWeight_flipDualLineq, hfold]
  | add _ _ _ _ _ =>
      simp [flipDualRCPStep, rcpStepMaxXWeight, rcpStepMaxYWeight, ← flipDualLineq_add,
        lineqXWeight_flipDualLineq, hfold]
  | scale _ _ _ _ =>
      simp [flipDualRCPStep, rcpStepMaxXWeight, rcpStepMaxYWeight, ← flipDualLineq_scale,
        lineqXWeight_flipDualLineq, hfold]
  | div d idx l target =>
      dsimp only [RCPStep.isValid] at hs
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some _ =>
          rw [hget] at hs; simp only [Bool.and_eq_true] at hs
          have hd : 0 < d := of_decide_eq_true hs.1.1
          have hdiv : ∀ v, l.coeffs v % (d : Int) = 0 := (cplineqDivisible_iff d l).mp hs.1.2
          simp [flipDualRCPStep, rcpStepMaxXWeight, rcpStepMaxYWeight,
            ← flipDualLineq_div d hd l hdiv, lineqXWeight_flipDualLineq, hfold]
  | cut _ _ _ _ =>
      simp [flipDualRCPStep, rcpStepMaxXWeight, rcpStepMaxYWeight, ← flipDualLineq_negSlab,
        lineqXWeight_flipDualLineq, hfold]

private theorem rcpStepsValid_flipDual {nA nB nZ k W_Y : Nat} (S : SplitCNF nA nB nZ)
    (steps : List (RCPStep (nA + nB + nZ))) :
    ∀ (prev : List (CPClause (nA + nB + nZ))),
      rcpStepsValid S.toCNF prev steps = true →
      rcpStepsValid (flipDualSplitCNF S).toCNF (prev.map (List.map flipDualLineq))
        (steps.map flipDualRCPStep) = true ∧
      (∀ s ∈ steps, s.clause.length ≤ k → (flipDualRCPStep s).clause.length ≤ k) ∧
      (∀ s ∈ steps, rcpStepMaxYWeight s ≤ W_Y → rcpStepMaxXWeight (flipDualRCPStep s) ≤ W_Y) := by
  induction steps with
  | nil => intro _ _; refine ⟨rfl, fun _ h => False.elim (by cases h), fun _ h => False.elim (by cases h)⟩
  | cons s ss ih =>
      intro prev hv
      simp only [rcpStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hs', hcl'⟩ := flipDualRCPStep_valid_clause S prev s hv.1
      obtain ⟨hvss, hwk, hwx⟩ := ih (prev ++ [s.clause]) hv.2
      rw [List.map_append, List.map_singleton, ← hcl'] at hvss
      refine ⟨by simp only [List.map_cons, rcpStepsValid, hs', hvss, Bool.and_self], ?_, ?_⟩
      · intro t ht ht_w
        rcases List.mem_cons.mp ht with rfl | hmem
        · rw [hcl', List.length_map]; exact ht_w
        · exact hwk t hmem ht_w
      · intro t ht ht_y
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact Nat.le_trans (rcpStepMaxXWeight_flipDual_le hv.1) ht_y
        · exact hwx t hmem ht_y

/-- Compile a sequence of `RCPStep`s into a circuit gate list, derived clause trace, and tuple tables. -/
def compileRCPSteps {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (W_X : Nat)
    (gs : List (MonoGate nZ)) (prev : List (CPClause (nA + nB + nZ)))
    (prevTables : List (List (MonoWire nZ))) :
    List (RCPStep (nA + nB + nZ)) →
      List (MonoGate nZ) × List (CPClause (nA + nB + nZ)) × List (List (MonoWire nZ))
  | [] => (gs, prev, prevTables)
  | s :: ss =>
      let res := compileRCPStep S W_X gs prev prevTables s
      compileRCPSteps S W_X res.1 (prev ++ [s.clause]) (prevTables ++ [res.2]) ss

private theorem compileRCPSteps_spec {nA nB nZ W_X k : Nat} {S : SplitCNF nA nB nZ}
    (hpos : S.zPosOnlyInA) :
    ∀ (steps : List (RCPStep (nA + nB + nZ)))
      (gs : List (MonoGate nZ)) (prev : List (CPClause (nA + nB + nZ)))
      (prevTables : List (List (MonoWire nZ))),
      TableInv S W_X gs prev prevTables →
      rcpStepsValid S.toCNF prev steps = true →
      (∀ s ∈ steps, s.clause.length ≤ k) →
      (∀ s ∈ steps, rcpStepMaxXWeight s ≤ W_X) →
      let out := compileRCPSteps S W_X gs prev prevTables steps
      out.1.length ≤ gs.length + ((maxZLiterals S.clausesA) ^ 2 +
        2 * (gridBase W_X) ^ (k + 1)) * steps.length ∧
      out.2.1 = prev ++ steps.map RCPStep.clause ∧
      TableInv S W_X out.1 out.2.1 out.2.2
  | [], gs, prev, prevTables, hinv, _, _, _ => by
      simp [compileRCPSteps, hinv]
  | s :: ss, gs, prev, prevTables, hinv, hval, hwk, hwt => by
      simp only [rcpStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hlen1, hinv1⟩ := compileRCPStep_spec hpos hinv hval.1 (hwt s List.mem_cons_self)
      obtain ⟨hlen2, hprev2, hinv2⟩ := compileRCPSteps_spec hpos ss
        (compileRCPStep S W_X gs prev prevTables s).1 (prev ++ [s.clause])
        (prevTables ++ [(compileRCPStep S W_X gs prev prevTables s).2])
        hinv1 hval.2
        (fun t ht => hwk t (List.mem_cons_of_mem _ ht))
        (fun t ht => hwt t (List.mem_cons_of_mem _ ht))
      refine ⟨?_, ?_, hinv2⟩
      · have hpow : (gridBase W_X) ^ (s.clause.length + 1) ≤ (gridBase W_X) ^ (k + 1) :=
          Nat.pow_le_pow_right (gridBase_pos W_X)
            (Nat.succ_le_succ (hwk s List.mem_cons_self))
        dsimp only [compileRCPSteps] at hlen2 ⊢
        rw [List.length_cons, Nat.mul_succ]
        omega
      · dsimp only [compileRCPSteps] at hprev2 ⊢
        rw [hprev2, List.map_cons, List.append_assoc, List.singleton_append]

/-- Explicit monotone Boolean circuit interpolant compiled from `π : BoundedWidthRCPProof k S.toCNF`
under `S.zPosOnlyInA` and `X`-weight bound `W_X`. -/
def compileBoundedWidthRCP {nA nB nZ k : Nat} (S : SplitCNF nA nB nZ) (W_X : Nat)
    (π : BoundedWidthRCPProof k S.toCNF) : MonotoneCircuit nZ :=
  let out := compileRCPSteps S W_X [] [] [] π.steps
  { gates := out.1
    output := (out.2.2.getD (out.2.1.length - 1) []).getD (encodeTuple W_X []) (.const false) }

/-- Correctness and explicit size bound for `compileBoundedWidthRCP`. -/
theorem compileBoundedWidthRCP_spec {nA nB nZ k W_X : Nat} {S : SplitCNF nA nB nZ}
    (hpos : S.zPosOnlyInA) (π : BoundedWidthRCPProof k S.toCNF)
    (hwt : rcpProofHasXWeightBound W_X π.toRCPProof) :
    let C := compileBoundedWidthRCP S W_X π
    C.WellFormed ∧
    C.size ≤ ((maxZLiterals S.clausesA) ^ 2 + 2 * (2 * W_X + 1) ^ (k + 1)) * π.steps.length ∧
    (∀ (x : Assignment nA) (z : Assignment nZ), S.evalA x z = true → C.eval z = true) ∧
    (∀ (y : Assignment nB) (z : Assignment nZ), S.evalB y z = true → C.eval z = false) := by
  obtain ⟨hlen, hprev, hinv⟩ :=
    compileRCPSteps_spec hpos π.steps [] [] [] (tableInv_empty S W_X) π.valid π.width_le hwt
  set out := compileRCPSteps S W_X [] [] [] π.steps
  have hsteps_pos : 0 < π.steps.length := List.length_pos_iff.mpr π.nonempty
  have hidx_lt : out.2.1.length - 1 < out.2.1.length := by rw [hprev]; simp; omega
  have hlast_eq : out.2.1[out.2.1.length - 1] = [] := by
    have hmap : out.2.1 = π.steps.map RCPStep.clause := by simpa using hprev
    have h1 : (π.steps.map RCPStep.clause).length = π.steps.length := List.length_map _
    have hidx' : π.steps.length - 1 < π.steps.length := by omega
    have hgetLast : π.steps[π.steps.length - 1] = π.steps.getLast π.nonempty :=
      (List.getLast_eq_getElem π.nonempty).symm
    simp only [hmap, List.length_map, List.getElem_map, hgetLast, π.last_nil]
  have htab := hinv.2.2 (out.2.1.length - 1) hidx_lt [] (by rw [hlast_eq]; rfl) (fun _ h => by cases h)
  dsimp only at htab
  refine ⟨⟨htab.1, hinv.1⟩, ?_, fun x z hx => ?_, fun y z hy => ?_⟩
  · simpa only [compileBoundedWidthRCP, MonotoneCircuit.size, List.length_nil, Nat.zero_add,
      gridBase] using hlen
  · exact htab.2.1 x z hx (by rw [hlast_eq]; exact List.Forall₂.nil)
  · exact htab.2.2 y z hy (by rw [hlast_eq]; exact List.Forall₂.nil)

/-- **Krajíček (1998) Bounded-Width `R_k(CP)` Monotone Boolean Feasible Interpolation:**
Under `S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S`, any `BoundedWidthRCPProof k S.toCNF` with
symmetric weight bound `W` yields a well-formed `MonotoneCircuit nZ` of size
`≤ (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 + 2 * (2 * W + 1) ^ (k + 1)) * π.steps.length`. -/
theorem rcpBoundedWidth_to_monotone_circuit {nA nB nZ k W : Nat} (S : SplitCNF nA nB nZ)
    (hmono : S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) (π : BoundedWidthRCPProof k S.toCNF)
    (hwt : rcpProofHasWeightBound W π.toRCPProof) :
    ∃ C : MonotoneCircuit nZ,
      C.WellFormed ∧
      C.size ≤ (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
        2 * (2 * W + 1) ^ (k + 1)) * π.steps.length ∧
      (∀ (x : Assignment nA) (z : Assignment nZ), S.evalA x z = true → C.eval z = true) ∧
      (∀ (y : Assignment nB) (z : Assignment nZ), S.evalB y z = true → C.eval z = false) := by
  rcases hmono with hposA | hnegB
  · obtain ⟨hwf, hsz, ha, hb⟩ :=
      compileBoundedWidthRCP_spec hposA π (rcpProof_hasXWeightBound_of_hasWeightBound hwt)
    have hm : maxZLiterals S.clausesA ≤ max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) :=
      le_max_left _ _
    have hsq : maxZLiterals S.clausesA ^ 2 ≤
        max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 := Nat.pow_le_pow_left hm 2
    exact ⟨compileBoundedWidthRCP S W π, hwf,
      Nat.le_trans hsz (Nat.mul_le_mul_right _ (Nat.add_le_add_right hsq _)), ha, hb⟩
  · let S' := flipDualSplitCNF S
    have hposA' : S'.zPosOnlyInA := flipDualSplitCNF_zPosOnlyInA hnegB
    obtain ⟨hv', hwk', hwx'⟩ :=
      rcpStepsValid_flipDual (k := k) (W_Y := W) S π.steps [] π.valid
    let π' : BoundedWidthRCPProof k S'.toCNF :=
      { steps := π.steps.map flipDualRCPStep
        valid := hv'
        nonempty := by simp [π.nonempty]
        last_nil := by
          have hv2 := π.valid
          rw [← List.dropLast_append_getLast π.nonempty, rcpStepsValid_append, Bool.and_eq_true] at hv2
          simp only [rcpStepsValid, Bool.and_eq_true] at hv2
          have hcl := (flipDualRCPStep_valid_clause S ([] ++ π.steps.dropLast.map RCPStep.clause) _ hv2.2.1).2
          rw [List.getLast_map, hcl, π.last_nil]; rfl
        width_le := fun s hs => by
          obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs; exact hwk' s₀ hs₀ (π.width_le s₀ hs₀) }
    have hwt' : rcpProofHasXWeightBound W π'.toRCPProof := fun s hs => by
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      exact hwx' s₀ hs₀ (Nat.le_trans (rcpStepMaxYWeight_le_maxUnaryWeight s₀) (hwt s₀ hs₀))
    obtain ⟨hwf', hsz', ha', hb'⟩ := compileBoundedWidthRCP_spec hposA' π' hwt'
    let C' := compileBoundedWidthRCP S' W π'; let C := dualMonoCircuit C'
    obtain ⟨hCsz, hCwf, hCeval⟩ := dualMonoCircuit_spec C' hwf'
    have hmaxZ_eq : maxZLiterals S'.clausesA ≤ maxZLiterals S.clausesB := by
      have hz_len : ∀ c : Clause (nA + nB + nZ),
          (zVarsOfClause (nA := nB) (nB := nA) (nZ := nZ) (flipDualClause c)).length =
            (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length := by
        intro c; induction c with | nil => rfl | cons l ls ih =>
          rw [flipDualClause, List.map_cons]; dsimp only [zVarsOfClause, flipDualLit, flipDualVar]
          by_cases h1 : l.var.val < nA
          · simp only [h1, show ¬ (nA + nB ≤ l.var.val) by omega,
              show ¬ (nB + nA ≤ nB + l.var.val) by omega, ↓reduceDIte]
            simpa [flipDualClause] using ih
          · by_cases h2 : l.var.val < nA + nB
            · simp only [h1, h2, show ¬ (nA + nB ≤ l.var.val) by omega,
                show ¬ (nB + nA ≤ l.var.val - nA) by omega, ↓reduceDIte]
              simpa [flipDualClause] using ih
            · simp only [h1, h2, show nA + nB ≤ l.var.val by omega,
                show nB + nA ≤ l.var.val by omega, ↓reduceDIte, List.length_cons]
              exact congrArg Nat.succ (by simpa [flipDualClause] using ih)
      dsimp only [maxZLiterals, S', flipDualSplitCNF]; rw [List.foldl_map]
      suffices hf : ∀ (cs : CNF (nA + nB + nZ)) (init : Nat),
          cs.foldl (fun m c => max m (zVarsOfClause (nA := nB) (nB := nA) (nZ := nZ)
            (flipDualClause c)).length) init =
          cs.foldl (fun m c => max m (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length) init from
        le_of_eq (hf S.clausesB 0)
      intro cs; induction cs with | nil => intro _; rfl | cons c cs ih =>
        intro _; simp only [List.foldl_cons, hz_len c, ih]
    refine ⟨C, hCwf, ?_, fun x z hx => ?_, fun y z hy => ?_⟩
    · have hm : maxZLiterals S'.clausesA ≤ max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) :=
        le_trans hmaxZ_eq (le_max_right _ _)
      have hsq : maxZLiterals S'.clausesA ^ 2 ≤
          max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 := Nat.pow_le_pow_left hm 2
      rw [hCsz]
      exact Nat.le_trans hsz' (by rw [List.length_map]; exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hsq _))
    · have hx' : S'.evalB x (flipAssign z) = true := by rw [flipDualSplitCNF_evalB S x z]; exact hx
      rw [hCeval z, hb' x (flipAssign z) hx']; rfl
    · have hy' : S'.evalA y (flipAssign z) = true := by rw [flipDualSplitCNF_evalA S y z]; exact hy
      rw [hCeval z, ha' y (flipAssign z) hy']; rfl

private theorem monoWireToMRC_valid {n b : Nat} :
    ∀ {w : MonoWire n}, w.valid b = true → (monoWireToMRC w).valid b = true
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .gate _, h => h

/-- Lift any `MonotoneCircuit nZ` interpolant to an `AllBinaryMRC` `MonotoneRealCircuit nZ`. -/
theorem monotoneCircuit_to_allBinaryMRC_interpolant {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    {C : MonotoneCircuit nZ} (hwf : C.WellFormed)
    (ha : ∀ (x : Assignment nA) (z : Assignment nZ), S.evalA x z = true → C.eval z = true)
    (hb : ∀ (y : Assignment nB) (z : Assignment nZ), S.evalB y z = true → C.eval z = false) :
    let R := monotoneCircuitToReal C
    R.WellFormed ∧ AllBinaryMRC R ∧ R.size = C.size ∧
    SeparatesMRC R
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  set R := monotoneCircuitToReal C; obtain ⟨hsz, hev⟩ := monotoneCircuit_to_real_spec C
  have hwfR : R.WellFormed :=
    ⟨by dsimp only [R, monotoneCircuitToReal]; rw [List.length_map]; exact monoWireToMRC_valid hwf.1,
    fun i hi => by
      dsimp only [R, monotoneCircuitToReal] at hi ⊢; rw [List.length_map] at hi; rw [List.getElem_map]
      have hgi := hwf.2 i hi
      cases hg : C.gates[i] with
      | and l r | or l r =>
          rw [hg] at hgi; simp only [MonoGate.valid, Bool.and_eq_true] at hgi
          simp only [monoGateToMRC, MRCGate.valid, Bool.and_eq_true]
          exact ⟨monoWireToMRC_valid hgi.1, monoWireToMRC_valid hgi.2⟩⟩
  have hbin : AllBinaryMRC R := fun g hg => by
    obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg; cases g₀ <;> exact ⟨_, _, _, _, rfl⟩
  refine ⟨hwfR, hbin, hsz, ?_, ?_⟩
  · rintro z ⟨x, hx⟩; rw [hev z, ha x z hx]; rfl
  · rintro z ⟨y, hy⟩; rw [hev z, hb y z hy]; rfl

/-- **Krajíček (1998) Bounded-Width `R_k(CP)` All-Binary Monotone Real Feasible Interpolation:**
Any `BoundedWidthRCPProof k S.toCNF` with symmetric weight bound `W` yields a `WellFormed`,
`AllBinaryMRC` `MonotoneRealCircuit nZ` separating `Sat(A(·, z))` (`≥ 1`) from `Sat(B(·, z))` (`≤ 0`). -/
theorem rcpBoundedWidth_to_monotone_real_interpolant {nA nB nZ k W : Nat} (S : SplitCNF nA nB nZ)
    (hmono : S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) (π : BoundedWidthRCPProof k S.toCNF)
    (hwt : rcpProofHasWeightBound W π.toRCPProof) :
    ∃ I : MonotoneRealCircuit nZ,
      I.WellFormed ∧ AllBinaryMRC I ∧
      I.size ≤ (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
        2 * (2 * W + 1) ^ (k + 1)) * π.steps.length ∧
      SeparatesMRC I
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  obtain ⟨C, hwf, hsz, ha, hb⟩ := rcpBoundedWidth_to_monotone_circuit S hmono π hwt
  obtain ⟨hwfR, hbin, hszR, hsep⟩ := monotoneCircuit_to_allBinaryMRC_interpolant hwf ha hb
  exact ⟨monotoneCircuitToReal C, hwfR, hbin, hszR ▸ hsz, hsep⟩

/-- **Unary Bounded-Width `R_k(CP)` Polynomial (at fixed `k`) Monotone Real Interpolation:**
Setting `W := π.toRCPProof.unarySize` yields an all-binary `MonotoneRealCircuit nZ` of size
`≤ (maxZ ^ 2 + 2 * (2 * S + 1) ^ (k + 1)) * S` where `S = π.toRCPProof.unarySize`. -/
theorem unaryRCPBoundedWidth_to_monotone_real_interpolant {nA nB nZ k : Nat} (S : SplitCNF nA nB nZ)
    (hmono : S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) (π : BoundedWidthRCPProof k S.toCNF) :
    ∃ I : MonotoneRealCircuit nZ,
      I.WellFormed ∧ AllBinaryMRC I ∧
      I.size ≤ (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
        2 * (2 * π.toRCPProof.unarySize + 1) ^ (k + 1)) * π.toRCPProof.unarySize ∧
      SeparatesMRC I
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  obtain ⟨I, hwf, hbin, hsz, hsep⟩ := rcpBoundedWidth_to_monotone_real_interpolant S hmono π
    (rcpProof_hasWeightBound_unarySize π.toRCPProof)
  exact ⟨I, hwf, hbin,
    Nat.le_trans hsz (Nat.mul_le_mul_left _ π.toRCPProof.length_le_unarySize), hsep⟩

/-! ## Section 2: `Tree-R(CP)` Communication Protocols, Centroid Balancing, & Monotone Interpolation -/

private theorem spSize_le_spProofSize {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) :
    spSize π ≤ spProofSize π := by
  dsimp only [spSize, spProofSize, StabbingPlanesTree.proofSize]; omega

/-- Extract a deterministic `RealCommProtocol nA nB Bool` from any `TreeRCPProof S.toCNF`
at fixed `z : Assignment nZ` via `treeRCPProofToSP`. -/
theorem treeRCP_to_realProtocol {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (π : TreeRCPProof S.toCNF) :
    ∃ P : RealCommProtocol nA nB Bool,
      P.depth ≤ spDepth (treeRCPProofToSP π) + 1 ∧
      P.size ≤ 24 * π.size ∧
      ∀ (x : Assignment nA) (y : Assignment nB),
        (P.eval x y = false → S.evalA x z = false) ∧
        (P.eval x y = true → S.evalB y z = false) := by
  let πSP := treeRCPProofToSP π
  obtain ⟨P, hd, hs, hok⟩ := sp_extracts_realProtocol S z πSP
  have hsp := Nat.le_trans (spSize_le_spProofSize πSP) (treeRCPProofToSP_size_le π)
  exact ⟨P, hd, Nat.le_trans hs (by omega), hok⟩

/-- Predicate asserting that every branch inequality inside a `TreeRCPTree` is split-separated. -/
def IsSplitSeparatedTreeRCP (nA nB nZ : Nat) : TreeRCPTree (nA + nB + nZ) → Prop
  | .axClause _ | .axNonneg _ | .axUpper _ | .axSplit _ => True
  | .weaken _ sub => IsSplitSeparatedTreeRCP nA nB nZ sub
  | .elimContra l _ sub | .scale _ l _ sub | .div _ l _ sub =>
      IsSplitSeparatedQuery nA nB nZ l ∧ IsSplitSeparatedTreeRCP nA nB nZ sub
  | .add l₁ l₂ _ _ t₁ t₂ =>
      IsSplitSeparatedQuery nA nB nZ l₁ ∧ IsSplitSeparatedQuery nA nB nZ l₂ ∧
      IsSplitSeparatedTreeRCP nA nB nZ t₁ ∧ IsSplitSeparatedTreeRCP nA nB nZ t₂
  | .cut q _ _ t₁ t₂ =>
      IsSplitSeparatedQuery nA nB nZ q ∧
      IsSplitSeparatedTreeRCP nA nB nZ t₁ ∧ IsSplitSeparatedTreeRCP nA nB nZ t₂

private theorem treeRCPToSP_preserves_splitSeparated {nA nB nZ : Nat} :
    ∀ (t : TreeRCPTree (nA + nB + nZ)) (ctx : List (CPLineq (nA + nB + nZ))),
      IsSplitSeparatedTreeRCP nA nB nZ t →
      IsSplitSeparatedTree nA nB nZ (treeRCPToSP ctx t)
  | .axClause _, _, _ | .axNonneg _, _, _ | .axUpper _, _, _ | .axSplit _, _, _ => trivial
  | .weaken _ sub, ctx, h => treeRCPToSP_preserves_splitSeparated sub ctx h
  | .elimContra l _ sub, ctx, ⟨hq, hsub⟩ | .scale _ l _ sub, ctx, ⟨hq, hsub⟩ |
    .div _ l _ sub, ctx, ⟨hq, hsub⟩ =>
      ⟨hq, trivial, treeRCPToSP_preserves_splitSeparated sub (ctx ++ [negSlab l]) hsub⟩
  | .add l₁ l₂ _ _ t₁ t₂, ctx, ⟨hq1, hq2, ht1, ht2⟩ =>
      ⟨hq1, ⟨hq2, trivial, treeRCPToSP_preserves_splitSeparated t₂ (ctx ++ [l₁] ++ [negSlab l₂]) ht2⟩,
        treeRCPToSP_preserves_splitSeparated t₁ (ctx ++ [negSlab l₁]) ht1⟩
  | .cut q _ _ t₁ t₂, ctx, ⟨hq, ht1, ht2⟩ =>
      ⟨hq, treeRCPToSP_preserves_splitSeparated t₂ (ctx ++ [q]) ht2,
        treeRCPToSP_preserves_splitSeparated t₁ (ctx ++ [negSlab q]) ht1⟩

/-- **Split-Separated Arbitrary-Weight `Tree-R(CP)` Monotone Real Feasible Interpolation:**
Any split-separated `TreeRCPProof S.toCNF` compiles to a `WellFormed`, `AllBinaryMRC`
`MonotoneRealCircuit nZ` of size `≤ 8 * (4 + maxZLiterals S.clausesA) * π.size` separating
`Sat(A(·, z))` (`≥ 1`) from `Sat(B(·, z))` (`≤ 0`). -/
theorem treeRCP_split_extracts_monotone_real_circuit {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) (hneg : splitCNF_zNegOnlyInB S) (π : TreeRCPProof S.toCNF)
    (hsep : IsSplitSeparatedTreeRCP nA nB nZ π.tree) :
    ∃ C : MonotoneRealCircuit nZ,
      C.WellFormed ∧ AllBinaryMRC C ∧
      C.size ≤ 8 * (4 + maxZLiterals S.clausesA) * π.size ∧
      SeparatesMRC C
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  let πSP := treeRCPProofToSP π
  have hspSep : IsSplitSeparatedTree nA nB nZ πSP.tree :=
    treeRCPToSP_preserves_splitSeparated π.tree [] hsep
  obtain ⟨C0, hwf0, hsz0, hsep0⟩ := sp_split_extracts_monotone_real_circuit S hpos hneg πSP hspSep
  let C := normalizeToBinaryMRC C0
  obtain ⟨hsz, hbin, hwf, hev⟩ := normalizeToBinaryMRC_spec C0
  have hsz8 := treeRCPProofToSP_size_le π
  have hn1 : spSize πSP ≤ 8 * π.size := Nat.le_trans (spSize_le_spProofSize πSP) hsz8
  have hn2 : πSP.tree.totalFarkasTerms ≤ 8 * π.size := by
    dsimp only [πSP, spProofSize, StabbingPlanesTree.proofSize] at hsz8 ⊢; omega
  have hmul : πSP.tree.totalFarkasTerms * maxZLiterals S.clausesA ≤ 8 * π.size * maxZLiterals S.clausesA :=
    Nat.mul_le_mul_right _ hn2
  refine ⟨C, hwf hwf0, hbin,
    by rw [hsz]; have := Nat.le_trans hsz0 (Nat.add_le_add (Nat.mul_le_mul_left 4 hn1) hmul); nlinarith,
    fun z hz => by rw [hev z]; exact hsep0.1 z hz, fun z hz => by rw [hev z]; exact hsep0.2 z hz⟩

/-- Maximum clause width across all nodes in a `TreeRCPTree`. -/
def treeRCPMaxWidth {n : Nat} : TreeRCPTree n → Nat
  | .axClause _ | .axNonneg _ | .axUpper _ => 1
  | .axSplit _ => 2
  | .weaken target s => max target.length (treeRCPMaxWidth s)
  | .elimContra _ Γ s => max Γ.length (treeRCPMaxWidth s)
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂ =>
      max ((l₁.add l₂) :: (Γ₁ ++ Γ₂)).length (max (treeRCPMaxWidth t₁) (treeRCPMaxWidth t₂))
  | .scale k l Γ s => max ((l.scale k) :: Γ).length (treeRCPMaxWidth s)
  | .div d l Γ s => max ((l.div d) :: Γ).length (treeRCPMaxWidth s)
  | .cut _ Γ₁ Γ₂ t₁ t₂ => max (Γ₁ ++ Γ₂).length (max (treeRCPMaxWidth t₁) (treeRCPMaxWidth t₂))

/-- Tree-Like `R(CP)` tree augmented with `.assumed Γ` placeholders for already-verified subtrees. -/
inductive PartialTreeRCP (n : Nat) where
  | assumed (Γ : CPClause n)
  | axClause (c : Clause n)
  | axNonneg (v : Fin n)
  | axUpper (v : Fin n)
  | axSplit (q : CPLineq n)
  | weaken (target : CPClause n) (sub : PartialTreeRCP n)
  | elimContra (l : CPLineq n) (Γ : CPClause n) (sub : PartialTreeRCP n)
  | add (l₁ l₂ : CPLineq n) (Γ₁ Γ₂ : CPClause n) (t₁ t₂ : PartialTreeRCP n)
  | scale (k : Nat) (l : CPLineq n) (Γ : CPClause n) (sub : PartialTreeRCP n)
  | div (d : Nat) (l : CPLineq n) (Γ : CPClause n) (sub : PartialTreeRCP n)
  | cut (q : CPLineq n) (Γ₁ Γ₂ : CPClause n) (t₁ t₂ : PartialTreeRCP n)

/-- Root `CPClause` of a `PartialTreeRCP`. -/
def PartialTreeRCP.clause {n : Nat} : PartialTreeRCP n → CPClause n
  | .assumed Γ => Γ
  | .axClause c => [clauseToCPLineq c]
  | .axNonneg v => [spBoxNonneg v]
  | .axUpper v => [spBoxUpper v]
  | .axSplit q => [q, negSlab q]
  | .weaken target _ => target
  | .elimContra _ Γ _ => Γ
  | .add l₁ l₂ Γ₁ Γ₂ _ _ => (l₁.add l₂) :: (Γ₁ ++ Γ₂)
  | .scale k l Γ _ => (l.scale k) :: Γ
  | .div d l Γ _ => (l.div d) :: Γ
  | .cut _ Γ₁ Γ₂ _ _ => Γ₁ ++ Γ₂

/-- List of CNF axiom clauses at the unverified leaves of a `PartialTreeRCP`. -/
def PartialTreeRCP.axLeaves {n : Nat} : PartialTreeRCP n → List (Clause n)
  | .axClause c => [c]
  | .assumed _ | .axNonneg _ | .axUpper _ | .axSplit _ => []
  | .weaken _ s | .elimContra _ _ s | .scale _ _ _ s | .div _ _ _ s => s.axLeaves
  | .add _ _ _ _ t₁ t₂ | .cut _ _ _ t₁ t₂ => t₁.axLeaves ++ t₂.axLeaves

/-- Additive count of unverified `.axClause` leaves in a `PartialTreeRCP`. -/
def PartialTreeRCP.axCount {n : Nat} : PartialTreeRCP n → Nat
  | .axClause _ => 1
  | .assumed _ | .axNonneg _ | .axUpper _ | .axSplit _ => 0
  | .weaken _ s | .elimContra _ _ s | .scale _ _ _ s | .div _ _ _ s => s.axCount
  | .add _ _ _ _ t₁ t₂ | .cut _ _ _ t₁ t₂ => t₁.axCount + t₂.axCount

private theorem PartialTreeRCP.axLeaves_length {n : Nat} :
    ∀ t : PartialTreeRCP n, t.axLeaves.length = t.axCount
  | .axClause _ | .assumed _ | .axNonneg _ | .axUpper _ | .axSplit _ => rfl
  | .weaken _ s | .elimContra _ _ s | .scale _ _ _ s | .div _ _ _ s => s.axLeaves_length
  | .add _ _ _ _ t₁ t₂ | .cut _ _ _ t₁ t₂ => by
      simp [PartialTreeRCP.axLeaves, PartialTreeRCP.axCount, t₁.axLeaves_length, t₂.axLeaves_length]

/-- Maximum clause width across all nodes in a `PartialTreeRCP`. -/
def PartialTreeRCP.maxWidth {n : Nat} : PartialTreeRCP n → Nat
  | .assumed Γ => Γ.length
  | .axClause _ | .axNonneg _ | .axUpper _ => 1
  | .axSplit _ => 2
  | .weaken target s => max target.length s.maxWidth
  | .elimContra _ Γ s => max Γ.length s.maxWidth
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂ => max ((l₁.add l₂) :: (Γ₁ ++ Γ₂)).length (max t₁.maxWidth t₂.maxWidth)
  | .scale k l Γ s => max ((l.scale k) :: Γ).length s.maxWidth
  | .div d l Γ s => max ((l.div d) :: Γ).length s.maxWidth
  | .cut _ Γ₁ Γ₂ t₁ t₂ => max (Γ₁ ++ Γ₂).length (max t₁.maxWidth t₂.maxWidth)

private theorem PartialTreeRCP.clause_length_le_maxWidth {n : Nat} :
    ∀ t : PartialTreeRCP n, t.clause.length ≤ t.maxWidth
  | .assumed _ | .axClause _ | .axNonneg _ | .axUpper _ | .axSplit _ => le_refl _
  | .weaken _ _ | .elimContra _ _ _ | .scale _ _ _ _ | .div _ _ _ _ => le_max_left _ _
  | .add _ _ _ _ _ _ | .cut _ _ _ _ _ => le_max_left _ _

/-- Structural and `.assumed`-satisfaction invariant for a `PartialTreeRCP` at `(cnf, a)`. -/
def PartialTreeRCP.isSoundAt {n : Nat} (cnf : CNF n) (a : Assignment n) : PartialTreeRCP n → Prop
  | .assumed Γ => Γ.eval a = true
  | .axClause c => c ∈ cnf
  | .axNonneg _ | .axUpper _ | .axSplit _ => True
  | .weaken target s => s.isSoundAt cnf a ∧ ∀ l ∈ s.clause, l ∈ target
  | .elimContra l Γ s => s.isSoundAt cnf a ∧ s.clause = l :: Γ ∧ l.isContradiction = true
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂ =>
      t₁.isSoundAt cnf a ∧ t₂.isSoundAt cnf a ∧ t₁.clause = l₁ :: Γ₁ ∧ t₂.clause = l₂ :: Γ₂
  | .scale _ l Γ s => s.isSoundAt cnf a ∧ s.clause = l :: Γ
  | .div d l Γ s => s.isSoundAt cnf a ∧ s.clause = l :: Γ ∧ 0 < d ∧ ∀ v, l.coeffs v % (d : Int) = 0
  | .cut q Γ₁ Γ₂ t₁ t₂ =>
      t₁.isSoundAt cnf a ∧ t₂.isSoundAt cnf a ∧ t₁.clause = q :: Γ₁ ∧ t₂.clause = negSlab q :: Γ₂

private theorem PartialTreeRCP.axLeaves_mem {n : Nat} {cnf : CNF n} {a : Assignment n} :
    ∀ t : PartialTreeRCP n, t.isSoundAt cnf a → ∀ c ∈ t.axLeaves, c ∈ cnf
  | .axClause c0, hc, c, h => by simp [PartialTreeRCP.axLeaves] at h; exact h ▸ hc
  | .assumed _, _, _, h | .axNonneg _, _, _, h | .axUpper _, _, _, h | .axSplit _, _, _, h => by cases h
  | .weaken _ s, hs, c, h | .elimContra _ _ s, hs, c, h | .scale _ _ _ s, hs, c, h |
    .div _ _ _ s, hs, c, h => s.axLeaves_mem hs.1 c h
  | .add _ _ _ _ t₁ t₂, hs, c, h | .cut _ _ _ t₁ t₂, hs, c, h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact t₁.axLeaves_mem hs.1 c h1
      · exact t₂.axLeaves_mem hs.2.1 c h2

private theorem PartialTreeRCP.soundAt_leaves {n : Nat} {cnf : CNF n} {a : Assignment n} :
    ∀ t : PartialTreeRCP n, t.isSoundAt cnf a →
      (∀ c ∈ t.axLeaves, c.eval a = true) → t.clause.eval a = true
  | .assumed _, h, _ => h
  | .axClause c, h, hl => (CPClause.eval_eq_true_iff _ a).mpr
      ⟨clauseToCPLineq c, List.mem_cons_self, clauseToCPLineq_sound c a (hl c List.mem_cons_self)⟩
  | .axNonneg v, _, _ => (CPClause.eval_eq_true_iff _ a).mpr ⟨spBoxNonneg v, List.mem_cons_self, spBoxNonneg_eval v a⟩
  | .axUpper v, _, _ => (CPClause.eval_eq_true_iff _ a).mpr ⟨spBoxUpper v, List.mem_cons_self, spBoxUpper_eval v a⟩
  | .axSplit q, _, _ => (CPClause.eval_eq_true_iff _ a).mpr (by
      rcases eval_or_negSlab q a with hq | hnq
      · exact ⟨q, List.mem_cons_self, hq⟩
      · exact ⟨negSlab q, List.mem_cons_of_mem _ List.mem_cons_self, hnq⟩)
  | .weaken _ s, ⟨hs, hsub⟩, hl => by
      obtain ⟨x, hx, hxe⟩ := (CPClause.eval_eq_true_iff _ a).mp (s.soundAt_leaves hs hl)
      exact (CPClause.eval_eq_true_iff _ a).mpr ⟨x, hsub x hx, hxe⟩
  | .elimContra _ _ s, ⟨hs, hcl, hcon⟩, hl => by
      have hs' := s.soundAt_leaves hs hl; rw [hcl] at hs'
      obtain ⟨x, hx, hxe⟩ := (CPClause.eval_eq_true_iff _ a).mp hs'
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [CPLineq.isContradiction_unsat hcon a] at hxe; cases hxe
      · exact (CPClause.eval_eq_true_iff _ a).mpr ⟨x, hx', hxe⟩
  | .add _ _ _ _ t₁ t₂, ⟨hs1, hs2, hcl1, hcl2⟩, hl => by
      have e1 := t₁.soundAt_leaves hs1 fun c hc => hl c (List.mem_append_left _ hc); rw [hcl1] at e1
      have e2 := t₂.soundAt_leaves hs2 fun c hc => hl c (List.mem_append_right _ hc); rw [hcl2] at e2
      obtain ⟨x₁, hx₁, hx₁e⟩ := (CPClause.eval_eq_true_iff _ a).mp e1
      obtain ⟨x₂, hx₂, hx₂e⟩ := (CPClause.eval_eq_true_iff _ a).mp e2
      rw [CPClause.eval_eq_true_iff]
      rcases List.mem_cons.mp hx₁ with rfl | hx₁'
      · rcases List.mem_cons.mp hx₂ with rfl | hx₂'
        · exact ⟨x₁.add x₂, List.mem_cons_self, CPLineq.add_sound hx₁e hx₂e⟩
        · exact ⟨x₂, List.mem_cons_of_mem _ (List.mem_append_right _ hx₂'), hx₂e⟩
      · exact ⟨x₁, List.mem_cons_of_mem _ (List.mem_append_left _ hx₁'), hx₁e⟩
  | .scale k _ _ s, ⟨hs, hcl⟩, hl => by
      have hs' := s.soundAt_leaves hs hl; rw [hcl] at hs'
      obtain ⟨x, hx, hxe⟩ := (CPClause.eval_eq_true_iff _ a).mp hs'
      rw [CPClause.eval_eq_true_iff]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨x.scale k, List.mem_cons_self, CPLineq.scale_sound k hxe⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx', hxe⟩
  | .div d _ _ s, ⟨hs, hcl, hd, hdiv⟩, hl => by
      have hs' := s.soundAt_leaves hs hl; rw [hcl] at hs'
      obtain ⟨x, hx, hxe⟩ := (CPClause.eval_eq_true_iff _ a).mp hs'
      rw [CPClause.eval_eq_true_iff]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨x.div d, List.mem_cons_self, CPLineq.div_sound hd (fun v _ => hdiv v) hxe⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx', hxe⟩
  | .cut _ _ _ t₁ t₂, ⟨hs1, hs2, hcl1, hcl2⟩, hl => by
      have e1 := t₁.soundAt_leaves hs1 fun c hc => hl c (List.mem_append_left _ hc); rw [hcl1] at e1
      have e2 := t₂.soundAt_leaves hs2 fun c hc => hl c (List.mem_append_right _ hc); rw [hcl2] at e2
      obtain ⟨x₁, hx₁, hx₁e⟩ := (CPClause.eval_eq_true_iff _ a).mp e1
      obtain ⟨x₂, hx₂, hx₂e⟩ := (CPClause.eval_eq_true_iff _ a).mp e2
      rw [CPClause.eval_eq_true_iff]
      rcases List.mem_cons.mp hx₁ with rfl | hx₁'
      · rcases List.mem_cons.mp hx₂ with rfl | hx₂'
        · have hf := CPLineq.isContradiction_unsat (add_negSlab_isContradiction x₁) a
          rw [CPLineq.add_sound hx₁e hx₂e] at hf; cases hf
        · exact ⟨x₂, List.mem_append_right _ hx₂', hx₂e⟩
      · exact ⟨x₁, List.mem_append_left _ hx₁', hx₁e⟩

/-- Embed a `TreeRCPTree` into `PartialTreeRCP`. -/
def treeRCPToPartial {n : Nat} : TreeRCPTree n → PartialTreeRCP n
  | .axClause c => .axClause c
  | .axNonneg v => .axNonneg v
  | .axUpper v => .axUpper v
  | .axSplit q => .axSplit q
  | .weaken t s => .weaken t (treeRCPToPartial s)
  | .elimContra l Γ s => .elimContra l Γ (treeRCPToPartial s)
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂ => .add l₁ l₂ Γ₁ Γ₂ (treeRCPToPartial t₁) (treeRCPToPartial t₂)
  | .scale k l Γ s => .scale k l Γ (treeRCPToPartial s)
  | .div d l Γ s => .div d l Γ (treeRCPToPartial s)
  | .cut q Γ₁ Γ₂ t₁ t₂ => .cut q Γ₁ Γ₂ (treeRCPToPartial t₁) (treeRCPToPartial t₂)

private theorem treeRCPToPartial_spec {n : Nat} (cnf : CNF n) (a : Assignment n) :
    ∀ t : TreeRCPTree n,
      (treeRCPToPartial t).clause = t.clause ∧
      (treeRCPToPartial t).axCount ≤ t.size ∧
      (treeRCPToPartial t).maxWidth = treeRCPMaxWidth t ∧
      (t.isValid cnf = true → (treeRCPToPartial t).isSoundAt cnf a) := by
  intro t
  induction t with
  | axClause c => exact ⟨rfl, Nat.le_refl 1, rfl, fun hv => by
      dsimp only [TreeRCPTree.isValid] at hv; exact of_decide_eq_true (p := c ∈ cnf) hv⟩
  | axNonneg _ | axUpper _ | axSplit _ => exact ⟨rfl, Nat.zero_le _, rfl, fun _ => trivial⟩
  | weaken t s ih =>
      refine ⟨rfl, Nat.le_trans ih.2.1 (Nat.le_add_left _ _),
        (by dsimp only [treeRCPToPartial, PartialTreeRCP.maxWidth, treeRCPMaxWidth]; rw [ih.2.2.1]),
        fun hv => by
          simp only [TreeRCPTree.isValid, Bool.and_eq_true, List.all_eq_true] at hv
          exact ⟨ih.2.2.2 hv.1, fun l hl => (cpClauseMem_iff l t).mp (hv.2 l (ih.1 ▸ hl))⟩⟩
  | elimContra l Γ s ih =>
      refine ⟨rfl, Nat.le_trans ih.2.1 (Nat.le_add_left _ _),
        (by dsimp only [treeRCPToPartial, PartialTreeRCP.maxWidth, treeRCPMaxWidth]; rw [ih.2.2.1]),
        fun hv => by
          simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
          exact ⟨ih.2.2.2 hv.1.1, ih.1.trans ((cpClauseBeq_iff _ _).mp hv.1.2), hv.2⟩⟩
  | add l₁ l₂ Γ₁ Γ₂ t₁ t₂ ih1 ih2 =>
      refine ⟨rfl, by dsimp [treeRCPToPartial, PartialTreeRCP.axCount, TreeRCPTree.size]; omega,
        (by dsimp only [treeRCPToPartial, PartialTreeRCP.maxWidth, treeRCPMaxWidth]; rw [ih1.2.2.1, ih2.2.2.1]),
        fun hv => by
          simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
          exact ⟨ih1.2.2.2 hv.1.1.1, ih2.2.2.2 hv.1.1.2,
            ih1.1.trans ((cpClauseBeq_iff _ _).mp hv.1.2), ih2.1.trans ((cpClauseBeq_iff _ _).mp hv.2)⟩⟩
  | scale k l Γ s ih =>
      refine ⟨rfl, Nat.le_trans ih.2.1 (Nat.le_add_left _ _),
        (by dsimp only [treeRCPToPartial, PartialTreeRCP.maxWidth, treeRCPMaxWidth]; rw [ih.2.2.1]),
        fun hv => by
          simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
          exact ⟨ih.2.2.2 hv.1, ih.1.trans ((cpClauseBeq_iff _ _).mp hv.2)⟩⟩
  | div d l Γ s ih =>
      refine ⟨rfl, Nat.le_trans ih.2.1 (Nat.le_add_left _ _),
        (by dsimp only [treeRCPToPartial, PartialTreeRCP.maxWidth, treeRCPMaxWidth]; rw [ih.2.2.1]),
        fun hv => by
          simp only [TreeRCPTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hv
          exact ⟨ih.2.2.2 hv.1.1.1, ih.1.trans ((cpClauseBeq_iff _ _).mp hv.1.1.2),
            hv.1.2, fun v => hv.2 v (List.mem_finRange v)⟩⟩
  | cut q Γ₁ Γ₂ t₁ t₂ ih1 ih2 =>
      refine ⟨rfl, by dsimp [treeRCPToPartial, PartialTreeRCP.axCount, TreeRCPTree.size]; omega,
        (by dsimp only [treeRCPToPartial, PartialTreeRCP.maxWidth, treeRCPMaxWidth]; rw [ih1.2.2.1, ih2.2.2.1]),
        fun hv => by
          simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
          exact ⟨ih1.2.2.2 hv.1.1.1, ih2.2.2.2 hv.1.1.2,
            ih1.1.trans ((cpClauseBeq_iff _ _).mp hv.1.2), ih2.1.trans ((cpClauseBeq_iff _ _).mp hv.2)⟩⟩

private def stepBinCentroid {n : Nat} (B : Nat) (t₁ t₂ : PartialTreeRCP n)
    (op : PartialTreeRCP n → PartialTreeRCP n → PartialTreeRCP n)
    (r₁ r₂ : PartialTreeRCP n × PartialTreeRCP n) : PartialTreeRCP n × PartialTreeRCP n :=
  if B < t₁.axCount then (r₁.1, op r₁.2 t₂)
  else if B < t₂.axCount then (r₂.1, op t₁ r₂.2)
  else if t₂.axCount ≤ t₁.axCount then (t₁, op (.assumed t₁.clause) t₂)
  else (t₂, op t₁ (.assumed t₂.clause))

/-- Centroid subtree splitter for `PartialTreeRCP`: given `B < t.axCount`, returns `(u, tRest)`
where `u` has at most `B` `.axClause` leaves and `tRest` replaces `u` by `.assumed u.clause`. -/
def findCentroidSplit {n : Nat} (B : Nat) :
    PartialTreeRCP n → PartialTreeRCP n × PartialTreeRCP n
  | t@(.assumed _) | t@(.axClause _) | t@(.axNonneg _) | t@(.axUpper _) | t@(.axSplit _) =>
      (t, .assumed t.clause)
  | .weaken tg s => let r := findCentroidSplit B s; (r.1, .weaken tg r.2)
  | .elimContra l Γ s => let r := findCentroidSplit B s; (r.1, .elimContra l Γ r.2)
  | .scale k l Γ s => let r := findCentroidSplit B s; (r.1, .scale k l Γ r.2)
  | .div d l Γ s => let r := findCentroidSplit B s; (r.1, .div d l Γ r.2)
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂ => stepBinCentroid B t₁ t₂ (.add l₁ l₂ Γ₁ Γ₂)
      (findCentroidSplit B t₁) (findCentroidSplit B t₂)
  | .cut q Γ₁ Γ₂ t₁ t₂ => stepBinCentroid B t₁ t₂ (.cut q Γ₁ Γ₂)
      (findCentroidSplit B t₁) (findCentroidSplit B t₂)

private theorem findCentroidSplit_spec {n : Nat} (cnf : CNF n) (a : Assignment n) (B : Nat)
    (hB1 : 1 ≤ B) : ∀ t : PartialTreeRCP n, B < t.axCount →
      let res := findCentroidSplit B t
      1 ≤ res.1.axCount ∧ res.1.axCount ≤ B ∧ B < 2 * res.1.axCount ∧
      res.2.axCount + res.1.axCount = t.axCount ∧ res.2.clause = t.clause ∧
      res.1.maxWidth ≤ t.maxWidth ∧ res.2.maxWidth ≤ t.maxWidth ∧
      (t.isSoundAt cnf a → res.1.isSoundAt cnf a) ∧
      (t.isSoundAt cnf a → res.1.clause.eval a = true → res.2.isSoundAt cnf a) := by
  intro t; induction t with
  | assumed _ | axClause _ | axNonneg _ | axUpper _ | axSplit _ =>
      intro hlt; dsimp [PartialTreeRCP.axCount] at hlt; omega
  | weaken _ _ ih =>
      intro hlt; obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ih hlt
      exact ⟨r1, r2, r3, r4, rfl, le_trans r6 (le_max_right _ _),
        max_le (le_max_left _ _) (le_trans r7 (le_max_right _ _)),
        fun h => r8 h.1, fun h he => ⟨r9 h.1 he, fun l hl => h.2 l (r5 ▸ hl)⟩⟩
  | scale _ _ _ _ ih =>
      intro hlt; obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ih hlt
      exact ⟨r1, r2, r3, r4, rfl, le_trans r6 (le_max_right _ _),
        max_le (le_max_left _ _) (le_trans r7 (le_max_right _ _)),
        fun h => r8 h.1, fun h he => by dsimp only [PartialTreeRCP.isSoundAt] at h ⊢; exact ⟨r9 h.1 he, r5.trans h.2⟩⟩
  | elimContra _ _ _ ih | div _ _ _ _ ih =>
      intro hlt; obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ih hlt
      exact ⟨r1, r2, r3, r4, rfl, le_trans r6 (le_max_right _ _),
        max_le (le_max_left _ _) (le_trans r7 (le_max_right _ _)),
        fun h => r8 h.1, fun h he => by
          dsimp only [PartialTreeRCP.isSoundAt] at h ⊢; exact ⟨r9 h.1 he, r5.trans h.2.1, h.2.2⟩⟩
  | add _ _ _ _ t₁ t₂ ih1 ih2 | cut _ _ _ t₁ t₂ ih1 ih2 =>
      intro hlt; dsimp only [findCentroidSplit, stepBinCentroid, PartialTreeRCP.axCount] at hlt ⊢
      by_cases h1 : B < t₁.axCount
      · obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ih1 h1; simp only [h1, ↓reduceIte]
        exact ⟨r1, r2, r3, by dsimp [PartialTreeRCP.axCount]; omega, rfl,
          le_trans r6 (le_trans (le_max_left _ _) (le_max_right _ _)),
          max_le (le_max_left _ _) (max_le (le_trans r7 (le_trans (le_max_left _ _) (le_max_right _ _)))
            (le_trans (le_max_right _ _) (le_max_right _ _))),
          fun h => r8 h.1, fun h he => ⟨r9 h.1 he, h.2.1, r5.trans h.2.2.1, h.2.2.2⟩⟩
      · by_cases h2 : B < t₂.axCount
        · obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ih2 h2; simp only [h1, h2, ↓reduceIte]
          exact ⟨r1, r2, r3, by dsimp [PartialTreeRCP.axCount]; omega, rfl,
            le_trans r6 (le_trans (le_max_right _ _) (le_max_right _ _)),
            max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
              (le_trans r7 (le_trans (le_max_right _ _) (le_max_right _ _)))),
            fun h => r8 h.2.1, fun h he => ⟨h.1, r9 h.2.1 he, h.2.2.1, r5.trans h.2.2.2⟩⟩
        · simp only [h1, h2, ↓reduceIte]; by_cases hcmp : t₂.axCount ≤ t₁.axCount
          · simp only [hcmp, ↓reduceIte]
            exact ⟨by omega, by omega, by omega, by dsimp [PartialTreeRCP.axCount]; omega, rfl,
              le_trans (le_max_left _ _) (le_max_right _ _),
              max_le (le_max_left _ _) (max_le (le_trans t₁.clause_length_le_maxWidth
                (le_trans (le_max_left _ _) (le_max_right _ _))) (le_trans (le_max_right _ _) (le_max_right _ _))),
              fun h => h.1, fun h he => ⟨he, h.2.1, h.2.2⟩⟩
          · simp only [hcmp, ↓reduceIte]
            exact ⟨by omega, by omega, by omega, rfl, rfl,
              le_trans (le_max_right _ _) (le_max_right _ _),
              max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
                (le_trans t₂.clause_length_le_maxWidth (le_trans (le_max_right _ _) (le_max_right _ _)))),
              fun h => h.2.1, fun h he => ⟨h.1, he, h.2.2⟩⟩

/-- Real-communication disjunction tester checking whether any `l ∈ Γ` holds at `(splitAssign x y z)`. -/
def testClauseProtocol {nA nB nZ : Nat} (z : Assignment nZ) (Γ : CPClause (nA + nB + nZ))
    (onTrue onFalse : RealCommProtocol nA nB Bool) : RealCommProtocol nA nB Bool :=
  match Γ with
  | [] => onFalse
  | l :: ls =>
      .cmp (fun x => ((lhsX l x + lhsZ l z : Int) : ℚ))
           (fun y => ((l.rhs - lhsY l y : Int) : ℚ))
           onTrue
           (testClauseProtocol z ls onTrue onFalse)

private theorem testClauseProtocol_spec {nA nB nZ : Nat} (z : Assignment nZ)
    (Γ : CPClause (nA + nB + nZ)) (onTrue onFalse : RealCommProtocol nA nB Bool) :
    (testClauseProtocol z Γ onTrue onFalse).depth ≤ Γ.length + max onTrue.depth onFalse.depth ∧
    ∀ x y, (testClauseProtocol z Γ onTrue onFalse).eval x y =
      if Γ.eval (splitAssign x y z) then onTrue.eval x y else onFalse.eval x y := by
  induction Γ with
  | nil => exact ⟨by simp [testClauseProtocol], fun _ _ => by simp [testClauseProtocol, CPClause.eval]⟩
  | cons l ls ih =>
      have hih := ih.1
      dsimp only [testClauseProtocol, RealCommProtocol.depth]; rw [List.length_cons]
      refine ⟨by omega, fun x y => ?_⟩
      dsimp only [RealCommProtocol.eval, CPClause.eval, List.any_cons]
      have hcmp : (((l.rhs - lhsY l y : Int) : ℚ) ≤ ((lhsX l x + lhsZ l z : Int) : ℚ)) ↔
          l.eval (splitAssign x y z) = true := by
        rw [Rat.intCast_le_intCast, CPLineq.eval_eq_true_iff, cpLineq_lhs_split]; omega
      by_cases hl : l.eval (splitAssign x y z) = true
      · simp only [hcmp.mpr hl, hl, Bool.true_or, ↓reduceIte]
      · have hlf : l.eval (splitAssign x y z) = false := Bool.eq_false_iff.mpr hl
        simp only [mt hcmp.mp hl, hlf, Bool.false_or, ↓reduceIte]
        exact ih.2 x y

/-- `2/3`-shrinking recurrence upper-bounding centroid recursion rounds by `2 * Nat.log2 n`. -/
def log23Bound (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else 1 + log23Bound (2 * n / 3)
termination_by n
decreasing_by omega

private theorem log23Bound_mono {a b : Nat} (hab : a ≤ b) : log23Bound a ≤ log23Bound b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
      by_cases hb1 : b ≤ 1
      · have ha1 : a ≤ 1 := by omega
        simp [log23Bound, ha1, hb1]
      · conv_rhs => rw [log23Bound]; simp only [hb1, ↓reduceDIte]
        by_cases ha1 : a ≤ 1
        · conv_lhs => rw [log23Bound]; simp only [ha1, ↓reduceDIte]
          exact Nat.zero_le _
        · conv_lhs => rw [log23Bound]; simp only [ha1, ↓reduceDIte]
          exact Nat.add_le_add_left (ih (2 * b / 3) (by omega) (a := 2 * a / 3) (by omega)) 1

private theorem log23Bound_le_two_log2 : ∀ n : Nat, log23Bound n ≤ 2 * Nat.log2 n := by
  intro n
  refine Nat.strong_induction_on n fun m ih => ?_
  by_cases hm1 : m ≤ 1
  · simp [log23Bound, hm1]
  · conv_lhs => rw [log23Bound]; simp only [hm1, ↓reduceDIte]
    set m1 := 2 * m / 3
    by_cases hm1_le : m1 ≤ 1
    · conv_lhs => rw [log23Bound]; simp only [hm1_le, ↓reduceDIte]
      have hlog : 1 ≤ Nat.log2 m := (Nat.le_log2 (by omega)).mpr (by omega)
      omega
    · conv_lhs => rw [log23Bound]; simp only [hm1_le, ↓reduceDIte]
      set m2 := 2 * m1 / 3
      have h1m2 : 1 ≤ m2 := by omega
      have h2m2 : 2 * m2 ≤ m := by omega
      have h2le : 2 ^ Nat.log2 m2 ≤ m2 := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
      have hlog_step : Nat.log2 m2 + 1 ≤ Nat.log2 m :=
        (Nat.le_log2 (by omega)).mpr (by rw [Nat.pow_succ, Nat.mul_two]; omega)
      have := ih m2 (by omega)
      omega

private theorem findCentroidSplit_axCount_lt {n : Nat} (t : PartialTreeRCP n) (ht : ¬ t.axCount ≤ 1) :
    (findCentroidSplit (2 * t.axCount / 3) t).1.axCount < t.axCount ∧
    (findCentroidSplit (2 * t.axCount / 3) t).2.axCount < t.axCount := by
  have hgt : 2 ≤ t.axCount := Nat.lt_of_not_ge ht
  obtain ⟨hr1_pos, hr1_le, _, hr_sum, _⟩ :=
    findCentroidSplit_spec ([] : CNF n) (fun _ => false) (2 * t.axCount / 3) (by omega) t (by omega)
  omega

/-- Balanced centroid compiler `PartialTreeRCP → RealCommProtocol nA nB Bool` of depth
`≤ t.maxWidth * (2 * Nat.log2 t.axCount)`. -/
def balancedPartialToProtocol {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (t : PartialTreeRCP (nA + nB + nZ)) : RealCommProtocol nA nB Bool :=
  if h : t.axCount ≤ 1 then .leaf (!cnfMemBool (t.axLeaves.headD []) S.clausesA)
  else
    let res := findCentroidSplit (2 * t.axCount / 3) t
    testClauseProtocol z res.1.clause (balancedPartialToProtocol S z res.2) (balancedPartialToProtocol S z res.1)
termination_by t.axCount
decreasing_by
  · exact (findCentroidSplit_axCount_lt t h).2
  · exact (findCentroidSplit_axCount_lt t h).1

private theorem balancedPartialToProtocol_spec {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (z : Assignment nZ) :
    ∀ t : PartialTreeRCP (nA + nB + nZ),
      let P := balancedPartialToProtocol S z t
      P.depth ≤ t.maxWidth * log23Bound t.axCount ∧
      ∀ x y, t.isSoundAt S.toCNF (splitAssign x y z) →
        t.clause.eval (splitAssign x y z) = false →
        (P.eval x y = false → S.evalA x z = false) ∧ (P.eval x y = true → S.evalB y z = false) := by
  intro t
  induction hn : t.axCount using Nat.strong_induction_on generalizing t with
  | _ N ih =>
      subst hn; by_cases h1 : t.axCount ≤ 1
      · have hd : (balancedPartialToProtocol S z t).depth = 0 := by
          rw [balancedPartialToProtocol]; simp only [h1, ↓reduceDIte]; rfl
        refine ⟨by rw [hd]; exact Nat.zero_le _, fun x y hs hcl => ?_⟩
        rw [balancedPartialToProtocol]; simp only [h1, ↓reduceDIte]
        have hlen : t.axLeaves.length ≤ 1 := by rw [t.axLeaves_length]; exact h1
        cases hl : t.axLeaves with
        | nil =>
            exfalso; have hc := PartialTreeRCP.soundAt_leaves t hs (fun _ h => by rw [hl] at h; cases h)
            rw [hc] at hcl; cases hcl
        | cons c cs =>
            have hcs : cs = [] := List.length_eq_zero_iff.mp (by rw [hl, List.length_cons] at hlen; omega)
            subst hcs
            have hc_mem : c ∈ S.toCNF := t.axLeaves_mem hs c (by rw [hl]; exact List.mem_cons_self)
            have hc_false : c.eval (splitAssign x y z) = false := by
              by_contra ht
              have hcl' := PartialTreeRCP.soundAt_leaves t hs fun c' hc' => by
                rw [hl, List.mem_singleton] at hc'; exact hc' ▸ Bool.eq_true_of_not_eq_false ht
              rw [hcl'] at hcl; cases hcl
            dsimp only [RealCommProtocol.eval, List.headD]
            by_cases hcA : cnfMemBool c S.clausesA = true
            · refine ⟨fun _ => ?_, fun h => by simp [hcA] at h⟩
              have hcA' := (cnfMemBool_iff c S.clausesA).mp hcA; by_contra hnt
              have hev := (CNF.eval_eq_true_iff S.clausesA _).mp
                ((S.evalA_eq x y z).trans (Bool.eq_true_of_not_eq_false hnt)) c hcA'
              rw [hev] at hc_false; cases hc_false
            · have hcAf : cnfMemBool c S.clausesA = false := Bool.eq_false_iff.mpr hcA
              refine ⟨fun h => by simp [hcAf] at h, fun _ => ?_⟩
              have hcB : c ∈ S.clausesB := (List.mem_append.mp hc_mem).elim
                (fun ha => False.elim (hcA ((cnfMemBool_iff c S.clausesA).mpr ha))) (fun hb => hb)
              by_contra hnt
              have hev := (CNF.eval_eq_true_iff S.clausesB _).mp
                ((S.evalB_eq x y z).trans (Bool.eq_true_of_not_eq_false hnt)) c hcB
              rw [hev] at hc_false; cases hc_false
      · have hgt : 2 ≤ t.axCount := Nat.lt_of_not_ge h1
        set B := 2 * t.axCount / 3
        rw [balancedPartialToProtocol]; simp only [h1, ↓reduceDIte]
        set res := findCentroidSplit B t
        obtain ⟨hr1_pos, hr1_le, hr1_half, hr_sum, _, hr1_w, hr2_w, _, _⟩ := findCentroidSplit_spec S.toCNF
          (splitAssign (fun _ => false) (fun _ => false) z) B (by omega) t (by omega)
        change 1 ≤ res.1.axCount at hr1_pos; change res.1.axCount ≤ B at hr1_le
        change B < 2 * res.1.axCount at hr1_half
        change res.2.axCount + res.1.axCount = t.axCount at hr_sum
        change res.1.maxWidth ≤ t.maxWidth at hr1_w; change res.2.maxWidth ≤ t.maxWidth at hr2_w
        have hlt1 : res.1.axCount < t.axCount := by omega
        have hlt2 : res.2.axCount < t.axCount := by omega
        have hd1 := (ih res.1.axCount hlt1 res.1 rfl).1
        have hd2 := (ih res.2.axCount hlt2 res.2 rfl).1
        have htc := testClauseProtocol_spec z res.1.clause
          (balancedPartialToProtocol S z res.2) (balancedPartialToProtocol S z res.1)
        have hhw1 := Nat.mul_le_mul hr1_w (log23Bound_mono hr1_le)
        have hhw2 := Nat.mul_le_mul hr2_w (log23Bound_mono (by omega : res.2.axCount ≤ B))
        have hcl_len := Nat.le_trans res.1.clause_length_le_maxWidth hr1_w
        have hlog_eq : log23Bound t.axCount = 1 + log23Bound B := by
          conv_lhs => rw [log23Bound]; simp only [h1, ↓reduceDIte]
        refine ⟨?_, fun x y hs hcl => ?_⟩
        · have hmax : max (balancedPartialToProtocol S z res.2).depth
              (balancedPartialToProtocol S z res.1).depth ≤ t.maxWidth * log23Bound B :=
            max_le (le_trans hd2 hhw2) (le_trans hd1 hhw1)
          have hadd := le_trans htc.1 (Nat.add_le_add hcl_len hmax)
          have hmul : t.maxWidth + t.maxWidth * log23Bound B = t.maxWidth * (1 + log23Bound B) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          rw [hlog_eq, ← hmul]; exact hadd
        · obtain ⟨_, _, _, _, hr_cl, _, _, hs1, hs2⟩ :=
            findCentroidSplit_spec S.toCNF (splitAssign x y z) B (by omega) t (by omega)
          have ih1 := (ih res.1.axCount hlt1 res.1 rfl).2 x y
          have ih2 := (ih res.2.axCount hlt2 res.2 rfl).2 x y
          rw [htc.2 x y]
          by_cases hres1 : res.1.clause.eval (splitAssign x y z) = true
          · simp only [hres1, ↓reduceIte]; exact ih2 (hs2 hs hres1) (hr_cl ▸ hcl)
          · have hres1f := Bool.eq_false_iff.mpr hres1
            simp only [hres1f, Bool.false_eq_true, ↓reduceIte]; exact ih1 (hs1 hs) hres1f

/-- **Krajíček (1998) Balanced `Tree-R_W(CP)` Real Communication Extraction (`O(W * log S)` depth):**
Every `TreeRCPProof S.toCNF` yields, for fixed `z : Assignment nZ`, a deterministic
`RealCommProtocol nA nB Bool` of depth `≤ treeRCPMaxWidth π.tree * (2 * Nat.log2 π.size)`
separating falsified `A`- vs `B`-clauses. -/
theorem treeRCP_to_balanced_realProtocol {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (z : Assignment nZ) (π : TreeRCPProof S.toCNF) :
    ∃ P : RealCommProtocol nA nB Bool,
      P.depth ≤ treeRCPMaxWidth π.tree * (2 * Nat.log2 π.size) ∧
      ∀ (x : Assignment nA) (y : Assignment nB),
        (P.eval x y = false → S.evalA x z = false) ∧
        (P.eval x y = true → S.evalB y z = false) := by
  let t := treeRCPToPartial π.tree; obtain ⟨hd, hok⟩ := balancedPartialToProtocol_spec S z t
  refine ⟨balancedPartialToProtocol S z t, ?_, fun x y => ?_⟩
  · have hs := treeRCPToPartial_spec S.toCNF (splitAssign (fun _ => false) (fun _ => false) z) π.tree
    rw [hs.2.2.1] at hd
    exact Nat.le_trans hd
      (Nat.mul_le_mul_left _ (Nat.le_trans (log23Bound_mono hs.2.1) (log23Bound_le_two_log2 π.size)))
  · have hs := treeRCPToPartial_spec S.toCNF (splitAssign x y z) π.tree
    exact hok x y (hs.2.2.2 π.valid) (by rw [hs.1, π.root_nil]; rfl)
