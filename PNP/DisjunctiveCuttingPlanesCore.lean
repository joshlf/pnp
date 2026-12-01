/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedDepthFregeAndInterpolation
import PNP.DAGResolutionWidthSize
import PNP.ResKCoreAndHierarchy
import PNP.StabbingPlanesCore

/-!
# Disjunctive Cutting Planes `R(CP)` and Bounded-Width `R_k(CP)`

This module formalizes Krajíček's **Disjunctive Cutting Planes** proof system `R(CP)` and its
bounded-width hierarchy `R_k(CP)` (*Discretely ordered modules as a first-order extension of the
cutting planes proof system*, J. Symbolic Logic 63(4), 1998, 1582–1596), together with their
constructive soundness (`[propext, Quot.sound]`), unary and binary size metrics, and polynomial
simulations linking Resolution, `Res(k)`, Cutting Planes `CP`, and Stabbing Planes `Tree-R(CP)`.

## Main Components

1. **DAG Disjunctive Cutting Planes (`RCPStep`, `RCPProof`, `BoundedWidthRCPProof`):**
   - Proofs are DAGs of disjunctions `CPClause n := List (CPLineq n)` derived from CNF clause
     axioms (`axClause`), Boolean box axioms (`axNonneg`, `axUpper`), semantic slab splits
     `q ∨ negSlab q` (`axSplit`), weakening (`weaken`), contradiction elimination (`elimContra`),
     integer linear combination (`add`, `scale`, `div`), and disjunctive cut (`cut`).
   - Constructive soundness (`rcp_sound`), unary/binary weight and line metrics (`rcpSystem`,
     `unaryRCPSystem`, `rcpLineSystem`, `boundedWidthRCPSystem k`,
     `unaryBoundedWidthRCPSystem k`, `lineBoundedWidthRCPSystem k`), and `RCPBuilder`.

2. **Exact Base Equivalence `CP ≡_p R_1(CP)` and Width Monotonicity:**
   - Every `CPProof` embeds step-for-step into `BoundedWidthRCPProof 1` (`cp_to_r1cp`,
     `r1cp_p_simulates_cp`, `bitCuttingPlanesSystem`, `unaryCPWeightSystem`).
   - Conversely, every `BoundedWidthRCPProof 1` compiles back to `CPProof` (`r1cp_to_cp`,
     `cp_equiv_r1cp_lines`, `bitCP_equiv_r1cp`, `unaryCPWeight_equiv_unaryR1CP`).
   - Width monotonicity `R_k(CP) ≤_p R_{k+1}(CP) ≤_p R(CP)` in line, binary, and unary size.

3. **Resolution and `Res(k)` Simulations (`DAGRes ≤_p R(CP)`, `Res(k) ≤_p R(CP)`):**
   - `DAGRes` compiles into `R(CP)` (`dagRes_to_rcp`, `rcp_p_simulates_dagRes`,
     `unaryRCP_p_simulates_dagRes`, `rcpLine_p_simulates_dagRes`) via `Res(1)` deduplication.
   - `Res(k)` compiles into `R(CP)` uniformly across all `k` (`resK_to_rcp`,
     `rcp_p_simulates_resK`, `unaryRCP_p_simulates_resK`, `rcpLine_p_simulates_resK`) by
     representing each `Res(k)` conjunction term as a single `0–1` linear inequality.

4. **Tree-like `R(CP)` (`Tree-R(CP) ≡_p SP` and `Tree-R(CP) ≤_p R(CP)`):**
   - Re-exports the bidirectional polynomial equivalence `SP ≡_p Tree-R(CP)` (Beame–Fleming–
     Impagliazzo–Kolokolova–Pankratov–Pitassi–Robere, ITCS 2018; Fleming–Pankratov–Pitassi–
     Robere, J. ACM 2022, doi:10.1145/3486680).
   - Defines `bitTreeRCPSystem` and `unaryTreeRCPSystem`, and constructs postorder DAG flattening
     `treeRCP_to_rcp`, proving `Tree-R(CP) ≤_p R(CP)` in line, binary, and unary size.
-/

namespace PNP.DisjunctiveCuttingPlanes

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ResKCoreAndHierarchy
open PNP.StabbingPlanes
open PNP.ThresholdAndNaturalProofsFrontier hiding Word

/-! ## Section 1: DAG Disjunctive Cutting Planes (`R(CP)`, `R_k(CP)`), Size Metrics & Soundness -/

/-- Decidable containment of clause `c` in `cnf`. -/
def cnfMemBool {n : Nat} (c : Clause n) (cnf : CNF n) : Bool :=
  cnf.any (fun c' => decide (c' = c))

/-- `cnfMemBool c cnf = true` iff `c ∈ cnf`. -/
theorem cnfMemBool_iff {n : Nat} (c : Clause n) (cnf : CNF n) :
    cnfMemBool c cnf = true ↔ c ∈ cnf := by
  dsimp only [cnfMemBool]
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, hmem, heq⟩ => heq ▸ hmem, fun hc => ⟨c, hc, rfl⟩⟩

/-- Every element of `xs` belongs to `ys` (decidable, `CPLineq`-level). -/
def cpClauseSubset {n : Nat} (xs ys : CPClause n) : Bool :=
  xs.all (fun l => cpClauseMem l ys)

/-- `cpClauseSubset xs ys = true` iff `∀ l ∈ xs, l ∈ ys`. -/
theorem cpClauseSubset_iff {n : Nat} (xs ys : CPClause n) :
    cpClauseSubset xs ys = true ↔ ∀ l ∈ xs, l ∈ ys := by
  dsimp only [cpClauseSubset]
  simp only [List.all_eq_true, cpClauseMem_iff]

/-- Every element of `xs` either equals `q` or belongs to `target`. -/
def cpClauseSplitCheck {n : Nat} (xs : CPClause n) (q : CPLineq n) (target : CPClause n) : Bool :=
  xs.all (fun l => cplineqBeq l q || cpClauseMem l target)

/-- `cpClauseSplitCheck xs q target = true` iff `∀ l ∈ xs, l = q ∨ l ∈ target`. -/
theorem cpClauseSplitCheck_iff {n : Nat} (xs : CPClause n) (q : CPLineq n) (target : CPClause n) :
    cpClauseSplitCheck xs q target = true ↔ ∀ l ∈ xs, l = q ∨ l ∈ target := by
  dsimp only [cpClauseSplitCheck]
  simp only [List.all_eq_true, Bool.or_eq_true, cplineqBeq_iff, cpClauseMem_iff]

/-- Decidable check that every coordinate coefficient of `l` is divisible by `d`. -/
def cplineqDivisible {n : Nat} (d : Nat) (l : CPLineq n) : Bool :=
  (List.finRange n).all (fun v => decide (l.coeffs v % (d : Int) = 0))

/-- `cplineqDivisible d l = true` iff `∀ v : Fin n, l.coeffs v % (d : Int) = 0`. -/
theorem cplineqDivisible_iff {n : Nat} (d : Nat) (l : CPLineq n) :
    cplineqDivisible d l = true ↔ ∀ v : Fin n, l.coeffs v % (d : Int) = 0 := by
  dsimp only [cplineqDivisible]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

/-- A single inference step in a DAG Disjunctive Cutting Planes (`R(CP)`) derivation over
`CPClause n` (`List (CPLineq n)`). Each step produces an explicit `CPClause n` line (`step.clause`),
allowing arbitrary DAG reuse, weakening, contraction, and disjunctive cut elimination. -/
inductive RCPStep (n : Nat) where
  | axClause (c : Clause n)
  | axNonneg (v : Fin n)
  | axUpper (v : Fin n)
  | axSplit (q : CPLineq n)
  | weaken (idx : Nat) (target : CPClause n)
  | elimContra (idx : Nat) (l : CPLineq n) (target : CPClause n)
  | add (i₁ i₂ : Nat) (l₁ l₂ : CPLineq n) (target : CPClause n)
  | scale (k idx : Nat) (l : CPLineq n) (target : CPClause n)
  | div (d idx : Nat) (l : CPLineq n) (target : CPClause n)
  | cut (i₁ i₂ : Nat) (q : CPLineq n) (target : CPClause n)

/-- The `CPClause n` line derived by an `RCPStep n`. -/
def RCPStep.clause {n : Nat} : RCPStep n → CPClause n
  | .axClause c => [clauseToCPLineq c]
  | .axNonneg v => [spBoxNonneg v]
  | .axUpper v => [spBoxUpper v]
  | .axSplit q => [q, negSlab q]
  | .weaken _ target => target
  | .elimContra _ _ target => target
  | .add _ _ l₁ l₂ target => l₁.add l₂ :: target
  | .scale k _ l target => l.scale k :: target
  | .div d _ l target => l.div d :: target
  | .cut _ _ _ target => target

/-- Computable local validity check for an `RCPStep n` against `cnf` and previously derived
clauses `prev`. -/
def RCPStep.isValid {n : Nat} (cnf : CNF n) (prev : List (CPClause n)) : RCPStep n → Bool
  | .axClause c => cnfMemBool c cnf
  | .axNonneg _ => true
  | .axUpper _ => true
  | .axSplit _ => true
  | .weaken idx target =>
      match prev[idx]? with
      | none => false
      | some G => cpClauseSubset G target
  | .elimContra idx l target =>
      match prev[idx]? with
      | none => false
      | some G => l.isContradiction && cpClauseSplitCheck G l target
  | .add i₁ i₂ l₁ l₂ target =>
      match prev[i₁]?, prev[i₂]? with
      | some G₁, some G₂ => cpClauseSplitCheck G₁ l₁ target && cpClauseSplitCheck G₂ l₂ target
      | _, _ => false
  | .scale _ idx l target =>
      match prev[idx]? with
      | none => false
      | some G => cpClauseSplitCheck G l target
  | .div d idx l target =>
      match prev[idx]? with
      | none => false
      | some G => decide (0 < d) && cplineqDivisible d l && cpClauseSplitCheck G l target
  | .cut i₁ i₂ q target =>
      match prev[i₁]?, prev[i₂]? with
      | some G₁, some G₂ =>
          cpClauseSplitCheck G₁ q target && cpClauseSplitCheck G₂ (negSlab q) target
      | _, _ => false

/-- Sequential validity checker over a list of `RCPStep n` starting from derived context `prev`. -/
def rcpStepsValid {n : Nat} (cnf : CNF n) : List (CPClause n) → List (RCPStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid cnf prev && rcpStepsValid cnf (prev ++ [s.clause]) ss

/-- `rcpStepsValid` over `s₁ ++ s₂` splits cleanly across the concatenation boundary. -/
theorem rcpStepsValid_append {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (CPClause n)) (s₁ s₂ : List (RCPStep n)),
      rcpStepsValid cnf prev (s₁ ++ s₂) =
        (rcpStepsValid cnf prev s₁ && rcpStepsValid cnf (prev ++ s₁.map RCPStep.clause) s₂)
  | prev, [], s₂ => by
      simp only [List.nil_append, rcpStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | prev, s :: ss, s₂ => by
      simp only [List.cons_append, rcpStepsValid, Bool.and_assoc, List.map_cons]
      rw [rcpStepsValid_append cnf (prev ++ [s.clause]) ss s₂, List.append_assoc, List.singleton_append]

/-- A DAG Disjunctive Cutting Planes (`R(CP)`) refutation of `cnf`: a nonempty valid sequence of
`RCPStep n` deriving the empty disjunction `[]`. -/
structure RCPProof {n : Nat} (cnf : CNF n) where
  steps : List (RCPStep n)
  valid : rcpStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Width (maximum number of linear inequalities in any derived line) of an `RCPProof`. -/
def RCPProof.width {n : Nat} {cnf : CNF n} (π : RCPProof cnf) : Nat :=
  (π.steps.map (fun s => s.clause.length)).foldl max 0

/-- Transparent unary weight of `l : CPLineq n`: sum of absolute variable coefficients plus
`|l.rhs| + 1`. -/
def cplineqUnaryWeight {n : Nat} (l : CPLineq n) : Nat :=
  (List.finRange n).foldl (fun acc v => acc + (l.coeffs v).natAbs) (l.rhs.natAbs + 1)

private theorem foldl_nat_add_le_base {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => acc + f x) init
  | [], _ => Nat.le_refl _
  | x :: xs, init => Nat.le_trans (Nat.le_add_right _ _) (foldl_nat_add_le_base f xs (init + f x))

/-- Every `CPLineq` has unary weight at least `1`. -/
theorem cplineqUnaryWeight_pos {n : Nat} (l : CPLineq n) : 1 ≤ cplineqUnaryWeight l := by
  dsimp only [cplineqUnaryWeight]
  exact Nat.le_trans (by omega) (foldl_nat_add_le_base _ (List.finRange n) (l.rhs.natAbs + 1))

/-- Unary weight of `q.add (negSlab q)` (`0 ≥ 1`) equals `2`. -/
theorem cplineqUnaryWeight_add_negSlab {n : Nat} (q : CPLineq n) :
    cplineqUnaryWeight (q.add (negSlab q)) = 2 := by
  dsimp only [cplineqUnaryWeight, CPLineq.add, negSlab]
  have hr : (q.rhs + (1 - q.rhs)).natAbs + 1 = 2 := by
    have heq : q.rhs + (1 - q.rhs) = 1 := by omega
    rw [heq]; rfl
  rw [hr]
  suffices ∀ (vs : List (Fin n)) (init : Nat),
      vs.foldl (fun acc v => acc + (q.coeffs v + -q.coeffs v).natAbs) init = init from
    this (List.finRange n) 2
  intro vs
  induction vs with
  | nil => intro init; rfl
  | cons v vs ih =>
      intro init
      dsimp only [List.foldl_cons]
      have hz : (q.coeffs v + -q.coeffs v).natAbs = 0 := by
        have heq : q.coeffs v + -q.coeffs v = 0 := by omega
        rw [heq]; rfl
      rw [hz, Nat.add_zero]
      exact ih init

/-- Unary weight of all inequalities appearing explicitly in a single `RCPStep` (both its derived
line and any active premise/cut inequalities, plus `1` per step so every step costs `≥ 1`). -/
def RCPStep.unarySize {n : Nat} : RCPStep n → Nat
  | .axClause c => 1 + cplineqUnaryWeight (clauseToCPLineq c)
  | .axNonneg v => 1 + cplineqUnaryWeight (spBoxNonneg v)
  | .axUpper v => 1 + cplineqUnaryWeight (spBoxUpper v)
  | .axSplit q => 1 + cplineqUnaryWeight q + cplineqUnaryWeight (negSlab q)
  | .weaken _ target => 1 + target.foldl (fun acc l => acc + cplineqUnaryWeight l) 0
  | .elimContra _ l target =>
      1 + cplineqUnaryWeight l + target.foldl (fun acc m => acc + cplineqUnaryWeight m) 0
  | .add _ _ l₁ l₂ target =>
      1 + cplineqUnaryWeight l₁ + cplineqUnaryWeight l₂ + cplineqUnaryWeight (l₁.add l₂) +
        target.foldl (fun acc m => acc + cplineqUnaryWeight m) 0
  | .scale k _ l target =>
      1 + k + cplineqUnaryWeight l + cplineqUnaryWeight (l.scale k) +
        target.foldl (fun acc m => acc + cplineqUnaryWeight m) 0
  | .div d _ l target =>
      1 + d + cplineqUnaryWeight l + cplineqUnaryWeight (l.div d) +
        target.foldl (fun acc m => acc + cplineqUnaryWeight m) 0
  | .cut _ _ q target =>
      1 + cplineqUnaryWeight q + cplineqUnaryWeight (negSlab q) +
        target.foldl (fun acc m => acc + cplineqUnaryWeight m) 0

/-- Binary bit-length size of a single `RCPStep` (coefficients and right-hand sides encoded in
binary via `lineqBitSize`, plus `1` per step). -/
def RCPStep.bitSize {n : Nat} : RCPStep n → Nat
  | .axClause c => 1 + lineqBitSize (clauseToCPLineq c)
  | .axNonneg v => 1 + lineqBitSize (spBoxNonneg v)
  | .axUpper v => 1 + lineqBitSize (spBoxUpper v)
  | .axSplit q => 1 + lineqBitSize q + lineqBitSize (negSlab q)
  | .weaken _ target => 1 + target.foldl (fun acc l => acc + lineqBitSize l) 0
  | .elimContra _ l target =>
      1 + lineqBitSize l + target.foldl (fun acc m => acc + lineqBitSize m) 0
  | .add _ _ l₁ l₂ target =>
      1 + lineqBitSize l₁ + lineqBitSize l₂ + lineqBitSize (l₁.add l₂) +
        target.foldl (fun acc m => acc + lineqBitSize m) 0
  | .scale k _ l target =>
      1 + Nat.log2 (k + 1) + 1 + lineqBitSize l + lineqBitSize (l.scale k) +
        target.foldl (fun acc m => acc + lineqBitSize m) 0
  | .div d _ l target =>
      1 + Nat.log2 (d + 1) + 1 + lineqBitSize l + lineqBitSize (l.div d) +
        target.foldl (fun acc m => acc + lineqBitSize m) 0
  | .cut _ _ q target =>
      1 + lineqBitSize q + lineqBitSize (negSlab q) +
        target.foldl (fun acc m => acc + lineqBitSize m) 0

/-- Every `RCPStep` has unary size at least `1`. -/
theorem RCPStep.unarySize_pos {n : Nat} (s : RCPStep n) : 1 ≤ s.unarySize := by
  cases s <;> dsimp only [RCPStep.unarySize] <;> omega

/-- Every `RCPStep` has binary bit size at least `1`. -/
theorem RCPStep.bitSize_pos {n : Nat} (s : RCPStep n) : 1 ≤ s.bitSize := by
  cases s <;> dsimp only [RCPStep.bitSize] <;> omega

/-- Total unary size of an `RCPProof`. -/
def RCPProof.unarySize {n : Nat} {cnf : CNF n} (π : RCPProof cnf) : Nat :=
  π.steps.foldl (fun acc s => acc + s.unarySize) 0

/-- Total binary bit size of an `RCPProof`. -/
def RCPProof.bitSize {n : Nat} {cnf : CNF n} (π : RCPProof cnf) : Nat :=
  π.steps.foldl (fun acc s => acc + s.bitSize) 0

/-- Number of lines (steps) in an `RCPProof`. -/
def RCPProof.numLines {n : Nat} {cnf : CNF n} (π : RCPProof cnf) : Nat :=
  π.steps.length

private theorem foldl_add_const_eq {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => by simp only [List.foldl_nil, Nat.add_zero]
  | x :: xs, init => by
      dsimp only [List.foldl_cons]
      rw [foldl_add_const_eq f xs (init + f x), foldl_add_const_eq f xs (0 + f x), Nat.zero_add,
        Nat.add_assoc]

/-- Number of steps is bounded by `π.unarySize`. -/
theorem RCPProof.length_le_unarySize {n : Nat} {cnf : CNF n} (π : RCPProof cnf) :
    π.steps.length ≤ π.unarySize := by
  dsimp only [RCPProof.unarySize]
  suffices h : ∀ (xs : List (RCPStep n)) (init : Nat),
      init + xs.length ≤ xs.foldl (fun acc s => acc + s.unarySize) init by
    have h0 := h π.steps 0
    rwa [Nat.zero_add] at h0
  intro xs
  induction xs with
  | nil => intro init; simp only [List.length_nil, List.foldl_nil, Nat.add_zero, Nat.le_refl]
  | cons x xs ih =>
      intro init
      dsimp only [List.length_cons, List.foldl_cons]
      have hpos := x.unarySize_pos
      exact Nat.le_trans (by omega) (ih (init + x.unarySize))

/-- Number of steps is bounded by `π.bitSize`. -/
theorem RCPProof.length_le_bitSize {n : Nat} {cnf : CNF n} (π : RCPProof cnf) :
    π.steps.length ≤ π.bitSize := by
  dsimp only [RCPProof.bitSize]
  suffices h : ∀ (xs : List (RCPStep n)) (init : Nat),
      init + xs.length ≤ xs.foldl (fun acc s => acc + s.bitSize) init by
    have h0 := h π.steps 0
    rwa [Nat.zero_add] at h0
  intro xs
  induction xs with
  | nil => intro init; simp only [List.length_nil, List.foldl_nil, Nat.add_zero, Nat.le_refl]
  | cons x xs ih =>
      intro init
      dsimp only [List.length_cons, List.foldl_cons]
      have hpos := x.bitSize_pos
      exact Nat.le_trans (by omega) (ih (init + x.bitSize))

/-- Bounded-width Disjunctive Cutting Planes (`R_k(CP)`) refutation of `cnf`, where every derived
line contains at most `k` inequalities. -/
structure BoundedWidthRCPProof (k : Nat) {n : Nat} (cnf : CNF n) extends RCPProof cnf where
  width_le : ∀ s ∈ steps, s.clause.length ≤ k

/-- An `R(CP)` proof has unary size bounded by `W` and binary size bounded as well. -/
theorem BoundedWidthRCPProof.unarySize_def {k n : Nat} {cnf : CNF n}
    (π : BoundedWidthRCPProof k cnf) :
    π.toRCPProof.unarySize = π.steps.foldl (fun acc s => acc + s.unarySize) 0 := rfl

/-! ### Constructive Soundness of `R(CP)` (`[propext, Quot.sound]`) -/

/-- Local single-step soundness of `RCPStep.isValid` with respect to any model `a` of `cnf`. -/
theorem RCPStep.sound_eval {n : Nat} {cnf : CNF n} {prev : List (CPClause n)} {s : RCPStep n}
    (a : Assignment n) (ha : CNF.eval cnf a = true)
    (hprev : ∀ G ∈ prev, CPClause.eval G a = true) (hv : s.isValid cnf prev = true) :
    CPClause.eval s.clause a = true := by
  cases s with
  | axClause c =>
      have hc : c ∈ cnf := (cnfMemBool_iff c cnf).mp hv
      have hce := (CNF.eval_eq_true_iff cnf a).mp ha c hc
      rw [RCPStep.clause, CPClause.eval_eq_true_iff]
      exact ⟨clauseToCPLineq c, List.mem_cons_self, clauseToCPLineq_sound c a hce⟩
  | axNonneg v =>
      rw [RCPStep.clause, CPClause.eval_eq_true_iff]
      exact ⟨spBoxNonneg v, List.mem_cons_self, spBoxNonneg_eval v a⟩
  | axUpper v =>
      rw [RCPStep.clause, CPClause.eval_eq_true_iff]
      exact ⟨spBoxUpper v, List.mem_cons_self, spBoxUpper_eval v a⟩
  | axSplit q =>
      rw [RCPStep.clause, CPClause.eval_eq_true_iff]
      rcases eval_or_negSlab q a with hq | hnq
      · exact ⟨q, List.mem_cons_self, hq⟩
      · exact ⟨negSlab q, List.mem_cons_of_mem _ List.mem_cons_self, hnq⟩
  | weaken idx target =>
      dsimp only [RCPStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          have hG := hprev G (List.mem_of_getElem? hget)
          obtain ⟨m, hmG, hma⟩ := (CPClause.eval_eq_true_iff G a).mp hG
          exact (CPClause.eval_eq_true_iff target a).mpr
            ⟨m, (cpClauseSubset_iff G target).mp hv m hmG, hma⟩
  | elimContra idx l target =>
      dsimp only [RCPStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          simp only [Bool.and_eq_true] at hv
          have hG := hprev G (List.mem_of_getElem? hget)
          obtain ⟨m, hmG, hma⟩ := (CPClause.eval_eq_true_iff G a).mp hG
          rcases (cpClauseSplitCheck_iff G l target).mp hv.2 m hmG with heq | hmt
          · exfalso
            rw [heq] at hma
            have hf := CPLineq.isContradiction_unsat hv.1 a
            rw [hma] at hf; cases hf
          · exact (CPClause.eval_eq_true_iff target a).mpr ⟨m, hmt, hma⟩
  | add i₁ i₂ l₁ l₂ target =>
      dsimp only [RCPStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true] at hv
              have hG1 := hprev G₁ (List.mem_of_getElem? h1)
              have hG2 := hprev G₂ (List.mem_of_getElem? h2)
              obtain ⟨m₁, hm₁, ha₁⟩ := (CPClause.eval_eq_true_iff G₁ a).mp hG1
              obtain ⟨m₂, hm₂, ha₂⟩ := (CPClause.eval_eq_true_iff G₂ a).mp hG2
              rw [RCPStep.clause, CPClause.eval_eq_true_iff]
              rcases (cpClauseSplitCheck_iff G₁ l₁ target).mp hv.1 m₁ hm₁ with rfl | ht₁
              · rcases (cpClauseSplitCheck_iff G₂ l₂ target).mp hv.2 m₂ hm₂ with rfl | ht₂
                · exact ⟨m₁.add m₂, List.mem_cons_self, CPLineq.add_sound ha₁ ha₂⟩
                · exact ⟨m₂, List.mem_cons_of_mem _ ht₂, ha₂⟩
              · exact ⟨m₁, List.mem_cons_of_mem _ ht₁, ha₁⟩
  | scale k idx l target =>
      dsimp only [RCPStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          have hG := hprev G (List.mem_of_getElem? hget)
          obtain ⟨m, hmG, hma⟩ := (CPClause.eval_eq_true_iff G a).mp hG
          rw [RCPStep.clause, CPClause.eval_eq_true_iff]
          rcases (cpClauseSplitCheck_iff G l target).mp hv m hmG with rfl | hmt
          · exact ⟨m.scale k, List.mem_cons_self, CPLineq.scale_sound k hma⟩
          · exact ⟨m, List.mem_cons_of_mem _ hmt, hma⟩
  | div d idx l target =>
      dsimp only [RCPStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          have hG := hprev G (List.mem_of_getElem? hget)
          obtain ⟨m, hmG, hma⟩ := (CPClause.eval_eq_true_iff G a).mp hG
          rw [RCPStep.clause, CPClause.eval_eq_true_iff]
          rcases (cpClauseSplitCheck_iff G l target).mp hv.2 m hmG with heq | hmt
          · rw [heq] at hma
            exact ⟨l.div d, List.mem_cons_self,
              CPLineq.div_sound hv.1.1 (fun v _ => (cplineqDivisible_iff d l).mp hv.1.2 v) hma⟩
          · exact ⟨m, List.mem_cons_of_mem _ hmt, hma⟩
  | cut i₁ i₂ q target =>
      dsimp only [RCPStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true] at hv
              have hG1 := hprev G₁ (List.mem_of_getElem? h1)
              have hG2 := hprev G₂ (List.mem_of_getElem? h2)
              obtain ⟨m₁, hm₁, ha₁⟩ := (CPClause.eval_eq_true_iff G₁ a).mp hG1
              obtain ⟨m₂, hm₂, ha₂⟩ := (CPClause.eval_eq_true_iff G₂ a).mp hG2
              rw [RCPStep.clause, CPClause.eval_eq_true_iff]
              rcases (cpClauseSplitCheck_iff G₁ q target).mp hv.1 m₁ hm₁ with heq₁ | ht₁
              · rcases (cpClauseSplitCheck_iff G₂ (negSlab q) target).mp hv.2 m₂ hm₂ with heq₂ | ht₂
                · exfalso
                  rw [heq₁] at ha₁
                  rw [heq₂] at ha₂
                  have he1 := (CPLineq.eval_eq_true_iff q a).mp ha₁
                  have he2 := (CPLineq.eval_eq_true_iff (negSlab q) a).mp ha₂
                  rw [lhs_negSlab] at he2
                  dsimp only [negSlab] at he2
                  omega
                · exact ⟨m₂, ht₂, ha₂⟩
              · exact ⟨m₁, ht₁, ha₁⟩

/-- Inductive soundness of `rcpStepsValid`: every derived line evaluates to `true` under any model
of `cnf`. -/
theorem rcpStepsValid_sound_eval {n : Nat} {cnf : CNF n} {steps : List (RCPStep n)}
    (a : Assignment n) (ha : CNF.eval cnf a = true) :
    ∀ {prev : List (CPClause n)},
      (∀ G ∈ prev, CPClause.eval G a = true) →
      rcpStepsValid cnf prev steps = true →
      ∀ s ∈ steps, CPClause.eval s.clause a = true := by
  induction steps with
  | nil => intro _ _ _ _ hs; cases hs
  | cons s ss ih =>
      intro prev hprev hv s' hs'
      simp only [rcpStepsValid, Bool.and_eq_true] at hv
      have hs := RCPStep.sound_eval a ha hprev hv.1
      rcases List.mem_cons.mp hs' with rfl | hmem
      · exact hs
      · refine ih (prev := prev ++ [s.clause]) (fun G hG => ?_) hv.2 s' hmem
        rcases List.mem_append.mp hG with h | h
        · exact hprev G h
        · obtain rfl := List.mem_singleton.mp h
          exact hs

/-- **Constructive Soundness of `R(CP)` (`[propext, Quot.sound]`):**
Any valid `RCPProof cnf` implies `CNF.Unsatisfiable cnf`. -/
theorem rcp_sound {n : Nat} {cnf : CNF n} (π : RCPProof cnf) :
    CNF.Unsatisfiable cnf := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso
      have hlast := rcpStepsValid_sound_eval a ha (fun _ h => by cases h) π.valid
        (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
      rw [π.last_nil] at hlast
      cases hlast

/-- Wiring `R(CP)` soundness to `OptimalProofSystems.unSatWord`. -/
theorem rcp_sound_unSatWord {n : Nat} {cnf : CNF n} (π : RCPProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (rcp_sound π)

/-- `CNFProofSystem` packaging for DAG Disjunctive Cutting Planes `R(CP)` with binary bit size. -/
def rcpSystem : CNFProofSystem where
  Proof := fun cnf => RCPProof cnf
  size := fun π => π.bitSize
  sound := fun π => rcp_sound π

/-- `CNFProofSystem` packaging for Unary `R(CP)` (`Unary-R(CP)`), charging unary coefficient weight. -/
def unaryRCPSystem : CNFProofSystem where
  Proof := fun cnf => RCPProof cnf
  size := fun π => π.unarySize
  sound := fun π => rcp_sound π

/-- `CNFProofSystem` packaging for bounded-width `R_k(CP)` with binary bit size. -/
def boundedWidthRCPSystem (k : Nat) : CNFProofSystem where
  Proof := fun cnf => BoundedWidthRCPProof k cnf
  size := fun π => π.toRCPProof.bitSize
  sound := fun π => rcp_sound π.toRCPProof

/-- `CNFProofSystem` packaging for unary bounded-width `Unary-R_k(CP)`. -/
def unaryBoundedWidthRCPSystem (k : Nat) : CNFProofSystem where
  Proof := fun cnf => BoundedWidthRCPProof k cnf
  size := fun π => π.toRCPProof.unarySize
  sound := fun π => rcp_sound π.toRCPProof

/-! ### Constructive `RCPBuilder` Abstraction for Polynomial Simulations -/

/-- Incremental builder maintaining an always-valid `R(CP)` step prefix over `cnf`. -/
structure RCPBuilder {n : Nat} (cnf : CNF n) where
  steps : List (RCPStep n)
  valid : rcpStepsValid cnf [] steps = true

/-- Empty `RCPBuilder`. -/
def RCPBuilder.empty {n : Nat} (cnf : CNF n) : RCPBuilder cnf where
  steps := []
  valid := rfl

/-- Sequence of derived `CPClause` lines in an `RCPBuilder`. -/
def RCPBuilder.derived {n : Nat} {cnf : CNF n} (b : RCPBuilder cnf) : List (CPClause n) :=
  b.steps.map RCPStep.clause

/-- Push a single locally valid step onto `b`, returning `(b', idx)` with proof of derivation. -/
def RCPBuilder.push {n : Nat} {cnf : CNF n} (b : RCPBuilder cnf) (s : RCPStep n)
    (hv : s.isValid cnf b.derived = true) :
    { p : RCPBuilder cnf × Nat //
      p.1.steps = b.steps ++ [s] ∧
      p.2 = b.steps.length ∧
      p.1.derived[p.2]? = some s.clause } := by
  let b' : RCPBuilder cnf :=
    { steps := b.steps ++ [s]
      valid := by
        rw [rcpStepsValid_append, b.valid, Bool.true_and, List.nil_append]
        dsimp only [rcpStepsValid, RCPBuilder.derived] at hv ⊢
        rw [hv]; rfl }
  refine ⟨(b', b.steps.length), rfl, rfl, ?_⟩
  dsimp only [RCPBuilder.derived, b']
  rw [List.map_append, List.map_singleton,
    List.getElem?_append_right (by rw [List.length_map]),
    List.length_map, Nat.sub_self, List.getElem?_cons_zero]

/-- Appending steps preserves every previously derived `CPClause` at its original index. -/
theorem RCPBuilder.get_mono {n : Nat} {cnf : CNF n} {b₁ b₂ : RCPBuilder cnf}
    {ext : List (RCPStep n)} (hext : b₂.steps = b₁.steps ++ ext)
    {i : Nat} {G : CPClause n} (h : b₁.derived[i]? = some G) :
    b₂.derived[i]? = some G := by
  dsimp only [RCPBuilder.derived] at h ⊢
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [hext, List.map_append, List.getElem?_append_left hi, h]

/-- Finalize an `RCPBuilder` whose last step derives `[]` into an `RCPProof cnf`. -/
def RCPBuilder.toProof {n : Nat} {cnf : CNF n} (b : RCPBuilder cnf)
    (hne : b.steps ≠ []) (hlast : (b.steps.getLast hne).clause = []) : RCPProof cnf where
  steps := b.steps
  valid := b.valid
  nonempty := hne
  last_nil := hlast

/-! ## Section 2: Width Monotonicity (`R_k(CP) ≤_p R_{k+1}(CP) ≤_p R(CP)`) & Base Equivalence `CP ≡_p R_1(CP)` -/

/-- `CNFProofSystem` packaging for line-count `R(CP)` (`size := numLines`). -/
def rcpLineSystem : CNFProofSystem where
  Proof := fun cnf => RCPProof cnf
  size := fun π => π.numLines
  sound := fun π => rcp_sound π

/-- `CNFProofSystem` packaging for line-count bounded-width `R_k(CP)` (`size := numLines`). -/
def lineBoundedWidthRCPSystem (k : Nat) : CNFProofSystem where
  Proof := fun cnf => BoundedWidthRCPProof k cnf
  size := fun π => π.toRCPProof.numLines
  sound := fun π => rcp_sound π.toRCPProof

/-! ### Part 2A: Width Monotonicity & Inclusion in Unrestricted `R(CP)` -/

/-- Monotone widening of a `BoundedWidthRCPProof` from width `k₁` to `k₂ ≥ k₁`. -/
def BoundedWidthRCPProof.toBoundedWidth {k₁ k₂ n : Nat} {cnf : CNF n} (hle : k₁ ≤ k₂)
    (π : BoundedWidthRCPProof k₁ cnf) : BoundedWidthRCPProof k₂ cnf where
  toRCPProof := π.toRCPProof
  width_le := fun s hs => Nat.le_trans (π.width_le s hs) hle

/-- Binary width monotonicity: `R_{k₁}(CP) ≤_p R_{k₂}(CP)` whenever `k₁ ≤ k₂`. -/
theorem boundedWidthRCP_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    PSimulates (boundedWidthRCPSystem k₂) (boundedWidthRCPSystem k₁) :=
  ⟨1, 1, fun π => ⟨π.toBoundedWidth hle, by
    dsimp only [boundedWidthRCPSystem, BoundedWidthRCPProof.toBoundedWidth]
    rw [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- Unary width monotonicity: `Unary-R_{k₁}(CP) ≤_p Unary-R_{k₂}(CP)` whenever `k₁ ≤ k₂`. -/
theorem unaryBoundedWidthRCP_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    PSimulates (unaryBoundedWidthRCPSystem k₂) (unaryBoundedWidthRCPSystem k₁) :=
  ⟨1, 1, fun π => ⟨π.toBoundedWidth hle, by
    dsimp only [unaryBoundedWidthRCPSystem, BoundedWidthRCPProof.toBoundedWidth]
    rw [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- Line-count width monotonicity: `(R_{k₁}(CP))_lines ≤_p (R_{k₂}(CP))_lines` when `k₁ ≤ k₂`. -/
theorem lineBoundedWidthRCP_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    PSimulates (lineBoundedWidthRCPSystem k₂) (lineBoundedWidthRCPSystem k₁) :=
  ⟨1, 1, fun π => ⟨π.toBoundedWidth hle, by
    dsimp only [lineBoundedWidthRCPSystem, BoundedWidthRCPProof.toBoundedWidth]
    rw [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- Inclusion of bounded-width `R_k(CP)` into unrestricted DAG `R(CP)` (binary size). -/
theorem rcp_p_simulates_boundedWidthRCP (k : Nat) :
    PSimulates rcpSystem (boundedWidthRCPSystem k) :=
  ⟨1, 1, fun π => ⟨π.toRCPProof, by
    dsimp only [rcpSystem, boundedWidthRCPSystem]
    rw [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- Inclusion of `Unary-R_k(CP)` into unrestricted `Unary-R(CP)`. -/
theorem unaryRCP_p_simulates_unaryBoundedWidthRCP (k : Nat) :
    PSimulates unaryRCPSystem (unaryBoundedWidthRCPSystem k) :=
  ⟨1, 1, fun π => ⟨π.toRCPProof, by
    dsimp only [unaryRCPSystem, unaryBoundedWidthRCPSystem]
    rw [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- Inclusion of line-count `R_k(CP)` into line-count `R(CP)`. -/
theorem rcpLine_p_simulates_lineBoundedWidthRCP (k : Nat) :
    PSimulates rcpLineSystem (lineBoundedWidthRCPSystem k) :=
  ⟨1, 1, fun π => ⟨π.toRCPProof, by
    dsimp only [rcpLineSystem, lineBoundedWidthRCPSystem]
    rw [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-! ### Part 2B: Cutting Planes Bit-Size & Unary-Weight Packagings -/

/-- Binary bit-length cost of a single `CPStep n` against derived trace `prev`. -/
def cpStepBitSize {n : Nat} (prev : List (CPLineq n)) : CPStep n → Nat
  | .axiomNonneg v => 1 + lineqBitSize (spBoxNonneg v)
  | .axiomUpper v => 1 + lineqBitSize (spBoxUpper v)
  | .axiomClause c => 1 + lineqBitSize (clauseToCPLineq c)
  | .add i j =>
      1 + lineqBitSize (prev.getD i (.zero n)) + lineqBitSize (prev.getD j (.zero n)) +
        lineqBitSize ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
  | .scale k i =>
      1 + Nat.log2 (k + 1) + 1 + lineqBitSize (prev.getD i (.zero n)) +
        lineqBitSize ((prev.getD i (.zero n)).scale k)
  | .div d i =>
      1 + Nat.log2 (d + 1) + 1 + lineqBitSize (prev.getD i (.zero n)) +
        lineqBitSize ((prev.getD i (.zero n)).div d)

/-- Unary-weight cost of a single `CPStep n` against derived trace `prev`. -/
def cpStepUnarySize {n : Nat} (prev : List (CPLineq n)) : CPStep n → Nat
  | .axiomNonneg v => 1 + cplineqUnaryWeight (spBoxNonneg v)
  | .axiomUpper v => 1 + cplineqUnaryWeight (spBoxUpper v)
  | .axiomClause c => 1 + cplineqUnaryWeight (clauseToCPLineq c)
  | .add i j =>
      1 + cplineqUnaryWeight (prev.getD i (.zero n)) + cplineqUnaryWeight (prev.getD j (.zero n)) +
        cplineqUnaryWeight ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
  | .scale k i =>
      1 + k + cplineqUnaryWeight (prev.getD i (.zero n)) +
        cplineqUnaryWeight ((prev.getD i (.zero n)).scale k)
  | .div d i =>
      1 + d + cplineqUnaryWeight (prev.getD i (.zero n)) +
        cplineqUnaryWeight ((prev.getD i (.zero n)).div d)

/-- Accumulate `cpStepBitSize` over a sequence of `CPStep n` starting from context `prev`. -/
def cpStepsBitSizeAux {n : Nat} : List (CPLineq n) → List (CPStep n) → Nat
  | _, [] => 0
  | prev, s :: ss => cpStepBitSize prev s + cpStepsBitSizeAux (prev ++ [s.ineq prev]) ss

/-- Accumulate `cpStepUnarySize` over a sequence of `CPStep n` starting from context `prev`. -/
def cpStepsUnarySizeAux {n : Nat} : List (CPLineq n) → List (CPStep n) → Nat
  | _, [] => 0
  | prev, s :: ss => cpStepUnarySize prev s + cpStepsUnarySizeAux (prev ++ [s.ineq prev]) ss

/-- Total binary bit size of a `CPProof`. -/
def cpProofBitSize {n : Nat} {cnf : CNF n} (π : CPProof cnf) : Nat :=
  cpStepsBitSizeAux [] π.steps

/-- Total unary weight size of a `CPProof`. -/
def cpProofUnaryWeightSize {n : Nat} {cnf : CNF n} (π : CPProof cnf) : Nat :=
  cpStepsUnarySizeAux [] π.steps

/-- Binary bit-length Cutting Planes packaged as a `CNFProofSystem`. -/
def bitCuttingPlanesSystem : CNFProofSystem where
  Proof := CPProof
  size := fun π => cpProofBitSize π
  sound := fun π => cuttingPlanes_sound π

/-- Full unary-weight Cutting Planes packaged as a `CNFProofSystem`. -/
def unaryCPWeightSystem : CNFProofSystem where
  Proof := CPProof
  size := fun π => cpProofUnaryWeightSize π
  sound := fun π => cuttingPlanes_sound π

private theorem cpStep_ineq_axiomNonneg {n : Nat} (v : Fin n) (prev : List (CPLineq n)) :
    (CPStep.axiomNonneg v).ineq prev = spBoxNonneg v := by
  apply cplineq_ext
  · intro w; rfl
  · rfl

private theorem cpStep_ineq_axiomUpper {n : Nat} (v : Fin n) (prev : List (CPLineq n)) :
    (CPStep.axiomUpper v).ineq prev = spBoxUpper v := by
  apply cplineq_ext
  · intro w; rfl
  · rfl

private theorem cpStepBitSize_pos {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    1 ≤ cpStepBitSize prev s := by
  cases s <;> dsimp only [cpStepBitSize] <;> omega

private theorem cpStepUnarySize_pos {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    1 ≤ cpStepUnarySize prev s := by
  cases s <;> dsimp only [cpStepUnarySize] <;> omega

private theorem cpStepsBitSizeAux_append {n : Nat} (prev : List (CPLineq n))
    (s₁ s₂ : List (CPStep n)) :
    cpStepsBitSizeAux prev (s₁ ++ s₂) =
      cpStepsBitSizeAux prev s₁ + cpStepsBitSizeAux (cpRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, cpStepsBitSizeAux, cpRun, Nat.zero_add]
  | cons s ss ih =>
      simp only [List.cons_append, cpStepsBitSizeAux, cpRun, ih, Nat.add_assoc]

private theorem cpStepsUnarySizeAux_append {n : Nat} (prev : List (CPLineq n))
    (s₁ s₂ : List (CPStep n)) :
    cpStepsUnarySizeAux prev (s₁ ++ s₂) =
      cpStepsUnarySizeAux prev s₁ + cpStepsUnarySizeAux (cpRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, cpStepsUnarySizeAux, cpRun, Nat.zero_add]
  | cons s ss ih =>
      simp only [List.cons_append, cpStepsUnarySizeAux, cpRun, ih, Nat.add_assoc]

private theorem lineqBitSize_add_negSlab {n : Nat} (q : CPLineq n) :
    lineqBitSize (q.add (negSlab q)) = n + 1 := by
  dsimp only [lineqBitSize, CPLineq.add, negSlab]
  have hr : natBitLen (q.rhs + (1 - q.rhs)).natAbs = 1 := by
    have heq : q.rhs + (1 - q.rhs) = 1 := by omega
    rw [heq]; rfl
  rw [hr]
  suffices h : ∀ (vs : List (Fin n)) (init : Nat),
      vs.foldl (fun acc v => acc + natBitLen (q.coeffs v + -q.coeffs v).natAbs) init =
        init + vs.length by
    have h0 := h (List.finRange n) 1
    rw [List.length_finRange, Nat.add_comm] at h0
    exact h0
  intro vs
  induction vs with
  | nil => intro init; rfl
  | cons v vs ih =>
      intro init
      dsimp only [List.foldl_cons, List.length_cons]
      have hz : natBitLen (q.coeffs v + -q.coeffs v).natAbs = 1 := by
        have heq : q.coeffs v + -q.coeffs v = 0 := by omega
        rw [heq]; rfl
      rw [hz, ih]
      omega

private theorem foldl_nat_le_foldl {α : Type} (f g : α → Nat) (hfg : ∀ x, f x ≤ g x) :
    ∀ (xs : List α) (a b : Nat), a ≤ b →
      xs.foldl (fun acc x => acc + f x) a ≤ xs.foldl (fun acc x => acc + g x) b
  | [], _, _, hab => hab
  | x :: xs, a, b, hab => by
      dsimp only [List.foldl_cons]
      exact foldl_nat_le_foldl f g hfg xs (a + f x) (b + g x) (Nat.add_le_add hab (hfg x))

private theorem lineqBitSize_pos {n : Nat} (l : CPLineq n) : 1 ≤ lineqBitSize l := by
  dsimp only [lineqBitSize]
  suffices h : ∀ (vs : List (Fin n)) (init : Nat),
      init ≤ vs.foldl (fun acc v => acc + natBitLen (l.coeffs v).natAbs) init by
    have hnb : 1 ≤ natBitLen l.rhs.natAbs := by
      dsimp only [natBitLen]; split_ifs <;> omega
    exact Nat.le_trans hnb (h (List.finRange n) _)
  intro vs
  induction vs with
  | nil => intro init; exact Nat.le_refl _
  | cons v vs ih =>
      intro init
      dsimp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

/-! ### Part 2C: Forward Translation `CP ≤_p R_1(CP)` (`cp_to_r1cp`) -/

/-- Translate a single `CPStep n` against trace `prev` into a single width-`1` `RCPStep n`. -/
def cpStepToRCP {n : Nat} (prev : List (CPLineq n)) : CPStep n → RCPStep n
  | .axiomNonneg v => .axNonneg v
  | .axiomUpper v => .axUpper v
  | .axiomClause c => .axClause c
  | .add i j => .add i j (prev.getD i (.zero n)) (prev.getD j (.zero n)) []
  | .scale k i => .scale k i (prev.getD i (.zero n)) []
  | .div d i => .div d i (prev.getD i (.zero n)) []

/-- The clause derived by `cpStepToRCP prev s` is `[s.ineq prev]`. -/
theorem cpStepToRCP_clause {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    (cpStepToRCP prev s).clause = [s.ineq prev] := by
  cases s with
  | axiomNonneg v =>
      dsimp only [cpStepToRCP, RCPStep.clause]
      rw [cpStep_ineq_axiomNonneg v prev]
  | axiomUpper v =>
      dsimp only [cpStepToRCP, RCPStep.clause]
      rw [cpStep_ineq_axiomUpper v prev]
  | axiomClause c => rfl
  | add i j => rfl
  | scale k i => rfl
  | div d i => rfl

/-- Exact match between `(cpStepToRCP prev s).bitSize` and `cpStepBitSize prev s`. -/
theorem cpStepToRCP_bitSize {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    (cpStepToRCP prev s).bitSize = cpStepBitSize prev s := by
  cases s with
  | axiomNonneg _ | axiomUpper _ | axiomClause _ | add _ _ | scale _ _ | div _ _ =>
      dsimp only [cpStepToRCP, RCPStep.bitSize, cpStepBitSize, List.foldl_nil, Nat.add_zero]

/-- Exact match between `(cpStepToRCP prev s).unarySize` and `cpStepUnarySize prev s`. -/
theorem cpStepToRCP_unarySize {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    (cpStepToRCP prev s).unarySize = cpStepUnarySize prev s := by
  cases s with
  | axiomNonneg _ | axiomUpper _ | axiomClause _ | add _ _ | scale _ _ | div _ _ =>
      dsimp only [cpStepToRCP, RCPStep.unarySize, cpStepUnarySize, List.foldl_nil, Nat.add_zero]

/-- Translate a list of `CPStep n` against trace `prev` into `RCPStep n` steps. -/
def cpStepsToRCP {n : Nat} : List (CPLineq n) → List (CPStep n) → List (RCPStep n)
  | _, [] => []
  | prev, s :: ss => cpStepToRCP prev s :: cpStepsToRCP (prev ++ [s.ineq prev]) ss

/-- Length of `cpStepsToRCP prev ss` equals `ss.length`. -/
theorem cpStepsToRCP_length {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n)) :
    (cpStepsToRCP prev ss).length = ss.length := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [cpStepsToRCP, List.length_cons, ih]

/-- Derived lines of `cpStepsToRCP prev ss` equal `[l]` across `cpRun` extension. -/
theorem cpStepsToRCP_map_clause {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n)) :
    prev.map (fun l => [l]) ++ (cpStepsToRCP prev ss).map RCPStep.clause =
      (cpRun prev ss).map (fun l => [l]) := by
  induction ss generalizing prev with
  | nil => simp only [cpStepsToRCP, List.map_nil, List.append_nil, cpRun]
  | cons s ss ih =>
      simp only [cpStepsToRCP, List.map_cons, cpRun]
      rw [cpStepToRCP_clause prev s]
      have h := ih (prev ++ [s.ineq prev])
      rw [List.map_append, List.map_singleton] at h
      simpa only [List.append_assoc, List.singleton_append] using h

private theorem cpStep_isValid_to_rcp {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)}
    {s : CPStep n} (hv : s.isValid cnf prev = true) :
    (cpStepToRCP prev s).isValid cnf (prev.map (fun l => [l])) = true := by
  cases s with
  | axiomNonneg _ | axiomUpper _ => rfl
  | axiomClause c =>
      exact (cnfMemBool_iff c cnf).mpr (of_decide_eq_true hv)
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [cpStepToRCP, RCPStep.isValid]
      rw [List.getElem?_map, List.getElem?_eq_getElem hv.1,
        List.getElem?_map, List.getElem?_eq_getElem hv.2]
      simp only [Option.map_some, Bool.and_eq_true]
      have h1 : (prev.getD i (.zero n)) = prev[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv.1, Option.getD_some]
      have h2 : (prev.getD j (.zero n)) = prev[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv.2, Option.getD_some]
      rw [h1, h2]
      exact ⟨(cpClauseSplitCheck_iff [prev[i]] prev[i] []).mpr (fun _ hm =>
          Or.inl (List.mem_singleton.mp hm)),
        (cpClauseSplitCheck_iff [prev[j]] prev[j] []).mpr (fun _ hm =>
          Or.inl (List.mem_singleton.mp hm))⟩
  | scale k i =>
      have hi : i < prev.length := of_decide_eq_true hv
      dsimp only [cpStepToRCP, RCPStep.isValid]
      rw [List.getElem?_map, List.getElem?_eq_getElem hi]
      have h1 : (prev.getD i (.zero n)) = prev[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [Option.map_some, h1]
      exact (cpClauseSplitCheck_iff [prev[i]] prev[i] []).mpr (fun _ hm =>
        Or.inl (List.mem_singleton.mp hm))
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hv
      have hi := hv.1.1
      dsimp only [cpStepToRCP, RCPStep.isValid]
      rw [List.getElem?_map, List.getElem?_eq_getElem hi]
      have h1 : (prev.getD i (.zero n)) = prev[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [Option.map_some, h1]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hv.1.2, (cplineqDivisible_iff d prev[i]).mpr fun v => by
          have hmod := hv.2 v (List.mem_finRange v)
          rwa [h1] at hmod⟩,
        (cpClauseSplitCheck_iff [prev[i]] prev[i] []).mpr fun _ hm =>
          Or.inl (List.mem_singleton.mp hm)⟩

private theorem cpStepsToRCP_valid {n : Nat} {cnf : CNF n} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      cpStepsValid cnf prev ss = true →
      rcpStepsValid cnf (prev.map (fun l => [l])) (cpStepsToRCP prev ss) = true
  | _, [], _ => rfl
  | prev, s :: ss, hv => by
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      simp only [cpStepsToRCP, rcpStepsValid, Bool.and_eq_true]
      refine ⟨cpStep_isValid_to_rcp hv.1, ?_⟩
      rw [cpStepToRCP_clause prev s]
      have ih := cpStepsToRCP_valid (prev ++ [s.ineq prev]) ss hv.2
      rwa [List.map_append, List.map_singleton] at ih

private theorem cpStepsToRCP_width_le_one {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (s : RCPStep n),
      s ∈ cpStepsToRCP prev ss → s.clause.length ≤ 1
  | prev, x :: xs, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hrest
      · rw [cpStepToRCP_clause prev x]; exact Nat.le_refl 1
      · exact cpStepsToRCP_width_le_one (prev ++ [x.ineq prev]) xs s hrest

private theorem cpStepsToRCP_bitSize {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (init : Nat),
      (cpStepsToRCP prev ss).foldl (fun acc s => acc + s.bitSize) init =
        init + cpStepsBitSizeAux prev ss
  | _, [], init => by simp only [cpStepsToRCP, List.foldl_nil, cpStepsBitSizeAux, Nat.add_zero]
  | prev, s :: ss, init => by
      simp only [cpStepsToRCP, List.foldl_cons, cpStepsBitSizeAux]
      rw [cpStepToRCP_bitSize prev s, cpStepsToRCP_bitSize (prev ++ [s.ineq prev]) ss]
      omega

private theorem cpStepsToRCP_unarySize {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (init : Nat),
      (cpStepsToRCP prev ss).foldl (fun acc s => acc + s.unarySize) init =
        init + cpStepsUnarySizeAux prev ss
  | _, [], init => by simp only [cpStepsToRCP, List.foldl_nil, cpStepsUnarySizeAux, Nat.add_zero]
  | prev, s :: ss, init => by
      simp only [cpStepsToRCP, List.foldl_cons, cpStepsUnarySizeAux]
      rw [cpStepToRCP_unarySize prev s, cpStepsToRCP_unarySize (prev ++ [s.ineq prev]) ss]
      omega

private theorem cpRun_getD_mem_bitSize {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (i : Nat),
      prev.length ≤ i → i < prev.length + ss.length →
      lineqBitSize ((cpRun prev ss).getD i (.zero n)) ≤ cpStepsBitSizeAux prev ss
  | prev, [], i, hlo, hhi => by simp only [List.length_nil, Nat.add_zero] at hhi; omega
  | prev, s :: ss, i, hlo, hhi => by
      dsimp only [cpRun, cpStepsBitSizeAux]
      have hp := cpStepBitSize_pos prev s
      have hss_nn : 0 ≤ cpStepsBitSizeAux (prev ++ [s.ineq prev]) ss := Nat.zero_le _
      by_cases heq : i = prev.length
      · subst heq
        have hget : (cpRun (prev ++ [s.ineq prev]) ss).getD prev.length (.zero n) = s.ineq prev := by
          rw [cpRun_prefix_getD (prev ++ [s.ineq prev]) ss (by rw [List.length_append, List.length_singleton]; omega)]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hget]
        cases s with
        | axiomNonneg v =>
            rw [cpStep_ineq_axiomNonneg v prev]; dsimp only [cpStepBitSize]; omega
        | axiomUpper v =>
            rw [cpStep_ineq_axiomUpper v prev]; dsimp only [cpStepBitSize]; omega
        | axiomClause _ | add _ _ | scale _ _ | div _ _ =>
            dsimp only [cpStepBitSize, CPStep.ineq]; omega
      · have hi1 : (prev ++ [s.ineq prev]).length ≤ i := by
          rw [List.length_append, List.length_singleton]; omega
        have hi2 : i < (prev ++ [s.ineq prev]).length + ss.length := by
          rw [List.length_append, List.length_singleton]; rw [List.length_cons] at hhi; omega
        have ih := cpRun_getD_mem_bitSize (prev ++ [s.ineq prev]) ss i hi1 hi2
        omega

private theorem cpRun_getD_mem_unarySize {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (i : Nat),
      prev.length ≤ i → i < prev.length + ss.length →
      cplineqUnaryWeight ((cpRun prev ss).getD i (.zero n)) ≤ cpStepsUnarySizeAux prev ss
  | prev, [], i, hlo, hhi => by simp only [List.length_nil, Nat.add_zero] at hhi; omega
  | prev, s :: ss, i, hlo, hhi => by
      dsimp only [cpRun, cpStepsUnarySizeAux]
      by_cases heq : i = prev.length
      · subst heq
        have hget : (cpRun (prev ++ [s.ineq prev]) ss).getD prev.length (.zero n) = s.ineq prev := by
          rw [cpRun_prefix_getD (prev ++ [s.ineq prev]) ss (by rw [List.length_append, List.length_singleton]; omega)]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hget]
        cases s with
        | axiomNonneg v =>
            rw [cpStep_ineq_axiomNonneg v prev]; dsimp only [cpStepUnarySize]; omega
        | axiomUpper v =>
            rw [cpStep_ineq_axiomUpper v prev]; dsimp only [cpStepUnarySize]; omega
        | axiomClause _ | add _ _ | scale _ _ | div _ _ =>
            dsimp only [cpStepUnarySize, CPStep.ineq]; omega
      · have hi1 : (prev ++ [s.ineq prev]).length ≤ i := by
          rw [List.length_append, List.length_singleton]; omega
        have hi2 : i < (prev ++ [s.ineq prev]).length + ss.length := by
          rw [List.length_append, List.length_singleton]; rw [List.length_cons] at hhi; omega
        have ih := cpRun_getD_mem_unarySize (prev ++ [s.ineq prev]) ss i hi1 hi2
        omega

/-- Translate any Cutting Planes refutation `π : CPProof cnf` into a width-`1` `R_1(CP)` refutation
`BoundedWidthRCPProof 1 cnf`, preserving line count (`+1`), binary bit size, and unary size. -/
def cp_to_r1cp {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    { π' : BoundedWidthRCPProof 1 cnf //
      π'.steps.length = π.steps.length + 1 ∧
      π'.toRCPProof.bitSize ≤ 2 * cpProofBitSize π + 1 ∧
      π'.toRCPProof.unarySize ≤ 2 * cpProofUnaryWeightSize π + 1 } := by
  let lastIdx := π.steps.length - 1
  let lBot := (cpRun [] π.steps).getD lastIdx (.zero n)
  let tail := RCPStep.elimContra lastIdx lBot []
  let allSteps := cpStepsToRCP [] π.steps ++ [tail]
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : lastIdx < (cpRun [] π.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  let cl := (cpStepsToRCP [] π.steps).map RCPStep.clause
  have hget_last : cl[lastIdx]? = some [lBot] := by
    have hmc := cpStepsToRCP_map_clause [] π.steps
    simp only [List.map_nil, List.nil_append] at hmc
    dsimp only [cl]
    rw [hmc, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
    congr 2
    dsimp only [lBot]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have htail_val : tail.isValid cnf cl = true := by
    dsimp only [tail, RCPStep.isValid]
    change (match cl[lastIdx]? with
      | none => false
      | some G => lBot.isContradiction && cpClauseSplitCheck G lBot []) = true
    rw [hget_last, Bool.and_eq_true]
    exact ⟨π.last_contra, (cpClauseSplitCheck_iff [lBot] lBot []).mpr (fun _ hm =>
      Or.inl (List.mem_singleton.mp hm))⟩
  have hval : rcpStepsValid cnf [] allSteps = true := by
    dsimp only [allSteps]
    have hval1 := cpStepsToRCP_valid [] π.steps π.valid
    rw [List.map_nil] at hval1
    rw [rcpStepsValid_append, hval1, Bool.true_and, List.nil_append]
    dsimp only [rcpStepsValid]
    change tail.isValid cnf cl && true = true
    rw [htail_val]
    rfl
  have hne : allSteps ≠ [] := by
    dsimp only [allSteps]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (allSteps.getLast hne).clause = [] := by
    dsimp only [allSteps]
    rw [List.getLast_append_singleton]
    rfl
  let rcp : BoundedWidthRCPProof 1 cnf :=
    { steps := allSteps
      valid := hval
      nonempty := hne
      last_nil := hlast
      width_le := fun s hs => by
        dsimp only [allSteps] at hs
        rcases List.mem_append.mp hs with h1 | h2
        · exact cpStepsToRCP_width_le_one [] π.steps s h1
        · obtain rfl := List.mem_singleton.mp h2
          exact Nat.zero_le 1 }
  refine ⟨rcp, ?_, ?_, ?_⟩
  · dsimp only [rcp, allSteps]
    rw [List.length_append, List.length_singleton, cpStepsToRCP_length]
  · have hfold : allSteps.foldl (fun acc s => acc + s.bitSize) 0 =
        (cpStepsToRCP [] π.steps).foldl (fun acc s => acc + s.bitSize) 0 + tail.bitSize := by
      dsimp only [allSteps]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := cpStepsToRCP_bitSize [] π.steps 0
    have h2 : tail.bitSize = 1 + lineqBitSize lBot := by
      dsimp only [tail, RCPStep.bitSize, List.foldl_nil, Nat.add_zero]
    have h3 : lineqBitSize lBot ≤ cpStepsBitSizeAux [] π.steps :=
      cpRun_getD_mem_bitSize [] π.steps lastIdx (Nat.zero_le _)
        (by rw [List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos)
    dsimp only [rcp, RCPProof.bitSize, cpProofBitSize] at hfold h1 h2 h3 ⊢
    omega
  · have hfold : allSteps.foldl (fun acc s => acc + s.unarySize) 0 =
        (cpStepsToRCP [] π.steps).foldl (fun acc s => acc + s.unarySize) 0 + tail.unarySize := by
      dsimp only [allSteps]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := cpStepsToRCP_unarySize [] π.steps 0
    have h2 : tail.unarySize = 1 + cplineqUnaryWeight lBot := by
      dsimp only [tail, RCPStep.unarySize, List.foldl_nil, Nat.add_zero]
    have h3 : cplineqUnaryWeight lBot ≤ cpStepsUnarySizeAux [] π.steps :=
      cpRun_getD_mem_unarySize [] π.steps lastIdx (Nat.zero_le _)
        (by rw [List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos)
    dsimp only [rcp, RCPProof.unarySize, cpProofUnaryWeightSize] at hfold h1 h2 h3 ⊢
    omega

/-- `R_1(CP)` `p`-simulates Cutting Planes `CP` (line-count metric). -/
theorem r1cp_line_p_simulates_cp :
    PSimulates (lineBoundedWidthRCPSystem 1) cuttingPlanesSystem := by
  refine ⟨2, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', hlen, _, _⟩ := cp_to_r1cp π
  refine ⟨π', ?_⟩
  dsimp only [lineBoundedWidthRCPSystem, RCPProof.numLines, cuttingPlanesSystem, CPProof.size] at hlen ⊢
  rw [Nat.pow_one]
  omega

/-- `R_1(CP)` `p`-simulates Cutting Planes `CP` (binary bit-length metric). -/
theorem r1cp_p_simulates_bitCP :
    PSimulates (boundedWidthRCPSystem 1) bitCuttingPlanesSystem := by
  refine ⟨2, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', _, hbit, _⟩ := cp_to_r1cp π
  refine ⟨π', ?_⟩
  dsimp only [boundedWidthRCPSystem, bitCuttingPlanesSystem] at hbit ⊢
  rw [Nat.pow_one]
  omega

/-- `Unary-R_1(CP)` `p`-simulates unary-weight Cutting Planes `CP`. -/
theorem r1cp_unary_p_simulates_unaryCPWeight :
    PSimulates (unaryBoundedWidthRCPSystem 1) unaryCPWeightSystem := by
  refine ⟨2, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', _, _, hun⟩ := cp_to_r1cp π
  refine ⟨π', ?_⟩
  dsimp only [unaryBoundedWidthRCPSystem, unaryCPWeightSystem] at hun ⊢
  rw [Nat.pow_one]
  omega

/-! ### Part 2D: Reverse Translation `R_1(CP) ≤_p CP` (`r1cp_to_cp`) -/

/-- Incremental `CP` builder maintaining an always-valid `CPStep` sequence. -/
structure CPBuilder {n : Nat} (cnf : CNF n) where
  steps : List (CPStep n)
  valid : cpStepsValid cnf [] steps = true

/-- Empty `CPBuilder`. -/
def CPBuilder.empty {n : Nat} (cnf : CNF n) : CPBuilder cnf where
  steps := []
  valid := rfl

/-- Trace of derived `CPLineq n` in a `CPBuilder`. -/
def CPBuilder.run {n : Nat} {cnf : CNF n} (b : CPBuilder cnf) : List (CPLineq n) :=
  cpRun [] b.steps

/-- Length of `b.run` equals `b.steps.length`. -/
theorem CPBuilder.run_length {n : Nat} {cnf : CNF n} (b : CPBuilder cnf) :
    b.run.length = b.steps.length := by
  dsimp only [CPBuilder.run]
  rw [cpRun_length, List.length_nil, Nat.zero_add]

/-- Push a locally valid `CPStep` onto a `CPBuilder`. -/
def CPBuilder.push {n : Nat} {cnf : CNF n} (b : CPBuilder cnf) (s : CPStep n)
    (hv : s.isValid cnf b.run = true) :
    { p : CPBuilder cnf × Nat //
      p.1.steps = b.steps ++ [s] ∧
      p.2 = b.steps.length ∧
      p.2 < p.1.steps.length ∧
      p.1.run.getD p.2 (.zero n) = s.ineq b.run ∧
      cpStepsBitSizeAux [] p.1.steps = cpStepsBitSizeAux [] b.steps + cpStepBitSize b.run s ∧
      cpStepsUnarySizeAux [] p.1.steps =
        cpStepsUnarySizeAux [] b.steps + cpStepUnarySize b.run s } := by
  let b' : CPBuilder cnf :=
    { steps := b.steps ++ [s]
      valid := by
        rw [cpStepsValid_append, b.valid, Bool.true_and]
        dsimp only [cpStepsValid, CPBuilder.run] at hv ⊢
        rw [hv]; rfl }
  refine ⟨(b', b.steps.length), rfl, rfl,
    by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, ?_, ?_, ?_⟩
  · dsimp only [CPBuilder.run, b']
    rw [cpRun_append, cpRun, cpRun]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [cpRun_length, List.length_nil, Nat.zero_add]),
      cpRun_length, List.length_nil, Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · dsimp only [b', CPBuilder.run]
    rw [cpStepsBitSizeAux_append]
    rfl
  · dsimp only [b', CPBuilder.run]
    rw [cpStepsUnarySizeAux_append]
    rfl

/-- Appending `CPStep`s preserves all previously derived `CPLineq`s. -/
theorem CPBuilder.run_mono {n : Nat} {cnf : CNF n} {b₁ b₂ : CPBuilder cnf}
    {ext : List (CPStep n)} (hext : b₂.steps = b₁.steps ++ ext)
    {i : Nat} (hi : i < b₁.steps.length) :
    i < b₂.steps.length ∧ b₂.run.getD i (.zero n) = b₁.run.getD i (.zero n) := by
  refine ⟨by rw [hext, List.length_append]; omega, ?_⟩
  dsimp only [CPBuilder.run]
  rw [hext, cpRun_append]
  exact cpRun_prefix_getD (cpRun [] b₁.steps) ext (by rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hi)

/-- State machine for compiling a `BoundedWidthRCPProof 1 cnf` prefix into `CPProof cnf`. -/
private theorem cplineq_scale_one {n : Nat} (l : CPLineq n) : l.scale 1 = l := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.scale]; exact Int.one_mul _
  · dsimp only [CPLineq.scale]; exact Int.one_mul _

private def rcpPrefBit {n : Nat} (pref : List (RCPStep n)) : Nat :=
  pref.foldl (fun acc s => acc + s.bitSize) 0

private def rcpPrefUnary {n : Nat} (pref : List (RCPStep n)) : Nat :=
  pref.foldl (fun acc s => acc + s.unarySize) 0

private theorem rcpPrefBit_snoc {n : Nat} (pref : List (RCPStep n)) (s : RCPStep n) :
    rcpPrefBit (pref ++ [s]) = rcpPrefBit pref + s.bitSize := by
  dsimp only [rcpPrefBit]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rcpPrefUnary_snoc {n : Nat} (pref : List (RCPStep n)) (s : RCPStep n) :
    rcpPrefUnary (pref ++ [s]) = rcpPrefUnary pref + s.unarySize := by
  dsimp only [rcpPrefUnary]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- State machine for compiling a `BoundedWidthRCPProof 1 cnf` prefix into `CPProof cnf`. -/
private inductive RCPToCPState {n : Nat} (cnf : CNF n) (pref : List (RCPStep n)) where
  | finished (b : CPBuilder cnf) (hne : b.steps ≠ [])
      (hcontra : (b.run.getD (b.steps.length - 1) (.zero n)).isContradiction = true)
      (hsteps_le : b.steps.length ≤ pref.length)
      (hbit_le : cpStepsBitSizeAux [] b.steps ≤ 3 * rcpPrefBit pref + n + 1)
      (hunary_le : cpStepsUnarySizeAux [] b.steps ≤ 3 * rcpPrefUnary pref + 2)
  | active (b : CPBuilder cnf) (idxMap : List Nat) (hlen : idxMap.length = pref.length)
      (hsteps_le : b.steps.length ≤ pref.length)
      (hbit_le : cpStepsBitSizeAux [] b.steps ≤ 3 * rcpPrefBit pref)
      (hunary_le : cpStepsUnarySizeAux [] b.steps ≤ 3 * rcpPrefUnary pref)
      (hinv : ∀ (i : Nat) (hi : i < pref.length),
        ∃ (l : CPLineq n) (j : Nat),
          (pref[i]).clause = [l] ∧ idxMap[i]? = some j ∧ j < b.steps.length ∧ b.run.getD j (.zero n) = l)

private theorem rcpStep_isContradiction_of_add_negSlab {n : Nat} (q : CPLineq n) :
    (q.add (negSlab q)).isContradiction = true :=
  add_negSlab_isContradiction q

private def stepRCPToCP {n : Nat} {cnf : CNF n} {pref : List (RCPStep n)}
    (st : RCPToCPState cnf pref) (s : RCPStep n)
    (hv : s.isValid cnf (pref.map RCPStep.clause) = true)
    (hwid : s.clause.length ≤ 1) :
    RCPToCPState cnf (pref ++ [s]) := by
  cases st with
  | finished b hne hcontra hst hbit hun =>
      exact .finished b hne hcontra
        (by rw [List.length_append, List.length_singleton]; omega)
        (by rw [rcpPrefBit_snoc]; omega)
        (by rw [rcpPrefUnary_snoc]; omega)
  | active b idxMap hlen hst hbit hun hinv =>
      let cl := pref.map RCPStep.clause
      let lookup_idx : ∀ {i : Nat} {G : CPClause n},
          cl[i]? = some G →
          Σ (l : CPLineq n) (j : Nat),
            PLift (G = [l] ∧ idxMap[i]? = some j ∧ j < b.steps.length ∧ b.run.getD j (.zero n) = l) :=
        fun {i G} hget =>
          ⟨G.headD (.zero n), idxMap[i]?.getD 0, ⟨by
            have hlt : i < cl.length := (List.getElem?_eq_some_iff.mp hget).1
            dsimp only [cl] at hlt
            rw [List.length_map] at hlt
            obtain ⟨l, j, hcl, hj1, hj2, hj3⟩ := hinv i hlt
            have hget' : cl[i]? = some (pref[i]).clause := by
              dsimp only [cl]
              rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
            rw [hget] at hget'
            have hG : G = [l] := (Option.some.inj hget').trans hcl
            rw [hG, hj1]
            exact ⟨rfl, rfl, hj2, hj3⟩⟩⟩
      have pushSingle : ∀ (step : CPStep n) (hval : step.isValid cnf b.run = true)
          (hcl : s.clause = [step.ineq b.run])
          (hbit_step : cpStepBitSize b.run step ≤ 3 * s.bitSize)
          (hun_step : cpStepUnarySize b.run step ≤ 3 * s.unarySize),
          RCPToCPState cnf (pref ++ [s]) := by
        intro step hval hcl hbit_step hun_step
        obtain ⟨⟨b', idxNew⟩, hsteps', hidx', hlt', hineq', hbit', hun'⟩ := b.push step hval
        refine .active b' (idxMap ++ [idxNew])
          (by rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, hlen])
          (by rw [hsteps', List.length_append, List.length_singleton, List.length_append, List.length_singleton]; omega)
          (by rw [rcpPrefBit_snoc, hbit']; omega)
          (by rw [rcpPrefUnary_snoc, hun']; omega)
          (fun i hi => ?_)
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < pref.length
        · rw [List.getElem_append_left hlt]
          obtain ⟨l₀, j, hcl_i, hj1, hj2, hj3⟩ := hinv i hlt
          have hmono := b.run_mono hsteps' hj2
          refine ⟨l₀, j, hcl_i, ?_, hmono.1, by rw [hmono.2, hj3]⟩
          have hj_lt : i < idxMap.length := by rw [hlen]; exact hlt
          rw [List.getElem?_append_left hj_lt]
          exact hj1
        · have hieq : i = pref.length := by omega
          subst hieq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero, hcl]
          refine ⟨step.ineq b.run, idxNew, rfl, ?_, hlt', hineq'⟩
          rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero]
      have finishWith : ∀ (step : CPStep n) (hval : step.isValid cnf b.run = true)
          (hcon : (step.ineq b.run).isContradiction = true)
          (hbit_step : cpStepBitSize b.run step ≤ 3 * s.bitSize + n + 1)
          (hun_step : cpStepUnarySize b.run step ≤ 3 * s.unarySize + 2),
          RCPToCPState cnf (pref ++ [s]) := by
        intro step hval hcon hbit_step hun_step
        obtain ⟨⟨b', idxNew⟩, hsteps', hidx', hlt', hineq', hbit', hun'⟩ := b.push step hval
        refine .finished b' (by rw [hsteps']; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          ?_
          (by rw [hsteps', List.length_append, List.length_singleton, List.length_append, List.length_singleton]; omega)
          (by rw [rcpPrefBit_snoc, hbit']; omega)
          (by rw [rcpPrefUnary_snoc, hun']; omega)
        change idxNew = b.steps.length at hidx'
        have hlast_idx : b'.steps.length - 1 = idxNew := by
          rw [hsteps', List.length_append, List.length_singleton, hidx']; omega
        rw [hlast_idx, hineq']
        exact hcon
      have keepExisting : ∀ (j : Nat) (l : CPLineq n)
          (hj_map : j < b.steps.length ∧ b.run.getD j (.zero n) = l)
          (hcl : s.clause = [l]),
          RCPToCPState cnf (pref ++ [s]) := by
        intro j l ⟨hj1, hj2⟩ hcl
        have hbp := s.bitSize_pos
        have hup := s.unarySize_pos
        refine .active b (idxMap ++ [j])
          (by rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, hlen])
          (by rw [List.length_append, List.length_singleton]; omega)
          (by rw [rcpPrefBit_snoc]; omega)
          (by rw [rcpPrefUnary_snoc]; omega)
          (fun i hi => ?_)
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < pref.length
        · rw [List.getElem_append_left hlt]
          obtain ⟨l₀, j', hcl_i, hj1', hj2', hj3'⟩ := hinv i hlt
          refine ⟨l₀, j', hcl_i, ?_, hj2', hj3'⟩
          rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]
          exact hj1'
        · have hieq : i = pref.length := by omega
          subst hieq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero, hcl]
          refine ⟨l, j, rfl, ?_, hj1, hj2⟩
          rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero]
      cases s with
      | axClause c =>
          have hv' : (CPStep.axiomClause c).isValid cnf b.run = true :=
            decide_eq_true ((cnfMemBool_iff c cnf).mp hv)
          refine pushSingle (.axiomClause c) hv' rfl ?_ ?_
          · dsimp only [cpStepBitSize, RCPStep.bitSize]; omega
          · dsimp only [cpStepUnarySize, RCPStep.unarySize]; omega
      | axNonneg v =>
          refine pushSingle (.axiomNonneg v) rfl (by dsimp only [RCPStep.clause]; rw [cpStep_ineq_axiomNonneg v]) ?_ ?_
          · dsimp only [cpStepBitSize, RCPStep.bitSize]; omega
          · dsimp only [cpStepUnarySize, RCPStep.unarySize]; omega
      | axUpper v =>
          refine pushSingle (.axiomUpper v) rfl (by dsimp only [RCPStep.clause]; rw [cpStep_ineq_axiomUpper v]) ?_ ?_
          · dsimp only [cpStepBitSize, RCPStep.bitSize]; omega
          · dsimp only [cpStepUnarySize, RCPStep.unarySize]; omega
      | axSplit q =>
          exfalso
          simp only [RCPStep.clause, List.length_cons, List.length_nil] at hwid
          omega
      | weaken idx target =>
          dsimp only [RCPStep.isValid] at hv
          cases hget : cl[idx]? with
          | none =>
              change (match cl[idx]? with | none => false | some G => cpClauseSubset G target) = true at hv
              rw [hget] at hv; cases hv
          | some G =>
              change (match cl[idx]? with | none => false | some G => cpClauseSubset G target) = true at hv
              rw [hget] at hv
              obtain ⟨l₀, j, ⟨rfl, _, hj1, hj2⟩⟩ := lookup_idx hget
              have hmem_tar : l₀ ∈ target := (cpClauseSubset_iff [l₀] target).mp hv l₀ List.mem_cons_self
              dsimp only [RCPStep.clause] at hwid
              cases target with
              | nil => exact False.elim (List.not_mem_nil hmem_tar)
              | cons t₀ ts₀ =>
                  cases ts₀ with
                  | nil =>
                      have heq : l₀ = t₀ := List.mem_singleton.mp hmem_tar
                      subst heq
                      exact keepExisting j l₀ ⟨hj1, hj2⟩ rfl
                  | cons _ _ =>
                      simp only [List.length_cons] at hwid; omega
      | elimContra idx l target =>
          dsimp only [RCPStep.isValid] at hv
          cases hget : cl[idx]? with
          | none =>
              change (match cl[idx]? with
                | none => false
                | some G => l.isContradiction && cpClauseSplitCheck G l target) = true at hv
              rw [hget] at hv; cases hv
          | some G =>
              change (match cl[idx]? with
                | none => false
                | some G => l.isContradiction && cpClauseSplitCheck G l target) = true at hv
              rw [hget] at hv
              simp only [Bool.and_eq_true] at hv
              obtain ⟨l₀, j, ⟨rfl, _, hj1, hj2⟩⟩ := lookup_idx hget
              if hc : cplineqBeq l₀ l = true then
                have heq : l₀ = l := (cplineqBeq_iff l₀ l).mp hc
                subst heq
                have hrun_len : j < b.run.length := by rw [b.run_length]; exact hj1
                refine finishWith (.scale 1 j) (decide_eq_true hrun_len) ?_ ?_ ?_
                · dsimp only [CPStep.ineq]; rw [hj2, cplineq_scale_one]; exact hv.1
                · dsimp only [cpStepBitSize, RCPStep.bitSize]
                  rw [hj2, cplineq_scale_one]
                  have hlog : Nat.log2 2 = 1 := by decide
                  rw [hlog]
                  have hpos := lineqBitSize_pos l₀
                  omega
                · dsimp only [cpStepUnarySize, RCPStep.unarySize]
                  rw [hj2, cplineq_scale_one]
                  have hpos := cplineqUnaryWeight_pos l₀
                  omega
              else
                have hmt : l₀ ∈ target := by
                  rcases (cpClauseSplitCheck_iff [l₀] l target).mp hv.2 l₀ List.mem_cons_self with heq | hm
                  · exfalso; exact hc ((cplineqBeq_iff l₀ l).mpr heq)
                  · exact hm
                dsimp only [RCPStep.clause] at hwid
                cases target with
                | nil => exact False.elim (List.not_mem_nil hmt)
                | cons t₀ ts₀ =>
                    cases ts₀ with
                    | nil =>
                        have heq : l₀ = t₀ := List.mem_singleton.mp hmt
                        subst heq
                        exact keepExisting j l₀ ⟨hj1, hj2⟩ rfl
                    | cons _ _ =>
                        simp only [List.length_cons] at hwid; omega
      | add i₁ i₂ l₁ l₂ target =>
          dsimp only [RCPStep.clause] at hwid
          cases target with
          | cons _ _ => simp only [List.length_cons] at hwid; omega
          | nil =>
              dsimp only [RCPStep.isValid] at hv
              change (match cl[i₁]?, cl[i₂]? with
                | some G₁, some G₂ => cpClauseSplitCheck G₁ l₁ [] && cpClauseSplitCheck G₂ l₂ []
                | _, _ => false) = true at hv
              cases h1 : cl[i₁]? with
              | none => rw [h1] at hv; cases hv
              | some G₁ =>
                  cases h2 : cl[i₂]? with
                  | none => rw [h1, h2] at hv; cases hv
                  | some G₂ =>
                      rw [h1, h2] at hv
                      simp only [Bool.and_eq_true] at hv
                      obtain ⟨g₁, j₁, ⟨rfl, _, hj1a, hj1b⟩⟩ := lookup_idx h1
                      obtain ⟨g₂, j₂, ⟨rfl, _, hj2a, hj2b⟩⟩ := lookup_idx h2
                      have heq1 : g₁ = l₁ := by
                        rcases (cpClauseSplitCheck_iff [g₁] l₁ []).mp hv.1 g₁ List.mem_cons_self with h | h
                        · exact h
                        · cases h
                      have heq2 : g₂ = l₂ := by
                        rcases (cpClauseSplitCheck_iff [g₂] l₂ []).mp hv.2 g₂ List.mem_cons_self with h | h
                        · exact h
                        · cases h
                      subst heq1; subst heq2
                      have hval : (CPStep.add j₁ j₂).isValid cnf b.run = true := by
                        dsimp only [CPStep.isValid]
                        rw [b.run_length, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                        exact ⟨hj1a, hj2a⟩
                      refine pushSingle (.add j₁ j₂) hval ?_ ?_ ?_
                      · dsimp only [RCPStep.clause, CPStep.ineq]; rw [hj1b, hj2b]
                      · dsimp only [cpStepBitSize, RCPStep.bitSize, List.foldl_nil, Nat.add_zero]
                        rw [hj1b, hj2b]; omega
                      · dsimp only [cpStepUnarySize, RCPStep.unarySize, List.foldl_nil, Nat.add_zero]
                        rw [hj1b, hj2b]; omega
      | scale k idx l target =>
          dsimp only [RCPStep.clause] at hwid
          cases target with
          | cons _ _ => simp only [List.length_cons] at hwid; omega
          | nil =>
              dsimp only [RCPStep.isValid] at hv
              change (match cl[idx]? with | none => false | some G => cpClauseSplitCheck G l []) = true at hv
              cases hget : cl[idx]? with
              | none => rw [hget] at hv; cases hv
              | some G =>
                  rw [hget] at hv
                  obtain ⟨g, j, ⟨rfl, _, hja, hjb⟩⟩ := lookup_idx hget
                  have heq : g = l := by
                    rcases (cpClauseSplitCheck_iff [g] l []).mp hv g List.mem_cons_self with h | h
                    · exact h
                    · cases h
                  subst heq
                  have hval : (CPStep.scale k j).isValid cnf b.run = true := by
                    dsimp only [CPStep.isValid]; rw [b.run_length]; exact decide_eq_true hja
                  refine pushSingle (.scale k j) hval ?_ ?_ ?_
                  · dsimp only [RCPStep.clause, CPStep.ineq]; rw [hjb]
                  · dsimp only [cpStepBitSize, RCPStep.bitSize, List.foldl_nil, Nat.add_zero]
                    rw [hjb]; omega
                  · dsimp only [cpStepUnarySize, RCPStep.unarySize, List.foldl_nil, Nat.add_zero]
                    rw [hjb]; omega
      | div d idx l target =>
          dsimp only [RCPStep.clause] at hwid
          cases target with
          | cons _ _ => simp only [List.length_cons] at hwid; omega
          | nil =>
              dsimp only [RCPStep.isValid] at hv
              change (match cl[idx]? with
                | none => false
                | some G => decide (0 < d) && cplineqDivisible d l && cpClauseSplitCheck G l []) = true at hv
              cases hget : cl[idx]? with
              | none => rw [hget] at hv; cases hv
              | some G =>
                  rw [hget] at hv
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                  obtain ⟨g, j, ⟨rfl, _, hja, hjb⟩⟩ := lookup_idx hget
                  have heq : g = l := by
                    rcases (cpClauseSplitCheck_iff [g] l []).mp hv.2 g List.mem_cons_self with h | h
                    · exact h
                    · cases h
                  subst heq
                  have hdiv' := (cplineqDivisible_iff d g).mp hv.1.2
                  have hval : (CPStep.div d j).isValid cnf b.run = true := by
                    dsimp only [CPStep.isValid]
                    rw [b.run_length, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                      List.all_eq_true]
                    refine ⟨⟨hja, hv.1.1⟩, fun v _ => by rw [hjb]; exact beq_iff_eq.mpr (hdiv' v)⟩
                  refine pushSingle (.div d j) hval ?_ ?_ ?_
                  · dsimp only [RCPStep.clause, CPStep.ineq]; rw [hjb]
                  · dsimp only [cpStepBitSize, RCPStep.bitSize, List.foldl_nil, Nat.add_zero]
                    rw [hjb]; omega
                  · dsimp only [cpStepUnarySize, RCPStep.unarySize, List.foldl_nil, Nat.add_zero]
                    rw [hjb]; omega
      | cut i₁ i₂ q target =>
          dsimp only [RCPStep.isValid] at hv
          change (match cl[i₁]?, cl[i₂]? with
            | some G₁, some G₂ => cpClauseSplitCheck G₁ q target && cpClauseSplitCheck G₂ (negSlab q) target
            | _, _ => false) = true at hv
          cases h1 : cl[i₁]? with
          | none => rw [h1] at hv; cases hv
          | some G₁ =>
              cases h2 : cl[i₂]? with
              | none => rw [h1, h2] at hv; cases hv
              | some G₂ =>
                  rw [h1, h2] at hv
                  simp only [Bool.and_eq_true] at hv
                  obtain ⟨g₁, j₁, ⟨rfl, _, hj1a, hj1b⟩⟩ := lookup_idx h1
                  obtain ⟨g₂, j₂, ⟨rfl, _, hj2a, hj2b⟩⟩ := lookup_idx h2
                  if hc1 : cplineqBeq g₁ q = true then
                    if hc2 : cplineqBeq g₂ (negSlab q) = true then
                      have hg1 : g₁ = q := (cplineqBeq_iff g₁ q).mp hc1
                      have hg2 : g₂ = negSlab q := (cplineqBeq_iff g₂ (negSlab q)).mp hc2
                      subst hg1; subst hg2
                      have hval : (CPStep.add j₁ j₂).isValid cnf b.run = true := by
                        dsimp only [CPStep.isValid]
                        rw [b.run_length, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                        exact ⟨hj1a, hj2a⟩
                      refine finishWith (.add j₁ j₂) hval ?_ ?_ ?_
                      · dsimp only [CPStep.ineq]; rw [hj1b, hj2b]
                        exact rcpStep_isContradiction_of_add_negSlab g₁
                      · dsimp only [cpStepBitSize, RCPStep.bitSize]
                        rw [hj1b, hj2b, lineqBitSize_add_negSlab g₁]
                        omega
                      · dsimp only [cpStepUnarySize, RCPStep.unarySize]
                        rw [hj1b, hj2b]
                        have hln := cplineqUnaryWeight_add_negSlab g₁
                        omega
                    else
                      have ht2 : g₂ ∈ target := by
                        rcases (cpClauseSplitCheck_iff [g₂] (negSlab q) target).mp hv.2 g₂ List.mem_cons_self with h | h
                        · exfalso; exact hc2 ((cplineqBeq_iff g₂ (negSlab q)).mpr h)
                        · exact h
                      dsimp only [RCPStep.clause] at hwid
                      cases target with
                      | nil => exact False.elim (List.not_mem_nil ht2)
                      | cons t₀ ts₀ =>
                          cases ts₀ with
                          | nil =>
                              have heq : g₂ = t₀ := List.mem_singleton.mp ht2
                              subst heq
                              exact keepExisting j₂ g₂ ⟨hj2a, hj2b⟩ rfl
                          | cons _ _ =>
                              simp only [List.length_cons] at hwid; omega
                  else
                    have ht1 : g₁ ∈ target := by
                      rcases (cpClauseSplitCheck_iff [g₁] q target).mp hv.1 g₁ List.mem_cons_self with h | h
                      · exfalso; exact hc1 ((cplineqBeq_iff g₁ q).mpr h)
                      · exact h
                    dsimp only [RCPStep.clause] at hwid
                    cases target with
                    | nil => exact False.elim (List.not_mem_nil ht1)
                    | cons t₀ ts₀ =>
                        cases ts₀ with
                        | nil =>
                            have heq : g₁ = t₀ := List.mem_singleton.mp ht1
                            subst heq
                            exact keepExisting j₁ g₁ ⟨hj1a, hj1b⟩ rfl
                        | cons _ _ =>
                            simp only [List.length_cons] at hwid; omega

private def runRCPToCP {n : Nat} {cnf : CNF n} :
    ∀ (pref rest : List (RCPStep n)),
      rcpStepsValid cnf (pref.map RCPStep.clause) rest = true →
      (∀ s ∈ rest, s.clause.length ≤ 1) →
      RCPToCPState cnf pref →
      RCPToCPState cnf (pref ++ rest)
  | pref, [], _, _, st => by rwa [List.append_nil]
  | pref, s :: rest, hv, hwid, st => by
      simp only [rcpStepsValid, Bool.and_eq_true] at hv
      have hs_wid : s.clause.length ≤ 1 := hwid s List.mem_cons_self
      have st' := stepRCPToCP st s hv.1 hs_wid
      have hrec := runRCPToCP (pref ++ [s]) rest
        (by rw [List.map_append, List.map_singleton]; exact hv.2)
        (fun x hx => hwid x (List.mem_cons_of_mem _ hx))
        st'
      simpa only [List.append_assoc, List.singleton_append] using hrec

private theorem rcpPrefBit_eq_bitSize {n : Nat} {cnf : CNF n} (π : RCPProof cnf) :
    rcpPrefBit π.steps = π.bitSize := rfl

private theorem rcpPrefUnary_eq_unarySize {n : Nat} {cnf : CNF n} (π : RCPProof cnf) :
    rcpPrefUnary π.steps = π.unarySize := rfl

/-- Compile any width-`1` `R_1(CP)` refutation `π : BoundedWidthRCPProof 1 cnf` into a standard
Cutting Planes refutation `CPProof cnf`, preserving step count, bit size, and unary size. -/
def r1cp_to_cp {n : Nat} {cnf : CNF n} (π : BoundedWidthRCPProof 1 cnf) :
    { π' : CPProof cnf //
      π'.steps.length ≤ π.steps.length ∧
      cpProofBitSize π' ≤ 3 * π.toRCPProof.bitSize + n + 1 ∧
      cpProofUnaryWeightSize π' ≤ 3 * π.toRCPProof.unarySize + 2 } := by
  let st0 : RCPToCPState cnf [] :=
    .active (CPBuilder.empty cnf) [] rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (fun i hi => by simp at hi)
  have stFin := runRCPToCP [] π.steps π.valid π.width_le st0
  simp only [List.nil_append] at stFin
  cases stFin with
  | finished b hne hcontra hst hbit hun =>
      refine ⟨{
        steps := b.steps
        valid := b.valid
        nonempty := hne
        last_contra := hcontra }, hst, ?_, ?_⟩
      · simpa only [cpProofBitSize, rcpPrefBit_eq_bitSize] using hbit
      · simpa only [cpProofUnaryWeightSize, rcpPrefUnary_eq_unarySize] using hun
  | active b idxMap hlen hst hbit hun hinv =>
      exfalso
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
      obtain ⟨l, j, hcl, _⟩ := hinv (π.steps.length - 1) hlt
      have hlast_eq : π.steps[π.steps.length - 1] = π.steps.getLast π.nonempty := by
        rw [List.getLast_eq_getElem]
      have hnil : (π.steps[π.steps.length - 1]).clause = [] := by
        rw [hlast_eq]; exact π.last_nil
      rw [hnil] at hcl
      cases hcl

/-- Cutting Planes `CP` `p`-simulates line-count `R_1(CP)`. -/
theorem cp_p_simulates_r1cp_lines :
    PSimulates cuttingPlanesSystem (lineBoundedWidthRCPSystem 1) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', hlen, _, _⟩ := r1cp_to_cp π
  refine ⟨π', ?_⟩
  dsimp only [cuttingPlanesSystem, CPProof.size, lineBoundedWidthRCPSystem, RCPProof.numLines]
  rw [Nat.one_mul, Nat.pow_one]
  omega

/-- Binary Cutting Planes `p`-simulates `R_1(CP)`. -/
theorem bitCP_p_simulates_r1cp :
    PSimulates bitCuttingPlanesSystem (boundedWidthRCPSystem 1) := by
  refine ⟨3, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', _, hbit, _⟩ := r1cp_to_cp π
  refine ⟨π', ?_⟩
  dsimp only [bitCuttingPlanesSystem, boundedWidthRCPSystem] at hbit ⊢
  rw [Nat.pow_one]
  omega

/-- Unary Cutting Planes `p`-simulates `Unary-R_1(CP)`. -/
theorem unaryCPWeight_p_simulates_r1cp_unary :
    PSimulates unaryCPWeightSystem (unaryBoundedWidthRCPSystem 1) := by
  refine ⟨3, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', _, _, hun⟩ := r1cp_to_cp π
  refine ⟨π', ?_⟩
  dsimp only [unaryCPWeightSystem, unaryBoundedWidthRCPSystem] at hun ⊢
  rw [Nat.pow_one]
  omega

/-- **Exact Base Equivalence `CP ≡_p R_1(CP)` (Line-Count Metric).** -/
theorem cp_equiv_r1cp_lines :
    PSimulates (lineBoundedWidthRCPSystem 1) cuttingPlanesSystem ∧
    PSimulates cuttingPlanesSystem (lineBoundedWidthRCPSystem 1) :=
  ⟨r1cp_line_p_simulates_cp, cp_p_simulates_r1cp_lines⟩

/-- **Exact Base Equivalence `CP ≡_p R_1(CP)` (Binary Bit-Length Metric).** -/
theorem bitCP_equiv_r1cp :
    PSimulates (boundedWidthRCPSystem 1) bitCuttingPlanesSystem ∧
    PSimulates bitCuttingPlanesSystem (boundedWidthRCPSystem 1) :=
  ⟨r1cp_p_simulates_bitCP, bitCP_p_simulates_r1cp⟩

/-- **Exact Base Equivalence `Unary-CP ≡_p Unary-R_1(CP)`.** -/
theorem unaryCPWeight_equiv_unaryR1CP :
    PSimulates (unaryBoundedWidthRCPSystem 1) unaryCPWeightSystem ∧
    PSimulates unaryCPWeightSystem (unaryBoundedWidthRCPSystem 1) :=
  ⟨r1cp_unary_p_simulates_unaryCPWeight, unaryCPWeight_p_simulates_r1cp_unary⟩

/-! ## Section 3: Polynomial Simulations of `DAGRes` and `Res(k)` (`DAGRes ≤_p R(CP)`, `Res(k) ≤_p R(CP)`) -/

/-! ### Part 3A: Literal Linear Encoding, CNF Clause Expansion, & `DAGRes ≤_p R(CP)` -/

/-- Encode a single propositional literal `lt` as an integer linear inequality (`x_v ≥ 1` for
positive `lt`, `-x_v ≥ 0` for negative `lt`). -/
def litToCPLineq {n : Nat} (lt : Lit n) : CPLineq n where
  coeffs := fun v => if lt.var == v then (if lt.sign then 1 else -1) else 0
  rhs := if lt.sign then 1 else 0

private theorem intSum_single_of_zero {α : Type} (l : List α) (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · have h0 : intSum xs f = 0 := by
          rw [← intSum_const xs (0 : Int) |>.trans (Int.mul_zero _)]
          exact intSum_congr fun w hw => hz w (List.mem_cons_of_mem _ hw) (fun h => hnd'.1 (h ▸ hw))
        rw [h0, Int.add_zero]
      · rw [hz x List.mem_cons_self (fun h => hnd'.1 (h ▸ hmem)), Int.zero_add]
        exact ih hnd'.2 hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)

/-- Evaluation of `litToCPLineq lt` matches Boolean literal evaluation `lt.eval a`. -/
theorem litToCPLineq_eval {n : Nat} (lt : Lit n) (a : Assignment n) :
    (litToCPLineq lt).eval a = lt.eval a := by
  have hlhs : (litToCPLineq lt).lhs a =
      if a lt.var then (if lt.sign then 1 else -1) else 0 := by
    dsimp only [CPLineq.lhs, litToCPLineq]
    have hs := intSum_single_of_zero (List.finRange n) (List.nodup_finRange n)
      (List.mem_finRange lt.var)
      (f := fun v => if a v then (if lt.var == v then (if lt.sign then 1 else -1) else 0) else 0)
      (fun w _ hne => by
        have hbf : (lt.var == w) = false := decide_eq_false (Ne.symm hne)
        cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true])
    rw [hs]
    have hbt : (lt.var == lt.var) = true := decide_eq_true rfl
    cases a lt.var <;> simp only [hbt, ↓reduceIte, Bool.false_eq_true]
  dsimp only [CPLineq.eval, Lit.eval, litToCPLineq] at hlhs ⊢
  rw [hlhs]
  cases a lt.var <;> cases lt.sign <;> simp

/-- Integer slab negation of `litToCPLineq lt` is syntactically `litToCPLineq (negLit lt)`. -/
theorem negSlab_litToCPLineq {n : Nat} (lt : Lit n) :
    negSlab (litToCPLineq lt) = litToCPLineq (negLit lt) := by
  rcases lt with ⟨var, (_ | _)⟩ <;> apply cplineq_ext <;>
    first
    | (intro v; dsimp only [negSlab, litToCPLineq, negLit]; by_cases h : (var == v) = true <;> simp [h])
    | rfl

/-- Singleton clause encoding equals literal encoding: `clauseToCPLineq [lt] = litToCPLineq lt`. -/
theorem clauseToCPLineq_singleton {n : Nat} (lt : Lit n) :
    clauseToCPLineq [lt] = litToCPLineq lt := by
  apply cplineq_ext
  · intro v
    dsimp only [clauseToCPLineq, litToCPLineq]
    rw [intSum_cons, intSum_nil, Int.add_zero]
  · dsimp only [clauseToCPLineq, litToCPLineq]
    rw [intSum_cons, intSum_nil, Int.add_zero]
    cases lt.sign <;> decide

/-- The empty clause encodes to the contradiction `0 ≥ 1`. -/
theorem clauseToCPLineq_nil_isContradiction {n : Nat} :
    (clauseToCPLineq ([] : Clause n)).isContradiction = true := by
  dsimp only [clauseToCPLineq, CPLineq.isContradiction]
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun _ _ => beq_iff_eq.mpr rfl, decide_eq_true (by change (1 : Int) ≤ 1 - 0; omega)⟩

/-- Peeling identity: adding `negSlab (litToCPLineq lt)` to `clauseToCPLineq (lt :: rest)` yields
syntactically `clauseToCPLineq rest`. -/
theorem clauseToCPLineq_cons_add_negLit {n : Nat} (lt : Lit n) (rest : Clause n) :
    (clauseToCPLineq (lt :: rest)).add (negSlab (litToCPLineq lt)) = clauseToCPLineq rest := by
  apply cplineq_ext
  · intro v
    dsimp only [CPLineq.add, clauseToCPLineq, negSlab, litToCPLineq]
    rw [intSum_cons]
    omega
  · dsimp only [CPLineq.add, clauseToCPLineq, negSlab, litToCPLineq]
    rw [intSum_cons]
    cases lt.sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem natBitLen_le_succ (k : Nat) : natBitLen k ≤ k + 1 := by
  dsimp only [natBitLen]
  split_ifs with hk
  · omega
  · have hlog : Nat.log 2 k < k := Nat.log_lt_self 2 (by omega)
    omega

/-- Sum of step cost over an extension list is bounded by `ext.length * B`. -/
private theorem foldl_cost_bound {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (xs : List α) (init : Nat),
      (∀ x ∈ xs, f x ≤ B) → xs.foldl (fun acc x => acc + f x) init ≤ init + xs.length * B
  | [], _, _ => by simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | x :: xs, init, hall => by
      dsimp only [List.foldl_cons, List.length_cons]
      have hx := hall x List.mem_cons_self
      have ih := foldl_cost_bound f B xs (init + f x) (fun s hs => hall s (List.mem_cons_of_mem _ hs))
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem lineqBitSize_le_of_bound {n : Nat} (l : CPLineq n) (B : Nat)
    (hc : ∀ v, (l.coeffs v).natAbs ≤ B) (hr : l.rhs.natAbs ≤ B) :
    lineqBitSize l ≤ (n + 1) * (B + 1) := by
  have hinit : natBitLen l.rhs.natAbs ≤ B + 1 := Nat.le_trans (natBitLen_le_succ _) (by omega)
  have h0 := foldl_cost_bound (fun v : Fin n => natBitLen (l.coeffs v).natAbs) (B + 1)
    (List.finRange n) (natBitLen l.rhs.natAbs)
    (fun v _ => Nat.le_trans (natBitLen_le_succ _) (Nat.add_le_add_right (hc v) 1))
  rw [List.length_finRange] at h0; rw [Nat.add_mul, Nat.one_mul]
  dsimp only [lineqBitSize]; omega

private theorem cplineqUnaryWeight_le_of_bound {n : Nat} (l : CPLineq n) (B : Nat)
    (hc : ∀ v, (l.coeffs v).natAbs ≤ B) (hr : l.rhs.natAbs ≤ B) :
    cplineqUnaryWeight l ≤ (n + 1) * (B + 1) + 1 := by
  have h0 := foldl_cost_bound (fun v : Fin n => (l.coeffs v).natAbs) (B + 1)
    (List.finRange n) (l.rhs.natAbs + 1) (fun v _ => Nat.le_trans (hc v) (Nat.le_succ B))
  rw [List.length_finRange] at h0; rw [Nat.add_mul, Nat.one_mul]
  dsimp only [cplineqUnaryWeight]; omega

private theorem litToCPLineq_coeff_le {n : Nat} (lt : Lit n) (v : Fin n) :
    ((litToCPLineq lt).coeffs v).natAbs ≤ 1 := by
  dsimp only [litToCPLineq]
  split_ifs <;> decide

private theorem litToCPLineq_rhs_le {n : Nat} (lt : Lit n) :
    (litToCPLineq lt).rhs.natAbs ≤ 1 := by
  dsimp only [litToCPLineq]
  cases lt.sign <;> decide

/-- Bit size of `litToCPLineq lt` is linear in `n`. -/
theorem lineqBitSize_litToCPLineq {n : Nat} (lt : Lit n) :
    lineqBitSize (litToCPLineq lt) ≤ 2 * (n + 1) := by
  have h := lineqBitSize_le_of_bound (litToCPLineq lt) 1 (litToCPLineq_coeff_le lt) (litToCPLineq_rhs_le lt)
  omega

/-- Unary weight of `litToCPLineq lt` is at most `2 * (n + 1) + 1`. -/
theorem cplineqUnaryWeight_litToCPLineq {n : Nat} (lt : Lit n) :
    cplineqUnaryWeight (litToCPLineq lt) ≤ 2 * (n + 1) + 1 := by
  have h := cplineqUnaryWeight_le_of_bound (litToCPLineq lt) 1 (litToCPLineq_coeff_le lt) (litToCPLineq_rhs_le lt)
  rw [Nat.mul_comm (n + 1) (1 + 1)] at h
  exact h

private theorem clauseToCPLineq_coeff_le {n : Nat} (c : Clause n) (v : Fin n) :
    ((clauseToCPLineq c).coeffs v).natAbs ≤ c.length := by
  dsimp only [clauseToCPLineq]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rw [intSum_cons, List.length_cons]
      have h1 : (if l.var == v then (if l.sign = true then (1 : Int) else -1) else 0).natAbs ≤ 1 := by
        split_ifs <;> decide
      omega

private theorem clauseToCPLineq_rhs_le {n : Nat} (c : Clause n) :
    (clauseToCPLineq c).rhs.natAbs ≤ c.length + 1 := by
  dsimp only [clauseToCPLineq]
  have hs : ∀ cs : Clause n, (intSum cs (fun l => if l.sign then (0 : Int) else 1)).natAbs ≤ cs.length := by
    intro cs
    induction cs with
    | nil => rfl
    | cons l ls ih =>
        rw [intSum_cons, List.length_cons]
        have h1 : (if l.sign = true then (0 : Int) else 1).natAbs ≤ 1 := by
          cases l.sign <;> decide
        omega
  have := hs c
  omega

private theorem cplineq_foldl_bitSize_map_lit {n : Nat} (c : Clause n) :
    (c.map litToCPLineq).foldl (fun acc m => acc + lineqBitSize m) 0 ≤ c.length * (2 * (n + 1)) := by
  have h0 := foldl_cost_bound lineqBitSize (2 * (n + 1)) (c.map litToCPLineq) 0
    (fun m hm => by obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hm; exact lineqBitSize_litToCPLineq lt)
  rw [List.length_map, Nat.zero_add] at h0; exact h0

private theorem cplineq_foldl_unary_map_lit {n : Nat} (c : Clause n) :
    (c.map litToCPLineq).foldl (fun acc m => acc + cplineqUnaryWeight m) 0 ≤
      c.length * (2 * (n + 1) + 1) := by
  have h0 := foldl_cost_bound cplineqUnaryWeight (2 * (n + 1) + 1) (c.map litToCPLineq) 0
    (fun m hm => by obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hm; exact cplineqUnaryWeight_litToCPLineq lt)
  rw [List.length_map, Nat.zero_add] at h0; exact h0

/-- Quantitative extension invariant certifying `b₂` extends `b₁` by `≤ L` steps, each costing
at most `C` in both binary bit size and unary weight. -/
private def RCPExtBound {n : Nat} {cnf : CNF n} (b₁ b₂ : RCPBuilder cnf) (L C : Nat) : Prop :=
  ∃ ext : List (RCPStep n), b₂.steps = b₁.steps ++ ext ∧ ext.length ≤ L ∧
    (∀ s ∈ ext, s.bitSize ≤ C ∧ s.unarySize ≤ C)

private theorem RCPExtBound.refl {n : Nat} {cnf : CNF n} (b : RCPBuilder cnf) (C : Nat) :
    RCPExtBound b b 0 C :=
  ⟨[], (List.append_nil _).symm, Nat.le_refl 0, fun _ h => by cases h⟩

private theorem RCPExtBound.of_push {n : Nat} {cnf : CNF n} {b₁ b₂ : RCPBuilder cnf}
    {s : RCPStep n} {C : Nat} (hst : b₂.steps = b₁.steps ++ [s])
    (hc : s.bitSize ≤ C ∧ s.unarySize ≤ C) : RCPExtBound b₁ b₂ 1 C :=
  ⟨[s], hst, Nat.le_refl 1, fun _ hx => (List.mem_singleton.mp hx) ▸ hc⟩

private theorem RCPExtBound.trans {n : Nat} {cnf : CNF n} {b₁ b₂ b₃ : RCPBuilder cnf}
    {L₁ L₂ C : Nat} (h₁ : RCPExtBound b₁ b₂ L₁ C) (h₂ : RCPExtBound b₂ b₃ L₂ C) :
    RCPExtBound b₁ b₃ (L₁ + L₂) C := by
  obtain ⟨e₁, he1, hl1, hc1⟩ := h₁
  obtain ⟨e₂, he2, hl2, hc2⟩ := h₂
  refine ⟨e₁ ++ e₂, by rw [he2, he1, List.append_assoc], by rw [List.length_append]; omega, ?_⟩
  intro s hs; rcases List.mem_append.mp hs with h | h; exact hc1 s h; exact hc2 s h

private theorem RCPExtBound.mono_len {n : Nat} {cnf : CNF n} {b₁ b₂ : RCPBuilder cnf}
    {L₁ L₂ C : Nat} (hL : L₁ ≤ L₂) (h : RCPExtBound b₁ b₂ L₁ C) : RCPExtBound b₁ b₂ L₂ C := by
  obtain ⟨ext, heq, hl, hc⟩ := h; exact ⟨ext, heq, Nat.le_trans hl hL, hc⟩

private theorem RCPExtBound.to_metrics {n : Nat} {cnf : CNF n} {b₁ b₂ : RCPBuilder cnf}
    {L C : Nat} (h : RCPExtBound b₁ b₂ L C) :
    b₂.steps.length ≤ b₁.steps.length + L ∧
    b₂.steps.foldl (fun acc s => acc + s.bitSize) 0 ≤
      b₁.steps.foldl (fun acc s => acc + s.bitSize) 0 + L * C ∧
    b₂.steps.foldl (fun acc s => acc + s.unarySize) 0 ≤
      b₁.steps.foldl (fun acc s => acc + s.unarySize) 0 + L * C := by
  obtain ⟨ext, heq, hl, hc⟩ := h
  refine ⟨by rw [heq, List.length_append]; omega, ?_, ?_⟩
  · rw [heq, List.foldl_append]
    have hf := foldl_cost_bound RCPStep.bitSize C ext
      (b₁.steps.foldl (fun acc s => acc + s.bitSize) 0) (fun s hs => (hc s hs).1)
    have hm := Nat.mul_le_mul_right C hl; omega
  · rw [heq, List.foldl_append]
    have hf := foldl_cost_bound RCPStep.unarySize C ext
      (b₁.steps.foldl (fun acc s => acc + s.unarySize) 0) (fun s hs => (hc s hs).2)
    have hm := Nat.mul_le_mul_right C hl; omega

private theorem RCPExtBound.exists_ext {n : Nat} {cnf : CNF n} {b₁ b₂ : RCPBuilder cnf}
    {L C : Nat} (h : RCPExtBound b₁ b₂ L C) : ∃ ext, b₂.steps = b₁.steps ++ ext :=
  let ⟨ext, heq, _⟩ := h; ⟨ext, heq⟩

private theorem RCPExtBound.mono_cost {n : Nat} {cnf : CNF n} {b₁ b₂ : RCPBuilder cnf}
    {L C₁ C₂ : Nat} (hC : C₁ ≤ C₂) (h : RCPExtBound b₁ b₂ L C₁) : RCPExtBound b₁ b₂ L C₂ := by
  obtain ⟨ext, heq, hl, hc⟩ := h
  exact ⟨ext, heq, hl, fun s hs => ⟨Nat.le_trans (hc s hs).1 hC, Nat.le_trans (hc s hs).2 hC⟩⟩

private theorem cpClauseSplitCheck_cons_append_left {n : Nat} {l : CPLineq n} {A B : CPClause n} :
    cpClauseSplitCheck (l :: A) l (A ++ B) = true :=
  (cpClauseSplitCheck_iff _ _ _).mpr fun _ hm =>
    (List.mem_cons.mp hm).elim Or.inl (fun h => Or.inr (List.mem_append_left _ h))

private theorem cpClauseSplitCheck_cons_append_right {n : Nat} {l : CPLineq n} {A B : CPClause n} :
    cpClauseSplitCheck (l :: B) l (A ++ B) = true :=
  (cpClauseSplitCheck_iff _ _ _).mpr fun _ hm =>
    (List.mem_cons.mp hm).elim Or.inl (fun h => Or.inr (List.mem_append_right _ h))

private def peelUnit (n m : Nat) : Nat :=
  4 * (n + 1) * (m + 3) + m * (2 * (n + 1) + 1) + 10

private theorem peel_mul_le (n m : Nat) :
    3 * ((n + 1) * (m + 1 + 1)) + 6 * (n + 1) ≤ 4 * (n + 1) * (m + 3) := by
  have h1 : 3 * ((n + 1) * (m + 1 + 1)) + 6 * (n + 1) = (n + 1) * (3 * (m + 1 + 1) + 6) := by
    rw [Nat.mul_left_comm 3 (n + 1), Nat.mul_comm 6 (n + 1), ← Nat.mul_add]
  have h2 : 4 * (n + 1) * (m + 3) = (n + 1) * (4 * (m + 3)) := by
    rw [Nat.mul_right_comm 4 (n + 1) (m + 3), Nat.mul_comm (4 * (m + 3)) (n + 1)]
  rw [h1, h2]
  exact Nat.mul_le_mul_left (n + 1) (by omega)

private theorem peel_single_le (n m : Nat) :
    (n + 1) * (m + 1 + 1) + 1 ≤ 4 * (n + 1) * (m + 3) := by
  have h := peel_mul_le n m
  have hpos : 1 ≤ n + 1 := Nat.succ_pos n
  omega

private def rcpPeelClause {n : Nat} {cnf : CNF n} (orig : Clause n)
    (b : RCPBuilder cnf) (idxCur : Nat) (pref rest : Clause n)
    (hcur : b.derived[idxCur]? = some (clauseToCPLineq rest :: pref.map litToCPLineq))
    (hperm : (rest ++ pref).Perm orig) :
    { p : RCPBuilder cnf × Nat //
      RCPExtBound b p.1 (2 * rest.length + 1) (peelUnit n orig.length) ∧
      p.2 < p.1.steps.length ∧
      p.1.derived[p.2]? = some (orig.map litToCPLineq) } :=
  match rest with
  | [] => by
      let target := orig.map litToCPLineq
      let s0 := RCPStep.elimContra idxCur (clauseToCPLineq []) target
      have hval : s0.isValid cnf b.derived = true := by
        dsimp only [s0, RCPStep.isValid]; rw [hcur, Bool.and_eq_true]
        refine ⟨clauseToCPLineq_nil_isContradiction, (cpClauseSplitCheck_iff _ _ _).mpr fun m hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inl rfl
        · obtain ⟨lt, hlt_mem, rfl⟩ := List.mem_map.mp hm'
          exact Or.inr (List.mem_map_of_mem (hperm.subset (List.mem_append_right [] hlt_mem)))
      obtain ⟨⟨b', idx'⟩, hst', hidx', hder'⟩ := b.push s0 hval
      have hs0 : s0.bitSize ≤ peelUnit n orig.length ∧ s0.unarySize ≤ peelUnit n orig.length := by
        dsimp only [s0, RCPStep.bitSize, RCPStep.unarySize, target, peelUnit]
        have hb0 := lineqBitSize_le_of_bound (clauseToCPLineq ([] : Clause n)) (orig.length + 1)
          (fun v => Nat.le_trans (clauseToCPLineq_coeff_le [] v) (Nat.zero_le _))
          (Nat.le_trans (clauseToCPLineq_rhs_le []) (by simp only [List.length_nil]; omega))
        have hu0 := cplineqUnaryWeight_le_of_bound (clauseToCPLineq ([] : Clause n)) (orig.length + 1)
          (fun v => Nat.le_trans (clauseToCPLineq_coeff_le [] v) (Nat.zero_le _))
          (Nat.le_trans (clauseToCPLineq_rhs_le []) (by simp only [List.length_nil]; omega))
        have hmb := cplineq_foldl_bitSize_map_lit orig
        have hmu := cplineq_foldl_unary_map_lit orig
        have hmul_b : orig.length * (2 * (n + 1)) ≤ orig.length * (2 * (n + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul_le := peel_single_le n orig.length
        omega
      refine ⟨(b', idx'), (RCPExtBound.of_push hst' hs0).mono_len (by simp),
        by rw [hst', List.length_append, List.length_singleton, hidx']; exact Nat.lt_succ_self _, hder'⟩
  | [lt] => by
      let target := orig.map litToCPLineq
      let s0 := RCPStep.weaken idxCur target
      have hval : s0.isValid cnf b.derived = true := by
        dsimp only [s0, RCPStep.isValid]; rw [hcur]
        refine (cpClauseSubset_iff _ _).mpr fun m hm => ?_
        rw [clauseToCPLineq_singleton] at hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact List.mem_map_of_mem (hperm.subset List.mem_cons_self)
        · obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hm'
          exact List.mem_map_of_mem (hperm.subset (List.mem_cons_of_mem _ hlt'))
      obtain ⟨⟨b', idx'⟩, hst', hidx', hder'⟩ := b.push s0 hval
      have hs0 : s0.bitSize ≤ peelUnit n orig.length ∧ s0.unarySize ≤ peelUnit n orig.length := by
        dsimp only [s0, RCPStep.bitSize, RCPStep.unarySize, target, peelUnit]
        have hmb := cplineq_foldl_bitSize_map_lit orig
        have hmu := cplineq_foldl_unary_map_lit orig
        have hmul_b : orig.length * (2 * (n + 1)) ≤ orig.length * (2 * (n + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      refine ⟨(b', idx'), (RCPExtBound.of_push hst' hs0).mono_len (by simp),
        by rw [hst', List.length_append, List.length_singleton, hidx']; exact Nat.lt_succ_self _, hder'⟩
  | lt :: r :: rs' => by
      have horig_len : (lt :: r :: rs').length + pref.length = orig.length := by
        rw [← List.length_append]; exact hperm.length_eq
      let q := litToCPLineq lt
      let s1 := RCPStep.axSplit q
      obtain ⟨⟨b1, idx1⟩, hst1, _, hder1⟩ := b.push s1 rfl
      have hcur1 := b.get_mono hst1 hcur
      let s2 := RCPStep.add idxCur idx1 (clauseToCPLineq (lt :: r :: rs')) (negSlab q)
        (q :: pref.map litToCPLineq)
      have hval2 : s2.isValid cnf b1.derived = true := by
        dsimp only [s2, RCPStep.isValid]; rw [hcur1, hder1, Bool.and_eq_true]
        refine ⟨(cpClauseSplitCheck_iff _ _ _).mpr fun m hm =>
            (List.mem_cons.mp hm).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)),
          (cpClauseSplitCheck_iff _ _ _).mpr fun m hm =>
            (List.mem_cons.mp hm).elim (fun h => h ▸ Or.inr List.mem_cons_self)
              (fun h => (List.mem_singleton.mp h) ▸ Or.inl rfl)⟩
      obtain ⟨⟨b2, idx2⟩, hst2, _, hder2⟩ := b1.push s2 hval2
      have hder2' : b2.derived[idx2]? =
          some (clauseToCPLineq (r :: rs') :: (lt :: pref).map litToCPLineq) := by
        rw [hder2]; dsimp only [s2, RCPStep.clause, q]
        rw [clauseToCPLineq_cons_add_negLit lt (r :: rs'), List.map_cons]
      have hperm' : ((r :: rs') ++ (lt :: pref)).Perm orig := by
        have hmid : (lt :: (r :: rs')) ++ pref = lt :: ((r :: rs') ++ pref) := rfl
        have hsw : (lt :: ((r :: rs') ++ pref)).Perm ((r :: rs') ++ (lt :: pref)) :=
          (List.perm_middle (l₁ := r :: rs') (l₂ := pref) (a := lt)).symm
        exact hsw.symm.trans (hmid ▸ hperm)
      let recRes := rcpPeelClause orig b2 idx2 (lt :: pref) (r :: rs') hder2' hperm'
      have hs1 : s1.bitSize ≤ peelUnit n orig.length ∧ s1.unarySize ≤ peelUnit n orig.length := by
        dsimp only [s1, RCPStep.bitSize, RCPStep.unarySize, q, peelUnit]; rw [negSlab_litToCPLineq]
        have ha := lineqBitSize_litToCPLineq lt; have hb := lineqBitSize_litToCPLineq (negLit lt)
        have hc := cplineqUnaryWeight_litToCPLineq lt; have hd := cplineqUnaryWeight_litToCPLineq (negLit lt)
        have hm := Nat.le_mul_of_pos_right (4 * (n + 1)) (show 1 ≤ orig.length + 3 by omega)
        omega
      have hs2 : s2.bitSize ≤ peelUnit n orig.length ∧ s2.unarySize ≤ peelUnit n orig.length := by
        have horig : (lt :: r :: rs').length ≤ orig.length := by
          simp only [List.length_cons] at horig_len ⊢; omega
        have hco : ∀ v, ((clauseToCPLineq (lt :: r :: rs')).coeffs v).natAbs ≤ orig.length :=
          fun v => Nat.le_trans (clauseToCPLineq_coeff_le _ v) horig
        have hrh : (clauseToCPLineq (lt :: r :: rs')).rhs.natAbs ≤ orig.length + 1 :=
          Nat.le_trans (clauseToCPLineq_rhs_le _) (by omega)
        have hco2 : ∀ v, (((clauseToCPLineq (lt :: r :: rs')).add (negSlab q)).coeffs v).natAbs ≤ orig.length :=
          fun v => by
            dsimp only [q]; rw [clauseToCPLineq_cons_add_negLit]
            exact Nat.le_trans (clauseToCPLineq_coeff_le _ v) (by simp only [List.length_cons] at horig ⊢; omega)
        have hrh2 : ((clauseToCPLineq (lt :: r :: rs')).add (negSlab q)).rhs.natAbs ≤ orig.length + 1 := by
          dsimp only [q]; rw [clauseToCPLineq_cons_add_negLit]
          exact Nat.le_trans (clauseToCPLineq_rhs_le _) (by simp only [List.length_cons] at horig ⊢; omega)
        have hb1 := lineqBitSize_le_of_bound (clauseToCPLineq (lt :: r :: rs')) (orig.length + 1)
          (fun v => by have := hco v; omega) hrh
        have hu1 := cplineqUnaryWeight_le_of_bound (clauseToCPLineq (lt :: r :: rs')) (orig.length + 1)
          (fun v => by have := hco v; omega) hrh
        have hb2 : lineqBitSize (negSlab (litToCPLineq lt)) ≤ 2 * (n + 1) := by
          rw [negSlab_litToCPLineq]; exact lineqBitSize_litToCPLineq (negLit lt)
        have hu2 : cplineqUnaryWeight (negSlab (litToCPLineq lt)) ≤ 2 * (n + 1) + 1 := by
          rw [negSlab_litToCPLineq]; exact cplineqUnaryWeight_litToCPLineq (negLit lt)
        have hb3 := lineqBitSize_le_of_bound
          ((clauseToCPLineq (lt :: r :: rs')).add (negSlab (litToCPLineq lt)))
          (orig.length + 1) (fun v => by have := hco2 v; dsimp only [q] at this; omega)
          (by dsimp only [q] at hrh2; exact hrh2)
        have hu3 := cplineqUnaryWeight_le_of_bound
          ((clauseToCPLineq (lt :: r :: rs')).add (negSlab (litToCPLineq lt)))
          (orig.length + 1) (fun v => by have := hco2 v; dsimp only [q] at this; omega)
          (by dsimp only [q] at hrh2; exact hrh2)
        have hb4 := lineqBitSize_litToCPLineq lt
        have hu4 := cplineqUnaryWeight_litToCPLineq lt
        have hm_pref_b := cplineq_foldl_bitSize_map_lit pref
        have hm_pref_u := cplineq_foldl_unary_map_lit pref
        have hm_orig_b : pref.length * (2 * (n + 1)) ≤ orig.length * (2 * (n + 1) + 1) :=
          Nat.mul_le_mul (by simp only [List.length_cons] at horig_len; omega) (by omega)
        have hm_orig_u : pref.length * (2 * (n + 1) + 1) ≤ orig.length * (2 * (n + 1) + 1) :=
          Nat.mul_le_mul_right _ (by simp only [List.length_cons] at horig_len; omega)
        have hmul_c := peel_mul_le n orig.length
        dsimp only [s2, RCPStep.bitSize, RCPStep.unarySize, List.foldl_cons, q, peelUnit]
        rw [foldl_add_const_eq lineqBitSize (pref.map litToCPLineq) (0 + lineqBitSize (litToCPLineq lt)),
          foldl_add_const_eq cplineqUnaryWeight (pref.map litToCPLineq) (0 + cplineqUnaryWeight (litToCPLineq lt))]
        omega
      have htot : RCPExtBound b recRes.1.1 (2 * (lt :: r :: rs').length + 1) (peelUnit n orig.length) :=
        (((RCPExtBound.of_push hst1 hs1).trans (RCPExtBound.of_push hst2 hs2)).trans recRes.2.1).mono_len
          (by simp only [List.length_cons]; omega)
      exact ⟨recRes.1, htot, recRes.2.2.1, recRes.2.2.2⟩
termination_by rest.length

private theorem mul_pow_add (p q : Nat) {a b c d Z : Nat}
    (h1 : a ≤ b * Z ^ p) (h2 : c ≤ d * Z ^ q) :
    a * c ≤ (b * d) * Z ^ (p + q) := by
  have h := Nat.mul_le_mul h1 h2
  have heq : (b * Z ^ p) * (d * Z ^ q) = (b * d) * Z ^ (p + q) := by
    rw [Nat.mul_assoc b, Nat.mul_left_comm (Z ^ p) d, ← Nat.mul_assoc b d, ← Nat.pow_add]
  omega

/-! ### Part 3B: `Res(k) ≤_p R(CP)` and `DAGRes ≤_p R(CP)` -/

/-- Encode a conjunctive term `t : ResKTerm n` (`⋀_{lt ∈ t} lt`) as the single linear inequality
`∑_{lt ∈ t} L(lt) ≥ |t|`, where `L(x_v) = x_v` and `L(¬x_v) = 1 - x_v`. -/
def termToCPLineq {n : Nat} : ResKTerm n → CPLineq n
  | [] => .zero n
  | lt :: lts => (litToCPLineq lt).add (termToCPLineq lts)

/-- Encode a DNF line `F : ResKDNF n` as a `CPClause n` via `termToCPLineq`. -/
def dnfToCPClause {n : Nat} (F : ResKDNF n) : CPClause n :=
  F.map termToCPLineq

private theorem cplineq_add_zero_local {n : Nat} (p : CPLineq n) : p.add (.zero n) = p :=
  cplineq_ext (fun _ => by dsimp only [CPLineq.add, CPLineq.zero]; omega)
    (by dsimp only [CPLineq.add, CPLineq.zero]; omega)

private theorem cplineq_add_comm_local {n : Nat} (p q : CPLineq n) : p.add q = q.add p :=
  cplineq_ext (fun _ => by dsimp only [CPLineq.add]; omega) (by dsimp only [CPLineq.add]; omega)

private theorem cplineq_add_assoc_local {n : Nat} (p q r : CPLineq n) : (p.add q).add r = p.add (q.add r) :=
  cplineq_ext (fun _ => by dsimp only [CPLineq.add]; omega) (by dsimp only [CPLineq.add]; omega)

private theorem cplineq_add_zero_left_local {n : Nat} (p : CPLineq n) : (CPLineq.zero n).add p = p := by
  rw [cplineq_add_comm_local]; exact cplineq_add_zero_local p

/-- `termToCPLineq` on a singleton term `[lt]` is syntactically `litToCPLineq lt`. -/
@[simp] theorem termToCPLineq_singleton {n : Nat} (lt : Lit n) : termToCPLineq [lt] = litToCPLineq lt :=
  cplineq_add_zero_local _

/-- `termToCPLineq` distributes additively over list append. -/
theorem termToCPLineq_append {n : Nat} :
    ∀ (t₁ t₂ : ResKTerm n), termToCPLineq (t₁ ++ t₂) = (termToCPLineq t₁).add (termToCPLineq t₂)
  | [], _ => by dsimp only [List.nil_append, termToCPLineq]; exact (cplineq_add_zero_left_local _).symm
  | _ :: lts, t₂ => by
      dsimp only [List.cons_append, termToCPLineq]; rw [termToCPLineq_append lts t₂, cplineq_add_assoc_local]

/-- `dnfToCPClause (clauseToDNF c)` equals `c.map litToCPLineq`. -/
theorem dnfToCPClause_clauseToDNF {n : Nat} (c : Clause n) :
    dnfToCPClause (clauseToDNF c) = c.map litToCPLineq := by
  dsimp only [dnfToCPClause, clauseToDNF]; rw [List.map_map]
  congr 1; funext lt; exact termToCPLineq_singleton lt

private theorem termToCPLineq_coeff_le {n : Nat} :
    ∀ (t : ResKTerm n) (v : Fin n), ((termToCPLineq t).coeffs v).natAbs ≤ t.length
  | [], _ => Nat.zero_le _
  | lt :: lts, v => by
      dsimp only [termToCPLineq, CPLineq.add, List.length_cons]
      have h1 := litToCPLineq_coeff_le lt v; have ih := termToCPLineq_coeff_le lts v; omega

private theorem termToCPLineq_rhs_le {n : Nat} : ∀ (t : ResKTerm n), (termToCPLineq t).rhs.natAbs ≤ t.length
  | [] => Nat.zero_le _
  | lt :: lts => by
      dsimp only [termToCPLineq, CPLineq.add, List.length_cons]
      have h1 := litToCPLineq_rhs_le lt; have ih := termToCPLineq_rhs_le lts; omega

/-- Box inequality cancelling a single literal indicator over `{0,1}ⁿ`. -/
private def boxCancelLineq {n : Nat} (lt : Lit n) : CPLineq n :=
  if lt.sign then spBoxUpper lt.var else spBoxNonneg lt.var

/-- `RCPStep` deriving `[boxCancelLineq lt]`. -/
private def boxCancelStep {n : Nat} (lt : Lit n) : RCPStep n :=
  if lt.sign then .axUpper lt.var else .axNonneg lt.var

private theorem boxCancelStep_clause {n : Nat} (lt : Lit n) :
    (boxCancelStep lt).clause = [boxCancelLineq lt] := by
  cases h : lt.sign <;> simp only [boxCancelStep, boxCancelLineq, h] <;> rfl

private theorem boxCancelStep_valid {n : Nat} (cnf : CNF n) (prev : List (CPClause n)) (lt : Lit n) :
    (boxCancelStep lt).isValid cnf prev = true := by
  cases h : lt.sign <;> simp only [boxCancelStep, h] <;> rfl

private theorem lit_add_boxCancel {n : Nat} (lt : Lit n) :
    (litToCPLineq lt).add (boxCancelLineq lt) = CPLineq.zero n := by
  apply cplineq_ext
  · intro v
    dsimp only [CPLineq.add, litToCPLineq, boxCancelLineq, spBoxUpper, spBoxNonneg, CPLineq.zero]
    by_cases hv : v = lt.var
    · subst hv; cases lt.sign <;> simp
    · cases lt.sign <;> simp [hv, Ne.symm hv]
  · dsimp only [CPLineq.add, litToCPLineq, boxCancelLineq, spBoxUpper, spBoxNonneg, CPLineq.zero]
    cases lt.sign <;> rfl

/-- Unified per-inequality binary and unary cost ceiling for the `Res(k) ≤_p R(CP)` simulation. -/
private def resKLineqCeil (n M : Nat) : Nat := (n + 1) * (2 * M + 2) + 1

/-- Unified per-step binary and unary cost ceiling for the `Res(k) ≤_p R(CP)` simulation. -/
private def resKSimUnit (n M : Nat) : Nat :=
  4 * (n + 1) * (M + 3) + (4 * M + 4) * resKLineqCeil n M + 20

private def CostBoundedLineq (n M : Nat) (l : CPLineq n) : Prop :=
  lineqBitSize l ≤ resKLineqCeil n M ∧ cplineqUnaryWeight l ≤ resKLineqCeil n M

private theorem costBounded_of_bound {n M : Nat} (l : CPLineq n)
    (hc : ∀ v, (l.coeffs v).natAbs ≤ 2 * M + 1) (hr : l.rhs.natAbs ≤ 2 * M + 1) :
    CostBoundedLineq n M l := by
  have hb := lineqBitSize_le_of_bound l (2 * M + 1) hc hr
  have hu := cplineqUnaryWeight_le_of_bound l (2 * M + 1) hc hr
  have h12 : 2 * M + 1 + 1 = 2 * M + 2 := by omega
  rw [h12] at hb hu
  exact ⟨by dsimp only [resKLineqCeil]; omega, by dsimp only [resKLineqCeil]; exact hu⟩

private theorem costBounded_term {n M : Nat} (t : ResKTerm n) (ht : t.length ≤ 2 * M) :
    CostBoundedLineq n M (termToCPLineq t) :=
  costBounded_of_bound (termToCPLineq t)
    (fun v => Nat.le_trans (termToCPLineq_coeff_le t v) (by omega))
    (Nat.le_trans (termToCPLineq_rhs_le t) (by omega))

private theorem costBounded_lit {n M : Nat} (lt : Lit n) :
    CostBoundedLineq n M (litToCPLineq lt) :=
  costBounded_of_bound (litToCPLineq lt)
    (fun v => Nat.le_trans (litToCPLineq_coeff_le lt v) (by omega))
    (Nat.le_trans (litToCPLineq_rhs_le lt) (by omega))

private theorem costBounded_boxCancel {n M : Nat} (lt : Lit n) :
    CostBoundedLineq n M (boxCancelLineq lt) :=
  costBounded_of_bound (boxCancelLineq lt)
    (fun v => by
      dsimp only [boxCancelLineq, spBoxUpper, spBoxNonneg]
      cases lt.sign <;> by_cases hv : v = lt.var <;> simp [hv])
    (by
      dsimp only [boxCancelLineq, spBoxUpper, spBoxNonneg]
      cases h : lt.sign
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
      · simp only [↓reduceIte]; change (1 : Nat) ≤ 2 * M + 1; omega)

private theorem boxCancelStep_cost_le {n M : Nat} (lt : Lit n) :
    (boxCancelStep lt).bitSize ≤ resKSimUnit n M ∧
    (boxCancelStep lt).unarySize ≤ resKSimUnit n M := by
  obtain ⟨hb, hu⟩ := costBounded_boxCancel (M := M) lt
  have h2 : resKLineqCeil n M ≤ (4 * M + 4) * resKLineqCeil n M :=
    Nat.le_mul_of_pos_left _ (by omega)
  cases h : lt.sign <;>
    simp only [boxCancelLineq, boxCancelStep, h, Bool.false_eq_true, ↓reduceIte,
      RCPStep.bitSize, RCPStep.unarySize, resKSimUnit] at hb hu ⊢ <;>
    omega

private theorem resKSim_weaken_le {n M : Nat} (idx : Nat) (Γ : CPClause n)
    (hlen : Γ.length ≤ 4 * M + 4) (hG : ∀ m ∈ Γ, CostBoundedLineq n M m) :
    (RCPStep.weaken idx Γ).bitSize ≤ resKSimUnit n M ∧
    (RCPStep.weaken idx Γ).unarySize ≤ resKSimUnit n M := by
  have hfb := foldl_cost_bound lineqBitSize (resKLineqCeil n M) Γ 0 (fun m hm => (hG m hm).1)
  have hfu := foldl_cost_bound cplineqUnaryWeight (resKLineqCeil n M) Γ 0 (fun m hm => (hG m hm).2)
  have hm := Nat.mul_le_mul_right (resKLineqCeil n M) hlen
  dsimp only [RCPStep.bitSize, RCPStep.unarySize, resKSimUnit]; omega

private theorem resKSim_add_le {n M : Nat} (i₁ i₂ : Nat) (l₁ l₂ : CPLineq n) (Γ : CPClause n)
    (h1 : CostBoundedLineq n M l₁) (h2 : CostBoundedLineq n M l₂)
    (h3 : CostBoundedLineq n M (l₁.add l₂))
    (hlen : Γ.length ≤ 4 * M) (hG : ∀ m ∈ Γ, CostBoundedLineq n M m) :
    (RCPStep.add i₁ i₂ l₁ l₂ Γ).bitSize ≤ resKSimUnit n M ∧
    (RCPStep.add i₁ i₂ l₁ l₂ Γ).unarySize ≤ resKSimUnit n M := by
  have hfb := foldl_cost_bound lineqBitSize (resKLineqCeil n M) Γ 0 (fun m hm => (hG m hm).1)
  have hfu := foldl_cost_bound cplineqUnaryWeight (resKLineqCeil n M) Γ 0 (fun m hm => (hG m hm).2)
  have hm : 3 * resKLineqCeil n M + Γ.length * resKLineqCeil n M ≤ (4 * M + 4) * resKLineqCeil n M := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  dsimp only [RCPStep.bitSize, RCPStep.unarySize, resKSimUnit]
  have ⟨_, _⟩ := h1; have ⟨_, _⟩ := h2; have ⟨_, _⟩ := h3; omega

private theorem resKSim_cut_le {n M : Nat} (i₁ i₂ : Nat) (q : CPLineq n) (Γ : CPClause n)
    (hq : CostBoundedLineq n M q) (hnq : CostBoundedLineq n M (negSlab q))
    (hlen : Γ.length ≤ 4 * M) (hG : ∀ m ∈ Γ, CostBoundedLineq n M m) :
    (RCPStep.cut i₁ i₂ q Γ).bitSize ≤ resKSimUnit n M ∧
    (RCPStep.cut i₁ i₂ q Γ).unarySize ≤ resKSimUnit n M := by
  have hfb := foldl_cost_bound lineqBitSize (resKLineqCeil n M) Γ 0 (fun m hm => (hG m hm).1)
  have hfu := foldl_cost_bound cplineqUnaryWeight (resKLineqCeil n M) Γ 0 (fun m hm => (hG m hm).2)
  have hm : 2 * resKLineqCeil n M + Γ.length * resKLineqCeil n M ≤ (4 * M + 4) * resKLineqCeil n M := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  dsimp only [RCPStep.bitSize, RCPStep.unarySize, resKSimUnit]
  have ⟨_, _⟩ := hq; have ⟨_, _⟩ := hnq; omega

/-- Constructively remove the first occurrence of literal `lt₀` from `t`. -/
private def splitFirstLit {n : Nat} (lt₀ : Lit n) : ResKTerm n → ResKTerm n
  | [] => []
  | lt :: ls => if lt == lt₀ then ls else lt :: splitFirstLit lt₀ ls

private theorem termToCPLineq_splitFirstLit {n : Nat} (lt₀ : Lit n) :
    ∀ (t : ResKTerm n), lt₀ ∈ t →
      (splitFirstLit lt₀ t).length + 1 = t.length ∧
      termToCPLineq t = (litToCPLineq lt₀).add (termToCPLineq (splitFirstLit lt₀ t))
  | [], h => by cases h
  | lt :: ls, h => by
      dsimp only [splitFirstLit]
      split_ifs with heq
      · have hlt : lt = lt₀ := of_decide_eq_true heq; subst hlt; exact ⟨rfl, rfl⟩
      · have hmem : lt₀ ∈ ls := by
          rcases List.mem_cons.mp h with rfl | hm
          · exact absurd (decide_eq_true rfl) heq
          · exact hm
        obtain ⟨hl, ht⟩ := termToCPLineq_splitFirstLit lt₀ ls hmem
        refine ⟨by dsimp only [List.length_cons]; omega, ?_⟩
        dsimp only [termToCPLineq]
        rw [ht, ← cplineq_add_assoc_local, cplineq_add_comm_local (litToCPLineq lt) (litToCPLineq lt₀),
          cplineq_add_assoc_local]

/-- Constructively pick a term `s ∈ F` satisfying `termSubBool s t = true` when one exists. -/
private def pickSubTerm {n : Nat} (t : ResKTerm n) : ResKDNF n → ResKTerm n
  | [] => []
  | s :: ss => if termSubBool s t then s else pickSubTerm t ss

private theorem pickSubTerm_spec {n : Nat} (t : ResKTerm n) :
    ∀ F : ResKDNF n, (∃ s ∈ F, termSubBool s t = true) →
      pickSubTerm t F ∈ F ∧ termSubBool (pickSubTerm t F) t = true
  | [], ⟨_, h, _⟩ => by cases h
  | s :: ss, hex => by
      dsimp only [pickSubTerm]
      split_ifs with hsub
      · exact ⟨List.mem_cons_self, hsub⟩
      · have hex' : ∃ x ∈ ss, termSubBool x t = true := by
          obtain ⟨x, hx, hxs⟩ := hex
          rcases List.mem_cons.mp hx with rfl | hm; exact absurd hxs hsub; exact ⟨x, hm, hxs⟩
        obtain ⟨hmem, hst⟩ := pickSubTerm_spec t ss hex'
        exact ⟨List.mem_cons_of_mem _ hmem, hst⟩

/-- Strip all literals of `rem` from `(p.add (termToCPLineq rem)) :: Γ` using box axioms. -/
private def rcpCancelTermList {n : Nat} {cnf : CNF n} (M : Nat)
    (b : RCPBuilder cnf) (idxCur : Nat) (p : CPLineq n) (Γ : CPClause n)
    (hp : (∀ v, (p.coeffs v).natAbs ≤ 1) ∧ p.rhs.natAbs ≤ 1)
    (hGLen : Γ.length ≤ 4 * M) (hG : ∀ m ∈ Γ, CostBoundedLineq n M m) :
    ∀ (rem : ResKTerm n),
      rem.length + 1 ≤ 2 * M + 1 →
      b.derived[idxCur]? = some (p.add (termToCPLineq rem) :: Γ) →
      { pr : RCPBuilder cnf × Nat //
        RCPExtBound b pr.1 (2 * rem.length) (resKSimUnit n M) ∧
        pr.2 < pr.1.steps.length ∧
        pr.1.derived[pr.2]? = some (p :: Γ) }
  | [], _, hcur => by
      rw [termToCPLineq, cplineq_add_zero_local] at hcur
      have hlt : idxCur < b.steps.length := by
        rw [← List.length_map (f := RCPStep.clause)]
        exact (List.getElem?_eq_some_iff.mp hcur).1
      exact ⟨(b, idxCur), RCPExtBound.refl b _, hlt, hcur⟩
  | lt :: rem', hlen, hcur => by
      let sBox := boxCancelStep lt
      obtain ⟨⟨b1, idxBox⟩, hst1, _, hderBox⟩ := b.push sBox (boxCancelStep_valid cnf b.derived lt)
      rw [boxCancelStep_clause] at hderBox
      have hcur1 : b1.derived[idxCur]? = some (p.add (termToCPLineq (lt :: rem')) :: Γ) :=
        b.get_mono hst1 hcur
      let curQ := p.add (termToCPLineq (lt :: rem'))
      let nextQ := p.add (termToCPLineq rem')
      have hadd_eq : curQ.add (boxCancelLineq lt) = nextQ := by
        dsimp only [curQ, nextQ, termToCPLineq]
        rw [cplineq_add_assoc_local p, cplineq_add_assoc_local (litToCPLineq lt),
          cplineq_add_comm_local (termToCPLineq rem') (boxCancelLineq lt),
          ← cplineq_add_assoc_local (litToCPLineq lt), lit_add_boxCancel, cplineq_add_zero_left_local]
      let sAdd := RCPStep.add idxCur idxBox curQ (boxCancelLineq lt) Γ
      have hAddVal : sAdd.isValid cnf b1.derived = true := by
        dsimp only [sAdd, RCPStep.isValid]; rw [hcur1, hderBox, Bool.and_eq_true]
        exact ⟨(cpClauseSplitCheck_iff _ _ _).mpr fun m hm => (List.mem_cons.mp hm).elim Or.inl Or.inr,
          (cpClauseSplitCheck_iff _ _ _).mpr fun m hm => (List.mem_singleton.mp hm) ▸ Or.inl rfl⟩
      obtain ⟨⟨b2, idx2⟩, hst2, _, hder2⟩ := b1.push sAdd hAddVal
      dsimp only [sAdd, RCPStep.clause] at hder2; rw [hadd_eq] at hder2
      have hcb_u : ∀ u : ResKTerm n, u.length + 1 ≤ 2 * M + 1 →
          CostBoundedLineq n M (p.add (termToCPLineq u)) := fun u hu =>
        costBounded_of_bound _
          (fun v => by dsimp only [CPLineq.add]; have h1 := hp.1 v; have h2 := termToCPLineq_coeff_le u v; omega)
          (by dsimp only [CPLineq.add]; have h1 := hp.2; have h2 := termToCPLineq_rhs_le u; omega)
      have haddB := resKSim_add_le idxCur idxBox curQ (boxCancelLineq lt) Γ
        (hcb_u (lt :: rem') hlen) (costBounded_boxCancel lt)
        (hadd_eq ▸ hcb_u rem' (by dsimp only [List.length_cons] at hlen; omega)) hGLen hG
      have recRes := rcpCancelTermList M b2 idx2 p Γ hp hGLen hG rem'
        (by dsimp only [List.length_cons] at hlen; omega) hder2
      have stepRes := (RCPExtBound.of_push hst1 (boxCancelStep_cost_le lt)).trans
        (RCPExtBound.of_push hst2 haddB)
      refine ⟨recRes.1, (stepRes.trans recRes.2.1).mono_len (by dsimp only [List.length_cons]; omega),
        recRes.2.2.1, recRes.2.2.2⟩

/-- Derive `litToCPLineq lt :: Γ` from `termToCPLineq t :: Γ` whenever `lt ∈ t`. -/
private def rcpExtractLit {n : Nat} {cnf : CNF n} (M : Nat)
    (b : RCPBuilder cnf) (idxT : Nat) (t : ResKTerm n) (Γ : CPClause n)
    (htLen : t.length ≤ 2 * M) (hGLen : Γ.length ≤ 4 * M)
    (hG : ∀ m ∈ Γ, CostBoundedLineq n M m)
    (ht : b.derived[idxT]? = some (termToCPLineq t :: Γ)) (lt : Lit n) (hlt : lt ∈ t) :
    { pr : RCPBuilder cnf × Nat //
      RCPExtBound b pr.1 (2 * t.length) (resKSimUnit n M) ∧
      pr.2 < pr.1.steps.length ∧ pr.1.derived[pr.2]? = some (litToCPLineq lt :: Γ) } := by
  let rest := splitFirstLit lt t
  have hsp := termToCPLineq_splitFirstLit lt t hlt
  have hcur : b.derived[idxT]? = some ((litToCPLineq lt).add (termToCPLineq rest) :: Γ) := by
    rw [← hsp.2]; exact ht
  have res := rcpCancelTermList M b idxT (litToCPLineq lt) Γ
    ⟨litToCPLineq_coeff_le lt, litToCPLineq_rhs_le lt⟩ hGLen hG rest
    (by dsimp only [rest]; omega) hcur
  exact ⟨res.1, res.2.1.mono_len (by dsimp only [rest]; omega), res.2.2.1, res.2.2.2⟩

/-- Synthesize `termToCPLineq s :: Γ` from `termToCPLineq t :: Γ` whenever `∀ lt ∈ s, lt ∈ t`. -/
private def rcpBuildTerm {n : Nat} {cnf : CNF n} (M : Nat)
    (b : RCPBuilder cnf) (idxT : Nat) (t : ResKTerm n) (Γ : CPClause n)
    (htLen : t.length ≤ 2 * M) (hGLen : Γ.length ≤ 2 * M)
    (hG : ∀ m ∈ Γ, CostBoundedLineq n M m)
    (ht : b.derived[idxT]? = some (termToCPLineq t :: Γ)) :
    ∀ (s : ResKTerm n), s.length ≤ 2 * M → (∀ lt ∈ s, lt ∈ t) →
      { pr : RCPBuilder cnf × Nat //
        RCPExtBound b pr.1 ((s.length + 1) * (2 * t.length + 2)) (resKSimUnit n M) ∧
        pr.2 < pr.1.steps.length ∧ pr.1.derived[pr.2]? = some (termToCPLineq s :: Γ) }
  | [], _, _ => by
      have hcur : b.derived[idxT]? = some ((CPLineq.zero n).add (termToCPLineq t) :: Γ) := by
        rw [cplineq_add_zero_left_local]; exact ht
      have res := rcpCancelTermList M b idxT (.zero n) Γ
        ⟨fun _ => Nat.zero_le _, Nat.zero_le _⟩ (by omega) hG t (by omega) hcur
      exact ⟨res.1, res.2.1.mono_len (by dsimp only [List.length_nil]; omega), res.2.2.1, res.2.2.2⟩
  | lt :: s', hsLen, hsub => by
      have recS := rcpBuildTerm M b idxT t Γ htLen hGLen hG ht s'
        (by dsimp only [List.length_cons] at hsLen; omega)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      have hT1 : recS.1.1.derived[idxT]? = some (termToCPLineq t :: Γ) :=
        b.get_mono recS.2.1.exists_ext.choose_spec ht
      have extL := rcpExtractLit M recS.1.1 idxT t Γ htLen (by omega) hG hT1 lt
        (hsub lt List.mem_cons_self)
      have hS1 : extL.1.1.derived[recS.1.2]? = some (termToCPLineq s' :: Γ) :=
        recS.1.1.get_mono extL.2.1.exists_ext.choose_spec recS.2.2.2
      let qL := litToCPLineq lt
      let qS := termToCPLineq s'
      let sAdd := RCPStep.add extL.1.2 recS.1.2 qL qS (Γ ++ Γ)
      have hAddVal : sAdd.isValid cnf extL.1.1.derived = true := by
        dsimp only [sAdd, RCPStep.isValid]; rw [extL.2.2.2, hS1, Bool.and_eq_true]
        exact ⟨cpClauseSplitCheck_cons_append_left, cpClauseSplitCheck_cons_append_right⟩
      obtain ⟨⟨b3, idx3⟩, hst3, _, hder3⟩ := extL.1.1.push sAdd hAddVal
      let sWk := RCPStep.weaken idx3 (termToCPLineq (lt :: s') :: Γ)
      have hWkVal : sWk.isValid cnf b3.derived = true := by
        dsimp only [sWk, RCPStep.isValid]; rw [hder3]
        dsimp only [sAdd, RCPStep.clause, qL, qS, termToCPLineq]
        refine (cpClauseSubset_iff _ _).mpr fun m hm => ?_
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact List.mem_cons_self
        · rcases List.mem_append.mp hm' with h | h <;> exact List.mem_cons_of_mem _ h
      obtain ⟨⟨b4, idx4⟩, hst4, hidx4, hder4⟩ := b3.push sWk hWkVal
      have hGG : ∀ m ∈ Γ ++ Γ, CostBoundedLineq n M m := fun m hm => by
        rcases List.mem_append.mp hm with h | h <;> exact hG m h
      have hqLS := costBounded_term (n := n) (M := M) (lt :: s') hsLen
      have haddB := resKSim_add_le (M := M) extL.1.2 recS.1.2 qL qS (Γ ++ Γ)
        (costBounded_lit lt)
        (costBounded_term (M := M) s' (by dsimp only [List.length_cons] at hsLen; omega))
        hqLS (by rw [List.length_append]; omega) hGG
      have hwkB := resKSim_weaken_le (M := M) idx3 (termToCPLineq (lt :: s') :: Γ)
        (by dsimp only [List.length_cons]; omega)
        (fun m hm => by rcases List.mem_cons.mp hm with rfl | h; exact hqLS; exact hG m h)
      have htot := ((recS.2.1.trans extL.2.1).trans (RCPExtBound.of_push hst3 haddB)).trans
        (RCPExtBound.of_push hst4 hwkB)
      have hlen_le : (s'.length + 1) * (2 * t.length + 2) + 2 * t.length + 1 + 1 ≤
          ((lt :: s').length + 1) * (2 * t.length + 2) := by
        dsimp only [List.length_cons]; rw [Nat.add_mul (s'.length + 1) 1, Nat.one_mul]; omega
      refine ⟨(b4, idx4), htot.mono_len hlen_le,
        by rw [hst4, List.length_append, List.length_singleton, hidx4]; exact Nat.lt_succ_self _, hder4⟩

/-- Transform `todo.map termToCPLineq ++ dnfToCPClause F` into `dnfToCPClause F` by term subsumption. -/
private def rcpWeakenDNF {n : Nat} {cnf : CNF n} (M : Nat) (F : ResKDNF n)
    (hFLen : F.length ≤ M) (hFT : ∀ s ∈ F, s.length ≤ M) :
    ∀ (todo : ResKDNF n) (b : RCPBuilder cnf) (idxCur : Nat),
      todo.length ≤ M → (∀ t ∈ todo, t.length ≤ M) →
      (∀ t ∈ todo, ∃ s ∈ F, termSubBool s t = true) →
      b.derived[idxCur]? = some (todo.map termToCPLineq ++ dnfToCPClause F) →
      { pr : RCPBuilder cnf × Nat //
        RCPExtBound b pr.1 (todo.length * (5 * (M + 2) ^ 2)) (resKSimUnit n M) ∧
        pr.2 < pr.1.steps.length ∧ pr.1.derived[pr.2]? = some (dnfToCPClause F) }
  | [], b, idxCur, _, _, _, hcur => by
      simp only [List.map_nil, List.nil_append] at hcur
      have hlt : idxCur < b.steps.length := by
        rw [← List.length_map (f := RCPStep.clause)]
        exact (List.getElem?_eq_some_iff.mp hcur).1
      exact ⟨(b, idxCur), by simpa only [List.length_nil, Nat.zero_mul] using RCPExtBound.refl b _,
        hlt, hcur⟩
  | t :: todo', b, idxCur, htodoLen, htodoT, hsub, hcur => by
      let s := pickSubTerm t F
      have hsSpec := pickSubTerm_spec t F (hsub t List.mem_cons_self)
      let Γ := todo'.map termToCPLineq ++ dnfToCPClause F
      have hGLen : Γ.length ≤ 2 * M := by
        dsimp only [Γ, dnfToCPClause]
        rw [List.length_append, List.length_map, List.length_map]
        dsimp only [List.length_cons] at htodoLen
        omega
      have hG : ∀ m ∈ Γ, CostBoundedLineq n M m := fun m hm => by
        rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
          exact costBounded_term u (Nat.le_trans (htodoT u (List.mem_cons_of_mem _ hu)) (by omega))
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
          exact costBounded_term u (Nat.le_trans (hFT u hu) (by omega))
      have buildRes := rcpBuildTerm M b idxCur t Γ
        (Nat.le_trans (htodoT t List.mem_cons_self) (by omega)) hGLen hG hcur s
        (Nat.le_trans (hFT s hsSpec.1) (by omega)) (termSubBool_eq_true_iff.mp hsSpec.2)
      let sWk := RCPStep.weaken buildRes.1.2 Γ
      have hWkVal : sWk.isValid cnf buildRes.1.1.derived = true := by
        dsimp only [sWk, RCPStep.isValid]; rw [buildRes.2.2.2]
        refine (cpClauseSubset_iff _ _).mpr fun m hm => ?_
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact List.mem_append_right _ (List.mem_map_of_mem hsSpec.1)
        · exact hm'
      obtain ⟨⟨b2, idx2⟩, hst2, _, hder2⟩ := buildRes.1.1.push sWk hWkVal
      have hwkB := resKSim_weaken_le (M := M) buildRes.1.2 Γ (by omega) hG
      have recRes := rcpWeakenDNF M F hFLen hFT todo' b2 idx2
        (by dsimp only [List.length_cons] at htodoLen; omega)
        (fun u hu => htodoT u (List.mem_cons_of_mem _ hu))
        (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) hder2
      have hs_bound : (s.length + 1) * (2 * t.length + 2) + 1 ≤ 5 * (M + 2) ^ 2 := by
        have htM := htodoT t List.mem_cons_self
        have hsM := hFT s hsSpec.1
        have hp1 := Nat.mul_le_mul (show s.length + 1 ≤ M + 2 by omega) (show 2 * t.length + 2 ≤ 2 * (M + 2) by omega)
        have heq : (M + 2) * (2 * (M + 2)) = 2 * (M + 2) ^ 2 := by
          rw [Nat.mul_comm (M + 2) (2 * (M + 2)), Nat.mul_assoc 2 (M + 2) (M + 2), ← Nat.pow_two (M + 2)]
        have hpos : 1 ≤ (M + 2) ^ 2 := Nat.pow_pos (by omega)
        omega
      have htot := ((buildRes.2.1.trans (RCPExtBound.of_push hst2 hwkB)).mono_len hs_bound).trans recRes.2.1
      have hlen_tot : 5 * (M + 2) ^ 2 + todo'.length * (5 * (M + 2) ^ 2) =
          (t :: todo').length * (5 * (M + 2) ^ 2) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      refine ⟨recRes.1, hlen_tot ▸ htot, recRes.2.2.1, recRes.2.2.2⟩

/-- Constructively extract a negated literal from `t` matching `s = [negLit l]`. -/
private def pickCutLit {n : Nat} (s : ResKTerm n) :
    ∀ (t : ResKTerm n), t.any (fun l => decide (s = [negLit l])) = true →
      { l : Lit n // l ∈ t ∧ s = [negLit l] }
  | [], h => by cases h
  | l :: ls, h =>
      if heq : decide (s = [negLit l]) = true then
        ⟨l, List.mem_cons_self, of_decide_eq_true heq⟩
      else
        let res := pickCutLit s ls (by
          have hf : decide (s = [negLit l]) = false := Bool.eq_false_iff.mpr heq
          rw [List.any_cons, hf, Bool.false_or] at h
          exact h)
        ⟨res.1, List.mem_cons_of_mem _ res.2.1, res.2.2⟩

/-- Eliminate `todo.map termToCPLineq ++ dnfToCPClause F` when each `s ∈ todo` is in `F` or
`[negLit l]` for some `l ∈ t`. -/
private def rcpCutG2 {n : Nat} {cnf : CNF n} (M : Nat) (F : ResKDNF n) (t : ResKTerm n)
    (idxT : Nat) (htLen : t.length ≤ M) (hFLen : F.length ≤ M) (hFT : ∀ s ∈ F, s.length ≤ M) :
    ∀ (todo : ResKDNF n) (b : RCPBuilder cnf) (idxCur : Nat),
      todo.length ≤ M →
      (∀ s ∈ todo, t.any (fun l => decide (s = [negLit l])) = true ∨ s ∈ F) →
      b.derived[idxT]? = some (termToCPLineq t :: dnfToCPClause F) →
      b.derived[idxCur]? = some (todo.map termToCPLineq ++ dnfToCPClause F) →
      { pr : RCPBuilder cnf × Nat //
        RCPExtBound b pr.1 (todo.length * (2 * M + 1)) (resKSimUnit n M) ∧
        pr.2 < pr.1.steps.length ∧ pr.1.derived[pr.2]? = some (dnfToCPClause F) }
  | [], b, idxCur, _, _, _, hcur => by
      simp only [List.map_nil, List.nil_append] at hcur
      have hlt : idxCur < b.steps.length := by
        rw [← List.length_map (f := RCPStep.clause)]
        exact (List.getElem?_eq_some_iff.mp hcur).1
      exact ⟨(b, idxCur), by simpa only [List.length_nil, Nat.zero_mul] using RCPExtBound.refl b _,
        hlt, hcur⟩
  | s :: todo', b, idxCur, htodoLen, hmem, hT, hcur => by
      have hM1 : 1 ≤ M := by dsimp only [List.length_cons] at htodoLen; omega
      let Fcp := dnfToCPClause F
      have hF : ∀ m ∈ Fcp, CostBoundedLineq n M m := fun m hm => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
        exact costBounded_term u (Nat.le_trans (hFT u hu) (by omega))
      let target := todo'.map termToCPLineq ++ Fcp
      have htarLen : target.length ≤ 4 * M := by
        dsimp only [target, Fcp, dnfToCPClause]
        rw [List.length_append, List.length_map, List.length_map]
        dsimp only [List.length_cons] at htodoLen; omega
      have htarCost : ∀ m ∈ target, CostBoundedLineq n M m := fun m hm => by
        rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
          rcases hmem u (List.mem_cons_of_mem _ hu) with hcut | hinF
          · obtain ⟨l, _, hl⟩ := List.any_eq_true.mp hcut
            rw [of_decide_eq_true hl]
            exact costBounded_term [negLit l] (by simp only [List.length_singleton]; omega)
          · exact costBounded_term u (Nat.le_trans (hFT u hinF) (by omega))
        · exact hF m h2
      have stepOut :
          { pr : RCPBuilder cnf × Nat //
            RCPExtBound b pr.1 (2 * M + 1) (resKSimUnit n M) ∧
            pr.2 < pr.1.steps.length ∧ pr.1.derived[pr.2]? = some target } :=
        if hsF : decide (s ∈ F) = true then by
          let sWk := RCPStep.weaken idxCur target
          have hWkVal : sWk.isValid cnf b.derived = true := by
            dsimp only [sWk, RCPStep.isValid]; rw [hcur]
            refine (cpClauseSubset_iff _ _).mpr fun m hm => ?_
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_append_right _ (List.mem_map_of_mem (of_decide_eq_true hsF))
            · exact hm'
          obtain ⟨⟨b2, idx2⟩, hst2, hidx2, hder2⟩ := b.push sWk hWkVal
          have hwkB := resKSim_weaken_le (M := M) idxCur target (by omega) htarCost
          exact ⟨(b2, idx2), (RCPExtBound.of_push hst2 hwkB).mono_len (by omega),
            by rw [hst2, List.length_append, List.length_singleton, hidx2]; exact Nat.lt_succ_self _, hder2⟩
        else by
          have hsNeg : t.any (fun l => decide (s = [negLit l])) = true := by
            rcases hmem s List.mem_cons_self with h | h
            · exact h
            · exact absurd (decide_eq_true h) hsF
          let lk := pickCutLit s t hsNeg
          have extL := rcpExtractLit M b idxT t Fcp (by omega)
            (by dsimp only [Fcp, dnfToCPClause]; rw [List.length_map]; omega) hF hT lk.1 lk.2.1
          have hcur1 : extL.1.1.derived[idxCur]? =
              some (negSlab (litToCPLineq lk.1) :: target) := by
            have h0 := b.get_mono extL.2.1.exists_ext.choose_spec hcur
            have hs_eq : termToCPLineq s = negSlab (litToCPLineq lk.1) :=
              (congrArg termToCPLineq lk.2.2).trans (by rw [termToCPLineq_singleton, negSlab_litToCPLineq])
            simpa only [List.map_cons, List.cons_append, hs_eq] using h0
          let q := litToCPLineq lk.1
          let sCut := RCPStep.cut extL.1.2 idxCur q target
          have hCutVal : sCut.isValid cnf extL.1.1.derived = true := by
            dsimp only [sCut, RCPStep.isValid]; rw [extL.2.2.2, hcur1, Bool.and_eq_true]
            refine ⟨(cpClauseSplitCheck_iff _ _ _).mpr fun m hm => ?_,
              (cpClauseSplitCheck_iff _ _ _).mpr fun m hm => ?_⟩
            · rcases List.mem_cons.mp hm with rfl | hm'
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_right _ hm')
            · rcases List.mem_cons.mp hm with rfl | hm'
              · exact Or.inl rfl
              · exact Or.inr hm'
          obtain ⟨⟨b2, idx2⟩, hst2, hidx2, hder2⟩ := extL.1.1.push sCut hCutVal
          have hnq : CostBoundedLineq n M (negSlab q) := by
            dsimp only [q]; rw [negSlab_litToCPLineq]; exact costBounded_lit _
          have hcutB := resKSim_cut_le (M := M) extL.1.2 idxCur q target (costBounded_lit lk.1) hnq htarLen htarCost
          exact ⟨(b2, idx2), (extL.2.1.trans (RCPExtBound.of_push hst2 hcutB)).mono_len (by omega),
            by rw [hst2, List.length_append, List.length_singleton, hidx2]; exact Nat.lt_succ_self _, hder2⟩
      have hT2 : stepOut.1.1.derived[idxT]? = some (termToCPLineq t :: Fcp) :=
        b.get_mono stepOut.2.1.exists_ext.choose_spec hT
      have recRes := rcpCutG2 M F t idxT htLen hFLen hFT todo' stepOut.1.1 stepOut.1.2
        (by dsimp only [List.length_cons] at htodoLen; omega)
        (fun u hu => hmem u (List.mem_cons_of_mem _ hu)) hT2 stepOut.2.2.2
      have hlen_tot : 2 * M + 1 + todo'.length * (2 * M + 1) = (s :: todo').length * (2 * M + 1) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      refine ⟨recRes.1, hlen_tot ▸ (stepOut.2.1.trans recRes.2.1), recRes.2.2.1, recRes.2.2.2⟩

/-- Uniform step-count factor per `Res(k)` step in `simResKStepsToRCP`. -/
private def resKSimK (M : Nat) : Nat := 6 * (M + 2) ^ 3

private theorem resKSimK_ge_six (M : Nat) : 6 ≤ resKSimK M := by
  dsimp only [resKSimK]
  have hp : 1 ≤ (M + 2) ^ 3 := Nat.pow_pos (by omega)
  omega

private theorem peelUnit_le_resKSimUnit {n m M : Nat} (hm : m ≤ M) :
    peelUnit n m ≤ resKSimUnit n M := by
  dsimp only [peelUnit, resKSimUnit, resKLineqCeil]
  have hm1 : 4 * (n + 1) * (m + 3) ≤ 4 * (n + 1) * (M + 3) := Nat.mul_le_mul_left _ (by omega)
  have hb2 : 2 * (n + 1) + 1 ≤ (n + 1) * (2 * M + 2) + 1 := by
    rw [Nat.mul_comm (n + 1) (2 * M + 2)]
    have := Nat.mul_le_mul_right (n + 1) (show 2 ≤ 2 * M + 2 by omega); omega
  have hm2 := Nat.mul_le_mul (show m ≤ 4 * M + 4 by omega) hb2
  omega

private theorem resKSim_axClause_le {n M : Nat} (c : Clause n) (hc : c.length ≤ M) :
    (RCPStep.axClause c).bitSize ≤ resKSimUnit n M ∧
    (RCPStep.axClause c).unarySize ≤ resKSimUnit n M := by
  have hcb := costBounded_of_bound (M := M) (clauseToCPLineq c)
    (fun v => Nat.le_trans (clauseToCPLineq_coeff_le c v) (by omega))
    (Nat.le_trans (clauseToCPLineq_rhs_le c) (by omega))
  have h2 : resKLineqCeil n M ≤ (4 * M + 4) * resKLineqCeil n M :=
    Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [RCPStep.bitSize, RCPStep.unarySize, resKSimUnit]; have ⟨_, _⟩ := hcb; omega

private theorem simLookupDNF {n : Nat} {cnf : CNF n} {b : RCPBuilder cnf}
    {prev : List (ResKDNF n)} {idxMap : List Nat}
    (hinv : ∀ i, i < prev.length → ∃ j, idxMap[i]? = some j ∧ j < b.steps.length ∧
      b.derived[j]? = some (dnfToCPClause (prev.getD i [])))
    {i : Nat} {G : ResKDNF n} (hget : prev[i]? = some G) :
    b.derived[idxMap[i]?.getD 0]? = some (dnfToCPClause G) := by
  obtain ⟨j, hj1, _, hj3⟩ := hinv i (List.getElem?_eq_some_iff.mp hget).1
  have hc : prev.getD i [] = G := by rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
  rw [hj1, Option.getD_some, ← hc]; exact hj3

/-- Simulate a sequence of valid `Res(k)` proof steps into `RCPBuilder`. -/
private def simResKStepsToRCP {n k : Nat} {cnf : CNF n} (M : Nat) (hM1 : 1 ≤ M)
    (hcnfM : ∀ c ∈ cnf, c.length ≤ M) :
    ∀ (steps : List (ResKStep n)) (prev : List (ResKDNF n))
      (b : RCPBuilder cnf) (idxMap : List Nat),
      idxMap.length = prev.length →
      (∀ G ∈ prev, G.length ≤ M ∧ ∀ t ∈ G, t.length ≤ M) →
      (∀ (i : Nat), i < prev.length →
        ∃ j, idxMap[i]? = some j ∧ j < b.steps.length ∧
          b.derived[j]? = some (dnfToCPClause (prev.getD i []))) →
      resKStepsValid k cnf prev steps = true →
      steps.all (fun s => decide (s.dnf.length ≤ M && s.dnf.all (fun t => decide (t.length ≤ M)))) = true →
      { p : RCPBuilder cnf × List Nat //
        p.2.length = prev.length + steps.length ∧
        (∀ (i : Nat), i < prev.length + steps.length →
          ∃ j, p.2[i]? = some j ∧ j < p.1.steps.length ∧
            p.1.derived[j]? = some (dnfToCPClause ((prev ++ steps.map ResKStep.dnf).getD i []))) ∧
        p.1.steps.length ≤ b.steps.length + steps.length * resKSimK M ∧
        p.1.steps.foldl (fun acc s => acc + s.bitSize) 0 ≤
          b.steps.foldl (fun acc s => acc + s.bitSize) 0 +
            steps.length * (resKSimK M * resKSimUnit n M) ∧
        p.1.steps.foldl (fun acc s => acc + s.unarySize) 0 ≤
          b.steps.foldl (fun acc s => acc + s.unarySize) 0 +
            steps.length * (resKSimK M * resKSimUnit n M) }
  | [], prev, b, idxMap, hlen, _, hinv, _, _ =>
      ⟨(b, idxMap), by simp [hlen], by
        intro i hi; simp only [List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] at hi ⊢
        exact hinv i hi, by simp, by simp, by simp⟩
  | s :: ss, prev, b, idxMap, hlen, hprevB, hinv, hv, hszAll => by
      have hv' : s.isValid k cnf prev = true ∧ resKStepsValid k cnf (prev ++ [s.dnf]) ss = true := by
        simpa only [resKStepsValid, Bool.and_eq_true] using hv
      have hsAll' : (s.dnf.length ≤ M ∧ ∀ t ∈ s.dnf, t.length ≤ M) ∧
          ss.all (fun x =>
            decide (x.dnf.length ≤ M && x.dnf.all (fun t => decide (t.length ≤ M)))) = true := by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hszAll
        exact ⟨hszAll.1, by simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact hszAll.2⟩
      have hK_sq : 6 * (M + 2) ^ 2 ≤ resKSimK M := by
        dsimp only [resKSimK]; rw [Nat.pow_succ (M + 2) 2, ← Nat.mul_assoc 6]
        exact Nat.le_mul_of_pos_right _ (by omega)
      let stepRes :
          { pr : RCPBuilder cnf × Nat //
            (∃ ext, pr.1.steps = b.steps ++ ext) ∧
            pr.2 < pr.1.steps.length ∧
            pr.1.derived[pr.2]? = some (dnfToCPClause s.dnf) ∧
            pr.1.steps.length ≤ b.steps.length + resKSimK M ∧
            pr.1.steps.foldl (fun acc x => acc + x.bitSize) 0 ≤
              b.steps.foldl (fun acc x => acc + x.bitSize) 0 + resKSimK M * resKSimUnit n M ∧
            pr.1.steps.foldl (fun acc x => acc + x.unarySize) 0 ≤
              b.steps.foldl (fun acc x => acc + x.unarySize) 0 + resKSimK M * resKSimUnit n M } :=
        match hs_eq : s with
        | .axiomClause c => by
            have hvc : (ResKStep.axiomClause c).isValid k cnf prev = true := hs_eq ▸ hv'.1
            have hc : c ∈ cnf := of_decide_eq_true ((Bool.and_eq_true _ _).mp hvc).2
            have hcM : c.length ≤ M := hcnfM c hc
            let sAx := RCPStep.axClause c
            obtain ⟨⟨b1, idx1⟩, hst1, _, hder1⟩ := b.push sAx ((cnfMemBool_iff c cnf).mpr hc)
            have hcur1 : b1.derived[idx1]? = some (clauseToCPLineq c :: ([] : Clause n).map litToCPLineq) := by
              dsimp only [sAx, RCPStep.clause, List.map_nil] at hder1 ⊢; exact hder1
            have hpeel := rcpPeelClause c b1 idx1 [] c hcur1
              (by simp only [List.append_nil]; exact List.Perm.refl c)
            have hder_dnf :
                hpeel.1.1.derived[hpeel.1.2]? = some (dnfToCPClause (ResKStep.axiomClause c).dnf) := by
              dsimp only [ResKStep.dnf]; rw [dnfToCPClause_clauseToDNF]; exact hpeel.2.2.2
            have hc1_le : 1 + (2 * c.length + 1) ≤ resKSimK M := by
              have h2m : 1 + (2 * c.length + 1) ≤ 2 * (M + 2) := by omega
              have h6m : 2 * (M + 2) ≤ 6 * (M + 2) ^ 2 := by
                rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))
              exact Nat.le_trans (Nat.le_trans h2m h6m) hK_sq
            have htot := ((RCPExtBound.of_push hst1 (resKSim_axClause_le c hcM)).trans
              (hpeel.2.1.mono_cost (peelUnit_le_resKSimUnit hcM))).mono_len hc1_le
            have hm := htot.to_metrics
            exact ⟨hpeel.1, htot.exists_ext, hpeel.2.2.1, hder_dnf, hm.1, hm.2.1, hm.2.2⟩
        | .weaken idx F => by
            have hval : (ResKStep.weaken idx F).isValid k cnf prev = true := hs_eq ▸ hv'.1
            dsimp only [ResKStep.isValid] at hval
            let j0 := idxMap[idx]?.getD 0
            cases hget : prev[idx]? with
            | none => rw [hget] at hval; cases hval
            | some G =>
                rw [hget] at hval
                have hG_sub : ∀ t ∈ G, ∃ s ∈ F, termSubBool s t = true := fun t ht =>
                  List.any_eq_true.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hval).2 t ht)
                have hj3 := simLookupDNF hinv hget
                have hGB := hprevB G (List.mem_of_getElem? hget)
                have hFB : F.length ≤ M ∧ ∀ t ∈ F, t.length ≤ M := hsAll'.1
                let tar0 := G.map termToCPLineq ++ dnfToCPClause F
                let sWk0 := RCPStep.weaken j0 tar0
                obtain ⟨⟨b1, idx1⟩, hst1, _, hder1⟩ := b.push sWk0 (by
                  dsimp only [sWk0, RCPStep.isValid]; rw [hj3]
                  exact (cpClauseSubset_iff _ _).mpr fun m hm => List.mem_append_left _ hm)
                have htarCost : ∀ m ∈ tar0, CostBoundedLineq n M m := fun m hm => by
                  rcases List.mem_append.mp hm with h1 | h2
                  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
                    exact costBounded_term u (Nat.le_trans (hGB.2 u hu) (by omega))
                  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
                    exact costBounded_term u (Nat.le_trans (hFB.2 u hu) (by omega))
                have hwk0B := resKSim_weaken_le (M := M) j0 tar0 (by
                  dsimp only [tar0, dnfToCPClause]; rw [List.length_append, List.length_map, List.length_map]; omega)
                  htarCost
                have wRes := rcpWeakenDNF M F hFB.1 hFB.2 G b1 idx1 hGB.1 hGB.2 hG_sub hder1
                have hlen_K : 1 + G.length * (5 * (M + 2) ^ 2) ≤ resKSimK M := by
                  have hpos3 : 1 ≤ (M + 2) ^ 3 := Nat.pow_pos (by omega)
                  have hm := Nat.mul_le_mul_right (5 * (M + 2) ^ 2) hGB.1
                  have heq : M * (5 * (M + 2) ^ 2) ≤ 5 * (M + 2) ^ 3 := by
                    calc M * (5 * (M + 2) ^ 2) = 5 * ((M + 2) ^ 2 * M) := by
                          rw [Nat.mul_left_comm M 5, Nat.mul_comm M ((M + 2) ^ 2)]
                      _ ≤ 5 * ((M + 2) ^ 2 * (M + 2)) :=
                          Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ (by omega))
                      _ = 5 * (M + 2) ^ 3 := by rw [← Nat.pow_succ (M + 2) 2]
                  dsimp only [resKSimK]; omega
                have htot := ((RCPExtBound.of_push hst1 hwk0B).trans wRes.2.1).mono_len hlen_K
                have hm := htot.to_metrics
                exact ⟨wRes.1, htot.exists_ext, wRes.2.2.1, wRes.2.2.2, hm.1, hm.2.1, hm.2.2⟩
        | .andIntro i₁ i₂ t₁ t₂ t F => by
            have hval : (ResKStep.andIntro i₁ i₂ t₁ t₂ t F).isValid k cnf prev = true := hs_eq ▸ hv'.1
            dsimp only [ResKStep.isValid] at hval
            cases h1 : prev[i₁]? with
            | none => rw [h1] at hval; cases hval
            | some G₁ =>
                cases h2 : prev[i₂]? with
                | none => rw [h1, h2] at hval; cases hval
                | some G₂ =>
                    have hval' : t₁ ∈ G₁ ∧ t₂ ∈ G₂ ∧ t ∈ F ∧
                        (∀ l ∈ t, l ∈ t₁ ∨ l ∈ t₂) ∧
                        (∀ s ∈ G₁, s = t₁ ∨ s ∈ F) ∧ (∀ s ∈ G₂, s = t₂ ∨ s ∈ F) := by
                      rw [h1, h2] at hval
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hval
                      exact ⟨hval.1.1.1.1.1.2, hval.1.1.1.1.2, hval.1.1.1.2, hval.1.1.2, hval.1.2, hval.2⟩
                    have hFB : F.length ≤ M ∧ ∀ t ∈ F, t.length ≤ M := hsAll'.1
                    have hG1B := hprevB G₁ (List.mem_of_getElem? h1)
                    have hG2B := hprevB G₂ (List.mem_of_getElem? h2)
                    let j₁ := idxMap[i₁]?.getD 0
                    let j₂ := idxMap[i₂]?.getD 0
                    have hj1c := simLookupDNF hinv h1
                    have hj2c := simLookupDNF hinv h2
                    let Fcp := dnfToCPClause F
                    have hFcp : ∀ m ∈ Fcp, CostBoundedLineq n M m := fun m hm => by
                      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
                      exact costBounded_term u (Nat.le_trans (hFB.2 u hu) (by omega))
                    have hFFcp : ∀ m ∈ Fcp ++ Fcp, CostBoundedLineq n M m := fun m hm =>
                      (List.mem_append.mp hm).elim (hFcp m) (hFcp m)
                    let sWk1 := RCPStep.weaken j₁ (termToCPLineq t₁ :: Fcp)
                    obtain ⟨⟨b1, idx1⟩, hst1, _, hder1⟩ := b.push sWk1 (by
                      dsimp only [sWk1, RCPStep.isValid]; rw [hj1c]
                      refine (cpClauseSubset_iff _ _).mpr fun m hm => ?_
                      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
                      exact (hval'.2.2.2.2.1 u hu).elim (· ▸ List.mem_cons_self)
                        (fun hmem => List.mem_cons_of_mem _ (List.mem_map_of_mem hmem)))
                    let sWk2 := RCPStep.weaken j₂ (termToCPLineq t₂ :: Fcp)
                    obtain ⟨⟨b2, idx2⟩, hst2, _, hder2⟩ := b1.push sWk2 (by
                      dsimp only [sWk2, RCPStep.isValid]; rw [b.get_mono hst1 hj2c]
                      refine (cpClauseSubset_iff _ _).mpr fun m hm => ?_
                      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
                      exact (hval'.2.2.2.2.2 u hu).elim (· ▸ List.mem_cons_self)
                        (fun hmem => List.mem_cons_of_mem _ (List.mem_map_of_mem hmem)))
                    let sAdd := RCPStep.add idx1 idx2 (termToCPLineq t₁) (termToCPLineq t₂) (Fcp ++ Fcp)
                    obtain ⟨⟨b3, idx3⟩, hst3, _, hder3⟩ := b2.push sAdd (by
                      dsimp only [sAdd, RCPStep.isValid]; rw [b1.get_mono hst2 hder1, hder2, Bool.and_eq_true]
                      exact ⟨cpClauseSplitCheck_cons_append_left, cpClauseSplitCheck_cons_append_right⟩)
                    let sWk3 := RCPStep.weaken idx3 (termToCPLineq (t₁ ++ t₂) :: Fcp)
                    obtain ⟨⟨b4, idx4⟩, hst4, _, hder4⟩ := b3.push sWk3 (by
                      dsimp only [sWk3, RCPStep.isValid]; rw [hder3]
                      dsimp only [sAdd, RCPStep.clause]; rw [termToCPLineq_append]
                      refine (cpClauseSubset_iff _ _).mpr fun m hm =>
                        (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) fun hm' =>
                          (List.mem_append.mp hm').elim (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
                    have ht1Len : t₁.length ≤ M := hG1B.2 t₁ hval'.1
                    have ht2Len : t₂.length ≤ M := hG2B.2 t₂ hval'.2.1
                    have hFLen := hFB.1
                    have hbt := rcpBuildTerm M b4 idx4 (t₁ ++ t₂) Fcp (by rw [List.length_append]; omega)
                      (by dsimp only [Fcp, dnfToCPClause]; rw [List.length_map]; omega) hFcp hder4 t
                      (Nat.le_trans (hFB.2 t hval'.2.2.1) (by omega))
                      (fun lt hlt => List.mem_append.mpr (hval'.2.2.2.1 lt hlt))
                    let sWk4 := RCPStep.weaken hbt.1.2 Fcp
                    obtain ⟨⟨bf, idxf⟩, hstf, hidxf, hderf⟩ := hbt.1.1.push sWk4 (by
                      dsimp only [sWk4, RCPStep.isValid]; rw [hbt.2.2.2]
                      exact (cpClauseSubset_iff _ _).mpr fun m hm =>
                        (List.mem_cons.mp hm).elim (· ▸ List.mem_map_of_mem hval'.2.2.1) id)
                    have hB1 := resKSim_weaken_le (M := M) j₁ (termToCPLineq t₁ :: Fcp)
                      (by dsimp only [Fcp, dnfToCPClause, List.length_cons]; rw [List.length_map]; omega)
                      (fun m hm => (List.mem_cons.mp hm).elim (· ▸ costBounded_term t₁ (by omega)) (hFcp m))
                    have hB2 := resKSim_weaken_le (M := M) j₂ (termToCPLineq t₂ :: Fcp)
                      (by dsimp only [Fcp, dnfToCPClause, List.length_cons]; rw [List.length_map]; omega)
                      (fun m hm => (List.mem_cons.mp hm).elim (· ▸ costBounded_term t₂ (by omega)) (hFcp m))
                    have hBAdd := resKSim_add_le (M := M) idx1 idx2
                      (termToCPLineq t₁) (termToCPLineq t₂) (Fcp ++ Fcp)
                      (costBounded_term t₁ (by omega)) (costBounded_term t₂ (by omega))
                      (by rw [← termToCPLineq_append]
                          exact costBounded_term (t₁ ++ t₂) (by rw [List.length_append]; omega))
                      (by dsimp only [Fcp, dnfToCPClause]; rw [List.length_append, List.length_map]; omega) hFFcp
                    have hB3 := resKSim_weaken_le (M := M) idx3 (termToCPLineq (t₁ ++ t₂) :: Fcp)
                      (by dsimp only [Fcp, dnfToCPClause, List.length_cons]; rw [List.length_map]; omega)
                      (fun m hm => (List.mem_cons.mp hm).elim
                        (· ▸ costBounded_term (t₁ ++ t₂) (by rw [List.length_append]; omega)) (hFcp m))
                    have hB4 := resKSim_weaken_le (M := M) hbt.1.2 Fcp
                      (by dsimp only [Fcp, dnfToCPClause]; rw [List.length_map]; omega) hFcp
                    have htot0 := ((((RCPExtBound.of_push hst1 hB1).trans (RCPExtBound.of_push hst2 hB2)).trans
                      (RCPExtBound.of_push hst3 hBAdd)).trans (RCPExtBound.of_push hst4 hB3)).trans
                      (hbt.2.1.trans (RCPExtBound.of_push hstf hB4))
                    have hlen_K : 1 + 1 + 1 + 1 + ((t.length + 1) * (2 * (t₁ ++ t₂).length + 2) + 1) ≤ resKSimK M := by
                      have htM := hFB.2 t hval'.2.2.1
                      have h12 : (t₁ ++ t₂).length ≤ 2 * M := by rw [List.length_append]; omega
                      have hp1 := Nat.mul_le_mul (show t.length + 1 ≤ M + 2 by omega)
                        (show 2 * (t₁ ++ t₂).length + 2 ≤ 4 * (M + 2) by omega)
                      have heq : (M + 2) * (4 * (M + 2)) = 4 * (M + 2) ^ 2 := by
                        rw [Nat.mul_comm (M + 2) (4 * (M + 2)), Nat.mul_assoc 4 (M + 2) (M + 2), ← Nat.pow_two]
                      have hpos : 9 ≤ (M + 2) ^ 2 := by
                        rw [Nat.pow_two]; exact Nat.mul_le_mul (show 3 ≤ M + 2 by omega) (show 3 ≤ M + 2 by omega)
                      exact Nat.le_trans (by omega) hK_sq
                    have htot := htot0.mono_len hlen_K
                    have hm := htot.to_metrics
                    exact ⟨(bf, idxf), htot.exists_ext,
                      by rw [hstf, List.length_append, List.length_singleton, hidxf]; exact Nat.lt_succ_self _,
                      hderf, hm.1, hm.2.1, hm.2.2⟩
        | .cut i₁ i₂ t F => by
            have hval : (ResKStep.cut i₁ i₂ t F).isValid k cnf prev = true := hs_eq ▸ hv'.1
            dsimp only [ResKStep.isValid] at hval
            cases h1 : prev[i₁]? with
            | none => rw [h1] at hval; cases hval
            | some G₁ =>
                cases h2 : prev[i₂]? with
                | none => rw [h1, h2] at hval; cases hval
                | some G₂ =>
                    have hval' : (∀ s ∈ G₁, s = t ∨ s ∈ F) ∧
                        (∀ s ∈ G₂, t.any (fun l => decide (s = [negLit l])) = true ∨ s ∈ F) := by
                      rw [h1, h2] at hval
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hval
                      exact ⟨hval.1.2, hval.2⟩
                    have hFB : F.length ≤ M ∧ ∀ t ∈ F, t.length ≤ M := hsAll'.1
                    have hG1B := hprevB G₁ (List.mem_of_getElem? h1)
                    have hG2B := hprevB G₂ (List.mem_of_getElem? h2)
                    let j₁ := idxMap[i₁]?.getD 0
                    let j₂ := idxMap[i₂]?.getD 0
                    have hj1c := simLookupDNF hinv h1
                    have hj2c := simLookupDNF hinv h2
                    let Fcp := dnfToCPClause F
                    have hFcp : ∀ m ∈ Fcp, CostBoundedLineq n M m := fun m hm => by
                      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
                      exact costBounded_term u (Nat.le_trans (hFB.2 u hu) (by omega))
                    if htG1 : decide (t ∈ G₁) = true then
                      have htLen : t.length ≤ M := hG1B.2 t (of_decide_eq_true htG1)
                      let sWk1 := RCPStep.weaken j₁ (termToCPLineq t :: Fcp)
                      obtain ⟨⟨b1, idx1⟩, hst1, _, hder1⟩ := b.push sWk1 (by
                        dsimp only [sWk1, RCPStep.isValid]; rw [hj1c]
                        refine (cpClauseSubset_iff _ _).mpr fun m hm => ?_
                        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
                        exact (hval'.1 u hu).elim (· ▸ List.mem_cons_self)
                          (fun hmem => List.mem_cons_of_mem _ (List.mem_map_of_mem hmem)))
                      let sWk2 := RCPStep.weaken j₂ (G₂.map termToCPLineq ++ Fcp)
                      obtain ⟨⟨b2, idx2⟩, hst2, _, hder2⟩ := b1.push sWk2 (by
                        dsimp only [sWk2, RCPStep.isValid]; rw [b.get_mono hst1 hj2c]
                        exact (cpClauseSubset_iff _ _).mpr fun m hm => List.mem_append_left _ hm)
                      have cRes := rcpCutG2 M F t idx1 htLen hFB.1 hFB.2 G₂ b2 idx2 hG2B.1
                        (fun u hu => hval'.2 u hu) (b1.get_mono hst2 hder1) hder2
                      have hB1 := resKSim_weaken_le (M := M) j₁ (termToCPLineq t :: Fcp)
                        (by dsimp only [Fcp, dnfToCPClause, List.length_cons]; rw [List.length_map]; omega)
                        (fun m hm => (List.mem_cons.mp hm).elim (· ▸ costBounded_term t (by omega)) (hFcp m))
                      have hB2 := resKSim_weaken_le (M := M) j₂ (G₂.map termToCPLineq ++ Fcp)
                        (by dsimp only [Fcp, dnfToCPClause]
                            rw [List.length_append, List.length_map, List.length_map]; omega)
                        (fun m hm => (List.mem_append.mp hm).elim
                          (fun h => by
                            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
                            exact costBounded_term u (by have := hG2B.2 u hu; omega))
                          (hFcp m))
                      have hlen_K : 1 + 1 + G₂.length * (2 * M + 1) ≤ resKSimK M := by
                        have hpos : 1 ≤ (M + 2) ^ 2 := Nat.pow_pos (by omega)
                        have hp := Nat.mul_le_mul hG2B.1 (show 2 * M + 1 ≤ 2 * (M + 2) by omega)
                        have hm : M * (2 * (M + 2)) ≤ 2 * (M + 2) ^ 2 := by
                          calc M * (2 * (M + 2)) = 2 * ((M + 2) * M) := by
                                rw [Nat.mul_comm M (2 * (M + 2)), Nat.mul_assoc 2 (M + 2) M]
                            _ ≤ 2 * ((M + 2) * (M + 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
                            _ = 2 * (M + 2) ^ 2 := by rw [← Nat.pow_two]
                        exact Nat.le_trans (by omega) hK_sq
                      have htot := (((RCPExtBound.of_push hst1 hB1).trans
                        (RCPExtBound.of_push hst2 hB2)).trans cRes.2.1).mono_len hlen_K
                      have hm := htot.to_metrics
                      exact ⟨cRes.1, htot.exists_ext, cRes.2.2.1, cRes.2.2.2, hm.1, hm.2.1, hm.2.2⟩
                    else
                      let sWk := RCPStep.weaken j₁ Fcp
                      obtain ⟨⟨bf, idxf⟩, hstf, hidxf, hderf⟩ := b.push sWk (by
                        dsimp only [sWk, RCPStep.isValid]; rw [hj1c]
                        refine (cpClauseSubset_iff _ _).mpr fun m hm => ?_
                        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
                        exact (hval'.1 u hu).elim (fun hu' => absurd (decide_eq_true (hu' ▸ hu)) htG1)
                          (fun hmem => List.mem_map_of_mem hmem))
                      have hB := resKSim_weaken_le (M := M) j₁ Fcp
                        (by dsimp only [Fcp, dnfToCPClause]; rw [List.length_map]; omega) hFcp
                      have htot := (RCPExtBound.of_push hstf hB).mono_len
                        (Nat.le_trans (by omega) (resKSimK_ge_six M))
                      have hm := htot.to_metrics
                      exact ⟨(bf, idxf), htot.exists_ext,
                        by rw [hstf, List.length_append, List.length_singleton, hidxf]; exact Nat.lt_succ_self _,
                        hderf, hm.1, hm.2.1, hm.2.2⟩
      let bNext := stepRes.1.1
      let idxNew := stepRes.1.2
      let idxNext := idxMap ++ [idxNew]
      have hinvNext : ∀ i, i < (prev ++ [s.dnf]).length →
          ∃ j, idxNext[i]? = some j ∧ j < bNext.steps.length ∧
            bNext.derived[j]? = some (dnfToCPClause ((prev ++ [s.dnf]).getD i [])) := by
        intro i hi; rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prev.length
        · obtain ⟨j, hj1, hj2, hj3⟩ := hinv i hlt; obtain ⟨ext, hext⟩ := stepRes.2.1
          refine ⟨j, by dsimp only [idxNext]; rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]; exact hj1,
            by dsimp only [bNext]; rw [hext, List.length_append]; omega, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          exact b.get_mono hext hj3
        · have heq : i = prev.length := by omega
          subst heq
          refine ⟨idxNew,
            by dsimp only [idxNext]
               rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero],
            stepRes.2.2.1, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact stepRes.2.2.2.1
      have hrec := simResKStepsToRCP M hM1 hcnfM ss (prev ++ [s.dnf]) bNext idxNext
        (by dsimp only [idxNext]; simp only [List.length_append, List.length_singleton, hlen])
        (fun G hG => (List.mem_append.mp hG).elim (hprevB G) (fun h => (List.mem_singleton.mp h) ▸ hsAll'.1))
        hinvNext hv'.2 hsAll'.2
      refine ⟨hrec.1, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hrec.2.1; simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega
      · intro i hi
        have h := hrec.2.2.1 i (by simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢; omega)
        simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h
      · have hr := hrec.2.2.2.1; have hs := stepRes.2.2.2.2.1; dsimp only [bNext] at hr
        have hm : (s :: ss).length * resKSimK M = ss.length * resKSimK M + resKSimK M := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        clear * - hr hs hm; omega
      · have hr := hrec.2.2.2.2.1; have hs := stepRes.2.2.2.2.2.1; dsimp only [bNext] at hr
        have hm : (s :: ss).length * (resKSimK M * resKSimUnit n M) =
            ss.length * (resKSimK M * resKSimUnit n M) + resKSimK M * resKSimUnit n M := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        clear * - hr hs hm; omega
      · have hr := hrec.2.2.2.2.2; have hs := stepRes.2.2.2.2.2.2; dsimp only [bNext] at hr
        have hm : (s :: ss).length * (resKSimK M * resKSimUnit n M) =
            ss.length * (resKSimK M * resKSimUnit n M) + resKSimK M * resKSimUnit n M := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        clear * - hr hs hm; omega

/-- Compile any `Res(k)` refutation `π : ResKProof k cnf` uniformly into `RCPProof cnf`. -/
def resK_to_rcp {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf) :
    { π' : RCPProof cnf //
      π'.numLines ≤ (π.symbolSize + cnfSize cnf + n + 2) ^ 4 * 50 ∧
      π'.bitSize ≤ (π.symbolSize + cnfSize cnf + n + 2) ^ 7 * 3000 ∧
      π'.unarySize ≤ (π.symbolSize + cnfSize cnf + n + 2) ^ 7 * 3000 } := by
  let M := π.symbolSize + cnfSize cnf + n + 2
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hcnfM : ∀ c ∈ cnf, c.length ≤ M := fun c hc => by
    have := length_lt_cnfSize hc; dsimp only [M]; omega
  have hszAll :
      π.steps.all (fun s => decide (s.dnf.length ≤ M && s.dnf.all (fun t => decide (t.length ≤ M)))) = true := by
    refine List.all_eq_true.mpr fun s hs => ?_
    have hd := dnfSize_le_resKStepsSymbolSize hs; have hl := length_lt_dnfSize s.dnf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by dsimp only [M, ResKProof.symbolSize] at *; omega, fun t ht => ?_⟩
    have htd := termSize_lt_dnfSize ht; dsimp only [M, ResKProof.symbolSize, termSize] at *; omega
  let sim := simResKStepsToRCP M hM1 hcnfM π.steps [] (RCPBuilder.empty cnf) [] rfl
    (fun _ h => by cases h) (fun i hi => by simp at hi) π.valid hszAll
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  let jLast := sim.1.2.getD (π.steps.length - 1) 0
  have hjLast_der : sim.1.1.derived[jLast]? = some [] := by
    obtain ⟨j, hj1, _, hj3⟩ := sim.2.2.1 (π.steps.length - 1)
      (by simpa only [List.length_nil, Nat.zero_add] using hlast_lt)
    rw [show jLast = j by dsimp only [jLast]; rw [List.getD_eq_getElem?_getD, hj1, Option.getD_some], hj3]
    have hlast_dnf :
        (([] : List (ResKDNF n)) ++ π.steps.map ResKStep.dnf).getD (π.steps.length - 1) [] = [] := by
      rw [List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hlast_lt), Option.getD_some,
        List.getElem_map, ← List.getLast_eq_getElem π.nonempty, π.last_nil]
    rw [hlast_dnf]; rfl
  obtain ⟨⟨bf, idxf⟩, hstf, hidxf, hderf⟩ := sim.1.1.push (.weaken jLast []) (by
    dsimp only [RCPStep.isValid]; rw [hjLast_der]; rfl)
  dsimp only at hstf hidxf hderf
  let rcp : RCPProof cnf := bf.toProof
    (by rw [hstf]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    (by simp only [hstf, List.getLast_append_singleton]; rfl)
  have hM4 : 1 ≤ M ^ 4 := Nat.pow_pos hM1
  have hM7 : 1 ≤ M ^ 7 := Nat.pow_pos hM1
  have hpi : π.steps.length ≤ 1 * M ^ 1 := by
    rw [Nat.pow_one]; have := length_le_resKStepsSymbolSize π.steps; dsimp only [M, ResKProof.symbolSize]; omega
  have hK_M3 : resKSimK M ≤ 48 * M ^ 3 := by
    have h3 := Nat.pow_le_pow_left (show M + 2 ≤ 2 * M by dsimp only [M]; omega) 3
    rw [Nat.mul_pow] at h3; dsimp only [resKSimK]; omega
  have hU_M3 : resKSimUnit n M ≤ 60 * M ^ 3 := by
    have hb1 : 4 * (n + 1) * (M + 3) ≤ 12 * M ^ 2 :=
      mul_pow_add 1 1 (show 4 * (n + 1) ≤ 4 * M ^ 1 by rw [Nat.pow_one]; dsimp only [M]; omega)
        (show M + 3 ≤ 3 * M ^ 1 by rw [Nat.pow_one]; dsimp only [M]; omega)
    have hce : resKLineqCeil n M ≤ 4 * M ^ 2 := by
      have hm : (n + 1) * (2 * M + 2) ≤ 3 * M ^ 2 :=
        mul_pow_add 1 1 (show n + 1 ≤ 1 * M ^ 1 by rw [Nat.pow_one, Nat.one_mul]; dsimp only [M]; omega)
          (show 2 * M + 2 ≤ 3 * M ^ 1 by rw [Nat.pow_one]; dsimp only [M]; omega)
      have hpos : 1 ≤ M ^ 2 := Nat.pow_pos hM1
      dsimp only [resKLineqCeil]; omega
    have hb2 : (4 * M + 4) * resKLineqCeil n M ≤ 24 * M ^ 3 :=
      mul_pow_add 1 2 (show 4 * M + 4 ≤ 6 * M ^ 1 by rw [Nat.pow_one]; dsimp only [M]; omega) hce
    have h2 : M ^ 2 ≤ M ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hM1
    have hpos3 : 1 ≤ M ^ 3 := Nat.pow_pos hM1
    dsimp only [resKSimUnit]; omega
  have hprod : π.steps.length * resKSimK M ≤ 48 * M ^ 4 := mul_pow_add 1 3 hpi hK_M3
  have hTotProd : π.steps.length * (resKSimK M * resKSimUnit n M) ≤ 2880 * M ^ 7 :=
    mul_pow_add 1 6 hpi (mul_pow_add 3 3 hK_M3 hU_M3)
  have hbf_len : bf.steps.length = sim.1.1.steps.length + 1 := by rw [hstf, List.length_append, List.length_singleton]
  have hbf_bit : bf.steps.foldl (fun acc s => acc + s.bitSize) 0 =
      sim.1.1.steps.foldl (fun acc s => acc + s.bitSize) 0 + 1 := by
    have hs1 : (RCPStep.weaken jLast ([] : CPClause n)).bitSize = 1 := rfl
    rw [hstf, List.foldl_append, List.foldl_cons, List.foldl_nil, hs1]
  have hbf_un : bf.steps.foldl (fun acc s => acc + s.unarySize) 0 =
      sim.1.1.steps.foldl (fun acc s => acc + s.unarySize) 0 + 1 := by
    have hs1 : (RCPStep.weaken jLast ([] : CPClause n)).unarySize = 1 := rfl
    rw [hstf, List.foldl_append, List.foldl_cons, List.foldl_nil, hs1]
  have h1 : sim.1.1.steps.length ≤ π.steps.length * resKSimK M := by
    have h := sim.2.2.2.1; dsimp only [RCPBuilder.empty, List.length_nil] at h; omega
  have h2 : sim.1.1.steps.foldl (fun acc s => acc + s.bitSize) 0 ≤
      π.steps.length * (resKSimK M * resKSimUnit n M) := by
    have h := sim.2.2.2.2.1; dsimp only [RCPBuilder.empty, List.foldl_nil] at h; omega
  have h3 : sim.1.1.steps.foldl (fun acc s => acc + s.unarySize) 0 ≤
      π.steps.length * (resKSimK M * resKSimUnit n M) := by
    have h := sim.2.2.2.2.2; dsimp only [RCPBuilder.empty, List.foldl_nil] at h; omega
  refine ⟨rcp, ?_, ?_, ?_⟩
  · show rcp.numLines ≤ M ^ 4 * 50
    dsimp only [rcp, RCPProof.numLines, RCPBuilder.toProof]; omega
  · show rcp.bitSize ≤ M ^ 7 * 3000
    dsimp only [rcp, RCPProof.bitSize, RCPBuilder.toProof]; omega
  · show rcp.unarySize ≤ M ^ 7 * 3000
    dsimp only [rcp, RCPProof.unarySize, RCPBuilder.toProof]; omega

/-- Uniform `p`-simulation of `Res(k)` in binary `R(CP)` (`Res(k) ≤_p R(CP)`). -/
theorem rcp_p_simulates_resK (k : Nat) : PSimulates rcpSystem (resKSystem k) := by
  refine ⟨3000, 7, fun π => ?_⟩
  obtain ⟨π', _, hbit, _⟩ := resK_to_rcp π
  exact ⟨π', by dsimp only [rcpSystem, resKSystem] at hbit ⊢; omega⟩

/-- Uniform `p`-simulation of `Res(k)` in `Unary-R(CP)` (`Res(k) ≤_p Unary-R(CP)`). -/
theorem unaryRCP_p_simulates_resK (k : Nat) : PSimulates unaryRCPSystem (resKSystem k) := by
  refine ⟨3000, 7, fun π => ?_⟩
  obtain ⟨π', _, _, hun⟩ := resK_to_rcp π
  exact ⟨π', by dsimp only [unaryRCPSystem, resKSystem] at hun ⊢; omega⟩

/-- Uniform `p`-simulation of `Res(k)` in line-count `R(CP)` (`Res(k) ≤_p R(CP)_lines`). -/
theorem rcpLine_p_simulates_resK (k : Nat) : PSimulates rcpLineSystem (resKSystem k) := by
  refine ⟨50, 4, fun π => ?_⟩
  obtain ⟨π', hlen, _, _⟩ := resK_to_rcp π
  exact ⟨π', by dsimp only [rcpLineSystem, resKSystem] at hlen ⊢; omega⟩

/-- Compile any general DAG Resolution refutation `π : DAGResProof cnf` into `RCPProof cnf`
via `dagRes_to_res1_poly` and `resK_to_rcp`. -/
def dagRes_to_rcp {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    { π' : RCPProof cnf //
      π'.numLines ≤ (π.size + cnfSize cnf + n + 2) ^ 8 * 500000 ∧
      π'.bitSize ≤ (π.size + cnfSize cnf + n + 2) ^ 14 * 30000000000 ∧
      π'.unarySize ≤ (π.size + cnfSize cnf + n + 2) ^ 14 * 30000000000 } := by
  let r1 := dagRes_to_res1_poly π
  obtain ⟨π', hlen, hbit, hun⟩ := resK_to_rcp r1
  let Z := π.size + cnfSize cnf + n + 2
  have hZ : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ2 : 1 ≤ Z ^ 2 := Nat.pow_pos hZ
  have hpi : π.size ≤ 1 * Z ^ 1 := by rw [Nat.pow_one]; dsimp only [Z]; omega
  have hc : 2 * cnfSize cnf + 8 * n + 2 ≤ 8 * Z ^ 1 := by rw [Nat.pow_one]; dsimp only [Z]; omega
  have hprod : π.size * (2 * cnfSize cnf + 8 * n + 2) ≤ 8 * Z ^ 2 := by
    have h := mul_pow_add 1 1 hpi hc; rw [Nat.one_mul] at h; exact h
  have hsym := dagRes_to_res1_poly_symbolSize π
  have hZ12 : Z ≤ Z ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hZ
  have hZ_rem : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
  have hM : r1.symbolSize + cnfSize cnf + n + 2 ≤ 10 * Z ^ 2 := by
    dsimp only [r1] at hsym ⊢; omega
  have hM4 : (r1.symbolSize + cnfSize cnf + n + 2) ^ 4 ≤ 10000 * Z ^ 8 := by
    have hp := Nat.pow_le_pow_left hM 4; rw [Nat.mul_pow, ← Nat.pow_mul] at hp; exact hp
  have hM7 : (r1.symbolSize + cnfSize cnf + n + 2) ^ 7 ≤ 10000000 * Z ^ 14 := by
    have hp := Nat.pow_le_pow_left hM 7; rw [Nat.mul_pow, ← Nat.pow_mul] at hp; exact hp
  have h1 : (r1.symbolSize + cnfSize cnf + n + 2) ^ 4 * 50 ≤ Z ^ 8 * 500000 := by
    have h := Nat.mul_le_mul_right 50 hM4
    rw [Nat.mul_right_comm 10000 (Z ^ 8) 50, Nat.mul_comm (10000 * 50) (Z ^ 8)] at h; exact h
  have h2 : (r1.symbolSize + cnfSize cnf + n + 2) ^ 7 * 3000 ≤ Z ^ 14 * 30000000000 := by
    have h := Nat.mul_le_mul_right 3000 hM7
    rw [Nat.mul_right_comm 10000000 (Z ^ 14) 3000, Nat.mul_comm (10000000 * 3000) (Z ^ 14)] at h; exact h
  exact ⟨π', Nat.le_trans hlen h1, Nat.le_trans hbit h2, Nat.le_trans hun h2⟩

/-- General DAG Resolution `p`-simulates into binary `R(CP)` (`DAGRes ≤_p R(CP)`). -/
theorem rcp_p_simulates_dagRes : PSimulates rcpSystem dagResSystem := by
  refine ⟨30000000000, 14, fun π => ?_⟩
  obtain ⟨π', _, hbit, _⟩ := dagRes_to_rcp π
  exact ⟨π', by dsimp only [rcpSystem, dagResSystem] at hbit ⊢; omega⟩

/-- General DAG Resolution `p`-simulates into `Unary-R(CP)` (`DAGRes ≤_p Unary-R(CP)`). -/
theorem unaryRCP_p_simulates_dagRes : PSimulates unaryRCPSystem dagResSystem := by
  refine ⟨30000000000, 14, fun π => ?_⟩
  obtain ⟨π', _, _, hun⟩ := dagRes_to_rcp π
  exact ⟨π', by dsimp only [unaryRCPSystem, dagResSystem] at hun ⊢; omega⟩

/-- General DAG Resolution `p`-simulates into line-count `R(CP)` (`DAGRes ≤_p R(CP)_lines`). -/
theorem rcpLine_p_simulates_dagRes : PSimulates rcpLineSystem dagResSystem := by
  refine ⟨500000, 8, fun π => ?_⟩
  obtain ⟨π', hlen, _, _⟩ := dagRes_to_rcp π
  exact ⟨π', by dsimp only [rcpLineSystem, dagResSystem] at hlen ⊢; omega⟩

/-! ## Section 4: Tree-Like `R(CP)` (`Tree-R(CP) ≡_p SP` and `Tree-R(CP) ≤_p R(CP)`) -/

/-- Re-export bidirectional linear equivalence between Stabbing Planes (`spSystem`) and
Tree-Like `R(CP)` (`treeRCPSystem`). -/
theorem treeRCP_p_equiv_sp :
    PSimulates spSystem treeRCPSystem ∧ PSimulates treeRCPSystem spSystem :=
  sp_equiv_treeRCP

/-- Binary bit size of a `TreeRCPTree n`, matching `RCPStep.bitSize` node-for-node. -/
def treeRCPBitSize {n : Nat} : TreeRCPTree n → Nat
  | .axClause c => 1 + lineqBitSize (clauseToCPLineq c)
  | .axNonneg v => 1 + lineqBitSize (spBoxNonneg v)
  | .axUpper v => 1 + lineqBitSize (spBoxUpper v)
  | .axSplit q => 1 + lineqBitSize q + lineqBitSize (negSlab q)
  | .weaken target sub => treeRCPBitSize sub + (1 + target.foldl (fun acc l => acc + lineqBitSize l) 0)
  | .elimContra l Γ sub =>
      treeRCPBitSize sub + (1 + lineqBitSize l + Γ.foldl (fun acc m => acc + lineqBitSize m) 0)
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂ =>
      treeRCPBitSize t₁ + treeRCPBitSize t₂ +
        (1 + lineqBitSize l₁ + lineqBitSize l₂ + lineqBitSize (l₁.add l₂) +
          (Γ₁ ++ Γ₂).foldl (fun acc m => acc + lineqBitSize m) 0)
  | .scale k l Γ sub =>
      treeRCPBitSize sub + (1 + Nat.log2 (k + 1) + 1 + lineqBitSize l + lineqBitSize (l.scale k) +
        Γ.foldl (fun acc m => acc + lineqBitSize m) 0)
  | .div d l Γ sub =>
      treeRCPBitSize sub + (1 + Nat.log2 (d + 1) + 1 + lineqBitSize l + lineqBitSize (l.div d) +
        Γ.foldl (fun acc m => acc + lineqBitSize m) 0)
  | .cut q Γ₁ Γ₂ t₁ t₂ =>
      treeRCPBitSize t₁ + treeRCPBitSize t₂ +
        (1 + lineqBitSize q + lineqBitSize (negSlab q) +
          (Γ₁ ++ Γ₂).foldl (fun acc m => acc + lineqBitSize m) 0)

/-- Unary weight size of a `TreeRCPTree n`, matching `RCPStep.unarySize` node-for-node. -/
def treeRCPUnarySize {n : Nat} : TreeRCPTree n → Nat
  | .axClause c => 1 + cplineqUnaryWeight (clauseToCPLineq c)
  | .axNonneg v => 1 + cplineqUnaryWeight (spBoxNonneg v)
  | .axUpper v => 1 + cplineqUnaryWeight (spBoxUpper v)
  | .axSplit q => 1 + cplineqUnaryWeight q + cplineqUnaryWeight (negSlab q)
  | .weaken target sub =>
      treeRCPUnarySize sub + (1 + target.foldl (fun acc l => acc + cplineqUnaryWeight l) 0)
  | .elimContra l Γ sub =>
      treeRCPUnarySize sub +
        (1 + cplineqUnaryWeight l + Γ.foldl (fun acc m => acc + cplineqUnaryWeight m) 0)
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂ =>
      treeRCPUnarySize t₁ + treeRCPUnarySize t₂ +
        (1 + cplineqUnaryWeight l₁ + cplineqUnaryWeight l₂ + cplineqUnaryWeight (l₁.add l₂) +
          (Γ₁ ++ Γ₂).foldl (fun acc m => acc + cplineqUnaryWeight m) 0)
  | .scale k l Γ sub =>
      treeRCPUnarySize sub + (1 + k + cplineqUnaryWeight l + cplineqUnaryWeight (l.scale k) +
        Γ.foldl (fun acc m => acc + cplineqUnaryWeight m) 0)
  | .div d l Γ sub =>
      treeRCPUnarySize sub + (1 + d + cplineqUnaryWeight l + cplineqUnaryWeight (l.div d) +
        Γ.foldl (fun acc m => acc + cplineqUnaryWeight m) 0)
  | .cut q Γ₁ Γ₂ t₁ t₂ =>
      treeRCPUnarySize t₁ + treeRCPUnarySize t₂ +
        (1 + cplineqUnaryWeight q + cplineqUnaryWeight (negSlab q) +
          (Γ₁ ++ Γ₂).foldl (fun acc m => acc + cplineqUnaryWeight m) 0)

/-- Binary bit-length packaging of `Tree-R(CP)`. -/
def bitTreeRCPSystem : CNFProofSystem where
  Proof := fun cnf => TreeRCPProof cnf
  size := fun π => treeRCPBitSize π.tree
  sound := fun π => treeRCP_sound π

/-- Unary-weight packaging of `Tree-R(CP)`. -/
def unaryTreeRCPSystem : CNFProofSystem where
  Proof := fun cnf => TreeRCPProof cnf
  size := fun π => treeRCPUnarySize π.tree
  sound := fun π => treeRCP_sound π

private theorem cpClauseSplitCheck_of_eq_cons {n : Nat} {G : CPClause n} {l : CPLineq n}
    {Γ target : CPClause n} (heq : G = l :: Γ) (hsub : ∀ m ∈ Γ, m ∈ target) :
    cpClauseSplitCheck G l target = true := by
  refine (cpClauseSplitCheck_iff G l target).mpr fun m hm => ?_
  rw [heq] at hm
  rcases List.mem_cons.mp hm with rfl | hmem
  · exact Or.inl rfl
  · exact Or.inr (hsub m hmem)

private theorem treeRCP_unary_step {n : Nat} {cnf : CNF n}
    {b b1 b2 : RCPBuilder cnf} {s : RCPStep n} {tsub tb1 tu1 tc tb tu : Nat}
    (hext : ∃ ext, b1.steps = b.steps ++ ext) (hst : b2.steps = b1.steps ++ [s])
    (hl : b1.steps.length = b.steps.length + tsub)
    (hb : b1.steps.foldl (fun acc x => acc + x.bitSize) 0 =
      b.steps.foldl (fun acc x => acc + x.bitSize) 0 + tb1)
    (hu : b1.steps.foldl (fun acc x => acc + x.unarySize) 0 =
      b.steps.foldl (fun acc x => acc + x.unarySize) 0 + tu1)
    (htl : tc = 1 + tsub) (htb : tb = tb1 + s.bitSize) (htu : tu = tu1 + s.unarySize) :
    (∃ ext, b2.steps = b.steps ++ ext) ∧ b2.steps.length = b.steps.length + tc ∧
    b2.steps.foldl (fun acc x => acc + x.bitSize) 0 =
      b.steps.foldl (fun acc x => acc + x.bitSize) 0 + tb ∧
    b2.steps.foldl (fun acc x => acc + x.unarySize) 0 =
      b.steps.foldl (fun acc x => acc + x.unarySize) 0 + tu := by
  obtain ⟨e1, he1⟩ := hext
  refine ⟨⟨e1 ++ [s], by rw [hst, he1, List.append_assoc]⟩,
    by rw [hst, List.length_append, List.length_singleton, hl, htl]; omega,
    by rw [hst, List.foldl_append, List.foldl_cons, List.foldl_nil, hb, htb]; omega,
    by rw [hst, List.foldl_append, List.foldl_cons, List.foldl_nil, hu, htu]; omega⟩

private theorem treeRCP_binary_step {n : Nat} {cnf : CNF n}
    {b b1 b2 b3 : RCPBuilder cnf} {s : RCPStep n} {t1l t2l t1b t2b t1u t2u tc tb tu : Nat}
    (hext1 : ∃ ext, b1.steps = b.steps ++ ext) (hext2 : ∃ ext, b2.steps = b1.steps ++ ext)
    (hst : b3.steps = b2.steps ++ [s])
    (hl1 : b1.steps.length = b.steps.length + t1l)
    (hl2 : b2.steps.length = b1.steps.length + t2l)
    (hb1 : b1.steps.foldl (fun acc x => acc + x.bitSize) 0 =
      b.steps.foldl (fun acc x => acc + x.bitSize) 0 + t1b)
    (hb2 : b2.steps.foldl (fun acc x => acc + x.bitSize) 0 =
      b1.steps.foldl (fun acc x => acc + x.bitSize) 0 + t2b)
    (hu1 : b1.steps.foldl (fun acc x => acc + x.unarySize) 0 =
      b.steps.foldl (fun acc x => acc + x.unarySize) 0 + t1u)
    (hu2 : b2.steps.foldl (fun acc x => acc + x.unarySize) 0 =
      b1.steps.foldl (fun acc x => acc + x.unarySize) 0 + t2u)
    (htl : tc = 1 + t1l + t2l) (htb : tb = t1b + t2b + s.bitSize) (htu : tu = t1u + t2u + s.unarySize) :
    (∃ ext, b3.steps = b.steps ++ ext) ∧ b3.steps.length = b.steps.length + tc ∧
    b3.steps.foldl (fun acc x => acc + x.bitSize) 0 =
      b.steps.foldl (fun acc x => acc + x.bitSize) 0 + tb ∧
    b3.steps.foldl (fun acc x => acc + x.unarySize) 0 =
      b.steps.foldl (fun acc x => acc + x.unarySize) 0 + tu := by
  obtain ⟨e1, he1⟩ := hext1
  obtain ⟨e2, he2⟩ := hext2
  refine ⟨⟨e1 ++ e2 ++ [s], by rw [hst, he2, he1]; simp only [List.append_assoc]⟩,
    by rw [hst, List.length_append, List.length_singleton, hl2, hl1, htl]; omega,
    by rw [hst, List.foldl_append, List.foldl_cons, List.foldl_nil, hb2, hb1, htb]; omega,
    by rw [hst, List.foldl_append, List.foldl_cons, List.foldl_nil, hu2, hu1, htu]; omega⟩

private def treeRCP_leaf_step {n : Nat} {cnf : CNF n} (b : RCPBuilder cnf) (s : RCPStep n)
    (hval : s.isValid cnf b.derived = true) :
    { pr : RCPBuilder cnf × Nat //
      (∃ ext, pr.1.steps = b.steps ++ ext) ∧ pr.2 < pr.1.steps.length ∧
      pr.1.derived[pr.2]? = some s.clause ∧ pr.1.steps.length = b.steps.length + 1 ∧
      pr.1.steps.foldl (fun acc x => acc + x.bitSize) 0 =
        b.steps.foldl (fun acc x => acc + x.bitSize) 0 + s.bitSize ∧
      pr.1.steps.foldl (fun acc x => acc + x.unarySize) 0 =
        b.steps.foldl (fun acc x => acc + x.unarySize) 0 + s.unarySize } :=
  let ⟨⟨b1, idx1⟩, hst1, hidx1, hder1⟩ := b.push s hval
  ⟨(b1, idx1), ⟨[s], hst1⟩,
    by rw [hst1, List.length_append, List.length_singleton, hidx1]; exact Nat.lt_succ_self _,
    hder1, by rw [hst1, List.length_append, List.length_singleton],
    by rw [hst1, List.foldl_append, List.foldl_cons, List.foldl_nil],
    by rw [hst1, List.foldl_append, List.foldl_cons, List.foldl_nil]⟩

/-- Exact postorder flattening of any valid `TreeRCPTree` into `RCPBuilder`, adding `t.size`
steps with exact `bitSize` and `unarySize` preservation. -/
private def treeRCPToBuilder {n : Nat} {cnf : CNF n} :
    ∀ (t : TreeRCPTree n) (b : RCPBuilder cnf),
      t.isValid cnf = true →
      { pr : RCPBuilder cnf × Nat //
        (∃ ext, pr.1.steps = b.steps ++ ext) ∧
        pr.2 < pr.1.steps.length ∧
        pr.1.derived[pr.2]? = some t.clause ∧
        pr.1.steps.length = b.steps.length + t.size ∧
        pr.1.steps.foldl (fun acc s => acc + s.bitSize) 0 =
          b.steps.foldl (fun acc s => acc + s.bitSize) 0 + treeRCPBitSize t ∧
        pr.1.steps.foldl (fun acc s => acc + s.unarySize) 0 =
          b.steps.foldl (fun acc s => acc + s.unarySize) 0 + treeRCPUnarySize t }
  | .axClause c, b, hv =>
      treeRCP_leaf_step b (.axClause c)
        (by dsimp only [RCPStep.isValid]; exact (cnfMemBool_iff c cnf).mpr (of_decide_eq_true hv))
  | .axNonneg v, b, _ => treeRCP_leaf_step b (.axNonneg v) rfl
  | .axUpper v, b, _ => treeRCP_leaf_step b (.axUpper v) rfl
  | .axSplit q, b, _ => treeRCP_leaf_step b (.axSplit q) rfl
  | .weaken target sub, b, hv => by
      have hv' : sub.isValid cnf = true ∧ ∀ m ∈ sub.clause, cpClauseMem m target = true := by
        simp only [TreeRCPTree.isValid, Bool.and_eq_true, List.all_eq_true] at hv; exact hv
      have r1 := treeRCPToBuilder sub b hv'.1
      let s := RCPStep.weaken r1.1.2 target
      obtain ⟨⟨b2, idx2⟩, hst2, hidx2, hder2⟩ := r1.1.1.push s (by
        dsimp only [s, RCPStep.isValid]; rw [r1.2.2.2.1]
        exact (cpClauseSubset_iff _ _).mpr fun m hm => (cpClauseMem_iff m target).mp (hv'.2 m hm))
      have hst := treeRCP_unary_step r1.2.1 hst2 r1.2.2.2.2.1 r1.2.2.2.2.2.1 r1.2.2.2.2.2.2 rfl rfl rfl
      exact ⟨(b2, idx2), hst.1,
        by rw [hst2, List.length_append, List.length_singleton, hidx2]; exact Nat.lt_succ_self _,
        hder2, hst.2.1, hst.2.2.1, hst.2.2.2⟩
  | .elimContra l Γ sub, b, hv => by
      have hv' : sub.isValid cnf = true ∧ sub.clause = l :: Γ ∧ l.isContradiction = true := by
        simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
        exact ⟨hv.1.1, (cpClauseBeq_iff _ _).mp hv.1.2, hv.2⟩
      have r1 := treeRCPToBuilder sub b hv'.1
      let s := RCPStep.elimContra r1.1.2 l Γ
      obtain ⟨⟨b2, idx2⟩, hst2, hidx2, hder2⟩ := r1.1.1.push s (by
        dsimp only [s, RCPStep.isValid]; rw [r1.2.2.2.1, Bool.and_eq_true]
        exact ⟨hv'.2.2, cpClauseSplitCheck_of_eq_cons hv'.2.1 fun _ h => h⟩)
      have hst := treeRCP_unary_step r1.2.1 hst2 r1.2.2.2.2.1 r1.2.2.2.2.2.1 r1.2.2.2.2.2.2 rfl rfl rfl
      exact ⟨(b2, idx2), hst.1,
        by rw [hst2, List.length_append, List.length_singleton, hidx2]; exact Nat.lt_succ_self _,
        hder2, hst.2.1, hst.2.2.1, hst.2.2.2⟩
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂, b, hv => by
      have hv' : t₁.isValid cnf = true ∧ t₂.isValid cnf = true ∧
          t₁.clause = l₁ :: Γ₁ ∧ t₂.clause = l₂ :: Γ₂ := by
        simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
        exact ⟨hv.1.1.1, hv.1.1.2, (cpClauseBeq_iff _ _).mp hv.1.2, (cpClauseBeq_iff _ _).mp hv.2⟩
      have r1 := treeRCPToBuilder t₁ b hv'.1
      have r2 := treeRCPToBuilder t₂ r1.1.1 hv'.2.1
      let s := RCPStep.add r1.1.2 r2.1.2 l₁ l₂ (Γ₁ ++ Γ₂)
      obtain ⟨⟨bf, idxf⟩, hstf, hidxf, hderf⟩ := r2.1.1.push s (by
        obtain ⟨e2, he2⟩ := r2.2.1
        dsimp only [s, RCPStep.isValid]
        rw [r1.1.1.get_mono he2 r1.2.2.2.1, r2.2.2.2.1, Bool.and_eq_true]
        exact ⟨cpClauseSplitCheck_of_eq_cons hv'.2.2.1 fun m hm => List.mem_append_left _ hm,
          cpClauseSplitCheck_of_eq_cons hv'.2.2.2 fun m hm => List.mem_append_right _ hm⟩)
      have hst := treeRCP_binary_step r1.2.1 r2.2.1 hstf r1.2.2.2.2.1 r2.2.2.2.2.1
        r1.2.2.2.2.2.1 r2.2.2.2.2.2.1 r1.2.2.2.2.2.2 r2.2.2.2.2.2.2 rfl rfl rfl
      exact ⟨(bf, idxf), hst.1,
        by rw [hstf, List.length_append, List.length_singleton, hidxf]; exact Nat.lt_succ_self _,
        hderf, hst.2.1, hst.2.2.1, hst.2.2.2⟩
  | .scale k l Γ sub, b, hv => by
      have hv' : sub.isValid cnf = true ∧ sub.clause = l :: Γ := by
        simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
        exact ⟨hv.1, (cpClauseBeq_iff _ _).mp hv.2⟩
      have r1 := treeRCPToBuilder sub b hv'.1
      let s := RCPStep.scale k r1.1.2 l Γ
      obtain ⟨⟨b2, idx2⟩, hst2, hidx2, hder2⟩ := r1.1.1.push s (by
        dsimp only [s, RCPStep.isValid]; rw [r1.2.2.2.1]
        exact cpClauseSplitCheck_of_eq_cons hv'.2 fun _ h => h)
      have hst := treeRCP_unary_step r1.2.1 hst2 r1.2.2.2.2.1 r1.2.2.2.2.2.1 r1.2.2.2.2.2.2 rfl rfl rfl
      exact ⟨(b2, idx2), hst.1,
        by rw [hst2, List.length_append, List.length_singleton, hidx2]; exact Nat.lt_succ_self _,
        hder2, hst.2.1, hst.2.2.1, hst.2.2.2⟩
  | .div d l Γ sub, b, hv => by
      have hv' : sub.isValid cnf = true ∧ sub.clause = l :: Γ ∧ 0 < d ∧ ∀ v, l.coeffs v % (d : Int) = 0 := by
        simp only [TreeRCPTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hv
        exact ⟨hv.1.1.1, (cpClauseBeq_iff _ _).mp hv.1.1.2, hv.1.2, fun v => hv.2 v (List.mem_finRange v)⟩
      have r1 := treeRCPToBuilder sub b hv'.1
      let s := RCPStep.div d r1.1.2 l Γ
      obtain ⟨⟨b2, idx2⟩, hst2, hidx2, hder2⟩ := r1.1.1.push s (by
        dsimp only [s, RCPStep.isValid]; rw [r1.2.2.2.1, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨decide_eq_true hv'.2.2.1, (cplineqDivisible_iff d l).mpr hv'.2.2.2⟩,
          cpClauseSplitCheck_of_eq_cons hv'.2.1 fun _ h => h⟩)
      have hst := treeRCP_unary_step r1.2.1 hst2 r1.2.2.2.2.1 r1.2.2.2.2.2.1 r1.2.2.2.2.2.2 rfl rfl rfl
      exact ⟨(b2, idx2), hst.1,
        by rw [hst2, List.length_append, List.length_singleton, hidx2]; exact Nat.lt_succ_self _,
        hder2, hst.2.1, hst.2.2.1, hst.2.2.2⟩
  | .cut q Γ₁ Γ₂ t₁ t₂, b, hv => by
      have hv' : t₁.isValid cnf = true ∧ t₂.isValid cnf = true ∧
          t₁.clause = q :: Γ₁ ∧ t₂.clause = negSlab q :: Γ₂ := by
        simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
        exact ⟨hv.1.1.1, hv.1.1.2, (cpClauseBeq_iff _ _).mp hv.1.2, (cpClauseBeq_iff _ _).mp hv.2⟩
      have r1 := treeRCPToBuilder t₁ b hv'.1
      have r2 := treeRCPToBuilder t₂ r1.1.1 hv'.2.1
      let s := RCPStep.cut r1.1.2 r2.1.2 q (Γ₁ ++ Γ₂)
      obtain ⟨⟨bf, idxf⟩, hstf, hidxf, hderf⟩ := r2.1.1.push s (by
        obtain ⟨e2, he2⟩ := r2.2.1
        dsimp only [s, RCPStep.isValid]
        rw [r1.1.1.get_mono he2 r1.2.2.2.1, r2.2.2.2.1, Bool.and_eq_true]
        exact ⟨cpClauseSplitCheck_of_eq_cons hv'.2.2.1 fun m hm => List.mem_append_left _ hm,
          cpClauseSplitCheck_of_eq_cons hv'.2.2.2 fun m hm => List.mem_append_right _ hm⟩)
      have hst := treeRCP_binary_step r1.2.1 r2.2.1 hstf r1.2.2.2.2.1 r2.2.2.2.2.1
        r1.2.2.2.2.2.1 r2.2.2.2.2.2.1 r1.2.2.2.2.2.2 r2.2.2.2.2.2.2 rfl rfl rfl
      exact ⟨(bf, idxf), hst.1,
        by rw [hstf, List.length_append, List.length_singleton, hidxf]; exact Nat.lt_succ_self _,
        hderf, hst.2.1, hst.2.2.1, hst.2.2.2⟩

/-- Postorder compilation of any `TreeRCPProof cnf` into a DAG `RCPProof cnf` with exact linear
line-count, binary bit-size, and unary-weight preservation. -/
def treeRCP_to_rcp {n : Nat} {cnf : CNF n} (π : TreeRCPProof cnf) :
    { π' : RCPProof cnf //
      π'.numLines ≤ π.size + 1 ∧
      π'.bitSize ≤ treeRCPBitSize π.tree + 1 ∧
      π'.unarySize ≤ treeRCPUnarySize π.tree + 1 } := by
  have r1 := treeRCPToBuilder π.tree (RCPBuilder.empty cnf) π.valid
  have hder : r1.1.1.derived[r1.1.2]? = some [] := by rw [r1.2.2.2.1, π.root_nil]
  obtain ⟨⟨bf, idxf⟩, hstf, hidxf, _⟩ := r1.1.1.push (.weaken r1.1.2 []) (by
    dsimp only [RCPStep.isValid]; rw [hder]; rfl)
  dsimp only at hstf hidxf
  let rcp : RCPProof cnf := bf.toProof
    (by rw [hstf]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    (by simp only [hstf, List.getLast_append_singleton]; rfl)
  refine ⟨rcp, ?_, ?_, ?_⟩
  · have hlen := r1.2.2.2.2.1; dsimp only [RCPBuilder.empty, List.length_nil] at hlen
    dsimp only [rcp, RCPProof.numLines, RCPBuilder.toProof, TreeRCPProof.size]
    rw [hstf, List.length_append, List.length_singleton, hlen]
    omega
  · have hb := r1.2.2.2.2.2.1; dsimp only [RCPBuilder.empty, List.foldl_nil] at hb
    have hs1 : (RCPStep.weaken r1.1.2 ([] : CPClause n)).bitSize = 1 := rfl
    dsimp only [rcp, RCPProof.bitSize, RCPBuilder.toProof]
    rw [hstf, List.foldl_append, List.foldl_cons, List.foldl_nil, hb, hs1]
    omega
  · have hu := r1.2.2.2.2.2.2; dsimp only [RCPBuilder.empty, List.foldl_nil] at hu
    have hs1 : (RCPStep.weaken r1.1.2 ([] : CPClause n)).unarySize = 1 := rfl
    dsimp only [rcp, RCPProof.unarySize, RCPBuilder.toProof]
    rw [hstf, List.foldl_append, List.foldl_cons, List.foldl_nil, hu, hs1]
    omega

/-- `Tree-R(CP) ≤_p R(CP)` in line-count complexity. -/
theorem rcpLine_p_simulates_treeRCP : PSimulates rcpLineSystem treeRCPSystem := by
  refine ⟨2, 1, fun π => ?_⟩
  obtain ⟨π', hlen, _, _⟩ := treeRCP_to_rcp π
  refine ⟨π', ?_⟩
  dsimp only [rcpLineSystem, treeRCPSystem] at hlen ⊢
  rw [Nat.pow_one]; omega

/-- `Tree-R(CP) ≤_p R(CP)` in binary bit-length complexity. -/
theorem rcp_p_simulates_bitTreeRCP : PSimulates rcpSystem bitTreeRCPSystem := by
  refine ⟨2, 1, fun π => ?_⟩
  obtain ⟨π', _, hbit, _⟩ := treeRCP_to_rcp π
  refine ⟨π', ?_⟩
  dsimp only [rcpSystem, bitTreeRCPSystem] at hbit ⊢
  rw [Nat.pow_one]; omega

/-- `Unary-Tree-R(CP) ≤_p Unary-R(CP)`. -/
theorem unaryRCP_p_simulates_unaryTreeRCP : PSimulates unaryRCPSystem unaryTreeRCPSystem := by
  refine ⟨2, 1, fun π => ?_⟩
  obtain ⟨π', _, _, hun⟩ := treeRCP_to_rcp π
  refine ⟨π', ?_⟩
  dsimp only [unaryRCPSystem, unaryTreeRCPSystem] at hun ⊢
  rw [Nat.pow_one]; omega

end PNP.DisjunctiveCuttingPlanes
