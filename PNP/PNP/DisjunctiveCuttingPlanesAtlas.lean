/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DisjunctiveCuttingPlanesCore
import PNP.ResCPFeasibleInterpolationCore
import PNP.ResCPExponentialLowerBounds
import PNP.TC0FregeCore
import PNP.TC0FregeSimulations
import PNP.StabbingPlanesCore
import PNP.StabbingPlanesTseitinAndPHP
import PNP.ResKCoreAndHierarchy
import PNP.ResKSwitchingAndSeparations

/-!
# Disjunctive Cutting Planes (`R(CP)`) Frontier & Simulation Lattice Atlas

This module completes the `R(CP)` formalization suite by establishing the upper-simulation bridge
from unary-weight Disjunctive Cutting Planes (`unaryRCPSystem`) into constant-depth threshold
Frege (`tc0PKFregeSystem d` for every `d ≥ 1`) and ordinary Frege (`pkFregeSystem`), and by
assembling the complete simulation, separation, and feasible-interpolation lattice for `R(CP)`:

1. **Multi-Succedent Threshold Sequent Compilation (`Section 1`):**
   - Compiles every `CPClause n` `Γ` directly as a multi-succedent depth-`1` threshold sequent
     `⟨[], Γ.map lineqToPKT⟩ : PKTSequent n` in `TC0Frege`, preserving formula depth `= 1` with no
     `orList` wrapper overhead.
   - Constructs polynomial-step `PKTDerives` gadgets (`pkt_rcp_clause`, `pkt_rcp_split`,
     `pkt_rcp_contra_split`, `pkt_rcp_overflow`, `pkt_rcp_add`, `pkt_rcp_scale`, `pkt_rcp_div`)
     covering all ten rules of `RCPStep`, handling zero-coefficient inequalities without external
     scalar-parameter caps.

2. **Polynomial Simulation `Unary-R(CP) ≤_p TC⁰-Frege ≤_p Frege` (`Section 2`):**
   - Compiles any `Unary-R(CP)` refutation `π : RCPProof cnf` into a depth-`d` `PKTRefutation cnf d`
     (`unaryRCP_to_tc0_frege`) for every `d ≥ 1`, proving `tc0Frege_p_simulates_unaryRCP` and
     `frege_p_simulates_unaryRCP`, together with corollaries for `Unary-R_k(CP)`, `Unary-R_1(CP)`,
     and `Unary-Tree-R(CP)`.

3. **Unified `R(CP)` Simulation Lattice & Strict Hierarchy (`Section 3`):**
   - Synthesizes `DAGRes ≡_p Res(1) ⊊_p CP =_p R_1(CP) ≤_p Tree-R(CP) ≡_p SP ≤_p R(CP)` across
     line-count, binary bit-size, and unary weight metrics, `Res(k) ⊊_p R(CP)`, `R_k(CP)` width
     monotonicity, and `Unary-R(CP) ≤_p TC⁰-Frege ≤_p Frege`.

4. **Feasible Interpolation & Master Frontier Atlas (`Section 4`):**
   - Contrasts the monotone real feasible-interpolation barrier for bounded-width `Unary-R_k(CP)`
     and split-separated `Tree-R(CP)` on `Clique–Coloring` (`2 ^ Ω((n / k) ^ (1 / 8))` and
     `2 ^ Ω(n ^ (1 / 8))`) against `Unary-R(CP) ≤_p TC⁰-Frege`, and exports the capstone structure
     `DisjunctiveCuttingPlanesAtlasPackage` (`disjunctive_cutting_planes_atlas`).

## References

- Jan Krajíček, *Disjunctive cutting planes*, 1998; and *Discretely ordered modules as a
  first-order extension of the cutting planes proof system*, J. Symbolic Logic, 1998.
- Pavel Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone computations*,
  J. Symbolic Logic 62(3):981–998, 1997.
- Paul Beame, Noah Fleming, Russell Impagliazzo, Antonina Kolokolova, Denis Pankratov,
  Toniann Pitassi, and Robert Robere, *Stabbing planes*, ITCS 2018.
- Noah Fleming, Denis Pankratov, Toniann Pitassi, and Robert Robere, *Stabbing planes*,
  J. ACM, 2022 (`doi:10.1145/3486680`).
- Samuel R. Buss and Toniann Pitassi, *Resolution and the weak pigeonhole principle*,
  CSL 1997.
-/

namespace PNP.DisjunctiveCuttingPlanesAtlas

open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.MonotoneKWAndRazborovBarrier (cliqueColoringSplitCNF)
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.StabbingPlanes
open PNP.TC0Frege
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneUnsatCertificateCore (AllBinaryMRC)
open PNP.DisjunctiveCuttingPlanes
open PNP.PudlakRealMonotoneCore
open PNP.TreeCPCommunicationCore
open PNP.ResCPFeasibleInterpolationCore
open PNP.ResCPExponentialLowerBounds
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations

/-! ## Section 1: Depth-1 `PKT` Gadgets for Disjunctive Cutting Planes Rules -/

/-- Canonical depth-`1` threshold width budget parameterized by unary inequality bound `M`. -/
def rcpPKTWidth (M : Nat) : Nat := 128 * M + 64

/-- Uniform polynomial step budget for simulating one `RCPStep` inside `PKT`. -/
def rcpPKTStepCost (M : Nat) : Nat := 8000000 * (M + 6) ^ 5

/-- Sequent translation of a disjunctive `CPClause n` as a multi-succedent depth-`1` sequent
`⟨[], Γ.map lineqToPKT⟩` with zero alternation overhead. -/
def cpClauseToPKTSequent {n : Nat} (Γ : CPClause n) : PKTSequent n :=
  ⟨[], Γ.map lineqToPKT⟩

private def rcpLitsLen {n : Nat} (coeffs : Fin n → Int) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => (coeffs v).natAbs + rcpLitsLen coeffs vs

private theorem coeffLits_length {n : Nat} (v : Fin n) (c : Int) :
    (coeffLits v c).length = c.natAbs := by
  dsimp only [coeffLits]
  split <;> simp only [List.length_replicate] <;> omega

private theorem rcpLitsLen_eq_flatMap {n : Nat} (coeffs : Fin n → Int) (vs : List (Fin n)) :
    (vs.flatMap (fun v => coeffLits v (coeffs v))).length = rcpLitsLen coeffs vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.flatMap_cons, List.length_append, coeffLits_length, rcpLitsLen, ih]

private theorem coeffShift_le_natAbs (c : Int) : coeffShift c ≤ c.natAbs := by
  dsimp only [coeffShift]
  split <;> omega

private theorem shiftSum_le_rcpLitsLen {n : Nat} (coeffs : Fin n → Int) (vs : List (Fin n)) :
    shiftSum coeffs vs ≤ rcpLitsLen coeffs vs := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
      exact Nat.add_le_add (coeffShift_le_natAbs (coeffs v)) ih

private theorem foldl_natAbs_add_init {n : Nat} (l : CPLineq n)
    (vs : List (Fin n)) (init : Nat) :
    vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init = init + rcpLitsLen l.coeffs vs := by
  induction vs generalizing init with
  | nil => simp [rcpLitsLen]
  | cons v vs ih =>
      simp only [List.foldl_cons, ih, rcpLitsLen, Nat.add_assoc]

/-- Every `CPLineq n` has `(lineqLits l).length ≤ cplineqUnaryWeight l`. -/
theorem lineqLits_length_le_cplineqUnaryWeight {n : Nat} (l : CPLineq n) :
    (lineqLits l).length ≤ cplineqUnaryWeight l := by
  dsimp only [lineqLits, cplineqUnaryWeight]
  rw [rcpLitsLen_eq_flatMap, foldl_natAbs_add_init]
  exact Nat.le_add_left _ _

/-- Every `CPLineq n` has `lineqShift l ≤ (lineqLits l).length`. -/
theorem lineqShift_le_lineqLits_length {n : Nat} (l : CPLineq n) :
    lineqShift l ≤ (lineqLits l).length := by
  dsimp only [lineqShift, lineqLits]
  rw [rcpLitsLen_eq_flatMap]
  exact shiftSum_le_rcpLitsLen l.coeffs (List.finRange n)

/-- Every `CPLineq n` has `lineqThresh l ≤ 2 * cplineqUnaryWeight l`. -/
theorem lineqThresh_le_two_mul_cplineqUnaryWeight {n : Nat} (l : CPLineq n) :
    lineqThresh l ≤ 2 * cplineqUnaryWeight l := by
  dsimp only [lineqThresh]
  have h1 : lineqShift l ≤ cplineqUnaryWeight l :=
    Nat.le_trans (lineqShift_le_lineqLits_length l) (lineqLits_length_le_cplineqUnaryWeight l)
  have h2 : l.rhs.natAbs + 1 ≤ cplineqUnaryWeight l := by
    dsimp only [cplineqUnaryWeight]
    rw [foldl_natAbs_add_init]
    omega
  omega

private theorem mem_lineqLits_iff {n : Nat} (l : CPLineq n) (φ : PKTFormula n) :
    φ ∈ lineqLits l ↔ ∃ v : Fin n, φ ∈ coeffLits v (l.coeffs v) := by
  simp only [lineqLits, List.mem_flatMap, List.mem_finRange, true_and]

private theorem coeffLits_mem_size_le_2 {n : Nat} (v : Fin n) (c : Int) {φ : PKTFormula n}
    (hφ : φ ∈ coeffLits v c) : φ.size ≤ 2 := by
  dsimp only [coeffLits] at hφ
  split at hφ
  · rw [(List.mem_replicate.mp hφ).2]; exact Nat.le_succ 1
  · rw [(List.mem_replicate.mp hφ).2]; exact Nat.le_refl 2

private theorem lineqLits_depth_size {n : Nat} (l : CPLineq n) :
    PKTFormula.depth.maxDepth (lineqLits l) = 0 ∧
    PKTFormula.size.sumSize (lineqLits l) ≤ 2 * (lineqLits l).length := by
  have hall : ∀ φ ∈ lineqLits l, φ.depth = 0 ∧ φ.size ≤ 2 := by
    intro φ hφ
    obtain ⟨v, hv⟩ := (mem_lineqLits_iff l φ).mp hφ
    dsimp only [coeffLits] at hv
    split at hv <;> rw [(List.mem_replicate.mp hv).2]
    · exact ⟨rfl, Nat.le_succ 1⟩
    · exact ⟨rfl, Nat.le_refl 2⟩
  refine ⟨Nat.eq_zero_of_le_zero ((PKTFormula.maxDepth_le_iff _ _).mpr fun φ hφ =>
    Nat.le_of_eq (hall φ hφ).1), ?_⟩
  rw [Nat.mul_comm]
  exact PKTFormula.sumSize_le_length_mul 2 (lineqLits l) fun φ hφ => (hall φ hφ).2

private theorem lineqToPKT_depth_cf {n : Nat} (l : CPLineq n) : (lineqToPKT l).depth = 1 := by
  dsimp only [lineqToPKT, PKTFormula.depth]
  rw [(lineqLits_depth_size l).1]

private theorem size_lineqToPKT_cf {n : Nat} (l : CPLineq n) :
    (lineqToPKT l).size ≤ 2 * (lineqLits l).length + 1 := by
  dsimp only [lineqToPKT, PKTFormula.size]
  have := (lineqLits_depth_size l).2
  omega

private theorem maxDepth_map_lineqToPKT {n : Nat} (Γ : CPClause n) :
    PKTFormula.depth.maxDepth (Γ.map lineqToPKT) ≤ 1 := by
  rw [PKTFormula.maxDepth_le_iff]
  intro φ hφ
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
  rw [lineqToPKT_depth_cf]

private theorem sumSize_map_lineqToPKT_le {n : Nat} (Γ : CPClause n) :
    PKTFormula.size.sumSize (Γ.map lineqToPKT) ≤
      2 * (Γ.map (fun l => (lineqLits l).length)).sum + Γ.length := by
  induction Γ with
  | nil => exact Nat.zero_le _
  | cons l Γ ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, PKTFormula.size.sumSize]
      have hs := size_lineqToPKT_cf l
      omega

private theorem sumSize_map_lineqToPKT_le_cplineqWeight {n : Nat} (Γ : CPClause n) :
    PKTFormula.size.sumSize (Γ.map lineqToPKT) ≤
      2 * (Γ.map cplineqUnaryWeight).sum + Γ.length := by
  have hsum : (Γ.map (fun l => (lineqLits l).length)).sum ≤ (Γ.map cplineqUnaryWeight).sum := by
    induction Γ with
    | nil => exact Nat.le_refl 0
    | cons l Γ ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (lineqLits_length_le_cplineqUnaryWeight l) ih
  exact Nat.le_trans (sumSize_map_lineqToPKT_le Γ) (by omega)

private theorem clause_sum_cplineqWeight_le_unarySize {n : Nat} (s : RCPStep n) :
    (s.clause.map cplineqUnaryWeight).sum + s.clause.length ≤ 4 * s.unarySize + 4 := by
  have hfold : ∀ (ls : CPClause n) (init : Nat),
      ls.foldl (fun acc l => acc + cplineqUnaryWeight l) init =
        init + (ls.map cplineqUnaryWeight).sum := by
    intro ls init
    induction ls generalizing init with
    | nil => simp
    | cons l ls ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]
  have hlen_le : ∀ ls : CPClause n, ls.length ≤ (ls.map cplineqUnaryWeight).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hpos := cplineqUnaryWeight_pos l
        omega
  cases s with
  | axClause c | axNonneg _ | axUpper _ =>
      simp only [RCPStep.clause, RCPStep.unarySize, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.add_zero]
      omega
  | axSplit q =>
      simp only [RCPStep.clause, RCPStep.unarySize, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.add_zero]
      have hns := cplineqUnaryWeight_add_negSlab q
      omega
  | weaken _ target | elimContra _ _ target | cut _ _ _ target =>
      simp only [RCPStep.clause, RCPStep.unarySize, hfold]
      have := hlen_le target; omega
  | scale _ _ _ target | div _ _ _ target | add _ _ _ _ target =>
      simp only [RCPStep.clause, RCPStep.unarySize, hfold, List.map_cons, List.sum_cons,
        List.length_cons]
      have := hlen_le target; omega

private theorem rcpStep_aux_cplineqWeights_le {n : Nat} (s : RCPStep n) :
    (∀ l ∈ s.clause, cplineqUnaryWeight l ≤ 4 * s.unarySize + 4) ∧
    (match s with
      | .axSplit q => cplineqUnaryWeight q ≤ s.unarySize ∧
          cplineqUnaryWeight (negSlab q) ≤ 2 * s.unarySize + 2
      | .scale _ _ l _ => cplineqUnaryWeight l ≤ s.unarySize
      | .div _ _ l _ => cplineqUnaryWeight l ≤ s.unarySize
      | .add _ _ l₁ l₂ _ =>
          cplineqUnaryWeight l₁ ≤ s.unarySize ∧ cplineqUnaryWeight l₂ ≤ s.unarySize
      | .elimContra _ l _ => cplineqUnaryWeight l ≤ s.unarySize
      | .cut _ _ q _ => cplineqUnaryWeight q ≤ s.unarySize ∧
          cplineqUnaryWeight (negSlab q) ≤ 2 * s.unarySize + 2
      | _ => True) := by
  have hmem_sum : ∀ (ls : CPClause n) {l : CPLineq n},
      l ∈ ls → cplineqUnaryWeight l ≤ (ls.map cplineqUnaryWeight).sum := by
    intro ls l hl
    induction ls with
    | nil => cases hl
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih hl') (Nat.le_add_left _ _)
  refine ⟨fun l hl => ?_, ?_⟩
  · have := hmem_sum s.clause hl
    have := clause_sum_cplineqWeight_le_unarySize s
    omega
  · cases s with
    | axClause _ | axNonneg _ | axUpper _ | weaken _ _ => trivial
    | axSplit q | cut _ _ q _ =>
        simp only [RCPStep.unarySize]
        have hns := cplineqUnaryWeight_add_negSlab q
        omega
    | elimContra _ _ _ | scale _ _ _ _ | div _ _ _ _ | add _ _ _ _ _ =>
        simp [RCPStep.unarySize]; omega

private theorem perm_flatMap_gen {α β : Type} (xs : List α) {f g : α → List β}
    (h : ∀ x ∈ xs, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      exact (h x List.mem_cons_self).append
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem perm_flatMap_append_gen {α β : Type} (f g : α → List β) (xs : List α) :
    (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap fun x => f x ++ g x) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      have hmid : (xs.flatMap f ++ (g x ++ xs.flatMap g)).Perm
          (g x ++ (xs.flatMap f ++ xs.flatMap g)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      have h1 : ((f x ++ xs.flatMap f) ++ (g x ++ xs.flatMap g)).Perm
          ((f x ++ g x) ++ (xs.flatMap f ++ xs.flatMap g)) := by
        rw [List.append_assoc (f x), List.append_assoc (f x) (g x)]
        exact List.Perm.append_left (f x) hmid
      exact h1.trans (List.Perm.append_left _ ih)

private theorem pkt_maxDepth_perm_eq {n : Nat} {xs ys : List (PKTFormula n)} (h : xs.Perm ys) :
    PKTFormula.depth.maxDepth xs = PKTFormula.depth.maxDepth ys :=
  Nat.le_antisymm
    ((PKTFormula.maxDepth_le_iff _ _).mpr fun _ hf =>
      PKTFormula.depth_le_maxDepth_of_mem (h.subset hf))
    ((PKTFormula.maxDepth_le_iff _ _).mpr fun _ hf =>
      PKTFormula.depth_le_maxDepth_of_mem (h.symm.subset hf))

private theorem rcp_perm_replicate_flatMap {α β : Type} (xs : List α) (f : α → List β)
    (k : Nat) :
    (List.replicate k (xs.flatMap f)).flatten.Perm
      (xs.flatMap fun x => (List.replicate k (f x)).flatten) := by
  induction k with
  | zero =>
      have hnil : (xs.flatMap fun _ => ([] : List β)) = [] := by
        induction xs with
        | nil => rfl
        | cons _ xs ih => simp [ih]
      simp [hnil]
  | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons]
      exact (List.Perm.append_left (xs.flatMap f) ih).trans
        (perm_flatMap_append_gen f (fun x => (List.replicate k (f x)).flatten) xs)

private theorem rcp_replicate_replicate_flatten {α : Type} (a : Nat) (x : α) (k : Nat) :
    (List.replicate k (List.replicate a x)).flatten = List.replicate (k * a) x := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, ih,
        Nat.add_mul, Nat.one_mul, Nat.add_comm (k * a) a, List.replicate_add]

private theorem rcp_coeff_lits_zero {n : Nat} {l : CPLineq n}
    (h0 : ∀ v : Fin n, l.coeffs v = 0) :
    lineqLits l = [] ∧ lineqShift l = 0 := by
  have hf : ∀ vs : List (Fin n),
      vs.flatMap (fun v => coeffLits v (l.coeffs v)) = [] ∧ shiftSum l.coeffs vs = 0 := by
    intro vs
    induction vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs ih =>
        have hcv : l.coeffs v = 0 := h0 v
        simp only [List.flatMap_cons, shiftSum]
        rw [ih.1, ih.2]
        simp [coeffLits, coeffShift, hcv]
  exact hf (List.finRange n)

private theorem rcp_pow_mono {X a b : Nat} (hX : 1 ≤ X) (hab : a ≤ b) : X ^ a ≤ X ^ b :=
  Nat.pow_le_pow_right hX hab

private theorem rcp_cmul2_le {c a b ca cb X : Nat} (ha : a ≤ ca * X) (hb : b ≤ cb * X) :
    c * a * b ≤ c * ca * cb * X ^ 2 := by
  have hm := Nat.mul_le_mul_left c (Nat.mul_le_mul ha hb)
  have heq1 : c * (a * b) = c * a * b := (Nat.mul_assoc c a b).symm
  have heq2 : c * (ca * X * (cb * X)) = c * ca * cb * X ^ 2 := by
    rw [Nat.pow_two]
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [heq1, heq2] at hm
  exact hm

private theorem rcp_cmul3_le {c a b d ca cb cd X : Nat}
    (ha : a ≤ ca * X) (hb : b ≤ cb * X) (hd : d ≤ cd * X) :
    c * a * b * d ≤ c * ca * cb * cd * X ^ 3 := by
  have hm := Nat.mul_le_mul (rcp_cmul2_le ha hb (c := c)) hd
  have heq2 : c * ca * cb * X ^ 2 * (cd * X) = c * ca * cb * cd * X ^ 3 := by
    rw [Nat.pow_succ X 2]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact heq2 ▸ hm

private theorem rcp_cmul4_le {c a b d e ca cb cd ce X : Nat}
    (ha : a ≤ ca * X) (hb : b ≤ cb * X) (hd : d ≤ cd * X) (he : e ≤ ce * X) :
    c * a * b * d * e ≤ c * ca * cb * cd * ce * X ^ 4 := by
  have hm := Nat.mul_le_mul (rcp_cmul3_le ha hb hd (c := c)) he
  have heq2 : c * ca * cb * cd * X ^ 3 * (ce * X) = c * ca * cb * cd * ce * X ^ 4 := by
    rw [Nat.pow_succ X 3]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact heq2 ▸ hm

private theorem rcp_mul_pow3_to_4 {a b ca cb X : Nat}
    (ha : a ≤ ca * X) (hb : b ≤ cb * X ^ 3) : a * b ≤ ca * cb * X ^ 4 := by
  have hm := Nat.mul_le_mul ha hb
  have heq : (ca * X) * (cb * X ^ 3) = ca * cb * X ^ 4 := by
    rw [Nat.pow_succ X 3]; ac_rfl
  exact heq ▸ hm

private theorem rcp_mul_pow4_to_5 {a b ca cb X : Nat}
    (ha : a ≤ ca * X) (hb : b ≤ cb * X ^ 4) : a * b ≤ ca * cb * X ^ 5 := by
  have hm := Nat.mul_le_mul ha hb
  have heq : (ca * X) * (cb * X ^ 4) = ca * cb * X ^ 5 := by
    rw [Nat.pow_succ X 4]; ac_rfl
  exact heq ▸ hm

private theorem rcp_x_le_pow {X k : Nat} (hX : 1 ≤ X) (hk : 1 ≤ k) : X ≤ X ^ k := by
  simpa only [Nat.pow_one] using Nat.pow_le_pow_right hX hk

private theorem rcp_overflow_poly_aux (A B X : Nat) (hX : 6 ≤ X) (hA : A ≤ X - 6) (hB : B ≤ X - 6) :
    20 * (A + 1) * (A + 1) * (A + 2) + 14 * (A + 1) * (B + 1) + 3 * B + 8 ≤
      1000 * X ^ 5 := by
  have hX1 : 1 ≤ X := Nat.le_trans (by omega) hX
  have h1 : A + 1 ≤ 1 * X := by omega
  have h2 : A + 2 ≤ 1 * X := by omega
  have h3 : B + 1 ≤ 1 * X := by omega
  have hc1 : 20 * (A + 1) * (A + 1) * (A + 2) ≤ 20 * X ^ 5 :=
    Nat.le_trans (rcp_cmul3_le h1 h1 h2) (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 20 (rcp_pow_mono hX1 (by omega : 3 ≤ 5)))
  have hc2 : 14 * (A + 1) * (B + 1) ≤ 14 * X ^ 5 :=
    Nat.le_trans (rcp_cmul2_le h1 h3) (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 14 (rcp_pow_mono hX1 (by omega : 2 ≤ 5)))
  have hB5 : 3 * B + 8 ≤ 11 * X ^ 5 :=
    Nat.le_trans (by omega : 3 * B + 8 ≤ 11 * X)
      (Nat.mul_le_mul_left 11 (rcp_x_le_pow hX1 (by omega : 1 ≤ 5)))
  have hsum : 20 * X ^ 5 + 14 * X ^ 5 + 11 * X ^ 5 ≤ 1000 * X ^ 5 := by omega
  omega

private theorem rcp_overflow_poly_le (A B M : Nat) (hA : A ≤ M) (hB : B ≤ M) :
    20 * (A + 1) * (A + 1) * (A + 2) + 14 * (A + 1) * (B + 1) + 3 * B + 8 ≤
      1000 * (M + 6) ^ 5 :=
  rcp_overflow_poly_aux A B (M + 6) (by omega) (by omega) (by omega)

private theorem rcp_sumOnes_poly_aux (S B X : Nat) (hX : 6 ≤ X) (hS : S ≤ X) (hB : B ≤ 2 * (X - 6)) :
    S * (10 + (B + 1) * (60 * ((B + 2) * (B + 2) * (B + 2)) + 20 * (X - 4) * (B + 2)) +
      28 * (B + 1) + 20) + 2 ≤ 1000000 * X ^ 5 := by
  have hX1 : 1 ≤ X := Nat.le_trans (by omega) hX
  have hb1 : B + 1 ≤ 2 * X := by omega
  have hb2 : B + 2 ≤ 2 * X := by omega
  have hm2 : X - 4 ≤ 2 * X := by omega
  have hc3 : 60 * ((B + 2) * (B + 2) * (B + 2)) ≤ 480 * X ^ 3 := by
    have t := rcp_cmul3_le hb2 hb2 hb2 (c := 60)
    simp only [Nat.mul_assoc] at t ⊢; exact Nat.le_trans t (by omega)
  have hm_prod : 20 * (X - 4) * (B + 2) ≤ 80 * X ^ 3 :=
    Nat.le_trans (rcp_cmul2_le hm2 hb2)
      (Nat.mul_le_mul_left 80 (rcp_pow_mono hX1 (by omega : 2 ≤ 3)))
  have hinner : 60 * ((B + 2) * (B + 2) * (B + 2)) + 20 * (X - 4) * (B + 2) ≤ 560 * X ^ 3 := by
    omega
  have hmul : (B + 1) * (60 * ((B + 2) * (B + 2) * (B + 2)) + 20 * (X - 4) * (B + 2)) ≤
      1120 * X ^ 4 :=
    Nat.le_trans (rcp_mul_pow3_to_4 hb1 hinner) (by omega)
  have hp4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX1
  have hX4 : X ≤ X ^ 4 := rcp_x_le_pow hX1 (by omega : 1 ≤ 4)
  have hlin : 10 + 28 * (B + 1) + 20 ≤ 880 * X ^ 4 := by
    have : 10 + 28 * (B + 1) + 20 ≤ 56 * X + 30 := by omega
    omega
  have hterm : 10 + (B + 1) * (60 * ((B + 2) * (B + 2) * (B + 2)) + 20 * (X - 4) * (B + 2)) +
      28 * (B + 1) + 20 ≤ 2000 * X ^ 4 := by omega
  have htot : S * (10 + (B + 1) * (60 * ((B + 2) * (B + 2) * (B + 2)) +
        20 * (X - 4) * (B + 2)) + 28 * (B + 1) + 20) ≤ 2000 * X ^ 5 :=
    Nat.le_trans (rcp_mul_pow4_to_5 (show S ≤ 1 * X by omega) hterm) (by omega)
  have hp5 : 1 ≤ X ^ 5 := Nat.one_le_pow _ _ hX1
  omega

private theorem rcp_sumOnes_poly_le (S B M : Nat) (hS : S ≤ M) (hB : B ≤ 2 * M) :
    S * (10 + (B + 1) * (60 * ((B + 2) * (B + 2) * (B + 2)) + 20 * (M + 2) * (B + 2)) +
      28 * (B + 1) + 20) + 2 ≤ 1000000 * (M + 6) ^ 5 := by
  have := rcp_sumOnes_poly_aux S B (M + 6) (by omega) (by omega) (by omega)
  rwa [show M + 6 - 4 = M + 2 by omega] at this

private theorem rcp_refute_poly_aux (S X : Nat) (hX : 6 ≤ X) (hS : S ≤ X) :
    S * (16 + (2 * (X - 6) + 1) * (100 * ((2 * (X - 6) + 2) * (2 * (X - 6) + 2) * (2 * (X - 6) + 2)) +
        20 * (X - 3) * (2 * (X - 6) + 2)) + 14 * (2 * (X - 6) + 1) * (X - 3) +
        3 * (X - 4) + 24) + 2 ≤ 1000000 * X ^ 5 := by
  have hX1 : 1 ≤ X := Nat.le_trans (by omega) hX
  have hm1 : 2 * (X - 6) + 1 ≤ 2 * X := by omega
  have hm2 : 2 * (X - 6) + 2 ≤ 2 * X := by omega
  have hm3 : X - 3 ≤ 1 * X := by omega
  have hc3 : 100 * ((2 * (X - 6) + 2) * (2 * (X - 6) + 2) * (2 * (X - 6) + 2)) ≤ 800 * X ^ 3 := by
    have t := rcp_cmul3_le hm2 hm2 hm2 (c := 100)
    simp only [Nat.mul_assoc] at t ⊢; exact Nat.le_trans t (by omega)
  have hmp : 20 * (X - 3) * (2 * (X - 6) + 2) ≤ 40 * X ^ 3 :=
    Nat.le_trans (rcp_cmul2_le hm3 hm2)
      (Nat.mul_le_mul_left 40 (rcp_pow_mono hX1 (by omega : 2 ≤ 3)))
  have hinner : 100 * ((2 * (X - 6) + 2) * (2 * (X - 6) + 2) * (2 * (X - 6) + 2)) +
      20 * (X - 3) * (2 * (X - 6) + 2) ≤ 840 * X ^ 3 := by omega
  have hmul : (2 * (X - 6) + 1) *
      (100 * ((2 * (X - 6) + 2) * (2 * (X - 6) + 2) * (2 * (X - 6) + 2)) +
        20 * (X - 3) * (2 * (X - 6) + 2)) ≤ 1680 * X ^ 4 :=
    Nat.le_trans (rcp_mul_pow3_to_4 hm1 hinner) (by omega)
  have hmp2 : 14 * (2 * (X - 6) + 1) * (X - 3) ≤ 28 * X ^ 4 :=
    Nat.le_trans (rcp_cmul2_le hm1 hm3)
      (Nat.mul_le_mul_left 28 (rcp_pow_mono hX1 (by omega : 2 ≤ 4)))
  have hX4 : X ≤ X ^ 4 := rcp_x_le_pow hX1 (by omega : 1 ≤ 4)
  have hp4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX1
  have hlin : 16 + 3 * (X - 4) + 24 ≤ 292 * X ^ 4 := by
    have : 16 + 3 * (X - 4) + 24 ≤ 3 * X + 40 := by omega
    omega
  have hterm : 16 + (2 * (X - 6) + 1) *
      (100 * ((2 * (X - 6) + 2) * (2 * (X - 6) + 2) * (2 * (X - 6) + 2)) +
        20 * (X - 3) * (2 * (X - 6) + 2)) + 14 * (2 * (X - 6) + 1) * (X - 3) +
      3 * (X - 4) + 24 ≤ 2000 * X ^ 4 := by omega
  have htot : S * _ ≤ 2000 * X ^ 5 :=
    Nat.le_trans (rcp_mul_pow4_to_5 (show S ≤ 1 * X by omega) hterm) (by omega)
  have hp5 : 1 ≤ X ^ 5 := Nat.one_le_pow _ _ hX1
  omega

private theorem rcp_refute_poly_le (S B M : Nat) (hS : S ≤ M) (_hB : B ≤ 2 * M) :
    S * (16 + (2 * M + 1) * (100 * ((2 * M + 2) * (2 * M + 2) * (2 * M + 2)) +
        20 * (M + 3) * (2 * M + 2)) + 14 * (2 * M + 1) * (M + 3) +
        3 * (M + 2) + 24) + 2 ≤ 1000000 * (M + 6) ^ 5 := by
  have := rcp_refute_poly_aux S (M + 6) (by omega) (by omega)
  rwa [show M + 6 - 6 = M by omega, show M + 6 - 3 = M + 3 by omega,
       show M + 6 - 4 = M + 2 by omega] at this

private theorem rcp_perm_poly_aux (L K X : Nat) (hX : 6 ≤ X) (hL : L ≤ 2 * (X - 6))
    (hK : K ≤ 2 * (X - 6) + 1) :
    160 * (L + 1) * (L + 4) * (L + 4) * (K + 1) ≤ 1000000 * X ^ 5 := by
  have hX1 : 1 ≤ X := Nat.le_trans (by omega) hX
  have hl1 : L + 1 ≤ 2 * X := by omega
  have hl4 : L + 4 ≤ 2 * X := by omega
  have hk1 : K + 1 ≤ 2 * X := by omega
  have t := rcp_cmul4_le hl1 hl4 hl4 hk1 (c := 160)
  exact Nat.le_trans t (Nat.le_trans (Nat.mul_le_mul_left 2560 (rcp_pow_mono hX1 (by omega : 4 ≤ 5)))
    (by omega))

private theorem rcp_perm_poly_le (L K M : Nat) (hL : L ≤ 2 * M) (hK : K ≤ 2 * M + 1) :
    160 * (L + 1) * (L + 4) * (L + 4) * (K + 1) ≤ 1000000 * (M + 6) ^ 5 :=
  rcp_perm_poly_aux L K (M + 6) (by omega) (by omega) (by omega)

private theorem rcp_subadd_poly_aux (L₁ L₂ a b X : Nat) (hX : 6 ≤ X)
    (hL₁ : L₁ ≤ X - 6) (hL₂ : L₁ + L₂ ≤ 2 * (X - 6)) (ha : a ≤ X - 6) (hb : b ≤ X - 6) :
    (L₁ + 1) * (100 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) +
        20 * (b + 3) * (L₁ + L₂ + 2)) +
      14 * (L₁ + L₂ + 1) * (a + b + 2) + 3 * (a + b + 1) + 12 ≤ 2000 * X ^ 4 := by
  have hX1 : 1 ≤ X := Nat.le_trans (by omega) hX
  have hl1 : L₁ + 1 ≤ 1 * X := by omega
  have hl12 : L₁ + L₂ + 2 ≤ 2 * X := by omega
  have hb3 : b + 3 ≤ 1 * X := by omega
  have hab2 : a + b + 2 ≤ 2 * X := by omega
  have hc3 : 100 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) ≤ 800 * X ^ 3 := by
    have t := rcp_cmul3_le hl12 hl12 hl12 (c := 100)
    simp only [Nat.mul_assoc] at t ⊢; exact Nat.le_trans t (by omega)
  have hmb : 20 * (b + 3) * (L₁ + L₂ + 2) ≤ 40 * X ^ 3 :=
    Nat.le_trans (rcp_cmul2_le hb3 hl12)
      (Nat.mul_le_mul_left 40 (rcp_pow_mono hX1 (by omega : 2 ≤ 3)))
  have hinner : 100 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) +
      20 * (b + 3) * (L₁ + L₂ + 2) ≤ 840 * X ^ 3 := by omega
  have hmul : (L₁ + 1) * (100 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) +
      20 * (b + 3) * (L₁ + L₂ + 2)) ≤ 840 * X ^ 4 :=
    Nat.le_trans (rcp_mul_pow3_to_4 hl1 hinner) (by omega)
  have hma : 14 * (L₁ + L₂ + 1) * (a + b + 2) ≤ 56 * X ^ 4 :=
    Nat.le_trans (rcp_cmul2_le (show L₁ + L₂ + 1 ≤ 2 * X by omega) hab2)
      (Nat.mul_le_mul_left 56 (rcp_pow_mono hX1 (by omega : 2 ≤ 4)))
  have hX4 : X ≤ X ^ 4 := rcp_x_le_pow hX1 (by omega : 1 ≤ 4)
  have hp4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX1
  have hlin : 3 * (a + b + 1) + 12 ≤ 1104 * X ^ 4 := by
    have : 3 * (a + b + 1) + 12 ≤ 6 * X + 15 := by omega
    omega
  omega

private theorem rcp_subadd_poly_le (L₁ L₂ a b M : Nat)
    (hL₁ : L₁ ≤ M) (hL₂ : L₁ + L₂ ≤ 2 * M) (ha : a ≤ M) (hb : b ≤ M) :
    (L₁ + 1) * (100 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) +
        20 * (b + 3) * (L₁ + L₂ + 2)) +
      14 * (L₁ + L₂ + 1) * (a + b + 2) + 3 * (a + b + 1) + 12 ≤ 2000 * (M + 6) ^ 4 :=
  rcp_subadd_poly_aux L₁ L₂ a b (M + 6) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem rcp_superadd_poly_aux (L₁ L₂ a b X : Nat) (hX : 6 ≤ X)
    (hL₁ : L₁ ≤ X - 6) (hL₂ : L₁ + L₂ ≤ 2 * (X - 6)) (ha : a ≤ X - 6) (hb : b ≤ X - 6) :
    (L₁ + 1) * (60 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) +
        20 * (b + 2) * (L₁ + L₂ + 2)) +
      14 * (L₁ + 1) * (a + 1) + 3 * a + 10 ≤ 2000 * X ^ 4 := by
  have hX1 : 1 ≤ X := Nat.le_trans (by omega) hX
  have hl1 : L₁ + 1 ≤ 1 * X := by omega
  have hl12 : L₁ + L₂ + 2 ≤ 2 * X := by omega
  have hb2 : b + 2 ≤ 1 * X := by omega
  have ha1 : a + 1 ≤ 1 * X := by omega
  have hc3 : 60 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) ≤ 480 * X ^ 3 := by
    have t := rcp_cmul3_le hl12 hl12 hl12 (c := 60)
    simp only [Nat.mul_assoc] at t ⊢; exact Nat.le_trans t (by omega)
  have hmb : 20 * (b + 2) * (L₁ + L₂ + 2) ≤ 40 * X ^ 3 :=
    Nat.le_trans (rcp_cmul2_le hb2 hl12)
      (Nat.mul_le_mul_left 40 (rcp_pow_mono hX1 (by omega : 2 ≤ 3)))
  have hinner : 60 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) +
      20 * (b + 2) * (L₁ + L₂ + 2) ≤ 520 * X ^ 3 := by omega
  have hmul : (L₁ + 1) * (60 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) +
      20 * (b + 2) * (L₁ + L₂ + 2)) ≤ 520 * X ^ 4 :=
    Nat.le_trans (rcp_mul_pow3_to_4 hl1 hinner) (by omega)
  have hma : 14 * (L₁ + 1) * (a + 1) ≤ 14 * X ^ 4 :=
    Nat.le_trans (rcp_cmul2_le hl1 ha1)
      (Nat.mul_le_mul_left 14 (rcp_pow_mono hX1 (by omega : 2 ≤ 4)))
  have hX4 : X ≤ X ^ 4 := rcp_x_le_pow hX1 (by omega : 1 ≤ 4)
  have hp4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX1
  have hlin : 3 * a + 10 ≤ 1466 * X ^ 4 := by
    have : 3 * a + 10 ≤ 3 * X + 10 := by omega
    omega
  omega

private theorem rcp_superadd_poly_le (L₁ L₂ a b M : Nat)
    (hL₁ : L₁ ≤ M) (hL₂ : L₁ + L₂ ≤ 2 * M) (ha : a ≤ M) (hb : b ≤ M) :
    (L₁ + 1) * (60 * ((L₁ + L₂ + 2) * (L₁ + L₂ + 2) * (L₁ + L₂ + 2)) +
        20 * (b + 2) * (L₁ + L₂ + 2)) +
      14 * (L₁ + 1) * (a + 1) + 3 * a + 10 ≤ 2000 * (M + 6) ^ 4 :=
  rcp_superadd_poly_aux L₁ L₂ a b (M + 6) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem rcp_mono_cost_aux (L T X : Nat) (hX : 6 ≤ X) (hL : L + 1 ≤ 2 * X) (hT : T + 1 ≤ 2 * X) :
    14 * (L + 1) * (T + 1) + 3 * T + 2 ≤ 1000000 * X ^ 5 := by
  have hX1 : 1 ≤ X := Nat.le_trans (by decide) hX
  have hm : 14 * (L + 1) * (T + 1) ≤ 56 * X ^ 5 :=
    Nat.le_trans (rcp_cmul2_le hL hT)
      (Nat.mul_le_mul_left 56 (rcp_pow_mono hX1 (by omega : 2 ≤ 5)))
  have hX5 : X ≤ X ^ 5 := rcp_x_le_pow hX1 (by omega : 1 ≤ 5)
  have hp5 : 1 ≤ X ^ 5 := Nat.one_le_pow _ _ hX1
  omega

private theorem rcp_iter_mul_cost_aux (k X : Nat) (hX : 1 ≤ X) (hk : k ≤ X) :
    k * (1000000 * X ^ 4 + 8) ≤ 2000000 * X ^ 5 := by
  have hm : k * (1000000 * X ^ 4 + 8) ≤ X * (1000000 * X ^ 4 + 8) :=
    Nat.mul_le_mul_right _ hk
  have hdistrib : X * (1000000 * X ^ 4 + 8) = 1000000 * X ^ 5 + 8 * X := by
    rw [Nat.mul_add, Nat.mul_left_comm, ← Nat.pow_succ', Nat.mul_comm X 8]
  have hX5 : X ≤ X ^ 5 := rcp_x_le_pow hX (by omega : 1 ≤ 5)
  omega

private theorem rcp_step_cost_ge_8 (M : Nat) : 8 ≤ rcpPKTStepCost M := by
  dsimp only [rcpPKTStepCost]
  have hp5 : 1 ≤ (M + 6) ^ 5 := Nat.one_le_pow _ _ (by omega)
  omega

private theorem rcp_poly5_of_poly4 {a c X : Nat} (hX : 1 ≤ X) (ha : a ≤ c * X ^ 4) :
    a ≤ c * X ^ 5 :=
  Nat.le_trans ha (Nat.mul_le_mul_left c (rcp_pow_mono hX (Nat.le_succ 4)))

private theorem rcp_add_combine5 {a b c e X : Nat} (hX : 1 ≤ X)
    (ha : a ≤ 2000000 * X ^ 5) (hb : b ≤ 2000000 * X ^ 5)
    (hc : c ≤ 2000000 * X ^ 5) (he : e ≤ 1000000 * X ^ 5) :
    a + b + c + e + 32 ≤ 8000000 * X ^ 5 := by
  have hp5 : 1 ≤ X ^ 5 := Nat.one_le_pow _ _ hX
  omega

private theorem rcpPairBlocks_bounds {n : Nat} (f : Fin n → Nat) :
    let blks : List (List (PKTFormula n)) :=
      (List.finRange n).flatMap fun v => List.replicate (f v) [.var v, .neg (.var v)]
    blks.flatten.length = 2 * blks.length ∧
    PKTFormula.depth.maxDepth blks.flatten = 0 ∧
    PKTFormula.size.sumSize blks.flatten ≤ 4 * blks.length ∧
    (∀ b ∈ blks, ∃ v : Fin n, b = [.var v, .neg (.var v)]) := by
  intro blks
  have hmem : ∀ b ∈ blks, ∃ v : Fin n, b = [.var v, .neg (.var v)] := by
    intro b hb
    obtain ⟨v, _, hbv⟩ := List.mem_flatMap.mp hb
    exact ⟨v, (List.mem_replicate.mp hbv).2⟩
  have hlen : blks.flatten.length = 2 * blks.length := by
    dsimp only [blks]
    induction List.finRange n with
    | nil => rfl
    | cons v vs ih =>
        simp only [List.flatMap_cons, List.flatten_append, List.length_append]
        have hrep : ∀ m : Nat, (List.replicate m [PKTFormula.var v, .neg (.var v)]).flatten.length =
            2 * m := by
          intro m; induction m with | zero => rfl | succ m inm => simp [List.replicate_succ, inm]; omega
        rw [hrep, List.length_replicate]; omega
  have hmd : PKTFormula.depth.maxDepth blks.flatten = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [PKTFormula.maxDepth_le_iff]
    intro φ hφ
    obtain ⟨b, hb, hφb⟩ := List.mem_flatten.mp hφ
    obtain ⟨v, rfl⟩ := hmem b hb
    rcases List.mem_cons.mp hφb with rfl | hφ'
    · exact Nat.le_refl 0
    · rcases List.mem_cons.mp hφ' with rfl | h0
      · exact Nat.le_refl 0
      · cases h0
  have hsz : PKTFormula.size.sumSize blks.flatten ≤ 4 * blks.length := by
    have hs := PKTFormula.sumSize_le_length_mul 2 blks.flatten fun φ hφ => by
      obtain ⟨b, hb, hφb⟩ := List.mem_flatten.mp hφ
      obtain ⟨v, rfl⟩ := hmem b hb
      rcases List.mem_cons.mp hφb with rfl | hφ'
      · exact Nat.le_succ 1
      · rcases List.mem_cons.mp hφ' with rfl | h0
        · exact Nat.le_refl 2
        · cases h0
    rw [hlen] at hs; omega
  exact ⟨hlen, hmd, hsz, hmem⟩

private theorem pkt_thZeroR_lineq {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d)
    (Γ Δ : List (PKTFormula n)) (l : CPLineq n) (ht0 : lineqThresh l = 0)
    (hgd : PKTFormula.depth.maxDepth Γ ≤ d) (hdd : PKTFormula.depth.maxDepth Δ ≤ d)
    (hsz : PKTFormula.size.sumSize Γ + PKTFormula.size.sumSize Δ +
        2 * (lineqLits l).length ≤ 128 * M + 60) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨Γ, lineqToPKT l :: Δ⟩ 2 := by
  obtain ⟨hmd, hszl⟩ := lineqLits_depth_size l
  have hz := PKTDerives.thZeroR (lineqLits l) (cnf := cnf) (avail := avail)
    (d := d) (w := rcpPKTWidth M) (Γ := Γ) (Δ := Δ)
    (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨hgd, Nat.max_le.mpr ⟨by rw [PKTFormula.depth, hmd]; omega, hdd⟩⟩)
    (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size, rcpPKTWidth]
        omega)
  change PKTDerives cnf avail d (rcpPKTWidth M) ⟨Γ, .th (lineqThresh l) (lineqLits l) :: Δ⟩ 2
  rw [ht0]
  exact hz

private theorem pkt_overflow_lineq_left {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d)
    (l : CPLineq n) (Δ : List (PKTFormula n))
    (hlt : (lineqLits l).length < lineqThresh l)
    (hl_len : (lineqLits l).length ≤ M) (ht_le : lineqThresh l ≤ M)
    (hdd : PKTFormula.depth.maxDepth Δ ≤ d)
    (hsz : PKTFormula.size.sumSize Δ ≤ 16 * M + 16) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨[lineqToPKT l], Δ⟩ (rcpPKTStepCost M) := by
  obtain ⟨hmd, hszl⟩ := lineqLits_depth_size l
  have hpk := pkt_th_overflow (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
    (lineqLits l) hlt (by rw [hmd]; omega) (by dsimp only [rcpPKTWidth]; omega)
  have hst : PKTDerives cnf avail d (rcpPKTWidth M) ⟨[lineqToPKT l], Δ⟩ _ :=
    PKTDerives.struct hpk (fun x hx => hx) nofun
      (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
          exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩, hdd⟩)
      (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, rcpPKTWidth]
          have := size_lineqToPKT_cf l; omega)
  refine hst.steps_le ?_
  have hb := rcp_overflow_poly_le (lineqLits l).length (lineqThresh l) M hl_len ht_le
  have h8 := @rcp_step_cost_ge_8 M
  dsimp only [rcpPKTStepCost] at h8 ⊢
  omega

private theorem rcp_replicate_flatten_len {α : Type} (xs : List α) (k : Nat) :
    (List.replicate k xs).flatten.length = k * xs.length := by
  induction k with
  | zero => simp
  | succ r ihr =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ihr, Nat.succ_mul,
        Nat.add_comm]

private theorem pkt_replicate_lits_bounds {n : Nat} (l : CPLineq n) (m M : Nat)
    (hm : m * (lineqLits l).length ≤ 2 * M) :
    (List.replicate m (lineqLits l)).flatten.length = m * (lineqLits l).length ∧
    PKTFormula.depth.maxDepth (List.replicate m (lineqLits l)).flatten = 0 ∧
    PKTFormula.size.sumSize (List.replicate m (lineqLits l)).flatten ≤ 4 * M := by
  have hlen := rcp_replicate_flatten_len (lineqLits l) m
  have hmd := (lineqLits_depth_size l).1
  have hd : PKTFormula.depth.maxDepth (List.replicate m (lineqLits l)).flatten = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [PKTFormula.maxDepth_le_iff]
    intro φ hφ
    obtain ⟨b, hb, hφb⟩ := List.mem_flatten.mp hφ
    rw [(List.mem_replicate.mp hb).2] at hφb
    exact Nat.le_trans (PKTFormula.depth_le_maxDepth_of_mem hφb) (Nat.le_of_eq hmd)
  have hs : PKTFormula.size.sumSize (List.replicate m (lineqLits l)).flatten ≤ 4 * M := by
    have hsm := PKTFormula.sumSize_le_length_mul 2 (List.replicate m (lineqLits l)).flatten
      fun φ hφ => by
        obtain ⟨b, hb, hφb⟩ := List.mem_flatten.mp hφ
        rw [(List.mem_replicate.mp hb).2] at hφb
        obtain ⟨v, hv⟩ := (mem_lineqLits_iff l φ).mp hφb
        exact coeffLits_mem_size_le_2 v (l.coeffs v) hv
    rw [hlen] at hsm
    omega
  exact ⟨hlen, hd, hs⟩

private theorem rcp_th_subadd {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (a b : Nat) (xs ys : List (PKTFormula n))
    (hd : 1 + PKTFormula.depth.maxDepth (xs ++ ys) ≤ d)
    (hw : 6 * PKTFormula.size.sumSize (xs ++ ys) + 16 ≤ rcpPKTWidth M)
    (hxs : xs.length ≤ M) (hsum : xs.length + ys.length ≤ 2 * M)
    (ha : a ≤ M) (hb : b ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[.th (a + b + 1) (xs ++ ys)], [.th (a + 1) xs, .th (b + 1) ys]⟩
      (2000 * (M + 6) ^ 4) := by
  have h0 := pkt_th_subadd a b xs ys (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
    (by omega) hw
  exact h0.steps_le (rcp_subadd_poly_le xs.length ys.length a b M hxs hsum ha hb)

private theorem rcp_th_superadd {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (a b : Nat) (xs ys : List (PKTFormula n))
    (hd : 1 + PKTFormula.depth.maxDepth (xs ++ ys) ≤ d)
    (hw : 6 * PKTFormula.size.sumSize (xs ++ ys) + 16 ≤ rcpPKTWidth M)
    (hxs : xs.length ≤ M) (hsum : xs.length + ys.length ≤ 2 * M)
    (ha : a ≤ M) (hb : b ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[.th a xs, .th b ys], [.th (a + b) (xs ++ ys)]⟩
      (2000 * (M + 6) ^ 4) := by
  have h0 := pkt_th_superadd a b xs ys (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
    (by omega) hw
  exact h0.steps_le (rcp_superadd_poly_le xs.length ys.length a b M hxs hsum ha hb)

private theorem rcp_th_sum_ones {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (blocks : List (List (PKTFormula n)))
    (hlen : blocks.length ≤ M) (hflat : blocks.flatten.length ≤ 2 * M)
    (hblks : ∀ b ∈ blocks, PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], [.th 1 b]⟩ 10)
    (hd : PKTFormula.depth.maxDepth blocks.flatten + 1 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize blocks.flatten + 20 ≤ rcpPKTWidth M) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], [.th blocks.length blocks.flatten]⟩
      (1000000 * (M + 6) ^ 5) := by
  have h0 := pkt_th_sum_ones (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
    M (2 * M) 10 blocks hlen hflat hblks hd hw
  have hs_eq : sumOnesStepCost M (2 * M) 10 =
      10 + (2 * M + 1) * (60 * ((2 * M + 2) * (2 * M + 2) * (2 * M + 2)) +
        20 * (M + 2) * (2 * M + 2)) + 28 * (2 * M + 1) + 20 := rfl
  rw [hs_eq] at h0
  exact h0.steps_le (rcp_sumOnes_poly_le blocks.length (2 * M) M hlen (le_refl _))

private theorem rcp_th_refute_atMostOne {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (blocks : List (List (PKTFormula n)))
    (hlen : blocks.length ≤ M) (hflat : blocks.flatten.length ≤ 2 * M)
    (hblks : ∀ b ∈ blocks, PKTDerives cnf avail d (rcpPKTWidth M) ⟨[.th 2 b], []⟩ 16)
    (hd : PKTFormula.depth.maxDepth blocks.flatten + 1 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize blocks.flatten + 20 ≤ rcpPKTWidth M) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨[.th (blocks.length + 1) blocks.flatten], []⟩
      (1000000 * (M + 6) ^ 5) := by
  have h0 := pkt_th_refute_atMostOne (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
    M (2 * M) 16 blocks hlen hflat hblks hd hw
  have hs_eq : refuteAtMostOneStepCost M (2 * M) 16 =
      16 + (2 * M + 1) * (100 * ((2 * M + 2) * (2 * M + 2) * (2 * M + 2)) +
        20 * (M + 3) * (2 * M + 2)) + 14 * (2 * M + 1) * (M + 3) + 3 * (M + 2) + 24 := rfl
  rw [hs_eq] at h0
  exact h0.steps_le (rcp_refute_poly_le blocks.length (2 * M) M hlen (le_refl _))

private theorem pkt_rcp_overflow {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (_hM1 : 1 ≤ M)
    (l : CPLineq n) (hl_len : (lineqLits l).length ≤ M) (ht_le : lineqThresh l ≤ M)
    (hcontra : l.isContradiction = true) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨[lineqToPKT l], []⟩ (rcpPKTStepCost M) := by
  have hlt : (lineqLits l).length < lineqThresh l := by
    dsimp only [CPLineq.isContradiction] at hcontra
    simp only [Bool.and_eq_true] at hcontra
    have hcoeff0 : ∀ v : Fin n, l.coeffs v = 0 := fun v =>
      beq_iff_eq.mp ((List.all_eq_true.mp hcontra.1) v (List.mem_finRange v))
    have hrhs : 0 < l.rhs := decide_eq_true_eq.mp hcontra.2
    obtain ⟨hl_nil, hs_nil⟩ := rcp_coeff_lits_zero hcoeff0
    rw [hl_nil]
    dsimp only [lineqThresh]
    rw [hs_nil]
    simp only [List.length_nil, Int.natCast_zero, Int.add_zero]
    omega
  exact pkt_overflow_lineq_left (M := M) hd l [] hlt hl_len ht_le (Nat.zero_le _) (Nat.zero_le _)

private theorem pkt_rcp_nonneg {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (v : Fin n) (hlt : (lineqLits (spBoxNonneg v)).length ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], [lineqToPKT (spBoxNonneg v)]⟩ 2 := by
  have ht0 : lineqThresh (spBoxNonneg v) = 0 := by
    dsimp only [lineqThresh, lineqShift, spBoxNonneg]
    have hss : ∀ vs : List (Fin n),
        shiftSum (fun u : Fin n => if u == v then (1 : Int) else 0) vs = 0 := by
      intro vs
      induction vs with
      | nil => rfl
      | cons u us ih =>
          have hc : coeffShift (if u == v then (1 : Int) else 0) = 0 := by
            dsimp only [coeffShift]
            split
            · rfl
            · split <;> omega
          dsimp only [shiftSum]
          rw [hc, Nat.zero_add]
          exact ih
    rw [hss]
    simp
  exact pkt_thZeroR_lineq (M := M) hd [] [] (spBoxNonneg v) ht0 (Nat.zero_le _) (Nat.zero_le _)
    (by simp only [PKTFormula.size.sumSize]; omega)

private theorem pkt_rcp_upper {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (v : Fin n) (hlt : (lineqLits (spBoxUpper v)).length ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], [lineqToPKT (spBoxUpper v)]⟩ 2 := by
  have ht0 : lineqThresh (spBoxUpper v) = 0 := by
    dsimp only [lineqThresh, lineqShift, spBoxUpper]
    have hss : ∀ vs : List (Fin n), vs.Nodup →
        shiftSum (fun u : Fin n => if u == v then (-1 : Int) else 0) vs =
          if v ∈ vs then 1 else 0 := by
      intro vs hnd
      induction vs with
      | nil => simp [shiftSum]
      | cons u us ih =>
          rw [List.nodup_cons] at hnd
          simp only [shiftSum, coeffShift, ih hnd.2, List.mem_cons]
          if huv : u = v then
            subst huv; simp [hnd.1]
          else
            have hne : (u == v) = false := beq_false_of_ne huv
            simp [hne, Ne.symm huv]
    rw [hss (List.finRange n) (List.nodup_finRange n)]
    simp [List.mem_finRange v]
  exact pkt_thZeroR_lineq hd [] [] (spBoxUpper v) ht0 (Nat.zero_le _) (Nat.zero_le _)
    (by simp only [PKTFormula.size.sumSize]; omega)

private def rcpClausePosCnt {n : Nat} (c : Clause n) (v : Fin n) : Nat :=
  (c.filter fun l => l.var == v && l.sign).length

private def rcpClauseNegCnt {n : Nat} (c : Clause n) (v : Fin n) : Nat :=
  (c.filter fun l => l.var == v && !l.sign).length

private theorem rcpClausePosCnt_cons {n : Nat} (lt : Lit n) (cs : Clause n) (v : Fin n) :
    rcpClausePosCnt (lt :: cs) v =
      (if lt.var = v ∧ lt.sign = true then 1 else 0) + rcpClausePosCnt cs v := by
  dsimp only [rcpClausePosCnt]
  rw [List.filter_cons]
  cases hv : (lt.var == v) <;> cases hs : lt.sign
  · simp [beq_eq_false_iff_ne.mp hv]
  · simp [beq_eq_false_iff_ne.mp hv]
  · simp [beq_iff_eq.mp hv]
  · simp [beq_iff_eq.mp hv]; omega

private theorem rcpClauseNegCnt_cons {n : Nat} (lt : Lit n) (cs : Clause n) (v : Fin n) :
    rcpClauseNegCnt (lt :: cs) v =
      (if lt.var = v ∧ lt.sign = false then 1 else 0) + rcpClauseNegCnt cs v := by
  dsimp only [rcpClauseNegCnt]
  rw [List.filter_cons]
  cases hv : (lt.var == v) <;> cases hs : lt.sign
  · simp [beq_eq_false_iff_ne.mp hv]
  · simp [beq_eq_false_iff_ne.mp hv]
  · simp [beq_iff_eq.mp hv]; omega
  · simp [beq_iff_eq.mp hv]

private theorem rcpClause_coeffs_eq {n : Nat} (c : Clause n) :
    ∀ v : Fin n, (clauseToCPLineq c).coeffs v =
      (rcpClausePosCnt c v : Int) - (rcpClauseNegCnt c v : Int) := by
  intro v
  dsimp only [clauseToCPLineq]
  induction c with
  | nil =>
      simp [ThresholdAndNaturalProofsFrontier.intSum_nil, rcpClausePosCnt, rcpClauseNegCnt]
  | cons lt cs ih =>
      rw [ThresholdAndNaturalProofsFrontier.intSum_cons, ih,
        rcpClausePosCnt_cons, rcpClauseNegCnt_cons]
      cases hv : (lt.var == v) <;> cases hs : lt.sign
      · have hvne : lt.var ≠ v := beq_eq_false_iff_ne.mp hv
        simp [hvne]
      · have hvne : lt.var ≠ v := beq_eq_false_iff_ne.mp hv
        simp [hvne]
      · have hveq : lt.var = v := beq_iff_eq.mp hv
        simp [hveq]; omega
      · have hveq : lt.var = v := beq_iff_eq.mp hv
        simp [hveq]; omega

private theorem rcpClause_rhs_eq {n : Nat} (c : Clause n) :
    (clauseToCPLineq c).rhs =
      1 - ((c.filter fun l => !l.sign).length : Int) := by
  dsimp only [clauseToCPLineq]
  suffices ∀ ls : Clause n,
      ThresholdAndNaturalProofsFrontier.intSum ls (fun l => if l.sign then (0 : Int) else 1) =
        ((ls.filter fun l => !l.sign).length : Int) by
    rw [this]
  intro ls
  induction ls with
  | nil => simp [ThresholdAndNaturalProofsFrontier.intSum_nil]
  | cons lt cs ih =>
      rw [ThresholdAndNaturalProofsFrontier.intSum_cons, ih, List.filter_cons]
      cases hs : lt.sign
      · simp; omega
      · simp

private theorem foldr_add_ite_eq {n : Nat} (u : Fin n) (f : Fin n → Nat)
    (vs : List (Fin n)) (hnd : vs.Nodup) :
    vs.foldr (fun v acc => (if u = v then 1 else 0) + f v + acc) 0 =
      (if u ∈ vs then 1 else 0) + vs.foldr (fun v acc => f v + acc) 0 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have hnd' := List.nodup_cons.mp hnd
      have ih' := ih hnd'.2
      simp only [List.foldr_cons, ih', List.mem_cons]
      if huv : u = v then
        subst huv; simp [hnd'.1]; omega
      else
        simp [huv]; omega

private theorem rcpClauseNegCnt_foldr_cons_lit {n : Nat} (l : Lit n) (ls : Clause n) :
    ∀ vs : List (Fin n), vs.Nodup →
      vs.foldr (fun v acc => rcpClauseNegCnt (l :: ls) v + acc) 0 =
        (if !l.sign && l.var ∈ vs then 1 else 0) +
          vs.foldr (fun v acc => rcpClauseNegCnt ls v + acc) 0 := by
  intro vs hnd
  cases hls : l.sign
  · have hstep : ∀ v, rcpClauseNegCnt (l :: ls) v =
        (if l.var = v then 1 else 0) + rcpClauseNegCnt ls v := by
      intro v; rw [rcpClauseNegCnt_cons]; simp [hls]
    simp only [hstep, Bool.not_false, Bool.true_and]
    simpa [decide_eq_true_eq] using foldr_add_ite_eq l.var (rcpClauseNegCnt ls) vs hnd
  · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    clear hnd
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        simp only [List.foldr_cons, rcpClauseNegCnt_cons, hls, Bool.true_eq_false, and_false,
          ↓reduceIte, Nat.zero_add]

private theorem rcpClause_negFilter_eq_sum {n : Nat} (vs : List (Fin n)) (hnd : vs.Nodup)
    (c : Clause n) :
    (vs.foldr (fun v acc => rcpClauseNegCnt c v + acc) 0) =
    (c.filter fun l => !l.sign && l.var ∈ vs).length := by
  induction c with
  | nil =>
      simp only [List.filter_nil, List.length_nil]
      induction vs with
      | nil => rfl
      | cons v vs ih =>
          have h0 : rcpClauseNegCnt [] v = 0 := rfl
          rw [List.foldr_cons, h0, Nat.zero_add]
          exact ih (List.nodup_cons.mp hnd).2
  | cons l ls ih =>
      rw [rcpClauseNegCnt_foldr_cons_lit l ls vs hnd, ih, List.filter_cons]
      cases hls : l.sign
      · if hmem : l.var ∈ vs then
          simp [hmem]; omega
        else
          simp [hmem]
      · simp

private theorem pkt_rcp_clause {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (c : Clause n) (hc : c ∈ cnf) (hclen : c.length ≤ M)
    (hout_l : (lineqLits (clauseToCPLineq c)).length ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], [lineqToPKT (clauseToCPLineq c)]⟩
      (rcpPKTStepCost M) := by
  have hneg_all : (c.filter fun l => !l.sign).length =
      (List.finRange n).foldr (fun v acc => rcpClauseNegCnt c v + acc) 0 := by
    rw [rcpClause_negFilter_eq_sum (List.finRange n) (List.nodup_finRange n) c]
    have hfeq : (c.filter fun l => !l.sign && l.var ∈ List.finRange n) =
        c.filter fun l => !l.sign := by
      congr 1; funext l; simp [List.mem_finRange]
    rw [hfeq]
  have hrhs := rcpClause_rhs_eq c
  rw [hneg_all] at hrhs
  have hcoeff := rcpClause_coeffs_eq c
  have hshift_le : ∀ vs : List (Fin n),
      shiftSum (clauseToCPLineq c).coeffs vs +
        (vs.foldr (fun v acc => min (rcpClausePosCnt c v) (rcpClauseNegCnt c v) + acc) 0) =
      vs.foldr (fun v acc => rcpClauseNegCnt c v + acc) 0 := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        simp only [shiftSum, List.foldr_cons, coeffShift, hcoeff v]
        split <;> omega
  have hshift := hshift_le (List.finRange n)
  let cancelSum := (List.finRange n).foldr
    (fun v acc => min (rcpClausePosCnt c v) (rcpClauseNegCnt c v) + acc) 0
  change (lineqShift (clauseToCPLineq c)) + cancelSum = _ at hshift
  obtain ⟨hmd_l, hsz_l⟩ := lineqLits_depth_size (clauseToCPLineq c)
  if hcanc0 : 0 < cancelSum then
    have ht0 : lineqThresh (clauseToCPLineq c) = 0 := by dsimp only [lineqThresh]; omega
    exact (pkt_thZeroR_lineq (M := M) hd [] [] (clauseToCPLineq c) ht0 (Nat.zero_le _) (Nat.zero_le _)
      (by simp only [PKTFormula.size.sumSize]; omega)).steps_le
      (Nat.le_trans (by decide : 2 ≤ 8) (rcp_step_cost_ge_8 M))
  else
    have hcanc : cancelSum = 0 := by omega
    have hht1 : lineqThresh (clauseToCPLineq c) = 1 := by dsimp only [lineqThresh]; omega
    have hmin0 : ∀ v : Fin n, min (rcpClausePosCnt c v) (rcpClauseNegCnt c v) = 0 := by
      have hall0 : ∀ vs : List (Fin n),
          vs.foldr (fun v acc => min (rcpClausePosCnt c v) (rcpClauseNegCnt c v) + acc) 0 = 0 →
          ∀ v ∈ vs, min (rcpClausePosCnt c v) (rcpClauseNegCnt c v) = 0 := by
        intro vs
        induction vs with
        | nil => intro _ _ hv; cases hv
        | cons u us ihu =>
            simp only [List.foldr_cons]
            intro hsum v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · omega
            · exact ihu (by omega) v hv'
      exact fun v => hall0 (List.finRange n) hcanc v (List.mem_finRange v)
    have hmem : ∀ φ ∈ c.map litToPKT, φ ∈ lineqLits (clauseToCPLineq c) := by
      intro φ hφ
      obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hφ
      have hm_lt := hmin0 lt.var
      rw [mem_lineqLits_iff]
      refine ⟨lt.var, ?_⟩
      have hcv := hcoeff lt.var
      cases hs : lt.sign
      · have hneg_pos : 1 ≤ rcpClauseNegCnt c lt.var :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hlt, by simp [hs]⟩)
        have hpos0 : rcpClausePosCnt c lt.var = 0 := by omega
        have hlt0 : ¬ 0 ≤ (clauseToCPLineq c).coeffs lt.var := by rw [hcv, hpos0]; omega
        dsimp only [litToPKT, coeffLits]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, hlt0]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      · have hpos_pos : 1 ≤ rcpClausePosCnt c lt.var :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hlt, by simp [hs]⟩)
        have hneg0 : rcpClauseNegCnt c lt.var = 0 := by omega
        have hge0 : 0 ≤ (clauseToCPLineq c).coeffs lt.var := by rw [hcv, hneg0]; omega
        dsimp only [litToPKT, coeffLits]
        simp only [hs, ↓reduceIte, hge0]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    have hhyp := PKTDerives.hyp (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
      hc hd (Nat.le_trans (Nat.add_le_add_right (size_clauseToPKT_le c) 1)
        (by simp only [rcpPKTWidth]; omega))
    have h_lits_d : PKTFormula.depth.maxDepth (c.map litToPKT) = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [PKTFormula.maxDepth_le_iff]
      intro f hf
      obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hf
      dsimp only [litToPKT]
      split <;> exact Nat.le_refl 0
    have h_lits_s : PKTFormula.size.sumSize (c.map litToPKT) ≤ 2 * c.length := by
      have := PKTFormula.sumSize_le_length_mul 2 (c.map litToPKT) (fun f hf => by
        obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hf
        dsimp only [litToPKT]
        split <;> [exact Nat.le_succ 1; exact Nat.le_refl 2])
      rw [List.length_map, Nat.mul_comm] at this
      exact this
    have hbr := PKTDerivesL.of_forall_mem (cnf := cnf) (avail := avail) (d := d)
      (w := rcpPKTWidth M) (c.map litToPKT)
      (fun φ => ⟨[φ], [.th 1 (lineqLits (clauseToCPLineq c))]⟩)
      (40 * (M + 1) * (M + 1))
      (fun φ hφ => (pkt_mem_imp_th1 (lineqLits (clauseToCPLineq c)) (hmem φ hφ)
        (by rw [hmd_l]; omega) (by dsimp only [rcpPKTWidth]; omega)).steps_le
        (Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega)) (by omega)))
    have horL := PKTDerives.orL (c.map litToPKT) hbr
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, hmd_l, h_lits_d]
          omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]
          dsimp only [rcpPKTWidth]; omega)
    have hmp := PKTDerives.mp0 hhyp horL
      (by dsimp only [clauseToPKT, PKTFormula.depth]; rw [h_lits_d]; omega)
      (by simp only [PKTFormula.depth.maxDepth, PKTFormula.depth, hmd_l]; omega)
      (by simp only [PKTFormula.size.sumSize, PKTFormula.size]
          have := size_clauseToPKT_le c
          dsimp only [rcpPKTWidth]; omega)
    change PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[], [.th (lineqThresh (clauseToCPLineq c)) (lineqLits (clauseToCPLineq c))]⟩
      (rcpPKTStepCost M)
    rw [hht1]
    refine hmp.steps_le ?_
    rw [List.length_map]
    have h40 : 40 * (M + 1) * (M + 1) * c.length ≤ 40 * (M + 6) ^ 5 :=
      Nat.le_trans (rcp_cmul3_le (show M + 1 ≤ 1 * (M + 6) by omega)
        (show M + 1 ≤ 1 * (M + 6) by omega) (show c.length ≤ 1 * (M + 6) by omega))
        (by simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left 40 (rcp_pow_mono (by omega : 1 ≤ M + 6) (by omega : 3 ≤ 5)))
    have hcb := rcp_add_combine5 (X := M + 6) (by omega)
      (Nat.le_trans h40 (Nat.mul_le_mul_right ((M + 6) ^ 5) (by decide : 40 ≤ 2000000)))
      (Nat.zero_le (2000000 * (M + 6) ^ 5))
      (Nat.zero_le (2000000 * (M + 6) ^ 5))
      (Nat.zero_le (1000000 * (M + 6) ^ 5))
    dsimp only [rcpPKTStepCost]
    exact Nat.le_trans (by omega) hcb

private def rcpCompPairBlocks {n : Nat} (q : CPLineq n) : List (List (PKTFormula n)) :=
  (List.finRange n).flatMap fun v =>
    List.replicate (q.coeffs v).natAbs [.var v, .neg (.var v)]

private theorem rcp_perm_replicate_pair {α : Type} (a b : α) :
    ∀ k : Nat, (List.replicate k a ++ List.replicate k b).Perm
      (List.replicate k [a, b]).flatten
  | 0 => by simp
  | k + 1 => by
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append]
      refine List.Perm.cons a ?_
      exact (@List.perm_middle α b (List.replicate k a) (List.replicate k b)).trans
        (List.Perm.cons b (rcp_perm_replicate_pair a b k))

private theorem rcpCompPairBlocks_negSlab_perm {n : Nat} (q : CPLineq n) :
    (lineqLits q ++ lineqLits (negSlab q)).Perm (rcpCompPairBlocks q).flatten ∧
    lineqShift q + lineqShift (negSlab q) = (rcpCompPairBlocks q).length ∧
    (rcpCompPairBlocks q).length = (lineqLits q).length ∧
    (lineqLits (negSlab q)).length = (lineqLits q).length := by
  have hfl_eq : ∀ vs : List (Fin n),
      (vs.flatMap fun v =>
        List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).flatten =
      vs.flatMap fun v =>
        (List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).flatten := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.flatMap_cons, List.flatten_append, ih]
  have hpair_v : ∀ v : Fin n,
      (coeffLits v (q.coeffs v) ++ coeffLits v ((negSlab q).coeffs v)).Perm
        (List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).flatten := by
    intro v
    dsimp only [negSlab, coeffLits]
    generalize q.coeffs v = c
    if h0 : c = 0 then
      subst h0; simp
    else if hp : 0 ≤ c then
      have hneg : ¬ 0 ≤ -c := by omega
      have hnat1 : c.toNat = c.natAbs := by omega
      have hnat2 : (- -c).toNat = c.natAbs := by omega
      simp only [hp, ↓reduceIte, hneg, hnat1, hnat2]
      exact rcp_perm_replicate_pair (PKTFormula.var v) (PKTFormula.neg (PKTFormula.var v)) c.natAbs
    else
      have hneg : 0 ≤ -c := by omega
      have hnat1 : (-c).toNat = c.natAbs := by omega
      simp only [hp, ↓reduceIte, hneg, hnat1]
      exact List.perm_append_comm.trans
        (rcp_perm_replicate_pair (PKTFormula.var v) (PKTFormula.neg (PKTFormula.var v)) c.natAbs)
  have hshift_v : ∀ vs : List (Fin n),
      shiftSum q.coeffs vs + shiftSum (negSlab q).coeffs vs =
        (vs.flatMap fun v =>
          List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).length ∧
      (vs.flatMap fun v =>
        List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).length =
        rcpLitsLen q.coeffs vs ∧
      rcpLitsLen (negSlab q).coeffs vs = rcpLitsLen q.coeffs vs := by
    intro vs
    dsimp only [negSlab]
    induction vs with
    | nil => simp [shiftSum, rcpLitsLen]
    | cons v vs ih =>
        rcases ih with ⟨ih1, ih2, ih3⟩
        simp only [shiftSum, List.flatMap_cons, List.length_append, List.length_replicate,
          rcpLitsLen, coeffShift]
        have hcv_abs : (-q.coeffs v).natAbs = (q.coeffs v).natAbs := Int.natAbs_neg _
        split <;> split <;> omega
  have hs := hshift_v (List.finRange n)
  refine ⟨?_, hs.1, ?_, ?_⟩
  · dsimp only [lineqLits, rcpCompPairBlocks]
    rw [hfl_eq]
    exact (perm_flatMap_append_gen _ _ _).trans
      (perm_flatMap_gen (List.finRange n) fun v _ => hpair_v v)
  · dsimp only [rcpCompPairBlocks, lineqLits]
    rw [rcpLitsLen_eq_flatMap]
    exact hs.2.1
  · dsimp only [lineqLits]
    rw [rcpLitsLen_eq_flatMap, rcpLitsLen_eq_flatMap]
    exact hs.2.2

private theorem rcpCompPairBlocks_mem {n : Nat} (q : CPLineq n)
    {b : List (PKTFormula n)} (hb : b ∈ rcpCompPairBlocks q) :
    ∃ v : Fin n, b = [.var v, .neg (.var v)] := by
  dsimp only [rcpCompPairBlocks] at hb
  obtain ⟨v, _, hbv⟩ := List.mem_flatMap.mp hb
  exact ⟨v, (List.mem_replicate.mp hbv).2⟩

private theorem pkt_comp_blks_sum_ones {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (q : CPLineq n)
    (hlen : (rcpCompPairBlocks q).length ≤ M)
    (hflat : (rcpCompPairBlocks q).flatten.length ≤ 2 * M)
    (hfd : PKTFormula.depth.maxDepth (rcpCompPairBlocks q).flatten = 0)
    (hfs : PKTFormula.size.sumSize (rcpCompPairBlocks q).flatten ≤ 4 * M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[], [.th (rcpCompPairBlocks q).length (rcpCompPairBlocks q).flatten]⟩
      (1000000 * (M + 6) ^ 5) :=
  rcp_th_sum_ones (rcpCompPairBlocks q) hlen hflat
    (fun b hb => by
      obtain ⟨v, rfl⟩ := rcpCompPairBlocks_mem q hb
      exact pkt_comp_pair_ge1 (.var v) (cnf := cnf) (avail := avail) (d := d)
        (w := rcpPKTWidth M) (by change 0 + 1 ≤ d; omega)
        (by change 6 * (PKTFormula.var v).size + 10 ≤ rcpPKTWidth M
            have : (PKTFormula.var v).size = 1 := rfl
            dsimp only [rcpPKTWidth]; omega))
    (by omega) (by dsimp only [rcpPKTWidth]; omega)

private theorem pkt_rcp_split {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (q : CPLineq n)
    (hq_len : (lineqLits q).length ≤ M)
    (hqs_len : (lineqLits (negSlab q)).length ≤ M)
    (ht1_le : lineqThresh q ≤ M)
    (ht2_le : lineqThresh (negSlab q) ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[], [lineqToPKT q, lineqToPKT (negSlab q)]⟩ (rcpPKTStepCost M) := by
  obtain ⟨hperm, hS, hS1, _hS2⟩ := rcpCompPairBlocks_negSlab_perm q
  let blks := rcpCompPairBlocks q
  let S := blks.length
  have hS_len : lineqShift q + lineqShift (negSlab q) = S := hS
  have hS1_len : S = (lineqLits q).length := hS1
  obtain ⟨hmd1, hsz1⟩ := lineqLits_depth_size q
  obtain ⟨hmd2, hsz2⟩ := lineqLits_depth_size (negSlab q)
  have hsum_thresh : (q.rhs + (lineqShift q : Int)) +
      ((negSlab q).rhs + (lineqShift (negSlab q) : Int)) = (S : Int) + 1 := by
    have hns_rhs : (negSlab q).rhs = 1 - q.rhs := rfl
    rw [hns_rhs]; omega
  if h1z : lineqThresh q = 0 then
    exact (pkt_thZeroR_lineq (M := M) hd [] [lineqToPKT (negSlab q)] q h1z
      (Nat.zero_le _) (Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩)
      (by simp only [PKTFormula.size.sumSize, Nat.zero_add, Nat.add_zero]
          have := size_lineqToPKT_cf (negSlab q); omega)).steps_le
      (Nat.le_trans (by decide : 2 ≤ 8) (rcp_step_cost_ge_8 M))
  else if h2z : lineqThresh (negSlab q) = 0 then
    have h0 := pkt_thZeroR_lineq (M := M) (cnf := cnf) (avail := avail) hd [] [lineqToPKT q]
      (negSlab q) h2z (Nat.zero_le _)
      (Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩)
      (by simp only [PKTFormula.size.sumSize, Nat.zero_add, Nat.add_zero]
          have := size_lineqToPKT_cf q; omega)
    have hsw : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[], [lineqToPKT q, lineqToPKT (negSlab q)]⟩ 3 :=
      PKTDerives.struct h0 nofun
        (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hψ'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hψ' with rfl | h0'
            · exact List.mem_cons_self
            · cases h0')
        (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
            simp only [lineqToPKT_depth_cf]; omega)
        (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, rcpPKTWidth]
            have := size_lineqToPKT_cf q; have := size_lineqToPKT_cf (negSlab q); omega)
    exact hsw.steps_le (Nat.le_trans (by decide : 3 ≤ 8) (rcp_step_cost_ge_8 M))
  else
    have ht1_pos : 1 ≤ lineqThresh q := by omega
    have ht2_pos : 1 ≤ lineqThresh (negSlab q) := by omega
    have ht_sum_eq : lineqThresh q + lineqThresh (negSlab q) = S + 1 := by
      dsimp only [lineqThresh] at ht1_pos ht2_pos ⊢; omega
    have hflat_perm : blks.flatten.Perm (lineqLits q ++ lineqLits (negSlab q)) := hperm.symm
    have hflat_len :
        blks.flatten.length = (lineqLits q).length + (lineqLits (negSlab q)).length := by
      rw [hflat_perm.length_eq, List.length_append]
    have hflat_d : PKTFormula.depth.maxDepth blks.flatten = 0 := by
      rw [pkt_maxDepth_perm_eq hflat_perm, PKTFormula.maxDepth_append, hmd1, hmd2]; rfl
    have hflat_s : PKTFormula.size.sumSize blks.flatten ≤ 4 * M := by
      rw [PKTFormula.sumSize_perm hflat_perm, PKTFormula.sumSize_append]; omega
    have hblks_le : blks.length ≤ M := by change S ≤ M; rw [hS1_len]; exact hq_len
    have hflat_len' : (rcpCompPairBlocks q).flatten.length ≤ 2 * M := by
      dsimp only [blks] at hflat_len; omega
    have hsum_ones : PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], [.th S blks.flatten]⟩
        (1000000 * (M + 6) ^ 5) := pkt_comp_blks_sum_ones (cnf := cnf) (avail := avail)
      hd q hblks_le hflat_len' hflat_d hflat_s
    have hpm := pkt_th_of_perm S hflat_perm (cnf := cnf) (avail := avail) (d := d)
      (w := rcpPKTWidth M) (by rw [hflat_d]; omega)
      (by dsimp only [rcpPKTWidth]; omega)
    have hpair_seq := PKTDerives.mp0 hsum_ones hpm
      (by change 1 + PKTFormula.depth.maxDepth blks.flatten ≤ d; rw [hflat_d]; omega)
      (by simp only [PKTFormula.depth.maxDepth, PKTFormula.depth, PKTFormula.maxDepth_append,
            hmd1, hmd2]; omega)
      (by simp only [PKTFormula.size.sumSize, PKTFormula.size, PKTFormula.sumSize_append]
          dsimp only [rcpPKTWidth]; omega)
    let a := lineqThresh q - 1
    let b := lineqThresh (negSlab q) - 1
    have hsub := rcp_th_subadd (cnf := cnf) (avail := avail) (d := d) (M := M)
      a b (lineqLits q) (lineqLits (negSlab q))
      (by rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by rw [PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
      hq_len (by omega) (by omega) (by omega)
    have hab1 : a + b + 1 = S := by omega
    have ha1 : a + 1 = lineqThresh q := by omega
    have hb1 : b + 1 = lineqThresh (negSlab q) := by omega
    rw [hab1, ha1, hb1] at hsub
    have hcut := PKTDerives.cutGen (.th S (lineqLits q ++ lineqLits (negSlab q))) hpair_seq hsub
      nofun nofun (fun x hx => hx) (fun x hx => hx)
      (by change 1 + PKTFormula.depth.maxDepth (lineqLits q ++ lineqLits (negSlab q)) ≤ d
          rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
          simp only [PKTFormula.depth]; omega)
      (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size, rcpPKTWidth]
          rw [PKTFormula.sumSize_append]
          have := size_lineqToPKT_cf q; have := size_lineqToPKT_cf (negSlab q)
          omega)
    refine hcut.steps_le ?_
    have h_pm := rcp_perm_poly_le blks.flatten.length S M (by omega) (by omega)
    have h_sub := rcp_poly5_of_poly4 (c := 2000) (by omega : 1 ≤ M + 6) (Nat.le_refl _)
    have hcb := rcp_add_combine5 (X := M + 6) (by omega)
      (Nat.le_trans h_pm (Nat.mul_le_mul_right _ (by decide)))
      (Nat.le_trans h_sub (Nat.mul_le_mul_right _ (by decide)))
      (Nat.zero_le _) (Nat.le_refl _)
    dsimp only [rcpPKTStepCost]
    exact Nat.le_trans (by omega) hcb

private theorem pkt_rcp_contra_split {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (q : CPLineq n)
    (hq_len : (lineqLits q).length ≤ M)
    (hqs_len : (lineqLits (negSlab q)).length ≤ M)
    (ht1_le : lineqThresh q ≤ M)
    (ht2_le : lineqThresh (negSlab q) ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[lineqToPKT q, lineqToPKT (negSlab q)], []⟩ (rcpPKTStepCost M) := by
  obtain ⟨hperm, hS, hS1, hS2⟩ := rcpCompPairBlocks_negSlab_perm q
  let blks := rcpCompPairBlocks q
  let S := blks.length
  have hS_len : lineqShift q + lineqShift (negSlab q) = S := hS
  have hS1_len : S = (lineqLits q).length := hS1
  obtain ⟨hmd1, hsz1⟩ := lineqLits_depth_size q
  obtain ⟨hmd2, hsz2⟩ := lineqLits_depth_size (negSlab q)
  if h1gt : S < lineqThresh q then
    have hlt1 : (lineqLits q).length < lineqThresh q := by rw [← hS1_len]; exact h1gt
    have hov := pkt_th_overflow (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
      (lineqLits q) hlt1 (by rw [hmd1]; omega) (by dsimp only [rcpPKTWidth]; omega)
    have hst : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[lineqToPKT q, lineqToPKT (negSlab q)], []⟩ _ :=
      PKTDerives.struct hov (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | h0
        · exact List.mem_cons_self
        · cases h0) nofun
        (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
            simp only [lineqToPKT_depth_cf]; omega)
        (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, rcpPKTWidth]
            have := size_lineqToPKT_cf q; have := size_lineqToPKT_cf (negSlab q); omega)
    refine hst.steps_le ?_
    have hb := rcp_overflow_poly_le (lineqLits q).length (lineqThresh q) M hq_len ht1_le
    dsimp only [rcpPKTStepCost]; omega
  else if h2gt : S < lineqThresh (negSlab q) then
    have hlt2 : (lineqLits (negSlab q)).length < lineqThresh (negSlab q) := by
      rw [hS2, ← hS1_len]; exact h2gt
    have hov := pkt_th_overflow (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
      (lineqLits (negSlab q)) hlt2 (by rw [hmd2]; omega)
      (by dsimp only [rcpPKTWidth]; omega)
    have hst : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[lineqToPKT q, lineqToPKT (negSlab q)], []⟩ _ :=
      PKTDerives.struct hov (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | h0
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · cases h0) nofun
        (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
            simp only [lineqToPKT_depth_cf]; omega)
        (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, rcpPKTWidth]
            have := size_lineqToPKT_cf q; have := size_lineqToPKT_cf (negSlab q); omega)
    refine hst.steps_le ?_
    have hb := rcp_overflow_poly_le (lineqLits (negSlab q)).length (lineqThresh (negSlab q)) M
      hqs_len ht2_le
    dsimp only [rcpPKTStepCost]; omega
  else
    have hsum_thresh : (q.rhs + (lineqShift q : Int)) +
        ((negSlab q).rhs + (lineqShift (negSlab q) : Int)) = (S : Int) + 1 := by
      have hns_rhs : (negSlab q).rhs = 1 - q.rhs := rfl
      rw [hns_rhs]; omega
    have ht_sum_eq : lineqThresh q + lineqThresh (negSlab q) = S + 1 := by
      dsimp only [lineqThresh, S] at h1gt h2gt hsum_thresh ⊢; omega
    have hsup := rcp_th_superadd (cnf := cnf) (avail := avail) (d := d) (M := M)
      (lineqThresh q) (lineqThresh (negSlab q)) (lineqLits q) (lineqLits (negSlab q))
      (by rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by rw [PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
      hq_len (by omega) ht1_le ht2_le
    rw [ht_sum_eq] at hsup
    have hpm := pkt_th_of_perm (S + 1) hperm (cnf := cnf) (avail := avail) (d := d)
      (w := rcpPKTWidth M)
      (by rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by rw [PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
    have hflat_len :
        blks.flatten.length = (lineqLits q).length + (lineqLits (negSlab q)).length := by
      rw [hperm.symm.length_eq, List.length_append]
    have hflat_d : PKTFormula.depth.maxDepth blks.flatten = 0 := by
      rw [pkt_maxDepth_perm_eq hperm.symm, PKTFormula.maxDepth_append, hmd1, hmd2]; rfl
    have hflat_s : PKTFormula.size.sumSize blks.flatten ≤ 4 * M := by
      rw [PKTFormula.sumSize_perm hperm.symm, PKTFormula.sumSize_append]; omega
    have hblks_le : blks.length ≤ M := by change S ≤ M; rw [hS1_len]; exact hq_len
    have href : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[.th (S + 1) blks.flatten], []⟩ (1000000 * (M + 6) ^ 5) :=
      rcp_th_refute_atMostOne blks hblks_le (by omega)
        (fun b hb => by
          obtain ⟨v, rfl⟩ := rcpCompPairBlocks_mem q hb
          exact pkt_comp_pair_lt2 (.var v) (cnf := cnf) (avail := avail) (d := d)
            (w := rcpPKTWidth M) (by change 0 + 1 ≤ d; omega)
            (by change 6 * (PKTFormula.var v).size + 10 ≤ rcpPKTWidth M
                have : (PKTFormula.var v).size = 1 := rfl
                dsimp only [rcpPKTWidth]; omega))
        (by rw [hflat_d]; omega) (by dsimp only [rcpPKTWidth]; omega)
    have hcut1 : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[.th (S + 1) (lineqLits q ++ lineqLits (negSlab q))], []⟩ _ :=
      PKTDerives.cutGen (.th (S + 1) blks.flatten) hpm href
        (fun x hx => hx) nofun nofun nofun
        (by change 1 + PKTFormula.depth.maxDepth blks.flatten ≤ d; rw [hflat_d]; omega)
        (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
              PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size,
              PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
    have hcut2 : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[lineqToPKT q, lineqToPKT (negSlab q)], []⟩ _ :=
      PKTDerives.cutGen (.th (S + 1) (lineqLits q ++ lineqLits (negSlab q)))
        hsup hcut1 (fun x hx => hx) nofun nofun nofun
        (by change 1 + PKTFormula.depth.maxDepth (lineqLits q ++ lineqLits (negSlab q)) ≤ d
            rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
        (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
            simp only [lineqToPKT_depth_cf]; omega)
        (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size,
              rcpPKTWidth]
            rw [PKTFormula.sumSize_append]
            have := size_lineqToPKT_cf q; have := size_lineqToPKT_cf (negSlab q); omega)
    refine hcut2.steps_le ?_
    have h_pm := rcp_perm_poly_le (lineqLits q ++ lineqLits (negSlab q)).length (S + 1) M
      (by rw [List.length_append]; omega) (by omega)
    have h_sup := rcp_poly5_of_poly4 (c := 2000) (by omega : 1 ≤ M + 6) (Nat.le_refl _)
    have hcb := rcp_add_combine5 (X := M + 6) (by omega)
      (Nat.le_trans h_sup (Nat.mul_le_mul_right _ (by decide)))
      (Nat.le_trans h_pm (Nat.mul_le_mul_right _ (by decide)))
      (Nat.zero_le _) (Nat.le_refl _)
    dsimp only [rcpPKTStepCost]
    exact Nat.le_trans (by omega) hcb

private def rcpCancelPairs (c₁ c₂ : Int) : Nat :=
  (coeffShift c₁ + coeffShift c₂) - coeffShift (c₁ + c₂)

private theorem rcp_coeffShift_add_cancel (c₁ c₂ : Int) :
    coeffShift (c₁ + c₂) + rcpCancelPairs c₁ c₂ = coeffShift c₁ + coeffShift c₂ := by
  dsimp only [rcpCancelPairs, coeffShift]
  split <;> split <;> split <;> omega

private theorem rcp_coeffLits_add_nonneg_neg {n : Nat} (v : Fin n) (c₁ c₂ : Int)
    (hc1 : 0 ≤ c₁) (hc2 : ¬ 0 ≤ c₂) :
    (coeffLits v c₁ ++ coeffLits v c₂).Perm
      (coeffLits v (c₁ + c₂) ++
        (List.replicate (rcpCancelPairs c₁ c₂) [.var v, .neg (.var v)]).flatten) := by
  have hp_pair := rcp_perm_replicate_pair (PKTFormula.var v) (.neg (.var v)) (rcpCancelPairs c₁ c₂)
  if h12 : 0 ≤ c₁ + c₂ then
    have hk : rcpCancelPairs c₁ c₂ = (-c₂).toNat := by
      dsimp only [rcpCancelPairs, coeffShift]; simp only [hc1, hc2, h12, ↓reduceIte]; omega
    have hsplit : c₁.toNat = (c₁ + c₂).toNat + (-c₂).toNat := by omega
    dsimp only [coeffLits]
    simp only [hc1, hc2, h12, ↓reduceIte]
    rw [hsplit, List.replicate_add, List.append_assoc, ← hk]
    exact List.Perm.append_left _ hp_pair
  else
    have hk : rcpCancelPairs c₁ c₂ = c₁.toNat := by
      dsimp only [rcpCancelPairs, coeffShift]; simp only [hc1, hc2, h12, ↓reduceIte]; omega
    have hsplit : (-c₂).toNat = (-(c₁ + c₂)).toNat + c₁.toNat := by omega
    dsimp only [coeffLits]
    simp only [hc1, hc2, h12, ↓reduceIte]
    rw [hsplit, Nat.add_comm (-(c₁ + c₂)).toNat c₁.toNat, List.replicate_add, ← hk,
      ← List.append_assoc]
    exact List.perm_append_comm.trans (List.Perm.append_left _ hp_pair)

private theorem rcp_coeffLits_add_perm {n : Nat} (v : Fin n) (c₁ c₂ : Int) :
    (coeffLits v c₁ ++ coeffLits v c₂).Perm
      (coeffLits v (c₁ + c₂) ++
        (List.replicate (rcpCancelPairs c₁ c₂) [.var v, .neg (.var v)]).flatten) := by
  if hc1 : 0 ≤ c₁ then
    if hc2 : 0 ≤ c₂ then
      have h12 : 0 ≤ c₁ + c₂ := by omega
      have hk : rcpCancelPairs c₁ c₂ = 0 := by
        dsimp only [rcpCancelPairs, coeffShift]; simp [hc1, hc2, h12]
      have hadd : c₁.toNat + c₂.toNat = (c₁ + c₂).toNat := by omega
      dsimp only [coeffLits]
      simp only [hc1, hc2, h12, ↓reduceIte, hk, List.replicate_zero, List.flatten_nil,
        List.append_nil, ← List.replicate_add, hadd]
      exact List.Perm.refl _
    else
      exact rcp_coeffLits_add_nonneg_neg v c₁ c₂ hc1 hc2
  else
    if hc2 : 0 ≤ c₂ then
      have hcomm : c₁ + c₂ = c₂ + c₁ := Int.add_comm c₁ c₂
      have hkcomm : rcpCancelPairs c₁ c₂ = rcpCancelPairs c₂ c₁ := by
        dsimp only [rcpCancelPairs]; rw [Nat.add_comm, hcomm]
      rw [hcomm, hkcomm]
      exact List.perm_append_comm.trans (rcp_coeffLits_add_nonneg_neg v c₂ c₁ hc2 hc1)
    else
      have h12 : ¬ 0 ≤ c₁ + c₂ := by omega
      have hk : rcpCancelPairs c₁ c₂ = 0 := by
        dsimp only [rcpCancelPairs, coeffShift]; simp only [hc1, hc2, h12, ↓reduceIte]; omega
      have hadd : (-c₁).toNat + (-c₂).toNat = (-(c₁ + c₂)).toNat := by omega
      dsimp only [coeffLits]
      simp only [hc1, hc2, h12, ↓reduceIte, hk, List.replicate_zero, List.flatten_nil,
        List.append_nil, ← List.replicate_add, hadd]
      exact List.Perm.refl _

private def rcpAddCancelBlocks {n : Nat} (l₁ l₂ : CPLineq n) : List (List (PKTFormula n)) :=
  (List.finRange n).flatMap fun v =>
    List.replicate (rcpCancelPairs (l₁.coeffs v) (l₂.coeffs v)) [.var v, .neg (.var v)]

private theorem rcp_add_lineq_perm_and_shift {n : Nat} (l₁ l₂ : CPLineq n) :
    (lineqLits l₁ ++ lineqLits l₂).Perm
      (lineqLits (l₁.add l₂) ++ (rcpAddCancelBlocks l₁ l₂).flatten) ∧
    lineqShift (l₁.add l₂) + (rcpAddCancelBlocks l₁ l₂).length =
      lineqShift l₁ + lineqShift l₂ := by
  have hfl_eq : ∀ vs : List (Fin n),
      (vs.flatMap fun v =>
        List.replicate (rcpCancelPairs (l₁.coeffs v) (l₂.coeffs v))
          ([PKTFormula.var v, .neg (.var v)])).flatten =
      vs.flatMap fun v =>
        (List.replicate (rcpCancelPairs (l₁.coeffs v) (l₂.coeffs v))
          ([PKTFormula.var v, .neg (.var v)])).flatten := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.flatMap_cons, List.flatten_append, ih]
  refine ⟨?_, ?_⟩
  · dsimp only [lineqLits, rcpAddCancelBlocks]
    rw [hfl_eq]
    have hp_mid : ((List.finRange n).flatMap fun x =>
          coeffLits x (l₁.coeffs x) ++ coeffLits x (l₂.coeffs x)).Perm
        ((List.finRange n).flatMap fun x =>
          coeffLits x ((l₁.add l₂).coeffs x) ++
            (List.replicate (rcpCancelPairs (l₁.coeffs x) (l₂.coeffs x))
              [.var x, .neg (.var x)]).flatten) :=
      perm_flatMap_gen _ fun v _ => rcp_coeffLits_add_perm v (l₁.coeffs v) (l₂.coeffs v)
    exact (perm_flatMap_append_gen _ _ _).trans
      (hp_mid.trans (perm_flatMap_append_gen _ _ _).symm)
  · dsimp only [lineqShift, rcpAddCancelBlocks, CPLineq.add]
    suffices ∀ vs : List (Fin n),
        shiftSum (fun v => l₁.coeffs v + l₂.coeffs v) vs +
          (vs.flatMap fun v =>
            List.replicate (rcpCancelPairs (l₁.coeffs v) (l₂.coeffs v))
              ([PKTFormula.var v, .neg (.var v)])).length =
          shiftSum l₁.coeffs vs + shiftSum l₂.coeffs vs from this (List.finRange n)
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        have hc := rcp_coeffShift_add_cancel (l₁.coeffs v) (l₂.coeffs v)
        simp only [shiftSum, List.flatMap_cons, List.length_append, List.length_replicate]
        omega

private theorem pkt_rcp_add {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (l₁ l₂ : CPLineq n)
    (hl1_len : (lineqLits l₁).length ≤ M) (ht1_le : lineqThresh l₁ ≤ M)
    (hl2_len : (lineqLits l₂).length ≤ M) (ht2_le : lineqThresh l₂ ≤ M)
    (hout_l : (lineqLits (l₁.add l₂)).length ≤ M)
    (_hout_t : lineqThresh (l₁.add l₂) ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[lineqToPKT l₁, lineqToPKT l₂], [lineqToPKT (l₁.add l₂)]⟩ (rcpPKTStepCost M) := by
  obtain ⟨hmd1, hsz1⟩ := lineqLits_depth_size l₁
  obtain ⟨hmd2, hsz2⟩ := lineqLits_depth_size l₂
  obtain ⟨hmd3, hsz3⟩ := lineqLits_depth_size (l₁.add l₂)
  if ht3z : lineqThresh (l₁.add l₂) = 0 then
    exact (pkt_thZeroR_lineq (M := M) hd [lineqToPKT l₁, lineqToPKT l₂] [] (l₁.add l₂) ht3z
      (Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd,
        Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩⟩)
      (Nat.zero_le _)
      (by simp only [PKTFormula.size.sumSize, Nat.add_zero]
          have := size_lineqToPKT_cf l₁; have := size_lineqToPKT_cf l₂; omega)).steps_le
      (Nat.le_trans (by decide : 2 ≤ 8) (rcp_step_cost_ge_8 M))
  else
    have ht3_pos : 1 ≤ lineqThresh (l₁.add l₂) := by omega
    obtain ⟨hperm, hsh⟩ := rcp_add_lineq_perm_and_shift l₁ l₂
    let cblks := rcpAddCancelBlocks l₁ l₂
    let K := cblks.length
    change (lineqLits l₁ ++ lineqLits l₂).Perm (lineqLits (l₁.add l₂) ++ cblks.flatten) at hperm
    have hK_sh : lineqShift (l₁.add l₂) + K = lineqShift l₁ + lineqShift l₂ := hsh
    obtain ⟨hfl2, hflat_d, hflat_s_K, hcblks_mem⟩ := rcpPairBlocks_bounds
      (fun v => rcpCancelPairs (l₁.coeffs v) (l₂.coeffs v))
    change cblks.flatten.length = 2 * K at hfl2
    change PKTFormula.depth.maxDepth cblks.flatten = 0 at hflat_d
    change PKTFormula.size.sumSize cblks.flatten ≤ 4 * K at hflat_s_K
    have hflat_len_eq : (lineqLits (l₁.add l₂)).length + 2 * K =
        (lineqLits l₁).length + (lineqLits l₂).length := by
      have hp := hperm.length_eq
      rw [List.length_append, List.length_append, hfl2] at hp
      exact hp.symm
    have hK_le : K ≤ M := by
      have hsh1 := lineqShift_le_lineqLits_length l₁
      have hsh2 := lineqShift_le_lineqLits_length l₂
      omega
    have hflat_s : PKTFormula.size.sumSize cblks.flatten ≤ 4 * K := hflat_s_K
    have hsup := rcp_th_superadd (cnf := cnf) (avail := avail) (d := d) (M := M)
      (lineqThresh l₁) (lineqThresh l₂) (lineqLits l₁) (lineqLits l₂)
      (by rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by rw [PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
      hl1_len (by omega) ht1_le ht2_le
    have ht_ineq : lineqThresh (l₁.add l₂) + K ≤ lineqThresh l₁ + lineqThresh l₂ := by
      have hrhs3 : (l₁.add l₂).rhs = l₁.rhs + l₂.rhs := rfl
      have ht_def3 : lineqThresh (l₁.add l₂) =
          (l₁.rhs + l₂.rhs + (lineqShift (l₁.add l₂) : Int)).toNat := by
        dsimp only [lineqThresh]; rw [hrhs3]
      have ht_def1 : lineqThresh l₁ = (l₁.rhs + (lineqShift l₁ : Int)).toNat := rfl
      have ht_def2 : lineqThresh l₂ = (l₂.rhs + (lineqShift l₂ : Int)).toNat := rfl
      rw [ht_def3] at ht3_pos ⊢; rw [ht_def1, ht_def2]; omega
    have hmo := pkt_th_mono (a := lineqThresh (l₁.add l₂) + K)
      (b := lineqThresh l₁ + lineqThresh l₂) (lineqLits l₁ ++ lineqLits l₂)
      ht_ineq (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
      (by rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by rw [PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
    have hpm := pkt_th_of_perm (lineqThresh (l₁.add l₂) + K) hperm
      (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
      (by rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by rw [PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
    have hc1 := PKTDerives.cutGen
      (.th (lineqThresh l₁ + lineqThresh l₂) (lineqLits l₁ ++ lineqLits l₂))
      hsup hmo (fun x hx => hx) nofun nofun (fun x hx => hx)
      (by change 1 + PKTFormula.depth.maxDepth (lineqLits l₁ ++ lineqLits l₂) ≤ d
          rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
            PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size,
            PKTFormula.sumSize_append]
          have := size_lineqToPKT_cf l₁; have := size_lineqToPKT_cf l₂
          dsimp only [rcpPKTWidth]; omega)
    have hc2 := PKTDerives.cutGen (.th (lineqThresh (l₁.add l₂) + K) (lineqLits l₁ ++ lineqLits l₂))
      hc1 hpm (fun x hx => hx) nofun nofun (fun x hx => hx)
      (by change 1 + PKTFormula.depth.maxDepth (lineqLits l₁ ++ lineqLits l₂) ≤ d
          rw [PKTFormula.maxDepth_append, hmd1, hmd2]; omega)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
            PKTFormula.maxDepth_append, hmd3, hflat_d]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size,
            PKTFormula.sumSize_append]
          have := size_lineqToPKT_cf l₁; have := size_lineqToPKT_cf l₂
          dsimp only [rcpPKTWidth]; omega)
    let m := lineqThresh (l₁.add l₂) - 1
    have hsub := rcp_th_subadd (cnf := cnf) (avail := avail) (d := d) (M := M)
      m K (lineqLits (l₁.add l₂)) cblks.flatten
      (by rw [PKTFormula.maxDepth_append, hmd3, hflat_d]; omega)
      (by rw [PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
      hout_l (by omega) (by omega) hK_le
    have hm1 : m + 1 = lineqThresh (l₁.add l₂) := by omega
    have hmK : m + K + 1 = lineqThresh (l₁.add l₂) + K := by omega
    rw [hm1, hmK] at hsub
    have href : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[.th (K + 1) cblks.flatten], []⟩ (1000000 * (M + 6) ^ 5) :=
      rcp_th_refute_atMostOne cblks (by omega) (by omega)
        (fun b hb => by
          obtain ⟨v, rfl⟩ := hcblks_mem b hb
          exact pkt_comp_pair_lt2 (.var v) (cnf := cnf) (avail := avail) (d := d)
            (w := rcpPKTWidth M) (by change 0 + 1 ≤ d; omega)
            (by change 6 * (PKTFormula.var v).size + 10 ≤ rcpPKTWidth M
                have : (PKTFormula.var v).size = 1 := rfl
                dsimp only [rcpPKTWidth]; omega))
        (by rw [hflat_d]; omega) (by dsimp only [rcpPKTWidth]; omega)
    have hsub_sw : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[.th (lineqThresh (l₁.add l₂) + K) (lineqLits (l₁.add l₂) ++ cblks.flatten)],
         [.th (K + 1) cblks.flatten, lineqToPKT (l₁.add l₂)]⟩ _ :=
      PKTDerives.struct hsub (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx' with rfl | h0
            · exact List.mem_cons_self
            · cases h0)
        (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
            simp only [PKTFormula.depth, PKTFormula.maxDepth_append, hmd3, hflat_d,
              lineqToPKT_depth_cf]; omega)
        (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize]
            simp only [PKTFormula.size, PKTFormula.sumSize_append]
            have := size_lineqToPKT_cf (l₁.add l₂); dsimp only [rcpPKTWidth]; omega)
    have hsub_cut := PKTDerives.cutGen (.th (K + 1) cblks.flatten) hsub_sw href
      (fun x hx => hx) (fun x hx => hx) nofun nofun
      (by change 1 + PKTFormula.depth.maxDepth cblks.flatten ≤ d; rw [hflat_d]; omega)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
            PKTFormula.maxDepth_append, hmd3, hflat_d, lineqToPKT_depth_cf]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size,
            PKTFormula.sumSize_append]
          have := size_lineqToPKT_cf (l₁.add l₂); dsimp only [rcpPKTWidth]; omega)
    refine (PKTDerives.cutGen
      (.th (lineqThresh (l₁.add l₂) + K) (lineqLits (l₁.add l₂) ++ cblks.flatten))
      hc2 hsub_cut (fun x hx => hx) nofun nofun (fun x hx => hx)
      (by change 1 + PKTFormula.depth.maxDepth (lineqLits (l₁.add l₂) ++ cblks.flatten) ≤ d
          rw [PKTFormula.maxDepth_append, hmd3, hflat_d]; omega)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
            lineqToPKT_depth_cf]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size,
            PKTFormula.sumSize_append, rcpPKTWidth]
          have := size_lineqToPKT_cf l₁; have := size_lineqToPKT_cf l₂
          have := size_lineqToPKT_cf (l₁.add l₂); omega)).steps_le ?_
    have h_sup5 := rcp_poly5_of_poly4 (c := 2000) (by omega : 1 ≤ M + 6) (Nat.le_refl _)
    have h_sub5 := rcp_poly5_of_poly4 (c := 2000) (by omega : 1 ≤ M + 6) (Nat.le_refl _)
    have h_pm5 := rcp_perm_poly_le (lineqLits l₁ ++ lineqLits l₂).length
      (lineqThresh (l₁.add l₂) + K) M (by rw [List.length_append]; omega) (by omega)
    have hmo_le := rcp_mono_cost_aux (lineqLits l₁ ++ lineqLits l₂).length
      (lineqThresh l₁ + lineqThresh l₂) (M + 6) (by omega)
      (by rw [List.length_append]; omega) (by omega)
    have hsum1 : 2000 * (M + 6) ^ 5 + 1000000 * (M + 6) ^ 5 ≤ 2000000 * (M + 6) ^ 5 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
    have hcb := rcp_add_combine5 (X := M + 6) (by omega)
      (Nat.le_trans (Nat.add_le_add h_sup5 hmo_le) hsum1)
      (Nat.le_trans h_pm5 (Nat.mul_le_mul_right _ (by decide)))
      (Nat.le_trans h_sub5 (Nat.mul_le_mul_right _ (by decide)))
      (Nat.le_refl _)
    dsimp only [rcpPKTStepCost]
    exact Nat.le_trans (by omega) hcb

private theorem rcp_coeffLits_scale {n : Nat} (k : Nat) (v : Fin n) (c : Int) :
    coeffLits v ((k : Int) * c) = (List.replicate k (coeffLits v c)).flatten := by
  cases k with
  | zero => simp [coeffLits]
  | succ k' =>
      dsimp only [coeffLits]
      if hc : 0 ≤ c then
        have hkc : 0 ≤ ((k' + 1 : Nat) : Int) * c :=
          Int.mul_nonneg (Int.natCast_nonneg _) hc
        have hnat : (((k' + 1 : Nat) : Int) * c).toNat = (k' + 1) * c.toNat := by
          rw [Int.toNat_mul (Int.natCast_nonneg _) hc]; rfl
        simp only [hc, hkc, ↓reduceIte, hnat, rcp_replicate_replicate_flatten]
      else
        have hkc_lt : ((k' + 1 : Nat) : Int) * c < 0 :=
          Int.mul_neg_of_pos_of_neg (by omega) (Int.lt_of_not_ge hc)
        have hkc : ¬ 0 ≤ ((k' + 1 : Nat) : Int) * c := Int.not_le.mpr hkc_lt
        have hneg : -(((k' + 1 : Nat) : Int) * c) = ((k' + 1 : Nat) : Int) * (-c) :=
          (Int.mul_neg _ _).symm
        have hnat : (-(((k' + 1 : Nat) : Int) * c)).toNat = (k' + 1) * (-c).toNat := by
          rw [hneg, Int.toNat_mul (Int.natCast_nonneg _) (by omega)]; rfl
        simp only [hc, hkc, ↓reduceIte, hnat, rcp_replicate_replicate_flatten]

private theorem rcp_coeffShift_scale (k : Nat) (c : Int) :
    coeffShift ((k : Int) * c) = k * coeffShift c := by
  dsimp only [coeffShift]
  cases k with
  | zero => simp
  | succ k' =>
      if hc : 0 ≤ c then
        have hkc : 0 ≤ ((k' + 1 : Nat) : Int) * c :=
          Int.mul_nonneg (Int.natCast_nonneg _) hc
        simp [hc]
      else
        have hlt : c < 0 := Int.lt_of_not_ge hc
        have hkc_lt : ((k' + 1 : Nat) : Int) * c < 0 :=
          Int.mul_neg_of_pos_of_neg (by omega) hlt
        have hkc : ¬ 0 ≤ ((k' + 1 : Nat) : Int) * c := Int.not_le.mpr hkc_lt
        have hneg : -(((k' + 1 : Nat) : Int) * c) = ((k' + 1 : Nat) : Int) * (-c) :=
          (Int.mul_neg _ _).symm
        have hnat : (-(((k' + 1 : Nat) : Int) * c)).toNat = (k' + 1) * (-c).toNat := by
          rw [hneg, Int.toNat_mul (Int.natCast_nonneg _) (by omega)]; rfl
        simp only [hc, hkc, ↓reduceIte, hnat]

private theorem rcp_scale_lineq_perm_and_shift {n : Nat} (k : Nat) (l : CPLineq n) :
    (List.replicate k (lineqLits l)).flatten.Perm (lineqLits (l.scale k)) ∧
    lineqShift (l.scale k) = k * lineqShift l := by
  refine ⟨?_, ?_⟩
  · dsimp only [lineqLits, CPLineq.scale]
    exact (rcp_perm_replicate_flatMap (List.finRange n) (fun v => coeffLits v (l.coeffs v)) k).trans
      (by have heq : (fun v => (List.replicate k (coeffLits v (l.coeffs v))).flatten) =
            (fun v => coeffLits v ((k : Int) * l.coeffs v)) :=
            funext fun v => (rcp_coeffLits_scale k v (l.coeffs v)).symm
          rw [heq])
  · dsimp only [lineqShift, CPLineq.scale]
    suffices ∀ vs : List (Fin n),
        shiftSum (fun v => (k : Int) * l.coeffs v) vs = k * shiftSum l.coeffs vs from
      this (List.finRange n)
    intro vs
    induction vs with
    | nil => simp [shiftSum]
    | cons v vs ih => simp only [shiftSum, rcp_coeffShift_scale, ih, Nat.mul_add]

private theorem pkt_scale_iter {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (l : CPLineq n) (hl_len : (lineqLits l).length ≤ M) (ht_le : lineqThresh l ≤ M)
    (k : Nat) (hk_pos : 1 ≤ k)
    (hk_lits : k * (lineqLits l).length ≤ M) (hk_thresh : k * lineqThresh l ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[lineqToPKT l], [.th (k * lineqThresh l) (List.replicate k (lineqLits l)).flatten]⟩
      (k * (1000000 * (M + 6) ^ 4 + 8)) := by
  induction k with
  | zero => omega
  | succ k' ih =>
      cases k' with
      | zero =>
          simp only [Nat.zero_add, Nat.one_mul, List.replicate_one, List.flatten_singleton]
          have hax := PKTDerives.ax (lineqToPKT l) (cnf := cnf) (avail := avail)
            (d := d) (w := rcpPKTWidth M) (Γ := [lineqToPKT l]) (Δ := [lineqToPKT l])
            List.mem_cons_self List.mem_cons_self
            (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, lineqToPKT_depth_cf]; omega)
            (by simp only [PKTSequent.size, PKTFormula.size.sumSize, Nat.add_zero]
                have := size_lineqToPKT_cf l; dsimp only [rcpPKTWidth]; omega)
          have hp4 : 1 ≤ (M + 6) ^ 4 := Nat.one_le_pow _ _ (by omega)
          exact hax.steps_le (by omega)
      | succ k'' =>
          let m := k'' + 1
          have hm_lits : m * (lineqLits l).length ≤ M :=
            Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp [m]; omega)) hk_lits
          have hm_thresh : m * lineqThresh l ≤ M :=
            Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp [m]; omega)) hk_thresh
          have ih' := ih (by omega) hm_lits hm_thresh
          obtain ⟨hmd, hsz⟩ := lineqLits_depth_size l
          obtain ⟨hlen_m, hfl_d, hfl_s⟩ := pkt_replicate_lits_bounds l m M (by omega)
          have hL_sum : (lineqLits l).length + (List.replicate m (lineqLits l)).flatten.length ≤
              M := by
            rw [hlen_m]
            have hm_eq : (lineqLits l).length + m * (lineqLits l).length =
                (m + 1) * (lineqLits l).length := by
              simp only [Nat.add_mul, Nat.one_mul]; exact Nat.add_comm _ _
            rw [hm_eq]; exact hk_lits
          have hsup := rcp_th_superadd (cnf := cnf) (avail := avail) (d := d) (M := M)
            (lineqThresh l) (m * lineqThresh l)
            (lineqLits l) (List.replicate m (lineqLits l)).flatten
            (by rw [PKTFormula.maxDepth_append, hmd, hfl_d]; omega)
            (by rw [PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
            hl_len (by omega) ht_le hm_thresh
          have hax : PKTDerives cnf avail d (rcpPKTWidth M) ⟨[lineqToPKT l], [lineqToPKT l]⟩ 2 :=
            PKTDerives.ax (lineqToPKT l) List.mem_cons_self List.mem_cons_self
              (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, lineqToPKT_depth_cf]; omega)
              (by simp only [PKTSequent.size, PKTFormula.size.sumSize, Nat.add_zero]
                  have := size_lineqToPKT_cf l; dsimp only [rcpPKTWidth]; omega)
          have hcutA := PKTDerives.cutGen (lineqToPKT l) hax hsup
            (fun x hx => List.mem_cons_of_mem _ hx) nofun
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
            (fun x hx => hx)
            (by simp only [lineqToPKT_depth_cf]; omega)
            (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
                  PKTFormula.maxDepth_append, hmd, hfl_d, lineqToPKT_depth_cf]; omega)
            (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size,
                  PKTFormula.sumSize_append]
                have := size_lineqToPKT_cf l; dsimp only [rcpPKTWidth]; omega)
          have hcutB := PKTDerives.cutGen
            (.th (m * lineqThresh l) (List.replicate m (lineqLits l)).flatten)
            ih' hcutA (fun x hx => hx) nofun (fun x hx => hx) (fun x hx => hx)
            (by change 1 + PKTFormula.depth.maxDepth (List.replicate m (lineqLits l)).flatten ≤ d
                rw [hfl_d]; omega)
            (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
                  PKTFormula.maxDepth_append, hmd, hfl_d, lineqToPKT_depth_cf]; omega)
            (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size,
                  PKTFormula.sumSize_append]
                have := size_lineqToPKT_cf l; dsimp only [rcpPKTWidth]; omega)
          have heq_t : lineqThresh l + m * lineqThresh l = (m + 1) * lineqThresh l := by
            simp only [Nat.add_mul, Nat.one_mul]; exact Nat.add_comm _ _
          have heq_l : lineqLits l ++ (List.replicate m (lineqLits l)).flatten =
              (List.replicate (m + 1) (lineqLits l)).flatten := by
            simp only [List.replicate_succ, List.flatten_cons]
          rw [heq_t, heq_l] at hcutB
          refine hcutB.steps_le ?_
          have hp4 : 1 ≤ (M + 6) ^ 4 := Nat.one_le_pow _ _ (by omega)
          have hm_step : (k'' + 1 + 1) * (1000000 * (M + 6) ^ 4 + 8) =
              (k'' + 1) * (1000000 * (M + 6) ^ 4 + 8) + (1000000 * (M + 6) ^ 4 + 8) :=
            Nat.succ_mul (k'' + 1) _
          omega

private theorem pkt_rcp_scale {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (k : Nat) (l : CPLineq n)
    (hl_len : (lineqLits l).length ≤ M) (ht_le : lineqThresh l ≤ M)
    (hout_l : (lineqLits (l.scale k)).length ≤ M) (_hout_t : lineqThresh (l.scale k) ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[lineqToPKT l], [lineqToPKT (l.scale k)]⟩ (rcpPKTStepCost M) := by
  obtain ⟨hmd1, hsz1⟩ := lineqLits_depth_size l
  obtain ⟨hmd2, hsz2⟩ := lineqLits_depth_size (l.scale k)
  if htz : lineqThresh (l.scale k) = 0 then
    exact (pkt_thZeroR_lineq (M := M) hd [lineqToPKT l] [] (l.scale k) htz
      (Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩) (Nat.zero_le _)
      (by simp only [PKTFormula.size.sumSize, Nat.add_zero]
          have := size_lineqToPKT_cf l; omega)).steps_le
      (Nat.le_trans (by decide : 2 ≤ 8) (rcp_step_cost_ge_8 M))
  else if hov : (lineqLits l).length < lineqThresh l then
    exact pkt_overflow_lineq_left hd l [lineqToPKT (l.scale k)] hov hl_len ht_le
      (Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩)
      (by simp only [PKTFormula.size.sumSize, Nat.add_zero]
          have := size_lineqToPKT_cf (l.scale k); omega)
  else
    have hk_pos : 1 ≤ k := by
      cases k with
      | zero =>
          exfalso; apply htz
          have hsc0 : lineqShift (l.scale 0) = 0 :=
            (rcp_coeff_lits_zero (l := l.scale 0) fun _ => by simp [CPLineq.scale]).2
          dsimp only [lineqThresh, CPLineq.scale] at *
          rw [hsc0]; simp
      | succ k' => omega
    obtain ⟨hperm, hsh⟩ := rcp_scale_lineq_perm_and_shift k l
    obtain ⟨hlen_eq, hfl_d, hfl_s⟩ := pkt_replicate_lits_bounds l k M
      (by have : (List.replicate k (lineqLits l)).flatten.length ≤ M := by
            rw [hperm.length_eq]; exact hout_l
          rw [rcp_replicate_flatten_len] at this; omega)
    have hk_lits : k * (lineqLits l).length ≤ M := by
      rw [← hlen_eq, hperm.length_eq]; exact hout_l
    have hring_int : (k : Int) * l.rhs + ((k * lineqShift l : Nat) : Int) =
        (k : Int) * (l.rhs + (lineqShift l : Int)) := by
      rw [Int.natCast_mul, Int.mul_add]
    have htl_pos : 1 ≤ lineqThresh l := by
      if h0 : lineqThresh l = 0 then
        exfalso; apply htz
        dsimp only [lineqThresh] at h0 ⊢
        rw [hsh]; dsimp only [CPLineq.scale]
        have h1 : l.rhs + (lineqShift l : Int) ≤ 0 := by omega
        have hmul := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) h1
        rw [hring_int]; omega
      else
        omega
    have hk_thresh : k * lineqThresh l ≤ M :=
      Nat.le_trans (Nat.mul_le_mul_left k (by omega)) hk_lits
    have hit := pkt_scale_iter (cnf := cnf) (avail := avail) hd hM1 l hl_len ht_le k hk_pos
      hk_lits hk_thresh
    have hpm := pkt_th_of_perm (k * lineqThresh l) hperm
      (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
      (by rw [hfl_d]; omega) (by dsimp only [rcpPKTWidth]; omega)
    have ht_sc_le : lineqThresh (l.scale k) ≤ k * lineqThresh l := by
      dsimp only [lineqThresh] at htl_pos ⊢
      rw [hsh]; dsimp only [CPLineq.scale]
      rw [hring_int]
      have hle_int : l.rhs + (lineqShift l : Int) ≤ ((l.rhs + (lineqShift l : Int)).toNat : Int) := by
        omega
      have hmul := Int.mul_le_mul_of_nonneg_left hle_int (Int.natCast_nonneg k)
      omega
    have hmo := pkt_th_mono (a := lineqThresh (l.scale k)) (b := k * lineqThresh l)
      (lineqLits (l.scale k)) ht_sc_le (cnf := cnf) (avail := avail) (d := d)
      (w := rcpPKTWidth M) (by rw [hmd2]; omega) (by dsimp only [rcpPKTWidth]; omega)
    have hc1 : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[lineqToPKT l], [.th (k * lineqThresh l) (lineqLits (l.scale k))]⟩ _ :=
      PKTDerives.cutGen
        (.th (k * lineqThresh l) (List.replicate k (lineqLits l)).flatten)
        hit hpm (fun x hx => hx) nofun nofun (fun x hx => hx)
        (by change 1 + PKTFormula.depth.maxDepth (List.replicate k (lineqLits l)).flatten ≤ d
            rw [hfl_d]; omega)
        (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
              lineqToPKT_depth_cf, hmd2]; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size, rcpPKTWidth]
            have := size_lineqToPKT_cf l; omega)
    refine (PKTDerives.cutGen
      (.th (k * lineqThresh l) (lineqLits (l.scale k)))
      hc1 hmo (fun x hx => hx) nofun nofun (fun x hx => hx)
      (by change 1 + PKTFormula.depth.maxDepth (lineqLits (l.scale k)) ≤ d; rw [hmd2]; omega)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
            lineqToPKT_depth_cf, hmd2]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size, rcpPKTWidth]
          have := size_lineqToPKT_cf l; have := size_lineqToPKT_cf (l.scale k); omega)).steps_le ?_
    have hk_le_M : k ≤ M := Nat.le_trans (Nat.le_mul_of_pos_right k (by omega)) hk_lits
    have hit_le := rcp_iter_mul_cost_aux k (M + 6) (by omega) (by omega)
    have hpm_le := rcp_perm_poly_le (List.replicate k (lineqLits l)).flatten.length
      (k * lineqThresh l) M (by rw [hlen_eq]; omega) (by omega)
    have hmo_le := rcp_mono_cost_aux (lineqLits (l.scale k)).length (k * lineqThresh l) (M + 6)
      (by omega) (by omega) (by omega)
    have hcb := rcp_add_combine5 (X := M + 6) (by omega) hit_le
      (Nat.le_trans hpm_le (Nat.mul_le_mul_right _ (by decide)))
      (Nat.le_trans hmo_le (Nat.mul_le_mul_right _ (by decide))) (Nat.zero_le _)
    dsimp only [rcpPKTStepCost]
    exact Nat.le_trans (by omega) hcb

private theorem pkt_div_iter {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (l' : CPLineq n) (hl'_len : (lineqLits l').length ≤ M) (ht'_pos : 1 ≤ lineqThresh l')
    (ht'_le : lineqThresh l' ≤ M) (d_div : Nat) (hd_pos : 1 ≤ d_div)
    (hd_lits : d_div * (lineqLits l').length ≤ M)
    (hd_thresh : d_div * (lineqThresh l' - 1) + 1 ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[.th (d_div * (lineqThresh l' - 1) + 1)
          (List.replicate d_div (lineqLits l')).flatten],
       [lineqToPKT l']⟩
      (d_div * (1000000 * (M + 6) ^ 4 + 8)) := by
  induction d_div with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          simp only [Nat.zero_add, Nat.one_mul, List.replicate_one, List.flatten_singleton]
          have htw : lineqThresh l' - 1 + 1 = lineqThresh l' := by omega
          rw [htw]
          have hax := PKTDerives.ax (lineqToPKT l') (cnf := cnf) (avail := avail)
            (d := d) (w := rcpPKTWidth M) (Γ := [lineqToPKT l']) (Δ := [lineqToPKT l'])
            List.mem_cons_self List.mem_cons_self
            (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, lineqToPKT_depth_cf]; omega)
            (by simp only [PKTSequent.size, PKTFormula.size.sumSize, Nat.add_zero]
                have := size_lineqToPKT_cf l'; dsimp only [rcpPKTWidth]; omega)
          have hp4 : 1 ≤ (M + 6) ^ 4 := Nat.one_le_pow _ _ (by omega)
          exact hax.steps_le (by omega)
      | succ k' =>
          let m := k' + 1
          have hm_lits : m * (lineqLits l').length ≤ M :=
            Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp [m]; omega)) hd_lits
          have hm_th : m * (lineqThresh l' - 1) + 1 ≤ M := by
            have h1 : m * (lineqThresh l' - 1) ≤ (k' + 1 + 1) * (lineqThresh l' - 1) :=
              Nat.mul_le_mul_right _ (by dsimp [m]; omega)
            omega
          have ih' := ih (by omega) hm_lits hm_th
          obtain ⟨hmd, hsz⟩ := lineqLits_depth_size l'
          obtain ⟨hlen_m, hfl_d, hfl_s⟩ := pkt_replicate_lits_bounds l' m M (by omega)
          have hlen_sum_le : (lineqLits l').length +
              (List.replicate m (lineqLits l')).flatten.length ≤ 2 * M := by
            rw [hlen_m]
            have hm1 : (lineqLits l').length + m * (lineqLits l').length =
                (m + 1) * (lineqLits l').length := by
              simp only [Nat.add_mul, Nat.one_mul]; exact Nat.add_comm _ _
            rw [hm1]; exact Nat.le_trans (show (m + 1) * (lineqLits l').length ≤ M from hd_lits) (by omega)
          let a := lineqThresh l' - 1
          let b := m * (lineqThresh l' - 1)
          have hb_le : b ≤ M := by
            dsimp only [b]
            have h1 : m * (lineqThresh l' - 1) ≤ (m + 1) * (lineqThresh l' - 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (m + 1) * (lineqThresh l' - 1) + 1 ≤ M := hd_thresh
            omega
          have hsub := rcp_th_subadd (cnf := cnf) (avail := avail) (d := d) (M := M)
            a b (lineqLits l') (List.replicate m (lineqLits l')).flatten
            (by rw [PKTFormula.maxDepth_append, hmd, hfl_d]; omega)
            (by rw [PKTFormula.sumSize_append]; dsimp only [rcpPKTWidth]; omega)
            hl'_len hlen_sum_le (by omega) hb_le
          have hab1 : a + b + 1 = (m + 1) * (lineqThresh l' - 1) + 1 := by
            dsimp only [a, b]
            have h1 : lineqThresh l' - 1 + m * (lineqThresh l' - 1) =
                (m + 1) * (lineqThresh l' - 1) := by
              simp only [Nat.add_mul, Nat.one_mul]; exact Nat.add_comm _ _
            omega
          have ha1 : a + 1 = lineqThresh l' := by omega
          have heq_l : lineqLits l' ++ (List.replicate m (lineqLits l')).flatten =
              (List.replicate (m + 1) (lineqLits l')).flatten := by
            simp only [List.replicate_succ, List.flatten_cons]
          rw [hab1, ha1, heq_l] at hsub
          let pivot := PKTFormula.th (m * (lineqThresh l' - 1) + 1)
            (List.replicate m (lineqLits l')).flatten
          obtain ⟨hlen_m1, hfl_d2, hfl_s2⟩ := pkt_replicate_lits_bounds l' (m + 1) M
            (by have h1 : (m + 1) * (lineqLits l').length ≤ M := hd_lits
                omega)
          have hsub_sw : PKTDerives cnf avail d (rcpPKTWidth M)
              ⟨[.th ((m + 1) * (lineqThresh l' - 1) + 1)
                  (List.replicate (m + 1) (lineqLits l')).flatten],
               [pivot, lineqToPKT l']⟩ _ :=
            PKTDerives.struct hsub (fun x hx => hx)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rcases List.mem_cons.mp hx' with rfl | h0
                  · exact List.mem_cons_self
                  · cases h0)
              (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, pivot]
                  simp only [PKTFormula.depth, lineqToPKT_depth_cf, hfl_d, hfl_d2]; omega)
              (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, pivot]
                  simp only [PKTFormula.size]
                  have := size_lineqToPKT_cf l'; dsimp only [rcpPKTWidth]; omega)
          have hcut := PKTDerives.cutGen pivot hsub_sw ih'
            (fun x hx => hx) (fun x hx => hx) nofun (fun x hx => hx)
            (by simp only [pivot, PKTFormula.depth, hfl_d]; omega)
            (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
                simp only [PKTFormula.depth, lineqToPKT_depth_cf, hfl_d2]; omega)
            (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, pivot]
                simp only [PKTFormula.size]
                have := size_lineqToPKT_cf l'; dsimp only [rcpPKTWidth]; omega)
          refine hcut.steps_le ?_
          have hp4 : 1 ≤ (M + 6) ^ 4 := Nat.one_le_pow _ _ (by omega)
          have hm_step : (k' + 1 + 1) * (1000000 * (M + 6) ^ 4 + 8) =
              (k' + 1) * (1000000 * (M + 6) ^ 4 + 8) + (1000000 * (M + 6) ^ 4 + 8) :=
            Nat.succ_mul (k' + 1) _
          omega

private theorem pkt_rcp_div {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (d_div : Nat) (l : CPLineq n) (hd_pos : 0 < d_div)
    (hdiv : cplineqDivisible d_div l = true)
    (hl_len : (lineqLits l).length ≤ M) (ht_le : lineqThresh l ≤ M)
    (hout_l : (lineqLits (CPLineq.div d_div l)).length ≤ M)
    (hout_t : lineqThresh (CPLineq.div d_div l) ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[lineqToPKT l], [lineqToPKT (CPLineq.div d_div l)]⟩ (rcpPKTStepCost M) := by
  let l' := CPLineq.div d_div l
  have hl'_len : (lineqLits l').length ≤ M := hout_l
  obtain ⟨hmd1, hsz1⟩ := lineqLits_depth_size l
  obtain ⟨hmd2, hsz2⟩ := lineqLits_depth_size l'
  if ht'z : lineqThresh l' = 0 then
    exact (pkt_thZeroR_lineq (M := M) hd [lineqToPKT l] [] l' ht'z
      (Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩) (Nat.zero_le _)
      (by simp only [PKTFormula.size.sumSize, Nat.add_zero]
          have := size_lineqToPKT_cf l; omega)).steps_le
      (Nat.le_trans (by decide : 2 ≤ 8) (rcp_step_cost_ge_8 M))
  else if hov : (lineqLits l).length < lineqThresh l then
    exact pkt_overflow_lineq_left hd l [lineqToPKT l'] hov hl_len ht_le
      (Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩)
      (by simp only [PKTFormula.size.sumSize, Nat.add_zero]
          have := size_lineqToPKT_cf l'; omega)
  else
    have ht'_pos : 1 ≤ lineqThresh l' := by omega
    have hdiv_all := (cplineqDivisible_iff d_div l).mp hdiv
    have hcoeff_eq : ∀ v : Fin n, (l'.scale d_div).coeffs v = l.coeffs v := fun v => by
      dsimp only [CPLineq.scale, l', CPLineq.div]
      exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hdiv_all v))
    have hlits_eq_sc : lineqLits l = lineqLits (l'.scale d_div) := by
      dsimp only [lineqLits]
      congr 1; funext v; rw [hcoeff_eq v]
    have hsh_eq_sc : lineqShift l = lineqShift (l'.scale d_div) := by
      dsimp only [lineqShift]
      suffices ∀ vs : List (Fin n), shiftSum l.coeffs vs = shiftSum (l'.scale d_div).coeffs vs from
        this (List.finRange n)
      intro vs
      induction vs with
      | nil => rfl
      | cons v vs ih => simp only [shiftSum, hcoeff_eq v, ih]
    obtain ⟨hperm_sc, hsh_sc⟩ := rcp_scale_lineq_perm_and_shift d_div l'
    have hperm : (lineqLits l).Perm (List.replicate d_div (lineqLits l')).flatten := by
      rw [hlits_eq_sc]; exact hperm_sc.symm
    have hsh : lineqShift l = d_div * lineqShift l' := by rw [hsh_eq_sc, hsh_sc]
    obtain ⟨hlen_rep, hfl_d_rep, hfl_s_rep⟩ := pkt_replicate_lits_bounds l' d_div M
      (by have : (List.replicate d_div (lineqLits l')).flatten.length ≤ M := by
            rw [← hperm.length_eq]; exact hl_len
          rw [rcp_replicate_flatten_len] at this; omega)
    have hlen_eq : (lineqLits l).length = d_div * (lineqLits l').length := by
      rw [hperm.length_eq, hlen_rep]
    have hceil : (d_div : Int) * (l'.rhs - 1) < l.rhs := by
      dsimp only [l', CPLineq.div, ceilDiv]
      have hd_pos_int : (0 : Int) < (d_div : Int) := by omega
      have h_eq := Int.mul_ediv_add_emod (-l.rhs) (d_div : Int)
      have hmod := Int.emod_lt_of_pos (-l.rhs) hd_pos_int
      have hm_sub : (d_div : Int) * (-((-l.rhs) / (d_div : Int)) - 1) =
          -((d_div : Int) * ((-l.rhs) / (d_div : Int))) - (d_div : Int) := by
        rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
      omega
    have hk_bound : d_div * (lineqThresh l' - 1) + 1 ≤ lineqThresh l := by
      dsimp only [lineqThresh] at ht'_pos ⊢
      rw [hsh]
      have hsub_nn : 0 ≤ l'.rhs - 1 + (lineqShift l' : Int) := by omega
      have hsub_eq : (l'.rhs + (lineqShift l' : Int)).toNat - 1 =
          (l'.rhs - 1 + (lineqShift l' : Int)).toNat := by omega
      rw [hsub_eq]
      have hnat : ((l'.rhs - 1 + (lineqShift l' : Int)).toNat : Int) =
          l'.rhs - 1 + (lineqShift l' : Int) := Int.toNat_of_nonneg hsub_nn
      have h_mul_lt : (d_div : Int) * ((l'.rhs - 1 + (lineqShift l' : Int)).toNat : Int) <
          l.rhs + ((d_div * lineqShift l' : Nat) : Int) := by
        rw [hnat, Int.mul_add, Int.natCast_mul]
        exact Int.add_lt_add_right hceil _
      have hcast : ((d_div * (l'.rhs - 1 + (lineqShift l' : Int)).toNat : Nat) : Int) <
          l.rhs + ((d_div * lineqShift l' : Nat) : Int) := by
        rw [Int.natCast_mul]; exact h_mul_lt
      omega
    have hl'_len_pos : 1 ≤ (lineqLits l').length := by
      by_contra h0
      have hlen0 : (lineqLits l').length = 0 := by omega
      have hlen_l0 : (lineqLits l).length = 0 := by rw [hlen_eq, hlen0, Nat.mul_zero]
      have htl0 : lineqThresh l = 0 := by omega
      have hk0 : d_div * (lineqThresh l' - 1) + 1 ≤ 0 := htl0 ▸ hk_bound
      omega
    have hd_le_M : d_div ≤ M :=
      Nat.le_trans (Nat.le_mul_of_pos_right d_div hl'_len_pos) (hlen_eq ▸ hl_len)
    have hd_lits : d_div * (lineqLits l').length ≤ M := hlen_eq ▸ hl_len
    have hd_thresh : d_div * (lineqThresh l' - 1) + 1 ≤ M := by omega
    have hmo := pkt_th_mono (a := d_div * (lineqThresh l' - 1) + 1) (b := lineqThresh l)
      (lineqLits l) hk_bound (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
      (by rw [hmd1]; omega) (by dsimp only [rcpPKTWidth]; omega)
    have hpm := pkt_th_of_perm (d_div * (lineqThresh l' - 1) + 1) hperm
      (cnf := cnf) (avail := avail) (d := d) (w := rcpPKTWidth M)
      (by rw [hmd1]; omega) (by dsimp only [rcpPKTWidth]; omega)
    have hit := pkt_div_iter (cnf := cnf) (avail := avail)
      hd hM1 l' hout_l ht'_pos hout_t d_div hd_pos hd_lits hd_thresh
    have hc1 : PKTDerives cnf avail d (rcpPKTWidth M)
        ⟨[lineqToPKT l], [.th (d_div * (lineqThresh l' - 1) + 1) (List.replicate d_div (lineqLits l')).flatten]⟩ _ :=
      PKTDerives.cutGen
        (.th (d_div * (lineqThresh l' - 1) + 1) (lineqLits l))
        hmo hpm (fun x hx => hx) nofun nofun (fun x hx => hx)
        (by change 1 + PKTFormula.depth.maxDepth (lineqLits l) ≤ d; rw [hmd1]; omega)
        (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
              lineqToPKT_depth_cf, hfl_d_rep]; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size, rcpPKTWidth]
            have := size_lineqToPKT_cf l; omega)
    refine (PKTDerives.cutGen
      (.th (d_div * (lineqThresh l' - 1) + 1) (List.replicate d_div (lineqLits l')).flatten)
      hc1 hit (fun x hx => hx) nofun nofun (fun x hx => hx)
      (by change 1 + PKTFormula.depth.maxDepth (List.replicate d_div (lineqLits l')).flatten ≤ d
          rw [hfl_d_rep]; omega)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, lineqToPKT_depth_cf]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size, rcpPKTWidth]
          have := size_lineqToPKT_cf l; have := size_lineqToPKT_cf l'; omega)).steps_le ?_
    have hmo_le := rcp_mono_cost_aux (lineqLits l).length (lineqThresh l) (M + 6)
      (by omega) (by omega) (by omega)
    have hpm_le := rcp_perm_poly_le (lineqLits l).length (d_div * (lineqThresh l' - 1) + 1) M
      (by omega) (by omega)
    have hit_le := rcp_iter_mul_cost_aux d_div (M + 6) (by omega) (by omega)
    have hcb := rcp_add_combine5 (X := M + 6) (by omega)
      (Nat.le_trans hmo_le (Nat.mul_le_mul_right _ (by decide)))
      (Nat.le_trans hpm_le (Nat.mul_le_mul_right _ (by decide))) hit_le (Nat.zero_le _)
    dsimp only [rcpPKTStepCost]
    exact Nat.le_trans (by omega) hcb

/-! ## Section 2: `Unary-R(CP) ≤_p TC⁰-Frege ≤_p Frege` -/

private theorem rcpStepsValid_cons_inv {n : Nat} {cnf : CNF n} {prev : List (CPClause n)}
    {s : RCPStep n} {rest : List (RCPStep n)}
    (h : rcpStepsValid cnf prev (s :: rest) = true) :
    s.isValid cnf prev = true ∧ rcpStepsValid cnf (prev ++ [s.clause]) rest = true := by
  dsimp only [rcpStepsValid] at h
  exact Bool.and_eq_true _ _ |>.mp h

private theorem rcpSteps_unarySize_cons_ge {n : Nat} (s : RCPStep n) (rest : List (RCPStep n)) :
    s.unarySize ≤ (s :: rest).foldl (fun acc st => acc + st.unarySize) 0 ∧
    rest.foldl (fun acc st => acc + st.unarySize) 0 ≤
      (s :: rest).foldl (fun acc st => acc + st.unarySize) 0 := by
  have hfold : ∀ (xs : List (RCPStep n)) (init : Nat),
      xs.foldl (fun acc st => acc + st.unarySize) init =
        init + xs.foldl (fun acc st => acc + st.unarySize) 0 := by
    intro xs init
    induction xs generalizing init with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + x.unarySize), ih x.unarySize, Nat.add_assoc]
  simp only [List.foldl_cons, Nat.zero_add, hfold rest s.unarySize]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

private theorem clause_sumSize_le_of_bound {n : Nat} {Γ : CPClause n} {U M : Nat}
    (hwt : (Γ.map cplineqUnaryWeight).sum + Γ.length ≤ 4 * U + 4) (hUM : 8 * U + 8 ≤ M) :
    PKTFormula.size.sumSize (Γ.map lineqToPKT) ≤ M :=
  Nat.le_trans (sumSize_map_lineqToPKT_le_cplineqWeight Γ) (by omega)

private theorem rcpStep_split_struct {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d U M : Nat} (hd : 1 ≤ d) (hUM : 8 * (U + cnfSize cnf + 4) ≤ M)
    {G target : CPClause n} {pivot : CPLineq n}
    (hav : cpClauseToPKTSequent G ∈ avail)
    (hsp : cpClauseSplitCheck G pivot target = true)
    (htw : (target.map cplineqUnaryWeight).sum + target.length ≤ 4 * U + 4)
    (hpw : (lineqLits pivot).length ≤ M) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      ⟨[], lineqToPKT pivot :: target.map lineqToPKT⟩ 1 := by
  have hsplit := (cpClauseSplitCheck_iff G pivot target).mp hsp
  refine PKTDerives.struct (PKTDerives.avail_mem hav) nofun (fun ψ hψ => ?_) ?_ ?_
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hψ
    rcases hsplit g hg with rfl | hgt
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g, hgt, rfl⟩)
  · simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, lineqToPKT_depth_cf]
    have := maxDepth_map_lineqToPKT target; omega
  · simp only [PKTSequent.size, PKTFormula.size.sumSize, Nat.zero_add]
    have hsz1 := size_lineqToPKT_cf pivot
    have hsz3 := clause_sumSize_le_of_bound htw (by omega : 8 * U + 8 ≤ M)
    dsimp only [rcpPKTWidth]; omega

private theorem rcpStep_cut1_empty {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d U M s1 s2 : Nat} (hd : 1 ≤ d) (hUM : 8 * (U + cnfSize cnf + 4) ≤ M)
    (pivot : CPLineq n) (target : CPClause n) (rhs2 : List (PKTFormula n))
    (h1 : PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], lineqToPKT pivot :: target.map lineqToPKT⟩ s1)
    (h2 : PKTDerives cnf avail d (rcpPKTWidth M) ⟨[lineqToPKT pivot], rhs2⟩ s2)
    (hrhs2 : ∀ x ∈ rhs2, x ∈ target.map lineqToPKT)
    (htw : (target.map cplineqUnaryWeight).sum + target.length ≤ 4 * U + 4)
    (hpw : (lineqLits pivot).length ≤ M) (hs : s1 + s2 + 3 ≤ rcpPKTStepCost M + 8) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], target.map lineqToPKT⟩ (rcpPKTStepCost M + 8) := by
  refine (PKTDerives.cutGen (lineqToPKT pivot) h1 h2 nofun (fun x hx => hx) nofun hrhs2
    (by rw [lineqToPKT_depth_cf]; exact hd)
    (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_trans (maxDepth_map_lineqToPKT target) hd⟩)
    (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, rcpPKTWidth]
        have := size_lineqToPKT_cf pivot
        have := clause_sumSize_le_of_bound htw (by omega : 8 * U + 8 ≤ M)
        omega)).steps_le hs

private theorem rcpStep_cut1_out {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d U M s1 s2 : Nat} (hd : 1 ≤ d) (hUM : 8 * (U + cnfSize cnf + 4) ≤ M)
    (pivot out : CPLineq n) (target : CPClause n)
    (h1 : PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], lineqToPKT pivot :: target.map lineqToPKT⟩ s1)
    (h2 : PKTDerives cnf avail d (rcpPKTWidth M) ⟨[lineqToPKT pivot], [lineqToPKT out]⟩ s2)
    (hcw : ((out :: target).map cplineqUnaryWeight).sum + (out :: target).length ≤ 4 * U + 4)
    (hpw : (lineqLits pivot).length ≤ M) (hs : s1 + s2 + 3 ≤ rcpPKTStepCost M + 8) :
    PKTDerives cnf avail d (rcpPKTWidth M)
      (cpClauseToPKTSequent (out :: target)) (rcpPKTStepCost M + 8) := by
  have hc := PKTDerives.cutGen (lineqToPKT pivot) h1 h2 nofun
    (fun x hx => List.mem_cons_of_mem _ hx) nofun
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    (by rw [lineqToPKT_depth_cf]; exact hd)
    (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_trans (maxDepth_map_lineqToPKT (out :: target)) hd⟩)
    (by change (⟨[], (out :: target).map lineqToPKT⟩ : PKTSequent n).size + (lineqToPKT pivot).size ≤
          rcpPKTWidth M
        simp only [PKTSequent.size, PKTFormula.size.sumSize, Nat.zero_add, rcpPKTWidth]
        have := size_lineqToPKT_cf pivot
        have := clause_sumSize_le_of_bound hcw (by omega : 8 * U + 8 ≤ M)
        omega)
  exact hc.steps_le hs

private theorem rcpStep_to_pkt {n : Nat} {cnf : CNF n}
    {avail : List (PKTSequent n)} {d U M : Nat}
    (hd : 1 ≤ d) (hUM : 8 * (U + cnfSize cnf + 4) ≤ M)
    {prev : List (CPClause n)} (s : RCPStep n)
    (hs_u : s.unarySize ≤ U)
    (hs_val : s.isValid cnf prev = true)
    (hprev_avail : ∀ Γ ∈ prev, cpClauseToPKTSequent Γ ∈ avail)
    (hprev_wt : ∀ Γ ∈ prev, (Γ.map cplineqUnaryWeight).sum + Γ.length ≤ 4 * U + 4) :
    PKTDerives cnf avail d (rcpPKTWidth M) (cpClauseToPKTSequent s.clause)
      (rcpPKTStepCost M + 8) := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨hs_cl_w, hs_aux_w⟩ := rcpStep_aux_cplineqWeights_le s
  have h_lits_M : ∀ l : CPLineq n, cplineqUnaryWeight l ≤ 4 * U + 4 →
      (lineqLits l).length ≤ M ∧ lineqThresh l ≤ M := fun l hl =>
    ⟨Nat.le_trans (lineqLits_length_le_cplineqUnaryWeight l) (by omega),
     Nat.le_trans (lineqThresh_le_two_mul_cplineqUnaryWeight l) (by omega)⟩
  have h_prev_elem : ∀ idx : Nat, ∀ G : CPClause n, prev[idx]? = some G →
      cpClauseToPKTSequent G ∈ avail ∧
      (G.map cplineqUnaryWeight).sum + G.length ≤ 4 * U + 4 := fun idx G hget => by
    have hmem : G ∈ prev := List.mem_of_getElem? hget
    exact ⟨hprev_avail G hmem, hprev_wt G hmem⟩
  cases s with
  | axClause c =>
      have hc : c ∈ cnf := by
        dsimp only [RCPStep.isValid] at hs_val
        exact (cnfMemBool_iff c cnf).mp hs_val
      have hcw : cplineqUnaryWeight (clauseToCPLineq c) ≤ 4 * U + 4 := by
        have := hs_cl_w (clauseToCPLineq c) (by simp [RCPStep.clause]); omega
      have hl := h_lits_M (clauseToCPLineq c) hcw
      have hcl_le : c.length ≤ M := Nat.le_trans (Nat.le_of_lt (length_lt_cnfSize hc)) (by omega)
      exact (pkt_rcp_clause hd hM1 c hc hcl_le hl.1).steps_le (by omega)
  | axNonneg v =>
      have hl := h_lits_M (spBoxNonneg v) (Nat.le_trans (hs_cl_w _ (by simp [RCPStep.clause])) (by omega))
      exact (pkt_rcp_nonneg hd hM1 v hl.1).steps_le (by omega)
  | axUpper v =>
      have hl := h_lits_M (spBoxUpper v) (Nat.le_trans (hs_cl_w _ (by simp [RCPStep.clause])) (by omega))
      exact (pkt_rcp_upper hd hM1 v hl.1).steps_le (by omega)
  | axSplit q =>
      have hq := h_lits_M q (by dsimp only at hs_aux_w; omega)
      have hqs := h_lits_M (negSlab q) (by dsimp only at hs_aux_w; omega)
      exact (pkt_rcp_split hd hM1 q hq.1 hqs.1 hq.2 hqs.2).steps_le (by omega)
  | weaken i target =>
      dsimp only [RCPStep.isValid] at hs_val
      cases hget : prev[i]? with
      | none => simp [hget] at hs_val
      | some G =>
          simp only [hget] at hs_val
          obtain ⟨hav, _⟩ := h_prev_elem i G hget
          have hsub_iff := (cpClauseSubset_iff _ _).mp hs_val
          have htw : (target.map cplineqUnaryWeight).sum + target.length ≤ 4 * U + 4 := by
            have := clause_sum_cplineqWeight_le_unarySize (.weaken i target)
            dsimp only [RCPStep.clause] at this; omega
          refine (PKTDerives.struct (PKTDerives.avail_mem hav) nofun (fun ψ hψ => ?_) ?_ ?_).steps_le (by omega)
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hψ
            exact List.mem_map.mpr ⟨g, hsub_iff g hg, rfl⟩
          · change (⟨[], target.map lineqToPKT⟩ : PKTSequent n).depth ≤ d
            simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
            exact Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_trans (maxDepth_map_lineqToPKT target) hd⟩
          · change (⟨[], target.map lineqToPKT⟩ : PKTSequent n).size ≤ rcpPKTWidth M
            simp only [PKTSequent.size, PKTFormula.size.sumSize, Nat.zero_add]
            have := clause_sumSize_le_of_bound htw (by omega : 8 * U + 8 ≤ M)
            dsimp only [rcpPKTWidth]; omega
  | elimContra i l target =>
      dsimp only [RCPStep.isValid] at hs_val
      cases hget : prev[i]? with
      | none => simp [hget] at hs_val
      | some G =>
          simp only [hget, Bool.and_eq_true] at hs_val
          obtain ⟨hcontra, hsp⟩ := hs_val
          obtain ⟨hav, _⟩ := h_prev_elem i G hget
          have hlw : cplineqUnaryWeight l ≤ 4 * U + 4 := by dsimp only at hs_aux_w; omega
          have htw : (target.map cplineqUnaryWeight).sum + target.length ≤ 4 * U + 4 := by
            have := clause_sum_cplineqWeight_le_unarySize (.elimContra i l target)
            dsimp only [RCPStep.clause] at this; omega
          have hl := h_lits_M l hlw
          exact rcpStep_cut1_empty hd hUM l target []
            (rcpStep_split_struct hd hUM hav hsp htw hl.1)
            (pkt_rcp_overflow hd hM1 l hl.1 hl.2 hcontra)
            nofun htw hl.1 (by omega)
  | scale k i l target =>
      dsimp only [RCPStep.isValid] at hs_val
      cases hget : prev[i]? with
      | none => simp [hget] at hs_val
      | some G =>
          simp only [hget] at hs_val
          obtain ⟨hav, _⟩ := h_prev_elem i G hget
          have hlw : cplineqUnaryWeight l ≤ 4 * U + 4 := by dsimp only at hs_aux_w; omega
          have hout_w : cplineqUnaryWeight (l.scale k) ≤ 4 * U + 4 :=
            Nat.le_trans (hs_cl_w _ (by simp [RCPStep.clause])) (by omega)
          have htw : (target.map cplineqUnaryWeight).sum + target.length ≤ 4 * U + 4 := by
            have := clause_sum_cplineqWeight_le_unarySize (.scale k i l target)
            simp only [RCPStep.clause, List.map_cons, List.sum_cons, List.length_cons] at this; omega
          have hcw_all : ((l.scale k :: target).map cplineqUnaryWeight).sum +
              (l.scale k :: target).length ≤ 4 * U + 4 := by
            have := clause_sum_cplineqWeight_le_unarySize (.scale k i l target)
            dsimp only [RCPStep.clause] at this; omega
          have hl := h_lits_M l hlw
          have hout := h_lits_M (l.scale k) hout_w
          exact rcpStep_cut1_out hd hUM l (l.scale k) target
            (rcpStep_split_struct hd hUM hav hs_val htw hl.1)
            (pkt_rcp_scale hd hM1 k l hl.1 hl.2 hout.1 hout.2)
            hcw_all hl.1 (by omega)
  | div d_div i l target =>
      dsimp only [RCPStep.isValid] at hs_val
      cases hget : prev[i]? with
      | none => simp [hget] at hs_val
      | some G =>
          simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hs_val
          obtain ⟨⟨hd_pos, hdiv⟩, hsp⟩ := hs_val
          obtain ⟨hav, _⟩ := h_prev_elem i G hget
          have hlw : cplineqUnaryWeight l ≤ 4 * U + 4 := by dsimp only at hs_aux_w; omega
          have hout_w : cplineqUnaryWeight (CPLineq.div d_div l) ≤ 4 * U + 4 :=
            Nat.le_trans (hs_cl_w _ (by simp [RCPStep.clause])) (by omega)
          have htw : (target.map cplineqUnaryWeight).sum + target.length ≤ 4 * U + 4 := by
            have := clause_sum_cplineqWeight_le_unarySize (.div d_div i l target)
            simp only [RCPStep.clause, List.map_cons, List.sum_cons, List.length_cons] at this; omega
          have hcw_all : ((CPLineq.div d_div l :: target).map cplineqUnaryWeight).sum +
              (CPLineq.div d_div l :: target).length ≤ 4 * U + 4 := by
            have := clause_sum_cplineqWeight_le_unarySize (.div d_div i l target)
            dsimp only [RCPStep.clause] at this; omega
          have hl := h_lits_M l hlw
          have hout := h_lits_M (CPLineq.div d_div l) hout_w
          exact rcpStep_cut1_out hd hUM l (CPLineq.div d_div l) target
            (rcpStep_split_struct hd hUM hav hsp htw hl.1)
            (pkt_rcp_div hd hM1 d_div l hd_pos hdiv hl.1 hl.2 hout.1 hout.2)
            hcw_all hl.1 (by omega)
  | add i₁ i₂ l₁ l₂ target =>
      dsimp only [RCPStep.isValid] at hs_val
      cases hget1 : prev[i₁]? with
      | none => simp [hget1] at hs_val
      | some G₁ =>
          cases hget2 : prev[i₂]? with
          | none => simp [hget1, hget2] at hs_val
          | some G₂ =>
              simp only [hget1, hget2, Bool.and_eq_true] at hs_val
              obtain ⟨hsp1, hsp2⟩ := hs_val
              obtain ⟨hav1, _⟩ := h_prev_elem i₁ G₁ hget1
              obtain ⟨hav2, _⟩ := h_prev_elem i₂ G₂ hget2
              have hl1w : cplineqUnaryWeight l₁ ≤ 4 * U + 4 := by dsimp only at hs_aux_w; omega
              have hl2w : cplineqUnaryWeight l₂ ≤ 4 * U + 4 := by dsimp only at hs_aux_w; omega
              have hout_w : cplineqUnaryWeight (l₁.add l₂) ≤ 4 * U + 4 :=
                Nat.le_trans (hs_cl_w _ (by simp [RCPStep.clause])) (by omega)
              have htw : (target.map cplineqUnaryWeight).sum + target.length ≤ 4 * U + 4 := by
                have := clause_sum_cplineqWeight_le_unarySize (.add i₁ i₂ l₁ l₂ target)
                simp only [RCPStep.clause, List.map_cons, List.sum_cons, List.length_cons] at this; omega
              have hcw_all : ((l₁.add l₂ :: target).map cplineqUnaryWeight).sum +
                  (l₁.add l₂ :: target).length ≤ 4 * U + 4 := by
                have := clause_sum_cplineqWeight_le_unarySize (.add i₁ i₂ l₁ l₂ target)
                dsimp only [RCPStep.clause] at this; omega
              have hl1 := h_lits_M l₁ hl1w
              have hl2 := h_lits_M l₂ hl2w
              have hout := h_lits_M (l₁.add l₂) hout_w
              have h1 := rcpStep_split_struct hd hUM hav1 hsp1 htw hl1.1
              have h3 := rcpStep_split_struct hd hUM hav2
                ((cpClauseSplitCheck_iff _ _ _).mpr fun g hg => by
                  rcases (cpClauseSplitCheck_iff _ _ _).mp hsp2 g hg with rfl | hgt
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem _ hgt))
                hcw_all hl2.1
              have h2 := pkt_rcp_add (cnf := cnf) (avail := avail) hd hM1 l₁ l₂
                hl1.1 hl1.2 hl2.1 hl2.2 hout.1 hout.2
              have hc12 := PKTDerives.cutGen (lineqToPKT l₁) h1 h2 nofun
                (fun x hx => List.mem_cons_of_mem _ hx) (fun x hx => hx)
                (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                (by rw [lineqToPKT_depth_cf]; exact hd)
                (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩,
                  Nat.le_trans (maxDepth_map_lineqToPKT (l₁.add l₂ :: target)) hd⟩)
                (by change (⟨[lineqToPKT l₂], (l₁.add l₂ :: target).map lineqToPKT⟩ : PKTSequent n).size +
                      (lineqToPKT l₁).size ≤ rcpPKTWidth M
                    dsimp only [PKTSequent.size, PKTFormula.size.sumSize, rcpPKTWidth]
                    have := size_lineqToPKT_cf l₁; have := size_lineqToPKT_cf l₂
                    have := clause_sumSize_le_of_bound hcw_all (by omega : 8 * U + 8 ≤ M)
                    omega)
              refine (PKTDerives.cutGen (lineqToPKT l₂) h3 hc12 nofun
                (fun x hx => hx) nofun (fun x hx => hx)
                (by rw [lineqToPKT_depth_cf]; exact hd)
                (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_trans (maxDepth_map_lineqToPKT (l₁.add l₂ :: target)) hd⟩)
                (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, rcpPKTWidth]
                    have := size_lineqToPKT_cf l₂
                    have := clause_sumSize_le_of_bound hcw_all (by omega : 8 * U + 8 ≤ M)
                    omega)).steps_le (by omega)
  | cut i₁ i₂ q target =>
      dsimp only [RCPStep.isValid] at hs_val
      cases hget1 : prev[i₁]? with
      | none => simp [hget1] at hs_val
      | some G₁ =>
          cases hget2 : prev[i₂]? with
          | none => simp [hget1, hget2] at hs_val
          | some G₂ =>
              simp only [hget1, hget2, Bool.and_eq_true] at hs_val
              obtain ⟨hsp1, hsp2⟩ := hs_val
              obtain ⟨hav1, _⟩ := h_prev_elem i₁ G₁ hget1
              obtain ⟨hav2, _⟩ := h_prev_elem i₂ G₂ hget2
              have hqw : cplineqUnaryWeight q ≤ 4 * U + 4 := by dsimp only at hs_aux_w; omega
              have hqsw : cplineqUnaryWeight (negSlab q) ≤ 4 * U + 4 := by
                dsimp only at hs_aux_w; omega
              have htw : (target.map cplineqUnaryWeight).sum + target.length ≤ 4 * U + 4 := by
                have := clause_sum_cplineqWeight_le_unarySize (.cut i₁ i₂ q target)
                dsimp only [RCPStep.clause] at this; omega
              have hq := h_lits_M q hqw
              have hqs := h_lits_M (negSlab q) hqsw
              have h1 := rcpStep_split_struct hd hUM hav1 hsp1 htw hq.1
              have h3 := rcpStep_split_struct hd hUM hav2 hsp2 htw hqs.1
              have h2 := pkt_rcp_contra_split (cnf := cnf) (avail := avail) hd hM1
                q hq.1 hqs.1 hq.2 hqs.2
              have hc12 : PKTDerives cnf avail d (rcpPKTWidth M)
                  ⟨[lineqToPKT (negSlab q)], target.map lineqToPKT⟩ _ :=
                PKTDerives.cutGen (lineqToPKT q) h1 h2 nofun
                  (fun x hx => hx) (fun x hx => hx) nofun
                  (by rw [lineqToPKT_depth_cf]; exact hd)
                  (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by rw [lineqToPKT_depth_cf]; exact hd, Nat.zero_le _⟩,
                    Nat.le_trans (maxDepth_map_lineqToPKT target) hd⟩)
                  (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, rcpPKTWidth]
                      have := size_lineqToPKT_cf q; have := size_lineqToPKT_cf (negSlab q)
                      have := clause_sumSize_le_of_bound htw (by omega : 8 * U + 8 ≤ M)
                      omega)
              exact rcpStep_cut1_empty hd hUM (negSlab q) target (target.map lineqToPKT)
                h3 hc12 (fun x hx => hx) htw hqs.1 (by omega)

private theorem rcpSteps_to_pkt {n : Nat} {cnf : CNF n} {d U M : Nat}
    (hd : 1 ≤ d) (hUM : 8 * (U + cnfSize cnf + 4) ≤ M)
    (rest : List (RCPStep n)) (prev : List (CPClause n)) (avail : List (PKTSequent n))
    (hval : rcpStepsValid cnf prev rest = true)
    (hsum : rest.foldl (fun acc st => acc + st.unarySize) 0 ≤ U)
    (hpa : ∀ Γ ∈ prev, cpClauseToPKTSequent Γ ∈ avail)
    (hwt : ∀ Γ ∈ prev, (Γ.map cplineqUnaryWeight).sum + Γ.length ≤ 4 * U + 4)
    (hlast : (prev ++ rest.map RCPStep.clause).getLast? = some [] ∨
      (rest = [] ∧ ([] : CPClause n) ∈ prev)) :
    PKTDerives cnf avail d (rcpPKTWidth M) ⟨[], []⟩
      (rest.length * (rcpPKTStepCost M + 8)) := by
  induction rest generalizing prev avail with
  | nil =>
      have hnil_mem : ([] : CPClause n) ∈ prev := by
        rcases hlast with h | ⟨_, hm⟩
        · simp only [List.map_nil, List.append_nil] at h
          have hne : prev ≠ [] := by intro h0; simp [h0] at h
          rw [List.getLast?_eq_some_getLast hne] at h
          injection h with h_eq
          rw [← h_eq]
          exact List.getLast_mem hne
        · exact hm
      exact (PKTDerives.avail_mem (hpa [] hnil_mem)).steps_le (by omega)
  | cons s rest ih =>
      obtain ⟨hs_val, hrest_val⟩ := rcpStepsValid_cons_inv hval
      obtain ⟨hs_u, hrest_u⟩ := rcpSteps_unarySize_cons_ge s rest
      have hs_pkt := rcpStep_to_pkt hd hUM s (by omega) hs_val hpa hwt
      have ih' := ih (prev ++ [s.clause]) (cpClauseToPKTSequent s.clause :: avail)
        hrest_val (by omega)
        (fun Γ hΓ => by
          rcases List.mem_append.mp hΓ with h1 | h2
          · exact List.mem_cons_of_mem _ (hpa Γ h1)
          · rw [List.mem_singleton.mp h2]; exact List.mem_cons_self)
        (fun Γ hΓ => by
          rcases List.mem_append.mp hΓ with h1 | h2
          · exact hwt Γ h1
          · rw [List.mem_singleton.mp h2]
            have := clause_sum_cplineqWeight_le_unarySize s; omega)
        (by left
            rcases hlast with h | ⟨habs, _⟩
            · rw [List.map_cons] at h
              simpa only [List.append_assoc, List.singleton_append] using h
            · cases habs)
      have hchain := PKTDerivesL.chain (PKTDerivesL.cons hs_pkt PKTDerivesL.nil) ih'
      refine hchain.steps_le ?_
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_zero]
      omega

private theorem unaryRCP_bound_arith (len w M Z : Nat)
    (hZ : 2 ≤ Z) (hlen : len ≤ Z) (hw : w + 1 ≤ 8192 * Z) (hM : M + 6 ≤ 32 * Z) :
    (len * (8000000 * (M + 6) ^ 5 + 8) + 1) * w + 1 ≤ 2 ^ 61 * Z ^ 7 := by
  have hZ1 : 1 ≤ Z := by omega
  have hpow5 : (M + 6) ^ 5 ≤ 32 ^ 5 * Z ^ 5 := by
    have := Nat.pow_le_pow_left hM 5
    rwa [Nat.mul_pow] at this
  have hpow1 : 1 ≤ Z ^ 5 := Nat.one_le_pow _ _ hZ1
  have hstep_cost : 8000000 * (M + 6) ^ 5 + 8 ≤ 8000008 * 32 ^ 5 * Z ^ 5 := by
    have h1 : 8000000 * (M + 6) ^ 5 ≤ 8000000 * 32 ^ 5 * Z ^ 5 := by
      have := Nat.mul_le_mul_left 8000000 hpow5; omega
    have h8 : 8 ≤ 8 * 32 ^ 5 * Z ^ 5 := by
      have h32 : 1 ≤ 32 ^ 5 := by decide
      have : 1 ≤ 32 ^ 5 * Z ^ 5 := Nat.mul_le_mul h32 hpow1
      omega
    omega
  have hp_steps : len * (8000000 * (M + 6) ^ 5 + 8) + 1 ≤
      (8000008 * 32 ^ 5 + 1) * Z ^ 6 := by
    have hm1 := Nat.mul_le_mul hlen hstep_cost
    have heq6 : Z * (8000008 * 32 ^ 5 * Z ^ 5) = 8000008 * 32 ^ 5 * Z ^ 6 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ']
    have hpow6 : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ hZ1
    rw [heq6] at hm1
    omega
  have hmul := Nat.mul_le_mul hp_steps hw
  have heq7 : ((8000008 * 32 ^ 5 + 1) * Z ^ 6) * (8192 * Z) =
      ((8000008 * 32 ^ 5 + 1) * 8192) * Z ^ 7 := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (Z ^ 6) 8192, ← Nat.pow_succ, ← Nat.mul_assoc]
  have hconst : (8000008 * 32 ^ 5 + 1) * 8192 ≤ 2 ^ 61 := by decide
  have hZ7 : (len * (8000000 * (M + 6) ^ 5 + 8) + 1) * w + 1 ≤
      (len * (8000000 * (M + 6) ^ 5 + 8) + 1) * (w + 1) := by
    have hmul_w : (len * (8000000 * (M + 6) ^ 5 + 8) + 1) * (w + 1) =
        (len * (8000000 * (M + 6) ^ 5 + 8) + 1) * w +
          (len * (8000000 * (M + 6) ^ 5 + 8) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hpos : 1 ≤ len * (8000000 * (M + 6) ^ 5 + 8) + 1 := Nat.le_add_left 1 _
    omega
  calc (len * (8000000 * (M + 6) ^ 5 + 8) + 1) * w + 1
      ≤ (len * (8000000 * (M + 6) ^ 5 + 8) + 1) * (w + 1) := hZ7
    _ ≤ ((8000008 * 32 ^ 5 + 1) * Z ^ 6) * (8192 * Z) := hmul
    _ = ((8000008 * 32 ^ 5 + 1) * 8192) * Z ^ 7 := heq7
    _ ≤ 2 ^ 61 * Z ^ 7 := Nat.mul_le_mul_right (Z ^ 7) hconst

/-- **Constructive `Unary-R(CP) → TC⁰-Frege` Compilation (`unaryRCP_to_tc0_frege`):**
Every `Unary-R(CP)` refutation `π : RCPProof cnf` compiles constructively into a `PKTRefutation cnf d`
at alternation depth `d ≥ 1` (`depth = 1` multi-succedent sequents `⟨[], Γ.map lineqToPKT⟩`), with
explicit polynomial `symbolSize` bound in `π.unarySize + cnfSize cnf + 2`. -/
theorem unaryRCP_to_tc0_frege {n : Nat} {cnf : CNF n} {d : Nat} (hd : 1 ≤ d)
    (π : RCPProof cnf) :
    ∃ ref : PKTRefutation cnf d,
      ref.symbolSize ≤ 2 ^ 61 * (π.unarySize + cnfSize cnf + 2) ^ 7 := by
  let U := π.unarySize
  let M := 8 * (U + cnfSize cnf + 4)
  have hsteps : PKTDerives cnf [] d (rcpPKTWidth M) ⟨[], []⟩
      (π.steps.length * (rcpPKTStepCost M + 8)) := by
    refine rcpSteps_to_pkt hd (le_refl M) π.steps [] [] π.valid (le_refl U) nofun nofun ?_
    left
    simp only [List.nil_append]
    have hne : π.steps ≠ [] := π.nonempty
    have hmap_ne : (π.steps.map RCPStep.clause) ≠ [] := by
      intro h; apply hne; exact List.eq_nil_of_map_eq_nil h
    rw [List.getLast?_eq_some_getLast hmap_ne]
    congr 1
    rw [List.getLast_map hmap_ne]
    exact π.last_nil
  obtain ⟨ref, _, hsz⟩ := hsteps.toRefutation (by dsimp only [rcpPKTWidth]; omega)
  refine ⟨ref, Nat.le_trans hsz ?_⟩
  let Z := π.unarySize + cnfSize cnf + 2
  have hlen := π.length_le_unarySize
  exact unaryRCP_bound_arith π.steps.length (rcpPKTWidth M) M Z
    (by dsimp only [Z]; omega) (by dsimp only [Z]; omega)
    (by dsimp only [rcpPKTWidth, M, U, Z]; omega) (by dsimp only [M, U, Z]; omega)

/-- **`Unary-R(CP) ≤_p TC⁰-Frege` (`tc0Frege_p_simulates_unaryRCP`):**
For every threshold depth `d ≥ 1`, `tc0PKFregeSystem d` polynomially simulates `unaryRCPSystem`. -/
theorem tc0Frege_p_simulates_unaryRCP {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) unaryRCPSystem := by
  refine ⟨2 ^ 61, 7, fun {n} {cnf} π => ?_⟩
  obtain ⟨ref, hsz⟩ := unaryRCP_to_tc0_frege hd π
  refine ⟨ref, Nat.le_trans hsz ?_⟩
  dsimp only [unaryRCPSystem]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 7)

/-- **`Unary-R(CP) ≤_p Frege` (`frege_p_simulates_unaryRCP`):**
Ordinary Frege (`pkFregeSystem`) polynomially simulates `unaryRCPSystem`. -/
theorem frege_p_simulates_unaryRCP :
    PSimulates pkFregeSystem unaryRCPSystem :=
  PSimulates.trans (frege_p_simulates_tc0_frege 1) (tc0Frege_p_simulates_unaryRCP (le_refl 1))

/-- **`Unary-R_k(CP) ≤_p TC⁰-Frege` (`tc0Frege_p_simulates_unaryBoundedWidthRCP`):**
For all `k` and `d ≥ 1`, `tc0PKFregeSystem d` polynomially simulates `unaryBoundedWidthRCPSystem k`. -/
theorem tc0Frege_p_simulates_unaryBoundedWidthRCP (k : Nat) {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) (unaryBoundedWidthRCPSystem k) :=
  PSimulates.trans (tc0Frege_p_simulates_unaryRCP hd) (unaryRCP_p_simulates_unaryBoundedWidthRCP k)

/-- **`Unary-R_1(CP) ≤_p TC⁰-Frege` (`tc0Frege_p_simulates_unaryR1CP`):**
Depth-`1` threshold Frege polynomially simulates unary width-`1` `R(CP)`. -/
theorem tc0Frege_p_simulates_unaryR1CP {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) (unaryBoundedWidthRCPSystem 1) :=
  tc0Frege_p_simulates_unaryBoundedWidthRCP 1 hd

/-- **`Unary-Tree-R(CP) ≤_p TC⁰-Frege` (`tc0Frege_p_simulates_unaryTreeRCP`):**
For every `d ≥ 1`, `tc0PKFregeSystem d` polynomially simulates `unaryTreeRCPSystem`. -/
theorem tc0Frege_p_simulates_unaryTreeRCP {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) unaryTreeRCPSystem :=
  PSimulates.trans (tc0Frege_p_simulates_unaryRCP hd) unaryRCP_p_simulates_unaryTreeRCP

/-- **`Unary-R_k(CP) ≤_p Frege` (`frege_p_simulates_unaryBoundedWidthRCP`):**
Ordinary Frege polynomially simulates `unaryBoundedWidthRCPSystem k` for every `k`. -/
theorem frege_p_simulates_unaryBoundedWidthRCP (k : Nat) :
    PSimulates pkFregeSystem (unaryBoundedWidthRCPSystem k) :=
  PSimulates.trans frege_p_simulates_unaryRCP (unaryRCP_p_simulates_unaryBoundedWidthRCP k)

/-- **`Unary-Tree-R(CP) ≤_p Frege` (`frege_p_simulates_unaryTreeRCP`):**
Ordinary Frege polynomially simulates `unaryTreeRCPSystem`. -/
theorem frege_p_simulates_unaryTreeRCP :
    PSimulates pkFregeSystem unaryTreeRCPSystem :=
  PSimulates.trans frege_p_simulates_unaryRCP unaryRCP_p_simulates_unaryTreeRCP

/-! ## Section 3: Unified `R(CP)` Simulation Lattice & Strict Separations -/

/-- Mutual polynomial simulation equivalence `S ≡_p T`. -/
def PEquiv (S T : CNFProofSystem) : Prop :=
  PSimulates S T ∧ PSimulates T S

/-- Strict polynomial dominance `T ⊊_p S`: `S` polynomially simulates `T`, while `T` cannot
polynomially simulate `S`. -/
def StrictPDominates (S T : CNFProofSystem) : Prop :=
  PSimulates S T ∧ ¬ PSimulates T S

/-- `Tree-R(CP)` polynomially simulates Cutting Planes (`cuttingPlanesSystem`). -/
theorem treeRCP_p_simulates_cp : PSimulates treeRCPSystem cuttingPlanesSystem :=
  PSimulates.trans treeRCP_p_equiv_sp.2 sp_p_simulates_dagCP

/-- `Tree-R(CP)` polynomially simulates width-`1` disjunctive Cutting Planes (`R_1(CP)` lines). -/
theorem treeRCP_p_simulates_r1cp_lines :
    PSimulates treeRCPSystem (lineBoundedWidthRCPSystem 1) :=
  PSimulates.trans treeRCP_p_simulates_cp cp_p_simulates_r1cp_lines

/-- Complete lattice packaging all `R(CP)` polynomial simulations, equivalences, and strict
hierarchy separations across resolution, `Res(k)`, Cutting Planes, Stabbing Planes,
`R_k(CP)`, `Tree-R(CP)`, `R(CP)`, `TC⁰-Frege`, and Frege. -/
structure DisjunctiveCuttingPlanesLatticePackage : Prop where
  -- `DAGRes ≡_p Res(1)`.
  dagRes_equiv_res1 : PEquiv (resKSystem 1) dagResSystem
  -- `Res(k) ⊊_p Res(k + 1)` for `1 ≤ k` (`k`-DNF resolution hierarchy).
  resK_strict_hierarchy : ∀ k : Nat, 1 ≤ k →
    StrictPDominates (resKSystem (k + 1)) (resKSystem k)
  -- `CP =_p R_1(CP)` across line count, bit size, and unary weight metrics.
  cp_equiv_r1cp_all_metrics :
    PEquiv (lineBoundedWidthRCPSystem 1) cuttingPlanesSystem ∧
    PEquiv (boundedWidthRCPSystem 1) bitCuttingPlanesSystem ∧
    PEquiv (unaryBoundedWidthRCPSystem 1) unaryCPWeightSystem
  -- `DAGRes ⊊_p R_1(CP)` and `Res(1) ⊊_p R_1(CP)`.
  dagRes_strict_below_r1cp :
    StrictPDominates (boundedWidthRCPSystem 1) dagResSystem ∧
    StrictPDominates (unaryBoundedWidthRCPSystem 1) dagResSystem ∧
    StrictPDominates (lineBoundedWidthRCPSystem 1) dagResSystem ∧
    StrictPDominates (boundedWidthRCPSystem 1) (resKSystem 1)
  -- `CP =_p R_1(CP) ≤_p Tree-R(CP) ≡_p SP ≤_p R(CP)` (with `DAGRes ⊊_p Tree-R(CP)`).
  treeRCP_sp_bridge :
    PEquiv spSystem treeRCPSystem ∧
    PSimulates treeRCPSystem cuttingPlanesSystem ∧
    PSimulates treeRCPSystem (lineBoundedWidthRCPSystem 1) ∧
    PSimulates rcpLineSystem treeRCPSystem ∧
    PSimulates rcpSystem bitTreeRCPSystem ∧
    PSimulates unaryRCPSystem unaryTreeRCPSystem ∧
    StrictPDominates treeRCPSystem dagResSystem
  -- Width monotonicity and embedding `R_k(CP) ≤_p R(CP)` across all three metrics.
  boundedWidth_hierarchy :
    (∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ →
      PSimulates (boundedWidthRCPSystem k₂) (boundedWidthRCPSystem k₁) ∧
      PSimulates (unaryBoundedWidthRCPSystem k₂) (unaryBoundedWidthRCPSystem k₁) ∧
      PSimulates (lineBoundedWidthRCPSystem k₂) (lineBoundedWidthRCPSystem k₁)) ∧
    (∀ k : Nat,
      PSimulates rcpSystem (boundedWidthRCPSystem k) ∧
      PSimulates unaryRCPSystem (unaryBoundedWidthRCPSystem k) ∧
      PSimulates rcpLineSystem (lineBoundedWidthRCPSystem k))
  -- Strict separations `Res(k) ⊊_p R(CP)` and `Res(k)` non-simulation of `R_1(CP)` and
  -- `Tree-R(CP)`.
  resK_strict_below_rcp :
    ∀ k : Nat,
      StrictPDominates rcpSystem (resKSystem k) ∧
      StrictPDominates unaryRCPSystem (resKSystem k) ∧
      StrictPDominates rcpLineSystem (resKSystem k) ∧
      ¬ PSimulates (resKSystem k) (lineBoundedWidthRCPSystem 1) ∧
      ¬ PSimulates (resKSystem k) treeRCPSystem
  -- `Unary-R(CP) ≤_p TC⁰-Frege ≤_p Frege`, plus strict `DAGRes ⊊_p TC⁰-Frege` and
  -- `DAGRes ⊊_p Frege`.
  unaryRCP_to_frege_chain :
    (∀ d : Nat, 1 ≤ d → PSimulates (tc0PKFregeSystem d) unaryRCPSystem) ∧
    (∀ d : Nat, PSimulates pkFregeSystem (tc0PKFregeSystem d)) ∧
    PSimulates pkFregeSystem unaryRCPSystem ∧
    (∀ d : Nat, 26 ≤ d → StrictPDominates (tc0PKFregeSystem d) dagResSystem) ∧
    StrictPDominates pkFregeSystem dagResSystem

/-- Constructive instantiation of `DisjunctiveCuttingPlanesLatticePackage`. -/
theorem disjunctive_cutting_planes_lattice_package : DisjunctiveCuttingPlanesLatticePackage where
  dagRes_equiv_res1 := res1_p_equiv_dagRes
  resK_strict_hierarchy := fun k hk => resK_strictly_p_dominated_by_succ k hk
  cp_equiv_r1cp_all_metrics :=
    ⟨cp_equiv_r1cp_lines, bitCP_equiv_r1cp, unaryCPWeight_equiv_unaryR1CP⟩
  dagRes_strict_below_r1cp :=
    ⟨dagRes_strictly_p_dominated_by_r1cp, dagRes_strictly_p_dominated_by_unaryR1CP,
     dagRes_strictly_p_dominated_by_r1cp_lines, res1_strictly_p_dominated_by_r1cp⟩
  treeRCP_sp_bridge :=
    ⟨treeRCP_p_equiv_sp, treeRCP_p_simulates_cp, treeRCP_p_simulates_r1cp_lines,
     rcpLine_p_simulates_treeRCP, rcp_p_simulates_bitTreeRCP,
     unaryRCP_p_simulates_unaryTreeRCP, dagRes_strictly_p_dominated_by_treeRCP⟩
  boundedWidth_hierarchy :=
    ⟨fun hle => ⟨boundedWidthRCP_mono hle, unaryBoundedWidthRCP_mono hle,
        lineBoundedWidthRCP_mono hle⟩,
     fun k => ⟨rcp_p_simulates_boundedWidthRCP k, unaryRCP_p_simulates_unaryBoundedWidthRCP k,
        rcpLine_p_simulates_lineBoundedWidthRCP k⟩⟩
  resK_strict_below_rcp := fun k =>
    ⟨resK_strictly_p_dominated_by_rcp k, resK_strictly_p_dominated_by_unaryRCP k,
     resK_strictly_p_dominated_by_rcpLine k, resK_cannot_p_simulate_r1cp_lines k,
     resK_cannot_p_simulate_treeRCP k⟩
  unaryRCP_to_frege_chain :=
    ⟨fun _ hd => tc0Frege_p_simulates_unaryRCP hd,
     frege_p_simulates_tc0_frege,
     frege_p_simulates_unaryRCP,
     fun _ hd => tc0_frege_strictly_stronger_than_dagRes hd,
     frege_strictly_stronger_than_dagRes⟩

/-! ## Section 4: Feasible Interpolation Frontier & Master `R(CP)` Atlas -/

/-- Monotone real feasible interpolation extraction and unconditional exponential lower-bound
frontier for bounded-width `R_k(CP)` and split-separated `Tree-R(CP)`, contrasted with the
polynomial Pigeonhole upper bounds (`CP`, `R(CP)`, `TC⁰-Frege`). -/
structure FeasibleInterpolationBoundaryPackage : Prop where
  -- Krajíček–Pudlák monotone real circuit feasible interpolation for `R_k(CP)` (weight `W`).
  rcpBoundedWidth_monotone_real_interp :
    ∀ {nA nB nZ k W : Nat} (S : SplitCNF nA nB nZ),
      (S.zPosOnlyInA ∨ PNP.CuttingPlanesRealInterpolationCore.SplitCNF.zNegOnlyInB S) →
      (π : BoundedWidthRCPProof k S.toCNF) →
      rcpProofHasWeightBound W π.toRCPProof →
      ∃ I : MonotoneRealCircuit nZ,
        I.WellFormed ∧ AllBinaryMRC I ∧
        I.size ≤ (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
          2 * (2 * W + 1) ^ (k + 1)) * π.steps.length ∧
        SeparatesMRC I
          (fun z => ∃ x : Assignment nA, S.evalA x z = true)
          (fun z => ∃ y : Assignment nB, S.evalB y z = true)
  -- Unary `R_k(CP)` monotone real circuit feasible interpolation (`size ≤ poly(unarySize)` for
  -- fixed width `k`).
  unaryRCPBoundedWidth_monotone_real_interp :
    ∀ {nA nB nZ k : Nat} (S : SplitCNF nA nB nZ),
      (S.zPosOnlyInA ∨ PNP.CuttingPlanesRealInterpolationCore.SplitCNF.zNegOnlyInB S) →
      (π : BoundedWidthRCPProof k S.toCNF) →
      ∃ I : MonotoneRealCircuit nZ,
        I.WellFormed ∧ AllBinaryMRC I ∧
        I.size ≤ (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB) ^ 2 +
          2 * (2 * π.toRCPProof.unarySize + 1) ^ (k + 1)) * π.toRCPProof.unarySize ∧
        SeparatesMRC I
          (fun z => ∃ x : Assignment nA, S.evalA x z = true)
          (fun z => ∃ y : Assignment nB, S.evalB y z = true)
  -- Split-separated `Tree-R(CP)` real communication & monotone circuit extraction.
  treeRCP_real_protocol_and_circuit :
    (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
      (π : TreeRCPProof S.toCNF),
      ∃ P : RealCommProtocol nA nB Bool,
        P.depth ≤ spDepth (treeRCPProofToSP π) + 1 ∧
        P.size ≤ 24 * π.size ∧
        ∀ (x : Assignment nA) (y : Assignment nB),
          (P.eval x y = false → S.evalA x z = false) ∧
          (P.eval x y = true → S.evalB y z = false)) ∧
    (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
      S.zPosOnlyInA → splitCNF_zNegOnlyInB S →
      ∀ (π : TreeRCPProof S.toCNF),
        IsSplitSeparatedTreeRCP nA nB nZ π.tree →
        ∃ C : MonotoneRealCircuit nZ,
          C.WellFormed ∧ AllBinaryMRC C ∧
          C.size ≤ 8 * (4 + maxZLiterals S.clausesA) * π.size ∧
          SeparatesMRC C
            (fun z => ∃ x : Assignment nA, S.evalA x z = true)
            (fun z => ∃ y : Assignment nB, S.evalB y z = true))
  -- Exponential `2 ^ Ω((n / k) ^ (1 / 8))` and sublinear-width Clique–Coloring lower bounds for
  -- `Unary-R_k(CP)`, plus exponential `2 ^ Ω(n ^ (1 / 8))` lower bound for split-separated
  -- `Tree-R(CP)`.
  clique_coloring_exponential_lbs :
    (∀ {t n k : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ π : BoundedWidthRCPProof k (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ ((t - 2) / (k + 2) - 1) ≤ π.toRCPProof.unarySize) ∧
    (∀ {s k n : Nat}, 1 ≤ s → 2048 * ((k + 2) * (s + 1) + 2) ^ 8 ≤ n →
      ∀ π : BoundedWidthRCPProof k
        (cliqueColoringSplitCNF n (((k + 2) * (s + 1) + 2) ^ 2 + 1)).toCNF,
        2 ^ s ≤ π.toRCPProof.unarySize) ∧
    (∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∀ π : TreeRCPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        IsSplitSeparatedTreeRCP ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π.tree →
        2 ^ t ≤ 40 * π.size)
  -- Polynomial Pigeonhole upper bounds in small-weight `CP` and `R(CP)` vs. exponential `Res(k)`
  -- PHP lower bound.
  php_contrast :
    (∀ n : Nat, ∃ π : CPProof (phpCNF n),
      π.size ≤ 3 * (n + 1) ^ 3 ∧
      cpProofUnaryWeightSize π ≤ 54 * (n + 1) ^ 6 ∧
      cpProofBitSize π ≤ 70 * (n + 1) ^ 6) ∧
    (∀ n : Nat, ∃ π : RCPProof (phpCNF n),
      π.numLines ≤ 3 * (n + 1) ^ 3 + 1 ∧
      π.unarySize ≤ 108 * (n + 1) ^ 6 + 1 ∧
      π.bitSize ≤ 140 * (n + 1) ^ 6 + 1) ∧
    (∀ (k n : Nat), (2 ^ 17) ^ 125 ≤ n →
      ∀ π : ResKProof k (phpCNF n), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize)

/-- Constructive instantiation of `FeasibleInterpolationBoundaryPackage`. -/
theorem feasible_interpolation_boundary_package : FeasibleInterpolationBoundaryPackage where
  rcpBoundedWidth_monotone_real_interp := fun S hmono π hW =>
    rcpBoundedWidth_to_monotone_real_interpolant S hmono π hW
  unaryRCPBoundedWidth_monotone_real_interp := fun S hmono π =>
    unaryRCPBoundedWidth_to_monotone_real_interpolant S hmono π
  treeRCP_real_protocol_and_circuit :=
    ⟨fun S z π => treeRCP_to_realProtocol S z π,
     fun S hpos hneg π hsep => treeRCP_split_extracts_monotone_real_circuit S hpos hneg π hsep⟩
  clique_coloring_exponential_lbs :=
    ⟨fun ht hn π => unaryRCPBoundedWidth_clique_coloring_exp_lb ht hn π,
     fun hs hn π => unaryRCPBoundedWidth_sublinear_width_clique_coloring_exp_lb hs hn π,
     fun ht hn π hsep => treeRCP_split_clique_coloring_exp_lb ht hn π hsep⟩
  php_contrast :=
    ⟨cp_php_poly_small_weight,
     rcp_php_poly_size,
     fun k n hn π => resK_php_exp_lower_bound k n hn π⟩

/-- Capstone package uniting the entire Krajíček (1998) `R(CP)` proof-complexity theory:
- Choice-free core systems, soundness, `CP =_p R_1(CP)`, `DAGRes / Res(k) / Tree-R(CP) ≡_p SP ≤_p R(CP)`
- Depth-`1` multi-succedent simulation `Unary-R(CP) ≤_p TC⁰-Frege ≤_p Frege`
- Complete simulation & strict hierarchy lattice (`DisjunctiveCuttingPlanesLatticePackage`)
- Monotone real feasible interpolation & Clique–Coloring / PHP lower-bound boundary
  (`FeasibleInterpolationBoundaryPackage`). -/
structure DisjunctiveCuttingPlanesAtlasPackage : Prop where
  -- Simulation, equivalence, and strict hierarchy lattice for `R(CP)` and adjacent systems.
  lattice : DisjunctiveCuttingPlanesLatticePackage
  -- Feasible interpolation extraction and unconditional exponential lower bounds vs. `PHP` upper
  -- bounds.
  frontier : FeasibleInterpolationBoundaryPackage

/-- **Disjunctive Cutting Planes (`R(CP)`) Frontier & Simulation Lattice Atlas
(`disjunctive_cutting_planes_atlas`):**
Master constructive theorem instantiating `DisjunctiveCuttingPlanesAtlasPackage`. -/
theorem disjunctive_cutting_planes_atlas : DisjunctiveCuttingPlanesAtlasPackage where
  lattice := disjunctive_cutting_planes_lattice_package
  frontier := feasible_interpolation_boundary_package

/-- **Headline `R(CP)` Hierarchy & Frontier Summary (`disjunctiveCuttingPlanes_hierarchy_summary`):**
Flat projection of the core equivalences, strict separations, upper simulations into `TC⁰-Frege` /
`Frege`, and exponential Clique–Coloring feasible-interpolation lower bounds:
1. `DAGRes ≡_p Res(1) ⊊_p R_1(CP) =_p CP ≤_p Tree-R(CP) ≡_p SP ≤_p R(CP)`;
2. `Res(k) ⊊_p R(CP)` and `¬ PSimulates (resKSystem k) (lineBoundedWidthRCPSystem 1)` /
   `treeRCPSystem`;
3. `Unary-R(CP) ≤_p TC⁰-Frege ≤_p Frege` for every `d ≥ 1`;
4. Unconditional `2 ^ Ω((n / k) ^ (1 / 8))` and `2 ^ Ω(n ^ (1 / 8))` Clique–Coloring lower bounds
   for `Unary-R_k(CP)` and split-separated `Tree-R(CP)`. -/
theorem disjunctiveCuttingPlanes_hierarchy_summary :
    (PEquiv (resKSystem 1) dagResSystem ∧
      PEquiv (lineBoundedWidthRCPSystem 1) cuttingPlanesSystem ∧
      StrictPDominates (lineBoundedWidthRCPSystem 1) dagResSystem ∧
      PEquiv spSystem treeRCPSystem ∧
      PSimulates treeRCPSystem (lineBoundedWidthRCPSystem 1) ∧
      PSimulates rcpLineSystem treeRCPSystem) ∧
    (∀ k : Nat,
      StrictPDominates rcpSystem (resKSystem k) ∧
      StrictPDominates unaryRCPSystem (resKSystem k) ∧
      ¬ PSimulates (resKSystem k) (lineBoundedWidthRCPSystem 1) ∧
      ¬ PSimulates (resKSystem k) treeRCPSystem) ∧
    ((∀ d : Nat, 1 ≤ d → PSimulates (tc0PKFregeSystem d) unaryRCPSystem) ∧
      PSimulates pkFregeSystem unaryRCPSystem) ∧
    ((∀ {t n k : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
        ∀ π : BoundedWidthRCPProof k (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          2 ^ ((t - 2) / (k + 2) - 1) ≤ π.toRCPProof.unarySize) ∧
      (∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
        ∀ π : TreeRCPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          IsSplitSeparatedTreeRCP ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π.tree →
          2 ^ t ≤ 40 * π.size)) := by
  let A := disjunctive_cutting_planes_atlas
  refine ⟨⟨A.lattice.dagRes_equiv_res1,
      A.lattice.cp_equiv_r1cp_all_metrics.1,
      A.lattice.dagRes_strict_below_r1cp.2.2.1,
      A.lattice.treeRCP_sp_bridge.1,
      A.lattice.treeRCP_sp_bridge.2.2.1,
      A.lattice.treeRCP_sp_bridge.2.2.2.1⟩,
    fun k =>
      let hr := A.lattice.resK_strict_below_rcp k
      ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩,
    ⟨A.lattice.unaryRCP_to_frege_chain.1,
      A.lattice.unaryRCP_to_frege_chain.2.2.1⟩,
    ⟨A.frontier.clique_coloring_exponential_lbs.1,
      A.frontier.clique_coloring_exponential_lbs.2.2⟩⟩

end PNP.DisjunctiveCuttingPlanesAtlas
