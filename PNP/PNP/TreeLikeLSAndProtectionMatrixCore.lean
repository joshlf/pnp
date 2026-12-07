/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LSPlusSemidefiniteCore
import PNP.LSPlusProtectionAndPHPLowerBound
import PNP.SheraliAdamsPHPLowerBound

/-!
# Tree-Like Lovász–Schrijver (`LS₀`, `LS`, `LS₊`), Protection Matrices, & Branch-and-Project Trees

This module formalizes exact rational tree-like Lovász–Schrijver lift-and-project proof systems
over `QLineq n` and `QMLPoly n`, their protection-matrix semantics, single-step geometric
branching characterizations, and branch-and-project decision-tree formulations:

1. **Nested Protection Operators `N₀(K) ⊇ N(K) ⊇ N₊(K)` (`Section 1`):**
   - Defines single-variable Balas / `LS₀` disjunctive protection `LS0Protected K x v`, full
     coordinate protection `LS0AllProtected K x`, and the inductive `r`-round polytope
     `LS0Polytope r P` (`N₀^r(P)`).
   - Projects symmetric matrix protection `LSProtected K Y x` (`N(K)`) and semidefinite matrix
     protection `PSDProtectionWitness K Y x` (`N₊(K)`, with `IsRatSOSPSD Y ↔ Nonempty
     (LDLTFactorization Y)`) into `LS0AllProtected K x`, proving the exact inclusion chain
     `LSPlusMatPolytope r P ⊆ LSPolytope r P ⊆ LS0Polytope r P ⊆ FracSol P ⊆ InUnitCube`.
   - Extracts normalized column projections `colPos Y i` and `colNeg Y i` certifying
     `Y e_i ∈ cone(K)` and `Y (e_0 - e_i) ∈ cone(K)` with `(colPos Y i) i = 1` and
     `(colNeg Y i) i = 0`.

2. **Syntactic Tree-Like `LS₀`, `LS`, & `LS₊` Derivation Trees (`Section 2`):**
   - Defines arbitrary-fan-in derivation trees `TreeLSPlusTree n` over `QLineq n` with axiom
     leaves (`axiomClause`, `axiomNonneg`, `axiomUpper`, `axiomOne`) and conic/lift/PSD-square
     internal nodes `combine` (plus `TreeLSPlusTree.ofMatrixCut` via `LDLTFactorization`).
   - Isolates linear `TreeLSProof` (`sq = []`) and single-variable `TreeLS0Proof` (`sq = []`
     and every `combine` node lifts by at most one variable `v`), together with `CNFProofSystem`
     instances `treeLS0System`, `treeLSSystem`, `treeLSPlusSystem`, and wire-size counterparts.
   - Proves exact single-step geometric violation branching (`ls0_singleStep_branch_violation`,
     `ls_singleStep_branch_violation`, `lsPlus_singleStep_branch_violation`), inductive round
     soundness against `LS0Polytope` / `LSPolytope` / `LSPlusMatPolytope`, and Boolean soundness
     `treeLSPlusProof_sound : TreeLSPlusProof cnf → cnf.Unsatisfiable`.

3. **Linear Compilations into DAG Lovász–Schrijver Systems (`Section 3`):**
   - Compiles `TreeLS0Proof ≤_p TreeLSProof ≤_p TreeLSPlusProof ≤_p LSPlusDAGProof` and
     `TreeLSProof ≤_p LSDAGProof`, preserving exact lift-round depth and polynomial size.

4. **Branch-and-Project `LS₀` / `LS` / `LS₊` Trees (`Section 4`):**
   - Defines `LSBranchTree n`, `TreeLS0BranchProof`, `TreeLSBranchProof r`, and
     `TreeLSPlusBranchProof r`: variable-splitting decision trees whose leaves carry `r`-round
     `LS₀` / `LS` / `LS₊` derivations of a branch-falsified linear inequality
     `-δ + ∑_{u ∈ dom(ρ)} c_u ℓ_u ≥ 0` (`δ > 0, c_u ≥ 0`).
   - Proves protection-matrix leaf obstruction (`treeLSPlusBranch_leaf_obstructed`,
     `treeLSBranch_leaf_obstructed`), Boolean soundness, `TreeSAProof` embedding into
     `TreeLS0BranchProof`, and exact `O(n · size)` compilation of `TreeLSPlusBranchProof r`
     into syntactic `TreeLSPlusProof` (and `LSPlusDAGProof`).

## References

- László Lovász and Alexander Schrijver (1991), *Cones of matrices and set-functions and 0–1
  optimization*, SIAM J. Optim. 1(2):166–190.
- Dima Grigoriev, Edward A. Hirsch, and Dmitrii V. Pasechnik (2002), *Complexity of
  semi-algebraic proofs*, Moscow Math. J. 2(4):647–679.
- Toniann Pitassi and Nathan Segerlind (2012), *Exponential lower bounds and integrality gaps
  for tree-like Lovász–Schrijver procedures*, SIAM J. Comput. 41(1):128–159,
  `doi:10.1137/100816833` (preliminary version in *SODA 2009*).
- Related Lean 4 foundations: builds on `PNP.LSPlusSemidefiniteCore`,
  `PNP.LSPlusProtectionAndPHPLowerBound`, `PNP.CliqueCardinalityLSPlusSeparation`, and
  `PNP.SheraliAdamsPHPLowerBound`, complementing `cslib-community/cslib-frontier`
  (`LovaszTheta.lean`, `SumOfSquares/*`) and `open-goat/pequalnp-proofs` (`Defs/SearchSoS.lean`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TreeLikeLSAndProtectionMatrixCore

open Classical
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval)
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube FracSol IntSol cpHoldsQ cpLhsQ
  assignToRat cpHoldsQ_assignToRat_iff cnfToPolySystem cnfToPolySystem_intSol_iff
  cnf_unsat_iff_no_intSol)
open PNP.LovaszSchrijverPSDCore
open PNP.CliqueCardinalityLSPlusSeparation (InConePoly LSProtected LSPolytope
  lsPolytope_inUnitCube lsPolytope_succ_subset lsPolytope_mono_le evalMomentQ
  evalMomentQ_eq_of_equiv evalMomentQ_add evalMomentQ_scale evalMomentQ_of_semDeg_le_one
  evalMomentQ_liftLit_of_semDeg_le_one)
open PNP.LSPlusProtectionAndPHPLowerBound (IsRatSOSPSD LDLTFactorization ldlt_quadForm_eq
  isRatSOSPSD_iff_exists_ldlt bilinForm quadForm PSDProtectionWitness LSPlusMatPolytope
  lsPlusMatPolytope_subset_lsPolytope lsPlusMatPolytope_inUnitCube lsPlusMatPolytope_succ_subset
  lsPlusMatPolytope_mono_le evalMomentQ_sq_eq_quadForm ofClause_equiv_cpLineqToQMLPoly)
open PNP.LSAndLSPlusDAGProofCore (qSum QLineq)
open PNP.LSPlusSemidefiniteCore
open PNP.SheraliAdamsPHPLowerBound (TreeSATree TreeSAProof LPLeafData)

/-! ## Section 1: Protection Matrices & Nested Operators `N₊(K) ⊆ N(K) ⊆ N₀(K)` -/

/-- Normalized positive column projection `colPos Y j = (Y e_{j+1}) / Y_{0, j+1}` of an
`(n + 1) × (n + 1)` matrix `Y`. -/
def colPos {n : Nat} (Y : Fin (n + 1) → Fin (n + 1) → ℚ) (j : Fin n) : Fin n → ℚ :=
  fun i => Y i.succ j.succ / Y 0 j.succ

/-- Normalized negative column projection `colNeg Y j = (Y (e_0 - e_{j+1})) / (1 - Y_{0, j+1})`
of an `(n + 1) × (n + 1)` matrix `Y`. -/
def colNeg {n : Nat} (Y : Fin (n + 1) → Fin (n + 1) → ℚ) (j : Fin n) : Fin n → ℚ :=
  fun i => (Y i.succ 0 - Y i.succ j.succ) / (1 - Y 0 j.succ)

/-- Every `LSProtected K Y y` places `y ∈ K` and `InUnitCube y`. -/
theorem lsProtected_mem_base {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ} (hY : LSProtected K Y y) :
    K y ∧ InUnitCube y := by
  have h0 : InConePoly K 1 y := by
    have hz := hY.col_zero
    rw [hY.norm_zero] at hz
    have hfun : (fun i : Fin n => Y i.succ 0) = y := funext fun i => (hY.diag_eq i).2.1
    rwa [hfun] at hz
  have hKy : K y := by
    have hsub := h0.2.2 zero_lt_one
    have hunit : (fun i : Fin n => y i / (1 : ℚ)) = y := funext fun i => div_one (y i)
    rwa [hunit] at hsub
  exact ⟨hKy, h0.2.1⟩

/-- If `LSProtected K Y y` and `0 < y j`, then `colPos Y j ∈ K` and `(colPos Y j) j = 1`. -/
theorem lsProtected_colPos {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ} (hY : LSProtected K Y y)
    {j : Fin n} (hj : 0 < y j) :
    K (colPos Y j) ∧ colPos Y j j = 1 := by
  have hpos : 0 < Y 0 j.succ := by rw [(hY.diag_eq j).1]; exact hj
  refine ⟨(hY.col_pos j).2.2 hpos, ?_⟩
  dsimp only [colPos]
  rw [(hY.diag_eq j).2.2, (hY.diag_eq j).1]
  exact div_self (ne_of_gt hj)

/-- If `LSProtected K Y y` and `y j < 1`, then `colNeg Y j ∈ K` and `(colNeg Y j) j = 0`. -/
theorem lsProtected_colNeg {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ} (hY : LSProtected K Y y)
    {j : Fin n} (hj : y j < 1) :
    K (colNeg Y j) ∧ colNeg Y j j = 0 := by
  have hpos : 0 < 1 - Y 0 j.succ := by rw [(hY.diag_eq j).1]; linarith
  refine ⟨(hY.col_neg j).2.2 hpos, ?_⟩
  dsimp only [colNeg]
  rw [(hY.diag_eq j).2.1, (hY.diag_eq j).2.2, sub_self, zero_div]

/-- Exact convex decomposition of `y` from any symmetric protection matrix `Y`:
for every `j` with `0 < y j < 1`, `y = (1 - y j) • colNeg Y j + (y j) • colPos Y j`. -/
theorem lsProtected_convex_decomp {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ} (hY : LSProtected K Y y)
    {j : Fin n} (h0 : 0 < y j) (h1 : y j < 1) (i : Fin n) :
    y i = (1 - y j) * colNeg Y j i + y j * colPos Y j i := by
  dsimp only [colNeg, colPos]
  rw [(hY.diag_eq j).1, (hY.diag_eq i).2.1]
  have hne0 : y j ≠ 0 := ne_of_gt h0
  have hne1 : 1 - y j ≠ 0 := ne_of_gt (sub_pos.mpr h1)
  field_simp [hne0, hne1]
  ring

/-- Single-variable Balas / `LS₀` disjunctive protection `LS0Protected K x v`:
`x ∈ K ∩ [0, 1]^n`, and whenever `0 < x v < 1`, `x` is a convex combination of points
`y₀ ∈ K` (`y₀ v = 0`) and `y₁ ∈ K` (`y₁ v = 1`) with weights `1 - x v` and `x v`. -/
structure LS0Protected {n : Nat} (K : (Fin n → ℚ) → Prop) (x : Fin n → ℚ) (v : Fin n) : Prop where
  -- Base membership `x ∈ K`.
  mem_base : K x
  -- Unit-cube membership `x ∈ [0, 1]^n`.
  in_cube : InUnitCube x
  -- Positive-branch witness `y₁ ∈ K` with `y₁ v = 1` when `0 < x v`.
  pos_branch : 0 < x v → ∃ y₁ : Fin n → ℚ, K y₁ ∧ y₁ v = 1 ∧
    (x v < 1 → ∃ y₀ : Fin n → ℚ, K y₀ ∧ y₀ v = 0 ∧
      ∀ i : Fin n, x i = (1 - x v) * y₀ i + x v * y₁ i)

/-- Simultaneous `LS₀` coordinate protection across all variables `v : Fin n` (`N₀(K)`). -/
def LS0AllProtected {n : Nat} (K : (Fin n → ℚ) → Prop) (x : Fin n → ℚ) : Prop :=
  ∀ v : Fin n, LS0Protected K x v

/-- Inductive `r`-th `LS₀` lift-and-project polytope `LS0Polytope r P` (`N₀^r(P)`). -/
def LS0Polytope {n : Nat} : Nat → PolySystem n → (Fin n → ℚ) → Prop
  | 0, P, x => FracSol P x
  | r + 1, P, x => LS0AllProtected (LS0Polytope r P) x

/-- Every `LSProtected K Y x` yields `LS0AllProtected K x` (`N(K) ⊆ N₀(K)`). -/
theorem lsProtected_implies_ls0AllProtected {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {x : Fin n → ℚ} (hY : LSProtected K Y x) :
    LS0AllProtected K x := by
  intro v
  obtain ⟨hKx, hcube⟩ := lsProtected_mem_base hY
  refine ⟨hKx, hcube, fun hv0 => ?_⟩
  obtain ⟨hKpos, hpos1⟩ := lsProtected_colPos hY hv0
  refine ⟨colPos Y v, hKpos, hpos1, fun hv1 => ?_⟩
  obtain ⟨hKneg, hneg0⟩ := lsProtected_colNeg hY hv1
  exact ⟨colNeg Y v, hKneg, hneg0, fun i => lsProtected_convex_decomp hY hv0 hv1 i⟩

/-- Monotonicity of `LS0Protected` in the underlying set `K`. -/
theorem ls0Protected_mono {n : Nat} {K₁ K₂ : (Fin n → ℚ) → Prop}
    (hsub : ∀ z, K₁ z → K₂ z) {x : Fin n → ℚ} {v : Fin n} (h : LS0Protected K₁ x v) :
    LS0Protected K₂ x v := by
  refine ⟨hsub x h.mem_base, h.in_cube, fun hv0 => ?_⟩
  obtain ⟨y₁, hy₁, hy₁v, hrest⟩ := h.pos_branch hv0
  refine ⟨y₁, hsub y₁ hy₁, hy₁v, fun hv1 => ?_⟩
  obtain ⟨y₀, hy₀, hy₀v, hconv⟩ := hrest hv1
  exact ⟨y₀, hsub y₀ hy₀, hy₀v, hconv⟩

/-- Every `x ∈ LS0Polytope r P` lies in `InUnitCube x`. -/
theorem ls0Polytope_inUnitCube {n : Nat} :
    ∀ (r : Nat) (P : PolySystem n) (x : Fin n → ℚ), LS0Polytope r P x → InUnitCube x
  | 0, _, _, hx => hx.1
  | r + 1, P, x, hx => by
      cases n with
      | zero => intro i; exact i.elim0
      | succ m => exact (hx ⟨0, Nat.zero_lt_succ m⟩).in_cube

/-- One-step monotonicity `LS0Polytope (r + 1) P x → LS0Polytope r P x` (for `1 ≤ n`). -/
theorem ls0Polytope_succ_subset {n : Nat} (hn : 1 ≤ n) (r : Nat) (P : PolySystem n)
    (x : Fin n → ℚ) (hx : LS0Polytope (r + 1) P x) : LS0Polytope r P x :=
  (hx ⟨0, hn⟩).mem_base

/-- General monotonicity `k ≤ r → LS0Polytope r P x → LS0Polytope k P x` (for `1 ≤ n`). -/
theorem ls0Polytope_mono_le {n : Nat} (hn : 1 ≤ n) {k r : Nat} (hkr : k ≤ r)
    (P : PolySystem n) (x : Fin n → ℚ) (hx : LS0Polytope r P x) : LS0Polytope k P x := by
  induction r with
  | zero =>
      have hk : k = 0 := Nat.le_zero.mp hkr
      subst hk; exact hx
  | succ r' ih =>
      rcases Nat.lt_or_eq_of_le hkr with hlt | rfl
      · exact ih (Nat.le_of_lt_succ hlt) (ls0Polytope_succ_subset hn r' P x hx)
      · exact hx

/-- Exact containment `LSPolytope r P x → LS0Polytope r P x` (`N^r(P) ⊆ N₀^r(P)`). -/
theorem lsPolytope_subset_ls0Polytope {n : Nat} :
    ∀ (r : Nat) (P : PolySystem n) (x : Fin n → ℚ), LSPolytope r P x → LS0Polytope r P x
  | 0, _, _, hx => hx
  | r + 1, P, _, ⟨_, hY⟩ => fun v =>
      ls0Protected_mono (lsPolytope_subset_ls0Polytope r P)
        (lsProtected_implies_ls0AllProtected hY v)

/-- Complete nested protection chain `N₊^r(P) ⊆ N^r(P) ⊆ N₀^r(P) ⊆ FracSol P ⊆ [0, 1]^n`. -/
theorem ls_protection_chain {n r : Nat} (P : PolySystem n) (x : Fin n → ℚ) :
    (LSPlusMatPolytope r P x → LSPolytope r P x) ∧
    (LSPolytope r P x → LS0Polytope r P x) ∧
    (LSPlusMatPolytope r P x → LS0Polytope r P x ∧ FracSol P x ∧ InUnitCube x) :=
  ⟨lsPlusMatPolytope_subset_lsPolytope r P x,
   lsPolytope_subset_ls0Polytope r P x,
   fun hx =>
     ⟨lsPolytope_subset_ls0Polytope r P x (lsPlusMatPolytope_subset_lsPolytope r P x hx),
      lsPlusMatPolytope_mono_le (Nat.zero_le r) P x hx,
      lsPlusMatPolytope_inUnitCube r P x hx⟩⟩

/-! ## Section 2: Syntactic Tree-Like `LS₀`, `LS`, & `LS₊` Derivation Trees -/

/-- Evaluating `f.toQMLPoly` at a fractional point `x : Fin n → ℚ` equals `f.evalPoint x`. -/
theorem evalPointQ_affineForm_toQMLPoly {n : Nat} (f : AffineForm n) (x : Fin n → ℚ) :
    evalPointQ x f.toQMLPoly = f.evalPoint x := by
  have hvar : ∀ (xs : List (Fin n)) (i : Fin n), xs.Nodup →
      (xs.foldr (fun k acc => ((QMLPoly.var k).scale (f.coeff k)).add acc)
        (QMLPoly.zero n)).coeff (Monomial.var i) = if i ∈ xs then f.coeff i else 0 := by
    intro xs i hnd
    induction xs with
    | nil => simp [QMLPoly.zero, QMLPoly.coeff]
    | cons a rest ih =>
        obtain ⟨han, hrest⟩ := List.nodup_cons.mp hnd
        rw [List.foldr_cons, QMLPoly.coeff_add, QMLPoly.coeff_scale, ih hrest]
        have hvc : (QMLPoly.var a).coeff (Monomial.var i) = if Monomial.var i = Monomial.var a then 1 else 0 := by
          unfold QMLPoly.coeff QMLPoly.var; simp [ratSum, eq_comm]
        rw [hvc]
        by_cases hia : i = a
        · subst hia; simp [han]
        · have hne : Monomial.var i ≠ Monomial.var a := fun h => by
            have hm := congrArg (fun m => i ∈ m.vars) h
            exact hia (by simpa [Monomial.var] using hm)
          simp [hne, hia]
  have hnon : ∀ (xs : List (Fin n)),
      (xs.foldr (fun k acc => ((QMLPoly.var k).scale (f.coeff k)).add acc)
        (QMLPoly.zero n)).coeff (Monomial.one n) = 0 := by
    intro xs
    induction xs with
    | nil => simp [QMLPoly.zero, QMLPoly.coeff]
    | cons a rest ih =>
        rw [List.foldr_cons, QMLPoly.coeff_add, QMLPoly.coeff_scale, ih]
        have hne : Monomial.one n ≠ Monomial.var a := fun h => by
          have hv := congrArg Monomial.vars h; simp [Monomial.one, Monomial.var] at hv
        have hvc : (QMLPoly.var a).coeff (Monomial.one n) = 0 := by
          unfold QMLPoly.coeff QMLPoly.var; simp [ratSum, hne.symm]
        simp [hvc]
  dsimp only [evalPointQ, AffineForm.evalPoint, AffineForm.toQMLPoly]
  rw [QMLPoly.coeff_add, QMLPoly.coeff_const, hnon (List.finRange n)]
  simp only [↓reduceIte, add_zero]
  congr 1
  refine ratSum_congr fun i _ => ?_
  have hne : Monomial.var i ≠ Monomial.one n := fun h => by
    have hv := congrArg Monomial.vars h; simp [Monomial.one, Monomial.var] at hv
  rw [QMLPoly.coeff_add, QMLPoly.coeff_const,
    hvar (List.finRange n) i (List.nodup_finRange n)]
  simp [hne, List.mem_finRange i]

/-- Exact rational evaluation of `QLineq.toQMLPoly` at a fractional point `x : Fin n → ℚ`:
`evalPointQ x l.toQMLPoly = l.evalLHS x - l.rhs`. -/
theorem qLineq_toQMLPoly_evalPointQ {n : Nat} (l : QLineq n) (x : Fin n → ℚ) :
    evalPointQ x l.toQMLPoly = l.evalLHS x - l.rhs := by
  dsimp only [QLineq.toQMLPoly, QLineq.toAffineForm, QLineq.evalLHS]
  rw [evalPointQ_affineForm_toQMLPoly]
  dsimp only [AffineForm.evalPoint]
  have hsum : ratSum (List.finRange n) (fun i => l.coeffs i * x i) =
      qSum (List.finRange n) (fun i => l.coeffs i * x i) := by
    induction (List.finRange n) with
    | nil => rfl
    | cons a rest ih => simp only [ratSum_cons, qSum, List.foldr_cons]; rw [ih]; rfl
  rw [hsum]
  ring

/-- `QLineq.Holds l x` holds iff `0 ≤ evalPointQ x l.toQMLPoly`. -/
theorem qLineq_holds_iff_evalPointQ {n : Nat} (l : QLineq n) (x : Fin n → ℚ) :
    l.Holds x ↔ 0 ≤ evalPointQ x l.toQMLPoly := by
  rw [qLineq_toQMLPoly_evalPointQ]
  dsimp only [QLineq.Holds]
  constructor <;> intro h <;> linarith

/-- Every `FracSol (cnfToPolySystem cnf) x` satisfies `0 ≤ evalPointQ x (QLineq.ofClause c).toQMLPoly`
for every clause `c ∈ cnf`. -/
theorem fracSol_evalPointQ_ofClause {n : Nat} {cnf : CNF n} {x : Fin n → ℚ}
    (hx : FracSol (cnfToPolySystem cnf) x) {c : Clause n} (hc : c ∈ cnf) :
    0 ≤ evalPointQ x (QLineq.ofClause c).toQMLPoly := by
  have heq : (QLineq.ofClause c).toQMLPoly.Equiv (QMLPoly.ofClause c) :=
    QLineq.ofClause_toQMLPoly_equiv c
  rw [evalPointQ_eq_of_equiv x heq,
    evalPointQ_eq_of_equiv x (ofClause_equiv_cpLineqToQMLPoly c),
    evalPointQ_cpLineqToQMLPoly]
  have hmem : clauseToCPLineq c ∈ cnfToPolySystem cnf :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  have hhold := hx.2 (clauseToCPLineq c) hmem
  dsimp only [cpHoldsQ] at hhold
  linarith

/-- Every `InUnitCube x` satisfies `0 ≤ evalPointQ x (QLineq.varNonneg v).toQMLPoly`,
`0 ≤ evalPointQ x (QLineq.varUpper v).toQMLPoly`, and `0 ≤ evalPointQ x (QLineq.one n).toQMLPoly`. -/
theorem inUnitCube_evalPointQ_box {n : Nat} {x : Fin n → ℚ} (hx : InUnitCube x) (v : Fin n) :
    0 ≤ evalPointQ x (QLineq.varNonneg v).toQMLPoly ∧
    0 ≤ evalPointQ x (QLineq.varUpper v).toQMLPoly ∧
    0 ≤ evalPointQ x (QLineq.one n).toQMLPoly := by
  have hq : ∀ (xs : List (Fin n)), xs.Nodup → v ∈ xs →
      qSum xs (fun w => (if w = v then (1 : ℚ) else 0) * x w) = x v := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a rest ih =>
        obtain ⟨han, hrest⟩ := List.nodup_cons.mp hnd
        simp only [qSum, List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | hmr
        · have hz : ∀ ys : List (Fin n), v ∉ ys →
              ys.foldr (fun w acc => (if w = v then (1 : ℚ) else 0) * x w + acc) 0 = 0 := by
            intro ys hnin
            induction ys with
            | nil => rfl
            | cons b bs ihb =>
                have hne : b ≠ v := fun e => hnin (e ▸ List.mem_cons_self)
                simp only [List.foldr_cons, hne, ↓reduceIte, zero_mul, zero_add]
                exact ihb fun h => hnin (List.mem_cons_of_mem _ h)
          rw [hz rest han]; simp
        · have hne : a ≠ v := fun e => han (e ▸ hmr)
          simp only [hne, ↓reduceIte, zero_mul, zero_add]
          exact ih hrest hmr
  have hqneg : ∀ (xs : List (Fin n)), xs.Nodup → v ∈ xs →
      qSum xs (fun w => (if w = v then (-1 : ℚ) else 0) * x w) = -x v := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a rest ih =>
        obtain ⟨han, hrest⟩ := List.nodup_cons.mp hnd
        simp only [qSum, List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | hmr
        · have hz : ∀ ys : List (Fin n), v ∉ ys →
              ys.foldr (fun w acc => (if w = v then (-1 : ℚ) else 0) * x w + acc) 0 = 0 := by
            intro ys hnin
            induction ys with
            | nil => rfl
            | cons b bs ihb =>
                have hne : b ≠ v := fun e => hnin (e ▸ List.mem_cons_self)
                simp only [List.foldr_cons, hne, ↓reduceIte, zero_mul, zero_add]
                exact ihb fun h => hnin (List.mem_cons_of_mem _ h)
          rw [hz rest han]; simp
        · have hne : a ≠ v := fun e => han (e ▸ hmr)
          simp only [hne, ↓reduceIte, zero_mul, zero_add]
          exact ih hrest hmr
  have hqzero : ∀ (xs : List (Fin n)), qSum xs (fun w => (0 : ℚ) * x w) = 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
        change (0 : ℚ) * x a + qSum rest (fun w => (0 : ℚ) * x w) = 0
        rw [zero_mul, zero_add, ih]
  refine ⟨?_, ?_, ?_⟩
  · rw [qLineq_toQMLPoly_evalPointQ]
    dsimp only [QLineq.evalLHS, QLineq.varNonneg]
    rw [hq (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v), sub_zero]
    exact (hx v).1
  · rw [qLineq_toQMLPoly_evalPointQ]
    dsimp only [QLineq.evalLHS, QLineq.varUpper]
    rw [hqneg (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)]
    linarith [(hx v).2]
  · rw [qLineq_toQMLPoly_evalPointQ]
    dsimp only [QLineq.evalLHS, QLineq.one]
    rw [hqzero (List.finRange n)]
    norm_num

/-- Syntactic tree-like Lovász–Schrijver (`LS₀` / `LS` / `LS₊`) derivation tree over `Fin n`.
Every child subtree is owned exclusively by its parent node (no DAG sharing of derived lines). -/
inductive TreeLSPlusTree (n : Nat) where
  -- Leaf introducing a CNF clause axiom `c ∈ cnf`.
  | axiomClause (c : Clause n)
  -- Leaf introducing the box lower bound `x_v ≥ 0`.
  | axiomNonneg (v : Fin n)
  -- Leaf introducing the box upper bound `1 - x_v ≥ 0`.
  | axiomUpper (v : Fin n)
  -- Leaf introducing the tautology `1 ≥ 0`.
  | axiomOne
  -- Lift-and-project conic combination projecting modulo `x_i² = x_i` to linear `target`.
  | combine
      (lin : List (ℚ × TreeLSPlusTree n))
      (liftPos : List (ℚ × Fin n × TreeLSPlusTree n))
      (liftNeg : List (ℚ × Fin n × TreeLSPlusTree n))
      (sq : List (ℚ × AffineForm n))
      (target : QLineq n)

/-- Construct a `TreeLSPlusTree.combine` node injecting a rational PSD matrix cut `vᵀ M v ≥ 0`
via its constructive `LDLTFactorization M`. -/
def TreeLSPlusTree.ofMatrixCut {n m : Nat} {M : Fin m → Fin m → ℚ} (F : LDLTFactorization M)
    (forms : Fin m → AffineForm n)
    (lin : List (ℚ × TreeLSPlusTree n))
    (liftPos liftNeg : List (ℚ × Fin n × TreeLSPlusTree n))
    (target : QLineq n) : TreeLSPlusTree n :=
  .combine lin liftPos liftNeg (ldltSqTerms F forms) target

/-- Derived linear inequality at the root of a `TreeLSPlusTree n`. -/
def TreeLSPlusTree.conclusion {n : Nat} : TreeLSPlusTree n → QLineq n
  | .axiomClause c => QLineq.ofClause c
  | .axiomNonneg v => QLineq.varNonneg v
  | .axiomUpper v => QLineq.varUpper v
  | .axiomOne => QLineq.one n
  | .combine _ _ _ _ target => target

/-- Sum of `f` over a list of `Nat`-valued items. -/
private def listNatSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listNatSum f xs

/-- Maximum of `f` over a list, returning `0` on `[]`. -/
private def listNatMax {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (f x) (listNatMax f xs)

/-- Total node count (tree size) of a `TreeLSPlusTree n`. -/
def TreeLSPlusTree.size {n : Nat} : TreeLSPlusTree n → Nat
  | .axiomClause _ => 1
  | .axiomNonneg _ => 1
  | .axiomUpper _ => 1
  | .axiomOne => 1
  | .combine lin lp ln _ _ =>
      1 + sumLin lin + sumLift lp + sumLift ln
where
  sumLin : List (ℚ × TreeLSPlusTree n) → Nat
    | [] => 0
    | t :: ts => t.2.size + sumLin ts
  sumLift : List (ℚ × Fin n × TreeLSPlusTree n) → Nat
    | [] => 0
    | t :: ts => t.2.2.size + sumLift ts

/-- Total leaf count of a `TreeLSPlusTree n`. -/
def TreeLSPlusTree.leaves {n : Nat} : TreeLSPlusTree n → Nat
  | .axiomClause _ => 1
  | .axiomNonneg _ => 1
  | .axiomUpper _ => 1
  | .axiomOne => 1
  | .combine lin lp ln _ _ =>
      max 1 (sumLin lin + sumLift lp + sumLift ln)
where
  sumLin : List (ℚ × TreeLSPlusTree n) → Nat
    | [] => 0
    | t :: ts => t.2.leaves + sumLin ts
  sumLift : List (ℚ × Fin n × TreeLSPlusTree n) → Nat
    | [] => 0
    | t :: ts => t.2.2.leaves + sumLift ts

/-- Total term-wire size (nodes plus square terms) of a `TreeLSPlusTree n`. -/
def TreeLSPlusTree.wireSize {n : Nat} : TreeLSPlusTree n → Nat
  | .axiomClause _ => 1
  | .axiomNonneg _ => 1
  | .axiomUpper _ => 1
  | .axiomOne => 1
  | .combine lin lp ln sq _ =>
      1 + sq.length + sumLin lin + sumLift lp + sumLift ln
where
  sumLin : List (ℚ × TreeLSPlusTree n) → Nat
    | [] => 0
    | t :: ts => t.2.wireSize + sumLin ts
  sumLift : List (ℚ × Fin n × TreeLSPlusTree n) → Nat
    | [] => 0
    | t :: ts => t.2.2.wireSize + sumLift ts

/-- Lift-and-project round depth (`LS` / `LS₊` rank) of a `TreeLSPlusTree n`. -/
def TreeLSPlusTree.rounds {n : Nat} : TreeLSPlusTree n → Nat
  | .axiomClause _ => 0
  | .axiomNonneg _ => 0
  | .axiomUpper _ => 0
  | .axiomOne => 0
  | .combine lin lp ln sq _ =>
      let rLin := maxLin lin
      let rLp := maxLift lp
      let rLn := maxLift ln
      let rSq := if sq.isEmpty then 0 else 1
      max (max rLin rLp) (max rLn rSq)
where
  maxLin : List (ℚ × TreeLSPlusTree n) → Nat
    | [] => 0
    | t :: ts => max t.2.rounds (maxLin ts)
  maxLift : List (ℚ × Fin n × TreeLSPlusTree n) → Nat
    | [] => 0
    | t :: ts => max (t.2.2.rounds + 1) (maxLift ts)

private theorem size_sumLin_eq {n : Nat} (xs : List (ℚ × TreeLSPlusTree n)) :
    TreeLSPlusTree.size.sumLin xs = listNatSum (fun t => t.2.size) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => dsimp only [TreeLSPlusTree.size.sumLin, listNatSum]; rw [ih]

private theorem size_sumLift_eq {n : Nat} (xs : List (ℚ × Fin n × TreeLSPlusTree n)) :
    TreeLSPlusTree.size.sumLift xs = listNatSum (fun t => t.2.2.size) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => dsimp only [TreeLSPlusTree.size.sumLift, listNatSum]; rw [ih]

private theorem rounds_maxLin_eq {n : Nat} (xs : List (ℚ × TreeLSPlusTree n)) :
    TreeLSPlusTree.rounds.maxLin xs = listNatMax (fun t => t.2.rounds) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => dsimp only [TreeLSPlusTree.rounds.maxLin, listNatMax]; rw [ih]

private theorem rounds_maxLift_eq {n : Nat} (xs : List (ℚ × Fin n × TreeLSPlusTree n)) :
    TreeLSPlusTree.rounds.maxLift xs = listNatMax (fun t => t.2.2.rounds + 1) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => dsimp only [TreeLSPlusTree.rounds.maxLift, listNatMax]; rw [ih]

private theorem mem_le_sumLin {n : Nat} {xs : List (ℚ × TreeLSPlusTree n)}
    {t : ℚ × TreeLSPlusTree n} (ht : t ∈ xs) : t.2.size ≤ TreeLSPlusTree.size.sumLin xs := by
  induction xs with
  | nil => cases ht
  | cons a rest ih =>
      dsimp only [TreeLSPlusTree.size.sumLin]
      rcases List.mem_cons.mp ht with rfl | hmr
      · omega
      · have := ih hmr; omega

private theorem mem_le_sumLift {n : Nat} {xs : List (ℚ × Fin n × TreeLSPlusTree n)}
    {t : ℚ × Fin n × TreeLSPlusTree n} (ht : t ∈ xs) :
    t.2.2.size ≤ TreeLSPlusTree.size.sumLift xs := by
  induction xs with
  | nil => cases ht
  | cons a rest ih =>
      dsimp only [TreeLSPlusTree.size.sumLift]
      rcases List.mem_cons.mp ht with rfl | hmr
      · omega
      · have := ih hmr; omega

/-- Every `TreeLSPlusTree` has `1 ≤ t.size`. -/
theorem TreeLSPlusTree.one_le_size {n : Nat} (t : TreeLSPlusTree n) : 1 ≤ t.size := by
  cases t with
  | combine _ _ _ _ _ => dsimp only [TreeLSPlusTree.size]; omega
  | _ => exact Nat.le_refl 1

/-- Every `TreeLSPlusTree` has `t.size ≤ t.wireSize`. -/
theorem TreeLSPlusTree.size_le_wireSize {n : Nat} (t : TreeLSPlusTree n) : t.size ≤ t.wireSize := by
  match t with
  | .axiomClause _ => exact Nat.le_refl 1
  | .axiomNonneg _ => exact Nat.le_refl 1
  | .axiomUpper _ => exact Nat.le_refl 1
  | .axiomOne => exact Nat.le_refl 1
  | .combine lin lp ln sq target =>
      have hlin : ∀ xs : List (ℚ × TreeLSPlusTree n),
          (∀ x ∈ xs, x.2.size < (TreeLSPlusTree.combine lin lp ln sq target).size) →
          TreeLSPlusTree.size.sumLin xs ≤ TreeLSPlusTree.wireSize.sumLin xs := by
        intro xs hxs
        induction xs with
        | nil => exact Nat.le_refl 0
        | cons x rest ih =>
            dsimp only [TreeLSPlusTree.size.sumLin, TreeLSPlusTree.wireSize.sumLin]
            have h1 : x.2.size < (TreeLSPlusTree.combine lin lp ln sq target).size :=
              hxs x List.mem_cons_self
            exact Nat.add_le_add (size_le_wireSize x.2)
              (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      have hlp : ∀ xs : List (ℚ × Fin n × TreeLSPlusTree n),
          (∀ x ∈ xs, x.2.2.size < (TreeLSPlusTree.combine lin lp ln sq target).size) →
          TreeLSPlusTree.size.sumLift xs ≤ TreeLSPlusTree.wireSize.sumLift xs := by
        intro xs hxs
        induction xs with
        | nil => exact Nat.le_refl 0
        | cons x rest ih =>
            dsimp only [TreeLSPlusTree.size.sumLift, TreeLSPlusTree.wireSize.sumLift]
            have h1 : x.2.2.size < (TreeLSPlusTree.combine lin lp ln sq target).size :=
              hxs x List.mem_cons_self
            exact Nat.add_le_add (size_le_wireSize x.2.2)
              (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      have h1 := hlin lin fun x hx => by
        have := mem_le_sumLin hx; dsimp only [TreeLSPlusTree.size]; omega
      have h2 := hlp lp fun x hx => by
        have := mem_le_sumLift hx; dsimp only [TreeLSPlusTree.size]; omega
      have h3 := hlp ln fun x hx => by
        have := mem_le_sumLift hx; dsimp only [TreeLSPlusTree.size]; omega
      dsimp only [TreeLSPlusTree.size, TreeLSPlusTree.wireSize]
      omega
termination_by t.size

/-- Multilinear polynomial sum of unlifted child terms `∑ (c, ch) ∈ lin, c * ch.conclusion`. -/
def treeLinPoly {n : Nat} (lin : List (ℚ × TreeLSPlusTree n)) : QMLPoly n :=
  lin.foldr (fun t acc => (t.2.conclusion.toQMLPoly.scale t.1).add acc) (QMLPoly.zero n)

/-- Multilinear polynomial sum of literal-lifted child terms
`∑ (c, v, ch) ∈ ts, c * ℓ(v, sign) * ch.conclusion`. -/
def treeLiftPoly {n : Nat} (sign : Bool) (ts : List (ℚ × Fin n × TreeLSPlusTree n)) : QMLPoly n :=
  ts.foldr
    (fun t acc => (((QMLPoly.ofLit ⟨t.2.1, sign⟩).mul t.2.2.conclusion.toQMLPoly).scale t.1).add acc)
    (QMLPoly.zero n)

/-- Combined multilinear polynomial of a `TreeLSPlusTree.combine` node. -/
def treeCombinePoly {n : Nat} (lin : List (ℚ × TreeLSPlusTree n))
    (lp ln : List (ℚ × Fin n × TreeLSPlusTree n)) (sq : List (ℚ × AffineForm n)) : QMLPoly n :=
  ((treeLinPoly lin).add (treeLiftPoly true lp)).add
    ((treeLiftPoly false ln).add (sqTermsPoly sq))

/-- Predicate asserting a `TreeLSPlusTree` is a valid `LS₊` derivation from `cnf`. -/
def TreeLSPlusTree.Valid {n : Nat} (cnf : CNF n) : TreeLSPlusTree n → Prop
  | .axiomClause c => c ∈ cnf
  | .axiomNonneg _ => True
  | .axiomUpper _ => True
  | .axiomOne => True
  | .combine lin lp ln sq target =>
      (∀ t ∈ lin, 0 ≤ t.1 ∧ t.2.Valid cnf) ∧
      (∀ t ∈ lp, 0 ≤ t.1 ∧ t.2.2.Valid cnf) ∧
      (∀ t ∈ ln, 0 ≤ t.1 ∧ t.2.2.Valid cnf) ∧
      (∀ t ∈ sq, 0 ≤ t.1) ∧
      (treeCombinePoly lin lp ln sq).Equiv target.toQMLPoly
termination_by t => t.size
decreasing_by
  all_goals
    dsimp only [TreeLSPlusTree.size]
    first
    | (have := mem_le_sumLin ‹_›; omega)
    | (have := mem_le_sumLift ‹_›; omega)

/-- Predicate asserting a `TreeLSPlusTree` uses only linear `LS` rules (`sq = []` everywhere). -/
def TreeLSPlusTree.IsLinearLS {n : Nat} : TreeLSPlusTree n → Prop
  | .axiomClause _ => True
  | .axiomNonneg _ => True
  | .axiomUpper _ => True
  | .axiomOne => True
  | .combine lin lp ln sq _ =>
      sq = [] ∧
      (∀ t ∈ lin, t.2.IsLinearLS) ∧
      (∀ t ∈ lp, t.2.2.IsLinearLS) ∧
      (∀ t ∈ ln, t.2.2.IsLinearLS)
termination_by t => t.size
decreasing_by
  all_goals
    dsimp only [TreeLSPlusTree.size]
    first
    | (have := mem_le_sumLin ‹_›; omega)
    | (have := mem_le_sumLift ‹_›; omega)

/-- Clean single-variable `LS₀` predicate: `sq = []`, all lifted variables at each node coincide,
and all children recursively satisfy `IsPureLS0`. -/
def TreeLSPlusTree.IsPureLS0 {n : Nat} : TreeLSPlusTree n → Prop
  | .axiomClause _ => True
  | .axiomNonneg _ => True
  | .axiomUpper _ => True
  | .axiomOne => True
  | .combine lin lp ln sq _ =>
      sq = [] ∧
      ((lp = [] ∧ ln = []) ∨ ∃ v : Fin n, (∀ t ∈ lp, t.2.1 = v) ∧ (∀ t ∈ ln, t.2.1 = v)) ∧
      (∀ t ∈ lin, t.2.IsPureLS0) ∧
      (∀ t ∈ lp, t.2.2.IsPureLS0) ∧
      (∀ t ∈ ln, t.2.2.IsPureLS0)
termination_by t => t.size
decreasing_by
  all_goals
    dsimp only [TreeLSPlusTree.size]
    first
    | (have := mem_le_sumLin ‹_›; omega)
    | (have := mem_le_sumLift ‹_›; omega)

private theorem ratSum_zero {α : Type} (xs : List α) : ratSum xs (fun _ => (0 : ℚ)) = 0 :=
  ratSum_zero_of_all fun _ _ => rfl

/-- Every `IsPureLS0` tree is also `IsLinearLS`. -/
theorem TreeLSPlusTree.isPureLS0_implies_isLinearLS {n : Nat} :
    ∀ t : TreeLSPlusTree n, t.IsPureLS0 → t.IsLinearLS
  | .axiomClause _, _ => by rw [TreeLSPlusTree.IsLinearLS]; trivial
  | .axiomNonneg _, _ => by rw [TreeLSPlusTree.IsLinearLS]; trivial
  | .axiomUpper _, _ => by rw [TreeLSPlusTree.IsLinearLS]; trivial
  | .axiomOne, _ => by rw [TreeLSPlusTree.IsLinearLS]; trivial
  | .combine lin lp ln sq target, h => by
      rw [TreeLSPlusTree.IsPureLS0] at h
      rw [TreeLSPlusTree.IsLinearLS]
      obtain ⟨hsq, _, hlin, hlp, hln⟩ := h
      exact ⟨hsq,
       fun t ht => isPureLS0_implies_isLinearLS t.2 (hlin t ht),
       fun t ht => isPureLS0_implies_isLinearLS t.2.2 (hlp t ht),
       fun t ht => isPureLS0_implies_isLinearLS t.2.2 (hln t ht)⟩
termination_by t => t.size
decreasing_by
  all_goals
    dsimp only [TreeLSPlusTree.size]
    first
    | (have := mem_le_sumLin ‹_›; omega)
    | (have := mem_le_sumLift ‹_›; omega)

/-- Bundled tree-like `LS₊` refutation of `cnf`. -/
structure TreeLSPlusProof {n : Nat} (cnf : CNF n) where
  -- Derivation tree.
  tree : TreeLSPlusTree n
  -- Tree validity relative to `cnf`.
  valid : tree.Valid cnf
  -- Root inequality is a syntactic contradiction `0ᵀ x ≥ d` with `d > 0`.
  contra : tree.conclusion.isContradiction = true

/-- Bundled tree-like linear `LS` refutation of `cnf` (no PSD square cuts). -/
structure TreeLSProof {n : Nat} (cnf : CNF n) extends TreeLSPlusProof cnf where
  -- Zero square cuts at every node.
  linear_only : tree.IsLinearLS

/-- Bundled tree-like `LS₀` refutation of `cnf` (single-variable lifts, no PSD square cuts). -/
structure TreeLS0Proof {n : Nat} (cnf : CNF n) extends TreeLSPlusProof cnf where
  -- Single-variable lift-and-project discipline at every node.
  ls0_only : tree.IsPureLS0

/-- Convert any `TreeLS0Proof` into a `TreeLSProof` with identical tree. -/
def TreeLS0Proof.toTreeLS {n : Nat} {cnf : CNF n} (π : TreeLS0Proof cnf) : TreeLSProof cnf :=
  ⟨π.toTreeLSPlusProof, π.tree.isPureLS0_implies_isLinearLS π.ls0_only⟩

/-- Moment evaluation of `treeLinPoly lin` on symmetric matrix `Y` with `Y 0 0 = 1`, `Y 0 i = y i`. -/
theorem evalMomentQ_treeLinPoly {n : Nat} {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ}
    (h0 : Y 0 0 = 1) (hrow : ∀ i : Fin n, Y 0 i.succ = y i)
    (lin : List (ℚ × TreeLSPlusTree n)) :
    evalMomentQ Y (treeLinPoly lin) =
      ratSum lin (fun t => t.1 * evalPointQ y t.2.conclusion.toQMLPoly) := by
  induction lin with
  | nil =>
      simp only [treeLinPoly, List.foldr_nil, ratSum_nil, evalMomentQ, QMLPoly.coeff_zero,
        zero_mul, ratSum_zero, add_zero]
  | cons t rest ih =>
      simp only [treeLinPoly, List.foldr_cons, ratSum_cons] at ih ⊢
      rw [evalMomentQ_add, evalMomentQ_scale, ih]
      have hdeg : qmlSemDeg t.2.conclusion.toQMLPoly ≤ 1 :=
        le_trans (qmlSemDeg_le_maxDeg _) t.2.conclusion.toQMLPoly_maxDeg_le
      rw [evalMomentQ_of_semDeg_le_one h0 hrow hdeg]

/-- Moment evaluation of `treeLiftPoly true lp` via normalized positive columns `colPos Y i`. -/
theorem evalMomentQ_treeLiftPoly_pos {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ} (hY : LSProtected K Y y)
    (lp : List (ℚ × Fin n × TreeLSPlusTree n)) :
    evalMomentQ Y (treeLiftPoly true lp) =
      ratSum lp (fun t =>
        if 0 < y t.2.1 then
          t.1 * (y t.2.1 * evalPointQ (colPos Y t.2.1) t.2.2.conclusion.toQMLPoly)
        else 0) := by
  have hcube := (lsProtected_mem_base hY).2
  induction lp with
  | nil =>
      simp only [treeLiftPoly, List.foldr_nil, ratSum_nil, evalMomentQ, QMLPoly.coeff_zero,
        zero_mul, ratSum_zero, add_zero]
  | cons t rest ih =>
      simp only [treeLiftPoly, List.foldr_cons, ratSum_cons] at ih ⊢
      rw [evalMomentQ_add, evalMomentQ_scale, ih]
      congr 1
      have hdeg : qmlSemDeg t.2.2.conclusion.toQMLPoly ≤ 1 :=
        le_trans (qmlSemDeg_le_maxDeg _) t.2.2.conclusion.toQMLPoly_maxDeg_le
      rw [evalMomentQ_liftLit_of_semDeg_le_one hY.symm hY.norm_zero hY.diag_eq ⟨t.2.1, true⟩ hdeg]
      simp only [↓reduceIte]
      by_cases hpos : 0 < y t.2.1
      · simp only [hpos, ↓reduceIte]
        have hy0 : Y 0 t.2.1.succ = y t.2.1 := (hY.diag_eq t.2.1).1
        have hne : y t.2.1 ≠ 0 := ne_of_gt hpos
        congr 1
        dsimp only [evalPointQ, colPos]
        rw [hy0, mul_add, ← ratSum_mul_left]
        congr 1
        refine ratSum_congr fun i _ => ?_
        field_simp [hne]
      · simp only [hpos, ↓reduceIte]
        have hyz : y t.2.1 = 0 := le_antisymm (le_of_not_gt hpos) (hcube t.2.1).1
        have hcol0 : Y 0 t.2.1.succ = 0 := by rw [(hY.diag_eq t.2.1).1, hyz]
        have hci : ∀ i : Fin n, Y i.succ t.2.1.succ = 0 := fun i => by
          have hb := (hY.col_pos t.2.1).2.1 i
          rw [hcol0] at hb
          linarith
        have hsum0 : ratSum (List.finRange n)
            (fun i => Y i.succ t.2.1.succ * t.2.2.conclusion.toQMLPoly.coeff (Monomial.var i)) = 0 :=
          ratSum_zero_of_all fun i _ => by simp [hci i]
        rw [hcol0, zero_mul, hsum0, add_zero, mul_zero]

/-- Moment evaluation of `treeLiftPoly false ln` via normalized negative columns `colNeg Y i`. -/
theorem evalMomentQ_treeLiftPoly_neg {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ} (hY : LSProtected K Y y)
    (ln : List (ℚ × Fin n × TreeLSPlusTree n)) :
    evalMomentQ Y (treeLiftPoly false ln) =
      ratSum ln (fun t =>
        if y t.2.1 < 1 then
          t.1 * ((1 - y t.2.1) * evalPointQ (colNeg Y t.2.1) t.2.2.conclusion.toQMLPoly)
        else 0) := by
  have hcube := (lsProtected_mem_base hY).2
  induction ln with
  | nil =>
      simp only [treeLiftPoly, List.foldr_nil, ratSum_nil, evalMomentQ, QMLPoly.coeff_zero,
        zero_mul, ratSum_zero, add_zero]
  | cons t rest ih =>
      simp only [treeLiftPoly, List.foldr_cons, ratSum_cons] at ih ⊢
      rw [evalMomentQ_add, evalMomentQ_scale, ih]
      congr 1
      have hdeg : qmlSemDeg t.2.2.conclusion.toQMLPoly ≤ 1 :=
        le_trans (qmlSemDeg_le_maxDeg _) t.2.2.conclusion.toQMLPoly_maxDeg_le
      rw [evalMomentQ_liftLit_of_semDeg_le_one hY.symm hY.norm_zero hY.diag_eq ⟨t.2.1, false⟩ hdeg]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : y t.2.1 < 1
      · simp only [hlt, ↓reduceIte]
        have hy0 : Y 0 t.2.1.succ = y t.2.1 := (hY.diag_eq t.2.1).1
        have hne : 1 - y t.2.1 ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
        congr 1
        dsimp only [evalPointQ, colNeg]
        rw [hy0, mul_add, ← ratSum_mul_left]
        congr 1
        refine ratSum_congr fun i _ => ?_
        field_simp [hne]
      · simp only [hlt, ↓reduceIte]
        have hy1 : y t.2.1 = 1 := le_antisymm (hcube t.2.1).2 (le_of_not_gt hlt)
        have hcol1 : 1 - Y 0 t.2.1.succ = 0 := by rw [(hY.diag_eq t.2.1).1, hy1, sub_self]
        have hci : ∀ i : Fin n, Y i.succ 0 - Y i.succ t.2.1.succ = 0 := fun i => by
          have hb := (hY.col_neg t.2.1).2.1 i
          rw [hcol1] at hb
          linarith
        have hsum0 : ratSum (List.finRange n)
            (fun i => (Y i.succ 0 - Y i.succ t.2.1.succ) *
              t.2.2.conclusion.toQMLPoly.coeff (Monomial.var i)) = 0 :=
          ratSum_zero_of_all fun i _ => by simp [hci i]
        rw [hcol1, zero_mul, hsum0, add_zero, mul_zero]

/-- Moment evaluation of `sqTermsPoly sq` is non-negative under any `PSDProtectionWitness`. -/
theorem evalMomentQ_sqTermsPoly_nonneg {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ} (hY : PSDProtectionWitness K Y y)
    {sq : List (ℚ × AffineForm n)} (hsq : ∀ t ∈ sq, 0 ≤ t.1) :
    0 ≤ evalMomentQ Y (sqTermsPoly sq) := by
  induction sq with
  | nil =>
      simp only [sqTermsPoly, List.foldr_nil, evalMomentQ, QMLPoly.coeff_zero, zero_mul,
        ratSum_zero, add_zero]
      exact le_refl 0
  | cons t rest ih =>
      simp only [sqTermsPoly, List.foldr_cons]
      rw [evalMomentQ_add, evalMomentQ_scale]
      have hsq_nn : 0 ≤ evalMomentQ Y (sqCutMod01 t.2) := by
        rw [evalMomentQ_eq_of_equiv Y (sqCutMod01_equiv t.2)]
        rw [evalMomentQ_sq_eq_quadForm hY.symm hY.norm_zero hY.diag_eq
          (le_trans (qmlSemDeg_le_maxDeg _) t.2.toQMLPoly_maxDeg_le)]
        exact hY.psd _
      exact add_nonneg (mul_nonneg (hsq t List.mem_cons_self) hsq_nn)
        (ih fun u hu => hsq u (List.mem_cons_of_mem _ hu))

private theorem exists_neg_of_ratSum_neg {α : Type} {xs : List α} {f : α → ℚ}
    (h : ratSum xs f < 0) : ∃ x ∈ xs, f x < 0 := by
  induction xs with
  | nil => rw [ratSum_nil] at h; exact False.elim (lt_irrefl (0 : ℚ) h)
  | cons x rest ih =>
      rw [ratSum_cons] at h
      by_cases hx : f x < 0
      · exact ⟨x, List.mem_cons_self, hx⟩
      · have hrest : ratSum rest f < 0 := by linarith
        obtain ⟨y, hy, hfy⟩ := ih hrest
        exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

/-- **Exact Single-Step Geometric Branching for `LS₊` (`lsPlus_singleStep_branch_violation`):**
If `PSDProtectionWitness K Y y` and `y` violates the linear target of a valid `combine` step,
then either an unlifted child is violated at `y`, or a positive-lifted child `(c, i, ch)` has
`0 < y i` and is violated at `colPos Y i ∈ K`, or a negative-lifted child `(c, i, ch)` has
`y i < 1` and is violated at `colNeg Y i ∈ K`. -/
theorem lsPlus_singleStep_branch_violation {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ} (hY : PSDProtectionWitness K Y y)
    {lin : List (ℚ × TreeLSPlusTree n)}
    {lp ln : List (ℚ × Fin n × TreeLSPlusTree n)}
    {sq : List (ℚ × AffineForm n)} {target : QLineq n}
    (hlin : ∀ t ∈ lin, 0 ≤ t.1) (hlp : ∀ t ∈ lp, 0 ≤ t.1)
    (hln : ∀ t ∈ ln, 0 ≤ t.1) (hsq : ∀ t ∈ sq, 0 ≤ t.1)
    (heq : (treeCombinePoly lin lp ln sq).Equiv target.toQMLPoly)
    (hviol : evalPointQ y target.toQMLPoly < 0) :
    (∃ t ∈ lin, evalPointQ y t.2.conclusion.toQMLPoly < 0) ∨
    (∃ t ∈ lp, 0 < y t.2.1 ∧ K (colPos Y t.2.1) ∧
      evalPointQ (colPos Y t.2.1) t.2.2.conclusion.toQMLPoly < 0) ∨
    (∃ t ∈ ln, y t.2.1 < 1 ∧ K (colNeg Y t.2.1) ∧
      evalPointQ (colNeg Y t.2.1) t.2.2.conclusion.toQMLPoly < 0) := by
  have hdeg : qmlSemDeg target.toQMLPoly ≤ 1 :=
    le_trans (qmlSemDeg_le_maxDeg _) target.toQMLPoly_maxDeg_le
  have hmom : evalMomentQ Y (treeCombinePoly lin lp ln sq) < 0 := by
    rw [evalMomentQ_eq_of_equiv Y heq,
      evalMomentQ_of_semDeg_le_one hY.norm_zero (fun i => (hY.diag_eq i).1) hdeg]
    exact hviol
  dsimp only [treeCombinePoly] at hmom
  rw [evalMomentQ_add, evalMomentQ_add, evalMomentQ_add] at hmom
  have hsq_nn := evalMomentQ_sqTermsPoly_nonneg hY hsq
  have hsum_neg : evalMomentQ Y (treeLinPoly lin) + evalMomentQ Y (treeLiftPoly true lp) +
      evalMomentQ Y (treeLiftPoly false ln) < 0 := by linarith
  by_cases h1 : evalMomentQ Y (treeLinPoly lin) < 0
  · left
    rw [evalMomentQ_treeLinPoly hY.norm_zero (fun i => (hY.diag_eq i).1)] at h1
    obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h1
    have hlt : evalPointQ y t.2.conclusion.toQMLPoly < 0 := by
      by_contra hge
      have hge' : 0 ≤ evalPointQ y t.2.conclusion.toQMLPoly := le_of_not_gt hge
      exact absurd (mul_nonneg (hlin t ht) hge') (not_le_of_gt hneg)
    exact ⟨t, ht, hlt⟩
  · by_cases h2 : evalMomentQ Y (treeLiftPoly true lp) < 0
    · right; left
      rw [evalMomentQ_treeLiftPoly_pos hY.toLSProtected] at h2
      obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h2
      by_cases hpos : 0 < y t.2.1
      · simp only [hpos, ↓reduceIte] at hneg
        have hlt : evalPointQ (colPos Y t.2.1) t.2.2.conclusion.toQMLPoly < 0 := by
          by_contra hge
          have hge' : 0 ≤ evalPointQ (colPos Y t.2.1) t.2.2.conclusion.toQMLPoly := le_of_not_gt hge
          exact absurd (mul_nonneg (hlp t ht) (mul_nonneg (le_of_lt hpos) hge')) (not_le_of_gt hneg)
        exact ⟨t, ht, hpos, (lsProtected_colPos hY.toLSProtected hpos).1, hlt⟩
      · simp only [hpos, ↓reduceIte] at hneg
        exact False.elim (lt_irrefl (0 : ℚ) hneg)
    · right; right
      have h3 : evalMomentQ Y (treeLiftPoly false ln) < 0 := by linarith
      rw [evalMomentQ_treeLiftPoly_neg hY.toLSProtected] at h3
      obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h3
      by_cases hlt1 : y t.2.1 < 1
      · simp only [hlt1, ↓reduceIte] at hneg
        have hlt : evalPointQ (colNeg Y t.2.1) t.2.2.conclusion.toQMLPoly < 0 := by
          by_contra hge
          have hge' : 0 ≤ evalPointQ (colNeg Y t.2.1) t.2.2.conclusion.toQMLPoly := le_of_not_gt hge
          exact absurd (mul_nonneg (hln t ht) (mul_nonneg (sub_nonneg.mpr (le_of_lt hlt1)) hge'))
            (not_le_of_gt hneg)
        exact ⟨t, ht, hlt1, (lsProtected_colNeg hY.toLSProtected hlt1).1, hlt⟩
      · simp only [hlt1, ↓reduceIte] at hneg
        exact False.elim (lt_irrefl (0 : ℚ) hneg)

/-- **Exact Single-Step Geometric Branching for Linear `LS` (`ls_singleStep_branch_violation`):**
Identical branching theorem under `LSProtected K Y y` without PSD whenever `sq = []`. -/
theorem ls_singleStep_branch_violation {n : Nat} {K : (Fin n → ℚ) → Prop}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ} (hY : LSProtected K Y y)
    {lin : List (ℚ × TreeLSPlusTree n)}
    {lp ln : List (ℚ × Fin n × TreeLSPlusTree n)} {target : QLineq n}
    (hlin : ∀ t ∈ lin, 0 ≤ t.1) (hlp : ∀ t ∈ lp, 0 ≤ t.1) (hln : ∀ t ∈ ln, 0 ≤ t.1)
    (heq : (treeCombinePoly lin lp ln []).Equiv target.toQMLPoly)
    (hviol : evalPointQ y target.toQMLPoly < 0) :
    (∃ t ∈ lin, evalPointQ y t.2.conclusion.toQMLPoly < 0) ∨
    (∃ t ∈ lp, 0 < y t.2.1 ∧ K (colPos Y t.2.1) ∧
      evalPointQ (colPos Y t.2.1) t.2.2.conclusion.toQMLPoly < 0) ∨
    (∃ t ∈ ln, y t.2.1 < 1 ∧ K (colNeg Y t.2.1) ∧
      evalPointQ (colNeg Y t.2.1) t.2.2.conclusion.toQMLPoly < 0) := by
  have hdeg : qmlSemDeg target.toQMLPoly ≤ 1 :=
    le_trans (qmlSemDeg_le_maxDeg _) target.toQMLPoly_maxDeg_le
  have hmom : evalMomentQ Y (treeCombinePoly lin lp ln []) < 0 := by
    rw [evalMomentQ_eq_of_equiv Y heq,
      evalMomentQ_of_semDeg_le_one hY.norm_zero (fun i => (hY.diag_eq i).1) hdeg]
    exact hviol
  dsimp only [treeCombinePoly, sqTermsPoly, List.foldr_nil] at hmom
  rw [evalMomentQ_add, evalMomentQ_add, evalMomentQ_add] at hmom
  have hzero : evalMomentQ Y (QMLPoly.zero n) = 0 := by
    simp only [evalMomentQ, QMLPoly.coeff_zero, zero_mul, ratSum_zero, add_zero]
  rw [hzero, add_zero] at hmom
  by_cases h1 : evalMomentQ Y (treeLinPoly lin) < 0
  · left
    rw [evalMomentQ_treeLinPoly hY.norm_zero (fun i => (hY.diag_eq i).1)] at h1
    obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h1
    have hlt : evalPointQ y t.2.conclusion.toQMLPoly < 0 := by
      by_contra hge
      exact absurd (mul_nonneg (hlin t ht) (le_of_not_gt hge)) (not_le_of_gt hneg)
    exact ⟨t, ht, hlt⟩
  · by_cases h2 : evalMomentQ Y (treeLiftPoly true lp) < 0
    · right; left
      rw [evalMomentQ_treeLiftPoly_pos hY] at h2
      obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h2
      by_cases hpos : 0 < y t.2.1
      · simp only [hpos, ↓reduceIte] at hneg
        have hlt : evalPointQ (colPos Y t.2.1) t.2.2.conclusion.toQMLPoly < 0 := by
          by_contra hge
          exact absurd (mul_nonneg (hlp t ht) (mul_nonneg (le_of_lt hpos) (le_of_not_gt hge)))
            (not_le_of_gt hneg)
        exact ⟨t, ht, hpos, (lsProtected_colPos hY hpos).1, hlt⟩
      · simp only [hpos, ↓reduceIte] at hneg; exact False.elim (lt_irrefl (0 : ℚ) hneg)
    · right; right
      have h3 : evalMomentQ Y (treeLiftPoly false ln) < 0 := by linarith
      rw [evalMomentQ_treeLiftPoly_neg hY] at h3
      obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h3
      by_cases hlt1 : y t.2.1 < 1
      · simp only [hlt1, ↓reduceIte] at hneg
        have hlt : evalPointQ (colNeg Y t.2.1) t.2.2.conclusion.toQMLPoly < 0 := by
          by_contra hge
          exact absurd
            (mul_nonneg (hln t ht) (mul_nonneg (sub_nonneg.mpr (le_of_lt hlt1)) (le_of_not_gt hge)))
            (not_le_of_gt hneg)
        exact ⟨t, ht, hlt1, (lsProtected_colNeg hY hlt1).1, hlt⟩
      · simp only [hlt1, ↓reduceIte] at hneg; exact False.elim (lt_irrefl (0 : ℚ) hneg)

/-- Evaluate `evalPointQ` of a single-variable `LS₀` combination at `z` with `z v ∈ {0, 1}`:
because `x_v (1 - x_v) = 0`, setting `x_v = b ∈ {0, 1}` eliminates the opposite lift branch. -/
theorem evalPointQ_treeCombine_at_fixed_var {n : Nat} {v : Fin n}
    {lin : List (ℚ × TreeLSPlusTree n)}
    {lp ln : List (ℚ × Fin n × TreeLSPlusTree n)} {target : QLineq n}
    (hlp_v : ∀ t ∈ lp, t.2.1 = v) (hln_v : ∀ t ∈ ln, t.2.1 = v)
    (heq : (treeCombinePoly lin lp ln []).Equiv target.toQMLPoly)
    (z : Fin n → ℚ) :
    (z v = 0 → evalPointQ z target.toQMLPoly =
      ratSum lin (fun t => t.1 * evalPointQ z t.2.conclusion.toQMLPoly) +
      ratSum ln (fun t => t.1 * evalPointQ z t.2.2.conclusion.toQMLPoly)) ∧
    (z v = 1 → evalPointQ z target.toQMLPoly =
      ratSum lin (fun t => t.1 * evalPointQ z t.2.conclusion.toQMLPoly) +
      ratSum lp (fun t => t.1 * evalPointQ z t.2.2.conclusion.toQMLPoly)) := by
  have heval_bool : ∀ (b : Bool) (a : Assignment n), a v = b →
      target.toQMLPoly.evalQ a =
        ratSum lin (fun t => t.1 * t.2.conclusion.toQMLPoly.evalQ a) +
        (if b then ratSum lp (fun t => t.1 * t.2.2.conclusion.toQMLPoly.evalQ a)
         else ratSum ln (fun t => t.1 * t.2.2.conclusion.toQMLPoly.evalQ a)) := by
    intro b a hav
    rw [← QMLPoly.evalQ_eq_of_equiv heq]
    dsimp only [treeCombinePoly, sqTermsPoly, List.foldr_nil]
    rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_zero, add_zero]
    have hlin_ev : ∀ xs : List (ℚ × TreeLSPlusTree n), (treeLinPoly xs).evalQ a =
        ratSum xs (fun t => t.1 * t.2.conclusion.toQMLPoly.evalQ a) := by
      intro xs
      induction xs with
      | nil => simp [treeLinPoly, ratSum_nil]
      | cons t rest ih =>
          change ((t.2.conclusion.toQMLPoly.scale t.1).add (treeLinPoly rest)).evalQ a = _
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, ratSum_cons, ih]
    have hlp_ev : ∀ xs : List (ℚ × Fin n × TreeLSPlusTree n), (∀ t ∈ xs, t.2.1 = v) →
        (treeLiftPoly true xs).evalQ a =
        if b then ratSum xs (fun t => t.1 * t.2.2.conclusion.toQMLPoly.evalQ a) else 0 := by
      intro xs hxv
      induction xs with
      | nil => simp [treeLiftPoly, ratSum_nil]
      | cons t rest ih =>
          have htv : t.2.1 = v := hxv t List.mem_cons_self
          have ih' := ih (fun u hu => hxv u (List.mem_cons_of_mem _ hu))
          change ((((QMLPoly.ofLit ⟨t.2.1, true⟩).mul t.2.2.conclusion.toQMLPoly).scale t.1).add
            (treeLiftPoly true rest)).evalQ a = _
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, ih']
          have hlit : (QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ a = if b then 1 else 0 := by
            rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
            simp only [Lit.eval, htv, hav]; cases b <;> rfl
          rw [hlit]; cases b <;> simp [ratSum_cons]
    have hln_ev : ∀ xs : List (ℚ × Fin n × TreeLSPlusTree n), (∀ t ∈ xs, t.2.1 = v) →
        (treeLiftPoly false xs).evalQ a =
        if b then 0 else ratSum xs (fun t => t.1 * t.2.2.conclusion.toQMLPoly.evalQ a) := by
      intro xs hxv
      induction xs with
      | nil => simp [treeLiftPoly, ratSum_nil]
      | cons t rest ih =>
          have htv : t.2.1 = v := hxv t List.mem_cons_self
          have ih' := ih (fun u hu => hxv u (List.mem_cons_of_mem _ hu))
          change ((((QMLPoly.ofLit ⟨t.2.1, false⟩).mul t.2.2.conclusion.toQMLPoly).scale t.1).add
            (treeLiftPoly false rest)).evalQ a = _
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, ih']
          have hlit : (QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ a = if b then 0 else 1 := by
            rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
            simp only [Lit.eval, htv, hav]; cases b <;> rfl
          rw [hlit]; cases b <;> simp [ratSum_cons]
    rw [hlin_ev lin, hlp_ev lp hlp_v, hln_ev ln hln_v]
    cases b <;> simp
  have hlin_comb : ∀ (b : Bool),
      let rhsPoly : QMLPoly n :=
        (treeLinPoly lin).add (if b then treeLinPoly (lp.map fun t => (t.1, t.2.2))
          else treeLinPoly (ln.map fun t => (t.1, t.2.2)))
      let diff : QMLPoly n := target.toQMLPoly.add (rhsPoly.scale (-1))
      (∀ a : Assignment n, a v = b → diff.evalQ a = 0) →
      ∀ z : Fin n → ℚ, z v = (if b then 1 else 0) →
        evalPointQ z target.toQMLPoly = evalPointQ z rhsPoly := by
    intro b rhsPoly diff hdiff z hzv
    have hdeg_lin : ∀ xs : List (ℚ × TreeLSPlusTree n), (treeLinPoly xs).maxDeg ≤ 1 := by
      intro xs
      induction xs with
      | nil => simp [treeLinPoly]
      | cons t rest ih =>
          simp only [treeLinPoly, List.foldr_cons]
          exact le_trans (QMLPoly.maxDeg_add_le _ _)
            (max_le (le_trans (QMLPoly.maxDeg_scale_le _ _) t.2.conclusion.toQMLPoly_maxDeg_le) ih)
    have hdeg_rhs : rhsPoly.maxDeg ≤ 1 := by
      dsimp only [rhsPoly]
      refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (hdeg_lin lin) ?_)
      cases b <;> exact hdeg_lin _
    have hdeg_diff : qmlSemDeg diff ≤ 1 := by
      refine le_trans (qmlSemDeg_le_maxDeg _) ?_
      dsimp only [diff]
      exact le_trans (QMLPoly.maxDeg_add_le _ _)
        (max_le target.toQMLPoly_maxDeg_le (le_trans (QMLPoly.maxDeg_scale_le _ _) hdeg_rhs))
    have haff := qmlPoly_semDeg_le_one_equiv_affineForm hdeg_diff
    let f := AffineForm.ofQMLPoly diff
    let a0 : Assignment n := fun w => if w = v then b else false
    have ha0v : a0 v = b := by simp [a0]
    have hf0 : f.evalQ a0 = 0 := by
      rw [← AffineForm.toQMLPoly_evalQ, ← QMLPoly.evalQ_eq_of_equiv haff]
      exact hdiff a0 ha0v
    have hite_sum : ∀ (xs : List (Fin n)) (u : Fin n) (val : ℚ), xs.Nodup → u ∈ xs →
        ratSum xs (fun i => if i = u then val else 0) = val := by
      intro xs u val hnd hm
      induction xs with
      | nil => cases hm
      | cons a us ihu =>
          obtain ⟨han, hus⟩ := List.nodup_cons.mp hnd
          rw [ratSum_cons]
          rcases List.mem_cons.mp hm with rfl | hmu
          · rw [ratSum_zero_of_all fun x hx => by
              have hne : x ≠ u := fun e => han (e ▸ hx); simp [hne], add_zero]; simp
          · have hne : a ≠ u := fun e => han (e ▸ hmu)
            simp [hne, ihu hus hmu]
    have hcoeff_ne : ∀ w : Fin n, w ≠ v → f.coeff w = 0 := by
      intro w hwv
      let aw : Assignment n := fun u => if u = w then true else a0 u
      have hawv : aw v = b := by simp [aw, hwv.symm, a0]
      have hfw : f.evalQ aw = 0 := by
        rw [← AffineForm.toQMLPoly_evalQ, ← QMLPoly.evalQ_eq_of_equiv haff]
        exact hdiff aw hawv
      have hsub : f.evalQ aw - f.evalQ a0 = f.coeff w := by
        dsimp only [AffineForm.evalQ]
        have hdiff_sum : ratSum (List.finRange n) (fun i => if aw i then f.coeff i else 0) -
            ratSum (List.finRange n) (fun i => if a0 i then f.coeff i else 0) =
            ratSum (List.finRange n) (fun i => if i = w then f.coeff w else 0) := by
          have h1 : ratSum (List.finRange n) (fun i => if aw i then f.coeff i else 0) =
              ratSum (List.finRange n) (fun i =>
                (if a0 i then f.coeff i else 0) + (if i = w then f.coeff w else 0)) := by
            refine ratSum_congr fun i _ => ?_
            by_cases hiw : i = w
            · subst hiw; simp [aw, a0, hwv]
            · simp [aw, hiw]
          rw [h1, ratSum_add]; ring
        have hit := hite_sum (List.finRange n) w (f.coeff w)
          (List.nodup_finRange n) (List.mem_finRange w)
        linarith
      linarith
    have hf_ev_z : f.evalPoint z = 0 := by
      dsimp only [AffineForm.evalPoint]
      have hconst_rel : f.const + (if b then f.coeff v else 0) = 0 := by
        have hsum_a0 : ratSum (List.finRange n) (fun i => if a0 i then f.coeff i else 0) =
            if b then f.coeff v else 0 := by
          have hcon : ratSum (List.finRange n) (fun i => if a0 i then f.coeff i else 0) =
              ratSum (List.finRange n) (fun i => if i = v then (if b then f.coeff v else 0) else 0) :=
            ratSum_congr fun i _ => by
              by_cases hiv : i = v
              · subst hiv; simp [a0]
              · simp [a0, hiv]
          rw [hcon]
          exact hite_sum (List.finRange n) v _ (List.nodup_finRange n) (List.mem_finRange v)
        dsimp only [AffineForm.evalQ] at hf0
        linarith
      have hsum_z : ratSum (List.finRange n) (fun i => f.coeff i * z i) =
          f.coeff v * z v := by
        have hcon : ratSum (List.finRange n) (fun i => f.coeff i * z i) =
            ratSum (List.finRange n) (fun i => if i = v then f.coeff v * z v else 0) :=
          ratSum_congr fun i _ => by
            by_cases hiv : i = v
            · subst hiv; simp
            · simp [hiv, hcoeff_ne i hiv]
        rw [hcon]
        exact hite_sum (List.finRange n) v _ (List.nodup_finRange n) (List.mem_finRange v)
      rw [hsum_z, hzv]
      cases b <;> simp at hconst_rel ⊢ <;> linarith
    have hdiff_z : evalPointQ z diff = 0 := by
      rw [evalPointQ_eq_of_equiv z haff, evalPointQ_affineForm_toQMLPoly]
      exact hf_ev_z
    dsimp only [diff] at hdiff_z
    rw [evalPointQ_add, evalPointQ_scale] at hdiff_z
    linarith
  have hev_lin : ∀ xs : List (ℚ × TreeLSPlusTree n),
      evalPointQ z (treeLinPoly xs) =
        ratSum xs (fun t => t.1 * evalPointQ z t.2.conclusion.toQMLPoly) := by
    intro xs
    induction xs with
    | nil => simp [treeLinPoly, evalPointQ, ratSum_nil, ratSum_zero]
    | cons t rest ih =>
        dsimp only [treeLinPoly] at ih ⊢
        rw [List.foldr_cons, evalPointQ_add, evalPointQ_scale, ratSum_cons, ih]
  have hev_lin_evalQ : ∀ (xs : List (ℚ × TreeLSPlusTree n)) (a : Assignment n),
      (treeLinPoly xs).evalQ a =
        ratSum xs (fun t => t.1 * t.2.conclusion.toQMLPoly.evalQ a) := by
    intro xs a
    induction xs with
    | nil => simp [treeLinPoly, ratSum_nil]
    | cons t rest ih =>
        dsimp only [treeLinPoly] at ih ⊢
        rw [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, ratSum_cons, ih]
  refine ⟨fun hz0 => ?_, fun hz1 => ?_⟩
  · have hstep := hlin_comb false (fun a hav => by
      simp only [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, hev_lin_evalQ, ratSum_map,
        Bool.false_eq_true, ↓reduceIte]
      have h1 := heval_bool false a hav
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      linarith) z (by simpa using hz0)
    rw [hstep, evalPointQ_add]
    simp only [Bool.false_eq_true, ↓reduceIte, hev_lin, ratSum_map]
  · have hstep := hlin_comb true (fun a hav => by
      simp only [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, hev_lin_evalQ, ratSum_map, ↓reduceIte]
      have h1 := heval_bool true a hav
      simp only [↓reduceIte] at h1
      linarith) z (by simpa using hz1)
    rw [hstep, evalPointQ_add]
    simp only [↓reduceIte, hev_lin, ratSum_map]

/-- Linearity of `evalPointQ` on convex combinations of two points. -/
theorem evalPointQ_convex {n : Nat} (p : QMLPoly n) (w : ℚ) (y₀ y₁ : Fin n → ℚ) :
    evalPointQ (fun i => (1 - w) * y₀ i + w * y₁ i) p =
      (1 - w) * evalPointQ y₀ p + w * evalPointQ y₁ p := by
  dsimp only [evalPointQ]
  have hsum : ratSum (List.finRange n)
      (fun i => p.coeff (Monomial.var i) * ((1 - w) * y₀ i + w * y₁ i)) =
      (1 - w) * ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * y₀ i) +
      w * ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * y₁ i) := by
    rw [← ratSum_mul_left, ← ratSum_mul_left, ← ratSum_add]
    exact ratSum_congr fun i _ => by ring
  rw [hsum]; ring

/-- **Exact Single-Step Geometric Branching for `LS₀` (`ls0_singleStep_branch_violation`):**
If `LS0Protected K x v` and `x` violates the linear target of a valid `LS₀` step on variable `v`,
then either an unlifted child is violated at `x` (or `y₀`/`y₁` in `K`), or a positive-lifted child
is violated at `y₁ ∈ K` (`y₁ v = 1`), or a negative-lifted child is violated at `y₀ ∈ K`
(`y₀ v = 0`). -/
theorem ls0_singleStep_branch_violation {n : Nat} {K : (Fin n → ℚ) → Prop}
    {x : Fin n → ℚ} {v : Fin n} (hprot : LS0Protected K x v)
    {lin : List (ℚ × TreeLSPlusTree n)}
    {lp ln : List (ℚ × Fin n × TreeLSPlusTree n)} {target : QLineq n}
    (hlin : ∀ t ∈ lin, 0 ≤ t.1) (hlp : ∀ t ∈ lp, 0 ≤ t.1) (hln : ∀ t ∈ ln, 0 ≤ t.1)
    (hlp_v : ∀ t ∈ lp, t.2.1 = v) (hln_v : ∀ t ∈ ln, t.2.1 = v)
    (heq : (treeCombinePoly lin lp ln []).Equiv target.toQMLPoly)
    (hviol : evalPointQ x target.toQMLPoly < 0) :
    ∃ z : Fin n → ℚ, K z ∧
      ((∃ t ∈ lin, evalPointQ z t.2.conclusion.toQMLPoly < 0) ∨
       (z v = 1 ∧ ∃ t ∈ lp, evalPointQ z t.2.2.conclusion.toQMLPoly < 0) ∨
       (z v = 0 ∧ ∃ t ∈ ln, evalPointQ z t.2.2.conclusion.toQMLPoly < 0)) := by
  rcases eq_or_lt_of_le (hprot.in_cube v).1 with hx0 | hxpos
  · have hx0' : x v = 0 := hx0.symm
    have hev := (evalPointQ_treeCombine_at_fixed_var hlp_v hln_v heq x).1 hx0'
    rw [hev] at hviol
    by_cases h1 : ratSum lin (fun t => t.1 * evalPointQ x t.2.conclusion.toQMLPoly) < 0
    · obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h1
      have hlt : evalPointQ x t.2.conclusion.toQMLPoly < 0 := by
        by_contra hge; exact absurd (mul_nonneg (hlin t ht) (le_of_not_gt hge)) (not_le_of_gt hneg)
      exact ⟨x, hprot.mem_base, Or.inl ⟨t, ht, hlt⟩⟩
    · have h2 : ratSum ln (fun t => t.1 * evalPointQ x t.2.2.conclusion.toQMLPoly) < 0 := by
        linarith
      obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h2
      have hlt : evalPointQ x t.2.2.conclusion.toQMLPoly < 0 := by
        by_contra hge; exact absurd (mul_nonneg (hln t ht) (le_of_not_gt hge)) (not_le_of_gt hneg)
      exact ⟨x, hprot.mem_base, Or.inr (Or.inr ⟨hx0', t, ht, hlt⟩)⟩
  · rcases eq_or_lt_of_le (hprot.in_cube v).2 with hx1 | hxlt1
    · have hev := (evalPointQ_treeCombine_at_fixed_var hlp_v hln_v heq x).2 hx1
      rw [hev] at hviol
      by_cases h1 : ratSum lin (fun t => t.1 * evalPointQ x t.2.conclusion.toQMLPoly) < 0
      · obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h1
        have hlt : evalPointQ x t.2.conclusion.toQMLPoly < 0 := by
          by_contra hge; exact absurd (mul_nonneg (hlin t ht) (le_of_not_gt hge)) (not_le_of_gt hneg)
        exact ⟨x, hprot.mem_base, Or.inl ⟨t, ht, hlt⟩⟩
      · have h2 : ratSum lp (fun t => t.1 * evalPointQ x t.2.2.conclusion.toQMLPoly) < 0 := by
          linarith
        obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h2
        have hlt : evalPointQ x t.2.2.conclusion.toQMLPoly < 0 := by
          by_contra hge; exact absurd (mul_nonneg (hlp t ht) (le_of_not_gt hge)) (not_le_of_gt hneg)
        exact ⟨x, hprot.mem_base, Or.inr (Or.inl ⟨hx1, t, ht, hlt⟩)⟩
    · obtain ⟨y₁, hy₁K, hy₁v, hrest⟩ := hprot.pos_branch hxpos
      obtain ⟨y₀, hy₀K, hy₀v, hconv⟩ := hrest hxlt1
      have hxfun : x = fun i => (1 - x v) * y₀ i + x v * y₁ i := funext hconv
      have hsplit : evalPointQ x target.toQMLPoly =
          (1 - x v) * evalPointQ y₀ target.toQMLPoly + x v * evalPointQ y₁ target.toQMLPoly := by
        conv_lhs => rw [hxfun]
        exact evalPointQ_convex target.toQMLPoly (x v) y₀ y₁
      rw [hsplit] at hviol
      by_cases hy0_neg : evalPointQ y₀ target.toQMLPoly < 0
      · have hev := (evalPointQ_treeCombine_at_fixed_var hlp_v hln_v heq y₀).1 hy₀v
        rw [hev] at hy0_neg
        by_cases h1 : ratSum lin (fun t => t.1 * evalPointQ y₀ t.2.conclusion.toQMLPoly) < 0
        · obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h1
          have hlt : evalPointQ y₀ t.2.conclusion.toQMLPoly < 0 := by
            by_contra hge; exact absurd (mul_nonneg (hlin t ht) (le_of_not_gt hge)) (not_le_of_gt hneg)
          exact ⟨y₀, hy₀K, Or.inl ⟨t, ht, hlt⟩⟩
        · have h2 : ratSum ln (fun t => t.1 * evalPointQ y₀ t.2.2.conclusion.toQMLPoly) < 0 := by
            linarith
          obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h2
          have hlt : evalPointQ y₀ t.2.2.conclusion.toQMLPoly < 0 := by
            by_contra hge; exact absurd (mul_nonneg (hln t ht) (le_of_not_gt hge)) (not_le_of_gt hneg)
          exact ⟨y₀, hy₀K, Or.inr (Or.inr ⟨hy₀v, t, ht, hlt⟩)⟩
      · have hy1_neg : evalPointQ y₁ target.toQMLPoly < 0 := by
          have h0ge : 0 ≤ (1 - x v) * evalPointQ y₀ target.toQMLPoly :=
            mul_nonneg (sub_nonneg.mpr (le_of_lt hxlt1)) (le_of_not_gt hy0_neg)
          have h1lt : x v * evalPointQ y₁ target.toQMLPoly < 0 := by linarith
          by_contra hge
          exact absurd (mul_nonneg (le_of_lt hxpos) (le_of_not_gt hge)) (not_le_of_gt h1lt)
        have hev := (evalPointQ_treeCombine_at_fixed_var hlp_v hln_v heq y₁).2 hy₁v
        rw [hev] at hy1_neg
        by_cases h1 : ratSum lin (fun t => t.1 * evalPointQ y₁ t.2.conclusion.toQMLPoly) < 0
        · obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h1
          have hlt : evalPointQ y₁ t.2.conclusion.toQMLPoly < 0 := by
            by_contra hge; exact absurd (mul_nonneg (hlin t ht) (le_of_not_gt hge)) (not_le_of_gt hneg)
          exact ⟨y₁, hy₁K, Or.inl ⟨t, ht, hlt⟩⟩
        · have h2 : ratSum lp (fun t => t.1 * evalPointQ y₁ t.2.2.conclusion.toQMLPoly) < 0 := by
            linarith
          obtain ⟨t, ht, hneg⟩ := exists_neg_of_ratSum_neg h2
          have hlt : evalPointQ y₁ t.2.2.conclusion.toQMLPoly < 0 := by
            by_contra hge; exact absurd (mul_nonneg (hlp t ht) (le_of_not_gt hge)) (not_le_of_gt hneg)
          exact ⟨y₁, hy₁K, Or.inr (Or.inl ⟨hy₁v, t, ht, hlt⟩)⟩

private theorem le_listNatMax_of_mem {α : Type} {f : α → Nat} {xs : List α} {x : α} (hx : x ∈ xs) :
    f x ≤ listNatMax f xs := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      dsimp only [listNatMax]
      rcases List.mem_cons.mp hx with rfl | hmr
      · exact le_max_left _ _
      · exact le_trans (ih hmr) (le_max_right _ _)

/-- **Round Soundness of `TreeLSPlusTree` against `LSPlusMatPolytope r` (`N₊^r`):**
Every valid `TreeLSPlusTree` of lift-depth `t.rounds ≤ r` evaluates non-negatively on every
`x ∈ LSPlusMatPolytope r (cnfToPolySystem cnf)`. -/
theorem treeLSPlusTree_sound_lsPlusMatPolytope {n : Nat} {cnf : CNF n}
    (t : TreeLSPlusTree n) (hv : t.Valid cnf) :
    ∀ {r : Nat} {x : Fin n → ℚ}, t.rounds ≤ r →
      LSPlusMatPolytope r (cnfToPolySystem cnf) x →
      0 ≤ evalPointQ x t.conclusion.toQMLPoly := by
  match t with
  | .axiomClause c =>
      intro r x _ hx
      rw [TreeLSPlusTree.Valid] at hv
      exact fracSol_evalPointQ_ofClause (lsPlusMatPolytope_mono_le (Nat.zero_le r) _ x hx) hv
  | .axiomNonneg v =>
      intro r x _ hx
      exact (inUnitCube_evalPointQ_box (lsPlusMatPolytope_inUnitCube r _ x hx) v).1
  | .axiomUpper v =>
      intro r x _ hx
      exact (inUnitCube_evalPointQ_box (lsPlusMatPolytope_inUnitCube r _ x hx) v).2.1
  | .axiomOne =>
      intro r x _ _
      dsimp only [TreeLSPlusTree.conclusion]
      rw [qLineq_toQMLPoly_evalPointQ]
      dsimp only [QLineq.evalLHS, QLineq.one]
      have hqz : ∀ xs : List (Fin n), qSum xs (fun w => (0 : ℚ) * x w) = 0 := by
        intro xs; induction xs with | nil => rfl | cons u us ih =>
          change (0 : ℚ) * x u + qSum us (fun w => (0 : ℚ) * x w) = 0; rw [zero_mul, zero_add, ih]
      rw [hqz]; norm_num
  | .combine lin lp ln sq target =>
      intro r x hr hx
      rw [TreeLSPlusTree.Valid] at hv
      obtain ⟨hlin, hlp, hln, hsq, heq⟩ := hv
      by_cases hr0 : r = 0
      · subst hr0
        have hr_eq : (TreeLSPlusTree.combine lin lp ln sq target).rounds = 0 := Nat.le_zero.mp hr
        dsimp only [TreeLSPlusTree.rounds] at hr_eq
        rw [rounds_maxLin_eq, rounds_maxLift_eq, rounds_maxLift_eq] at hr_eq
        have hlp_nil : lp = [] := by
          cases lp with
          | nil => rfl
          | cons a rest =>
              have hle := le_listNatMax_of_mem (f := fun u : ℚ × Fin n × TreeLSPlusTree n =>
                u.2.2.rounds + 1) (List.mem_cons_self (a := a) (l := rest))
              omega
        have hln_nil : ln = [] := by
          cases ln with
          | nil => rfl
          | cons a rest =>
              have hle := le_listNatMax_of_mem (f := fun u : ℚ × Fin n × TreeLSPlusTree n =>
                u.2.2.rounds + 1) (List.mem_cons_self (a := a) (l := rest))
              omega
        have hsq_nil : sq = [] := by
          cases sq with
          | nil => rfl
          | cons a rest => simp at hr_eq
        subst hlp_nil; subst hln_nil; subst hsq_nil
        dsimp only [TreeLSPlusTree.conclusion]
        rw [← evalPointQ_eq_of_equiv x heq]
        dsimp only [treeCombinePoly, treeLiftPoly, sqTermsPoly, List.foldr_nil]
        rw [evalPointQ_add, evalPointQ_add, evalPointQ_add]
        have hz : evalPointQ x (QMLPoly.zero n) = 0 := by
          simp [evalPointQ, ratSum_zero]
        rw [hz, add_zero, add_zero, add_zero]
        have hlin_nn : ∀ xs : List (ℚ × TreeLSPlusTree n),
            (∀ u ∈ xs, 0 ≤ u.1 ∧ u.2.Valid cnf ∧ u.2.rounds ≤ 0 ∧
              u.2.size < (TreeLSPlusTree.combine lin [] [] [] target).size) →
            0 ≤ evalPointQ x (treeLinPoly xs) := by
          intro xs hxs
          induction xs with
          | nil => simp [treeLinPoly, evalPointQ, ratSum_zero]
          | cons u us ih =>
              dsimp only [treeLinPoly] at ih ⊢
              rw [List.foldr_cons, evalPointQ_add, evalPointQ_scale]
              obtain ⟨hc, huv, hur, hsz⟩ := hxs u List.mem_cons_self
              exact add_nonneg
                (mul_nonneg hc (treeLSPlusTree_sound_lsPlusMatPolytope u.2 huv hur hx))
                (ih fun w hw => hxs w (List.mem_cons_of_mem _ hw))
        exact hlin_nn lin fun u hu =>
          ⟨(hlin u hu).1, (hlin u hu).2,
           le_trans (le_listNatMax_of_mem (f := fun w : ℚ × TreeLSPlusTree n => w.2.rounds) hu)
             (by omega),
           by have := mem_le_sumLin hu; dsimp only [TreeLSPlusTree.size]; omega⟩
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := Nat.exists_eq_succ_of_ne_zero hr0
        obtain ⟨Y, hY⟩ := hx
        by_contra hneg
        have hviol : evalPointQ x target.toQMLPoly < 0 := lt_of_not_ge hneg
        dsimp only [TreeLSPlusTree.rounds] at hr
        rw [rounds_maxLin_eq, rounds_maxLift_eq, rounds_maxLift_eq] at hr
        rcases lsPlus_singleStep_branch_violation hY
            (fun u hu => (hlin u hu).1) (fun u hu => (hlp u hu).1)
            (fun u hu => (hln u hu).1) hsq heq hviol with
          ⟨u, hu, hlt⟩ | ⟨u, hu, _, hK, hlt⟩ | ⟨u, hu, _, hK, hlt⟩
        · have hur : u.2.rounds ≤ r' + 1 :=
            le_trans (le_listNatMax_of_mem (f := fun w : ℚ × TreeLSPlusTree n => w.2.rounds) hu)
              (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr))
          exact not_le_of_gt hlt
            (treeLSPlusTree_sound_lsPlusMatPolytope u.2 (hlin u hu).2 hur ⟨Y, hY⟩)
        · have hur : u.2.2.rounds ≤ r' := by
            have hm := le_listNatMax_of_mem
              (f := fun w : ℚ × Fin n × TreeLSPlusTree n => w.2.2.rounds + 1) hu
            have hle : u.2.2.rounds + 1 ≤ r' + 1 :=
              le_trans hm (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr))
            omega
          exact not_le_of_gt hlt
            (treeLSPlusTree_sound_lsPlusMatPolytope u.2.2 (hlp u hu).2 hur hK)
        · have hur : u.2.2.rounds ≤ r' := by
            have hm := le_listNatMax_of_mem
              (f := fun w : ℚ × Fin n × TreeLSPlusTree n => w.2.2.rounds + 1) hu
            have hle : u.2.2.rounds + 1 ≤ r' + 1 :=
              le_trans hm (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr))
            omega
          exact not_le_of_gt hlt
            (treeLSPlusTree_sound_lsPlusMatPolytope u.2.2 (hln u hu).2 hur hK)
termination_by t.size
decreasing_by
  all_goals
    first
    | (subst_vars; exact hsz)
    | (dsimp only [TreeLSPlusTree.size]; have := mem_le_sumLin ‹_›; omega)
    | (dsimp only [TreeLSPlusTree.size]; have := mem_le_sumLift ‹_›; omega)

/-- **Round Soundness of Linear `TreeLSPlusTree` against `LSPolytope r` (`N^r`):**
Every valid linear `TreeLSPlusTree` (`t.IsLinearLS`, `t.rounds ≤ r`) evaluates non-negatively on
every `x ∈ LSPolytope r (cnfToPolySystem cnf)`. -/
theorem treeLSTree_sound_lsPolytope {n : Nat} {cnf : CNF n}
    (t : TreeLSPlusTree n) (hv : t.Valid cnf) (hlinT : t.IsLinearLS) :
    ∀ {r : Nat} {x : Fin n → ℚ}, t.rounds ≤ r →
      LSPolytope r (cnfToPolySystem cnf) x →
      0 ≤ evalPointQ x t.conclusion.toQMLPoly := by
  match t with
  | .axiomClause c =>
      intro r x _ hx
      rw [TreeLSPlusTree.Valid] at hv
      exact fracSol_evalPointQ_ofClause (lsPolytope_mono_le (Nat.zero_le r) _ x hx) hv
  | .axiomNonneg v =>
      intro r x _ hx
      exact (inUnitCube_evalPointQ_box (lsPolytope_inUnitCube r _ x hx) v).1
  | .axiomUpper v =>
      intro r x _ hx
      exact (inUnitCube_evalPointQ_box (lsPolytope_inUnitCube r _ x hx) v).2.1
  | .axiomOne =>
      intro r x _ _
      dsimp only [TreeLSPlusTree.conclusion]
      rw [qLineq_toQMLPoly_evalPointQ]
      dsimp only [QLineq.evalLHS, QLineq.one]
      have hqz : ∀ xs : List (Fin n), qSum xs (fun w => (0 : ℚ) * x w) = 0 := by
        intro xs; induction xs with | nil => rfl | cons u us ih =>
          change (0 : ℚ) * x u + qSum us (fun w => (0 : ℚ) * x w) = 0; rw [zero_mul, zero_add, ih]
      rw [hqz]; norm_num
  | .combine lin lp ln sq target =>
      intro r x hr hx
      rw [TreeLSPlusTree.Valid] at hv
      rw [TreeLSPlusTree.IsLinearLS] at hlinT
      obtain ⟨hlin, hlp, hln, _, heq⟩ := hv
      obtain ⟨hsq_nil, hlinL, hlpL, hlnL⟩ := hlinT
      subst hsq_nil
      by_cases hr0 : r = 0
      · subst hr0
        have hr_eq : (TreeLSPlusTree.combine lin lp ln [] target).rounds = 0 := Nat.le_zero.mp hr
        dsimp only [TreeLSPlusTree.rounds] at hr_eq
        rw [rounds_maxLin_eq, rounds_maxLift_eq, rounds_maxLift_eq] at hr_eq
        have hlp_nil : lp = [] := by
          cases lp with
          | nil => rfl
          | cons a rest =>
              have hle := le_listNatMax_of_mem (f := fun u : ℚ × Fin n × TreeLSPlusTree n =>
                u.2.2.rounds + 1) (List.mem_cons_self (a := a) (l := rest))
              omega
        have hln_nil : ln = [] := by
          cases ln with
          | nil => rfl
          | cons a rest =>
              have hle := le_listNatMax_of_mem (f := fun u : ℚ × Fin n × TreeLSPlusTree n =>
                u.2.2.rounds + 1) (List.mem_cons_self (a := a) (l := rest))
              omega
        subst hlp_nil; subst hln_nil
        dsimp only [TreeLSPlusTree.conclusion]
        rw [← evalPointQ_eq_of_equiv x heq]
        dsimp only [treeCombinePoly, treeLiftPoly, sqTermsPoly, List.foldr_nil]
        rw [evalPointQ_add, evalPointQ_add, evalPointQ_add]
        have hz : evalPointQ x (QMLPoly.zero n) = 0 := by simp [evalPointQ, ratSum_zero]
        rw [hz, add_zero, add_zero, add_zero]
        have hlin_nn : ∀ xs : List (ℚ × TreeLSPlusTree n),
            (∀ u ∈ xs, 0 ≤ u.1 ∧ u.2.Valid cnf ∧ u.2.IsLinearLS ∧ u.2.rounds ≤ 0 ∧
              u.2.size < (TreeLSPlusTree.combine lin [] [] [] target).size) →
            0 ≤ evalPointQ x (treeLinPoly xs) := by
          intro xs hxs
          induction xs with
          | nil => simp [treeLinPoly, evalPointQ, ratSum_zero]
          | cons u us ih =>
              dsimp only [treeLinPoly] at ih ⊢
              rw [List.foldr_cons, evalPointQ_add, evalPointQ_scale]
              obtain ⟨hc, huv, hul, hur, hsz⟩ := hxs u List.mem_cons_self
              exact add_nonneg
                (mul_nonneg hc (treeLSTree_sound_lsPolytope u.2 huv hul hur hx))
                (ih fun w hw => hxs w (List.mem_cons_of_mem _ hw))
        exact hlin_nn lin fun u hu =>
          ⟨(hlin u hu).1, (hlin u hu).2, hlinL u hu,
           le_trans (le_listNatMax_of_mem (f := fun w : ℚ × TreeLSPlusTree n => w.2.rounds) hu)
             (by omega),
           by have := mem_le_sumLin hu; dsimp only [TreeLSPlusTree.size]; omega⟩
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := Nat.exists_eq_succ_of_ne_zero hr0
        obtain ⟨Y, hY⟩ := hx
        by_contra hneg
        have hviol : evalPointQ x target.toQMLPoly < 0 := lt_of_not_ge hneg
        dsimp only [TreeLSPlusTree.rounds] at hr
        rw [rounds_maxLin_eq, rounds_maxLift_eq, rounds_maxLift_eq] at hr
        rcases ls_singleStep_branch_violation hY
            (fun u hu => (hlin u hu).1) (fun u hu => (hlp u hu).1)
            (fun u hu => (hln u hu).1) heq hviol with
          ⟨u, hu, hlt⟩ | ⟨u, hu, _, hK, hlt⟩ | ⟨u, hu, _, hK, hlt⟩
        · have hur : u.2.rounds ≤ r' + 1 :=
            le_trans (le_listNatMax_of_mem (f := fun w : ℚ × TreeLSPlusTree n => w.2.rounds) hu)
              (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr))
          exact not_le_of_gt hlt
            (treeLSTree_sound_lsPolytope u.2 (hlin u hu).2 (hlinL u hu) hur ⟨Y, hY⟩)
        · have hur : u.2.2.rounds ≤ r' := by
            have hm := le_listNatMax_of_mem
              (f := fun w : ℚ × Fin n × TreeLSPlusTree n => w.2.2.rounds + 1) hu
            have hle : u.2.2.rounds + 1 ≤ r' + 1 :=
              le_trans hm (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr))
            omega
          exact not_le_of_gt hlt
            (treeLSTree_sound_lsPolytope u.2.2 (hlp u hu).2 (hlpL u hu) hur hK)
        · have hur : u.2.2.rounds ≤ r' := by
            have hm := le_listNatMax_of_mem
              (f := fun w : ℚ × Fin n × TreeLSPlusTree n => w.2.2.rounds + 1) hu
            have hle : u.2.2.rounds + 1 ≤ r' + 1 :=
              le_trans hm (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr))
            omega
          exact not_le_of_gt hlt
            (treeLSTree_sound_lsPolytope u.2.2 (hln u hu).2 (hlnL u hu) hur hK)
termination_by t.size
decreasing_by
  all_goals
    first
    | (subst_vars; exact hsz)
    | (dsimp only [TreeLSPlusTree.size]; have := mem_le_sumLin ‹_›; omega)
    | (dsimp only [TreeLSPlusTree.size]; have := mem_le_sumLift ‹_›; omega)

/-- Any syntactic contradiction `l.isContradiction = true` evaluates strictly negatively at every
point `x : Fin n → ℚ`. -/
theorem isContradiction_evalPointQ_neg {n : Nat} {l : QLineq n}
    (hc : l.isContradiction = true) (x : Fin n → ℚ) :
    evalPointQ x l.toQMLPoly < 0 := by
  dsimp only [QLineq.isContradiction] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hc
  obtain ⟨h0, hpos⟩ := hc
  rw [qLineq_toQMLPoly_evalPointQ]
  dsimp only [QLineq.evalLHS]
  have hz : qSum (List.finRange n) (fun v => l.coeffs v * x v) = 0 := by
    have hgen : ∀ xs : List (Fin n), (∀ v ∈ xs, l.coeffs v = 0) →
        qSum xs (fun v => l.coeffs v * x v) = 0 := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a rest ih =>
          simp only [qSum, List.foldr_cons, hxs a List.mem_cons_self, zero_mul, zero_add]
          exact ih fun w hw => hxs w (List.mem_cons_of_mem _ hw)
    exact hgen (List.finRange n) fun v _ => h0 v
  rw [hz]; linarith

/-- **Boolean Soundness of `TreeLSPlusTree`:** every valid derivation evaluates non-negatively on
every satisfying assignment `a` of `cnf`. -/
theorem treeLSPlusTree_sound_bool {n : Nat} {cnf : CNF n} (t : TreeLSPlusTree n) (hv : t.Valid cnf)
    (a : Assignment n) (hsat : CNF.eval cnf a = true) :
    0 ≤ t.conclusion.toQMLPoly.evalQ a := by
  match t with
  | .axiomClause c =>
      rw [TreeLSPlusTree.Valid] at hv
      dsimp only [TreeLSPlusTree.conclusion]
      have hcsat : c.eval a = true := (CNF.eval_eq_true_iff cnf a).mp hsat c hv
      rw [QMLPoly.evalQ_eq_of_equiv (QLineq.ofClause_toQMLPoly_equiv c)]
      exact (QMLPoly.evalQ_ofClause_nonneg c a).mpr hcsat
  | .axiomNonneg v =>
      dsimp only [TreeLSPlusTree.conclusion]
      rw [QLineq.toQMLPoly_evalQ]
      have hx : InUnitCube (assignToRat a) := fun w => by
        dsimp only [assignToRat]; cases a w <;> norm_num
      have hpt := (inUnitCube_evalPointQ_box hx v).1
      rw [qLineq_toQMLPoly_evalPointQ] at hpt
      have heq := QLineq.evalBool_eq_evalLHS (QLineq.varNonneg v) a
      have hfun : (fun w => if a w = true then (1 : ℚ) else 0) = assignToRat a :=
        funext fun w => by cases h : a w <;> simp [assignToRat, h]
      rw [hfun] at heq
      linarith
  | .axiomUpper v =>
      dsimp only [TreeLSPlusTree.conclusion]
      rw [QLineq.toQMLPoly_evalQ]
      have hx : InUnitCube (assignToRat a) := fun w => by
        dsimp only [assignToRat]; cases a w <;> norm_num
      have hpt := (inUnitCube_evalPointQ_box hx v).2.1
      rw [qLineq_toQMLPoly_evalPointQ] at hpt
      have heq := QLineq.evalBool_eq_evalLHS (QLineq.varUpper v) a
      have hfun : (fun w => if a w = true then (1 : ℚ) else 0) = assignToRat a :=
        funext fun w => by cases h : a w <;> simp [assignToRat, h]
      rw [hfun] at heq
      linarith
  | .axiomOne =>
      dsimp only [TreeLSPlusTree.conclusion]
      rw [QLineq.toQMLPoly_evalQ]
      dsimp only [QLineq.evalBool, QLineq.one]
      have hz : ∀ xs : List (Fin n), qSum xs (fun w => if a w then (0 : ℚ) else 0) = 0 := by
        intro xs; induction xs with | nil => rfl | cons u us ih =>
          change (if a u then (0 : ℚ) else 0) + qSum us (fun w => if a w then (0 : ℚ) else 0) = 0
          rw [ite_self, zero_add, ih]
      rw [hz]; norm_num
  | .combine lin lp ln sq target =>
      rw [TreeLSPlusTree.Valid] at hv
      obtain ⟨hlin, hlp, hln, hsq, heq⟩ := hv
      dsimp only [TreeLSPlusTree.conclusion]
      rw [← QMLPoly.evalQ_eq_of_equiv heq]
      dsimp only [treeCombinePoly]
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add]
      have h1 : 0 ≤ (treeLinPoly lin).evalQ a := by
        have hgen : ∀ xs : List (ℚ × TreeLSPlusTree n),
            (∀ u ∈ xs, 0 ≤ u.1 ∧ u.2.Valid cnf ∧ u.2.size < (TreeLSPlusTree.combine lin lp ln sq target).size) →
            0 ≤ (treeLinPoly xs).evalQ a := by
          intro xs hxs
          induction xs with
          | nil => simp [treeLinPoly]
          | cons u us ih =>
              dsimp only [treeLinPoly] at ih ⊢
              rw [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale]
              obtain ⟨hc, huv, _⟩ := hxs u List.mem_cons_self
              exact add_nonneg (mul_nonneg hc (treeLSPlusTree_sound_bool u.2 huv a hsat))
                (ih fun w hw => hxs w (List.mem_cons_of_mem _ hw))
        exact hgen lin fun u hu => ⟨(hlin u hu).1, (hlin u hu).2, by
          have := mem_le_sumLin hu; dsimp only [TreeLSPlusTree.size]; omega⟩
      have h2 : 0 ≤ (treeLiftPoly true lp).evalQ a := by
        have hgen : ∀ xs : List (ℚ × Fin n × TreeLSPlusTree n),
            (∀ u ∈ xs, 0 ≤ u.1 ∧ u.2.2.Valid cnf ∧ u.2.2.size < (TreeLSPlusTree.combine lin lp ln sq target).size) →
            0 ≤ (treeLiftPoly true xs).evalQ a := by
          intro xs hxs
          induction xs with
          | nil => simp [treeLiftPoly]
          | cons u us ih =>
              dsimp only [treeLiftPoly] at ih ⊢
              rw [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
              obtain ⟨hc, huv, _⟩ := hxs u List.mem_cons_self
              have hlit : 0 ≤ (QMLPoly.ofLit ⟨u.2.1, true⟩).evalQ a := by
                rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
                cases (Lit.eval ⟨u.2.1, true⟩ a) <;> norm_num
              exact add_nonneg
                (mul_nonneg hc (mul_nonneg hlit (treeLSPlusTree_sound_bool u.2.2 huv a hsat)))
                (ih fun w hw => hxs w (List.mem_cons_of_mem _ hw))
        exact hgen lp fun u hu => ⟨(hlp u hu).1, (hlp u hu).2, by
          have := mem_le_sumLift hu; dsimp only [TreeLSPlusTree.size]; omega⟩
      have h3 : 0 ≤ (treeLiftPoly false ln).evalQ a := by
        have hgen : ∀ xs : List (ℚ × Fin n × TreeLSPlusTree n),
            (∀ u ∈ xs, 0 ≤ u.1 ∧ u.2.2.Valid cnf ∧ u.2.2.size < (TreeLSPlusTree.combine lin lp ln sq target).size) →
            0 ≤ (treeLiftPoly false xs).evalQ a := by
          intro xs hxs
          induction xs with
          | nil => simp [treeLiftPoly]
          | cons u us ih =>
              dsimp only [treeLiftPoly] at ih ⊢
              rw [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
              obtain ⟨hc, huv, _⟩ := hxs u List.mem_cons_self
              have hlit : 0 ≤ (QMLPoly.ofLit ⟨u.2.1, false⟩).evalQ a := by
                rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
                cases (Lit.eval ⟨u.2.1, false⟩ a) <;> norm_num
              exact add_nonneg
                (mul_nonneg hc (mul_nonneg hlit (treeLSPlusTree_sound_bool u.2.2 huv a hsat)))
                (ih fun w hw => hxs w (List.mem_cons_of_mem _ hw))
        exact hgen ln fun u hu => ⟨(hln u hu).1, (hln u hu).2, by
          have := mem_le_sumLift hu; dsimp only [TreeLSPlusTree.size]; omega⟩
      have h4 : 0 ≤ (sqTermsPoly sq).evalQ a := eval_sosCut_nonneg sq hsq a
      linarith
termination_by t.size

/-- **Unconditional Soundness of `TreeLSPlusProof`:** every valid tree-like `LS₊` refutation
certifies `cnf.Unsatisfiable`. -/
theorem treeLSPlusProof_sound {n : Nat} {cnf : CNF n} (π : TreeLSPlusProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases hsat : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso
      have hge := treeLSPlusTree_sound_bool π.tree π.valid a hsat
      have hneg := isContradiction_evalPointQ_neg π.contra (assignToRat a)
      rw [QLineq.toQMLPoly_evalQ, QLineq.evalBool_eq_evalLHS] at hge
      rw [qLineq_toQMLPoly_evalPointQ] at hneg
      have hfun : (fun w => if a w = true then (1 : ℚ) else 0) = assignToRat a :=
        funext fun w => by cases h : a w <;> simp [assignToRat, h]
      rw [hfun] at hge
      linarith

/-- Any point `x ∈ LSPlusMatPolytope r (cnfToPolySystem cnf)` forces `r < π.tree.rounds` for
every `TreeLSPlusProof cnf`. -/
theorem treeLSPlusProof_rounds_gt_of_lsPlusMatPolytope {n r : Nat} {cnf : CNF n}
    (π : TreeLSPlusProof cnf) {x : Fin n → ℚ}
    (hx : LSPlusMatPolytope r (cnfToPolySystem cnf) x) :
    r < π.tree.rounds := by
  by_contra hle
  have hge := treeLSPlusTree_sound_lsPlusMatPolytope π.tree π.valid (Nat.le_of_not_lt hle) hx
  have hneg := isContradiction_evalPointQ_neg π.contra x
  linarith

/-- Any point `x ∈ LSPolytope r (cnfToPolySystem cnf)` forces `r < π.tree.rounds` for every
linear `TreeLSProof cnf`. -/
theorem treeLSProof_rounds_gt_of_lsPolytope {n r : Nat} {cnf : CNF n}
    (π : TreeLSProof cnf) {x : Fin n → ℚ}
    (hx : LSPolytope r (cnfToPolySystem cnf) x) :
    r < π.tree.rounds := by
  by_contra hle
  have hge := treeLSTree_sound_lsPolytope π.tree π.valid π.linear_only (Nat.le_of_not_lt hle) hx
  have hneg := isContradiction_evalPointQ_neg π.contra x
  linarith

/-- `CNFProofSystem` instance for tree-like `LS₀` (node-count size). -/
def treeLS0System : CNFProofSystem where
  Proof := fun cnf => TreeLS0Proof cnf
  size := fun π => π.tree.size
  sound := fun π => treeLSPlusProof_sound π.toTreeLSPlusProof

/-- `CNFProofSystem` instance for tree-like `LS₀` (wire-count size). -/
def treeLS0WireSystem : CNFProofSystem where
  Proof := fun cnf => TreeLS0Proof cnf
  size := fun π => π.tree.wireSize
  sound := fun π => treeLSPlusProof_sound π.toTreeLSPlusProof

/-- `CNFProofSystem` instance for tree-like linear `LS` (node-count size). -/
def treeLSSystem : CNFProofSystem where
  Proof := fun cnf => TreeLSProof cnf
  size := fun π => π.tree.size
  sound := fun π => treeLSPlusProof_sound π.toTreeLSPlusProof

/-- `CNFProofSystem` instance for tree-like semidefinite `LS₊` (node-count size). -/
def treeLSPlusSystem : CNFProofSystem where
  Proof := fun cnf => TreeLSPlusProof cnf
  size := fun π => π.tree.size
  sound := fun π => treeLSPlusProof_sound π

/-! ## Section 3: Linear Compilation to DAG `LS` / `LS₊` Systems -/

/-- Flatten a `TreeLSPlusTree n` into a sequential list of `LSPlusDAGStep n` starting at index
offset `off`, returning `(steps, rootIndex)`. -/
def flattenTreeLSPlus {n : Nat} (off : Nat) :
    TreeLSPlusTree n → List (LSPlusDAGStep n) × Nat
  | .axiomClause c => ([.axiomClause c], off)
  | .axiomNonneg v => ([.axiomNonneg v], off)
  | .axiomUpper v => ([.axiomUpper v], off)
  | .axiomOne => ([.axiomOne], off)
  | .combine lin lp ln sq target =>
      let (sLin, idxLin) := flattenLin off lin
      let (sLp, idxLp) := flattenLift (off + sLin.length) lp
      let (sLn, idxLn) := flattenLift (off + sLin.length + sLp.length) ln
      let steps := sLin ++ sLp ++ sLn ++ [.combine idxLin idxLp idxLn sq target]
      (steps, off + sLin.length + sLp.length + sLn.length)
where
  flattenLin (o : Nat) : List (ℚ × TreeLSPlusTree n) → List (LSPlusDAGStep n) × List (ℚ × Nat)
    | [] => ([], [])
    | (c, ch) :: rest =>
        let (s1, i1) := flattenTreeLSPlus o ch
        let (s2, i2) := flattenLin (o + s1.length) rest
        (s1 ++ s2, (c, i1) :: i2)
  flattenLift (o : Nat) :
      List (ℚ × Fin n × TreeLSPlusTree n) → List (LSPlusDAGStep n) × List (ℚ × Fin n × Nat)
    | [] => ([], [])
    | (c, v, ch) :: rest =>
        let (s1, i1) := flattenTreeLSPlus o ch
        let (s2, i2) := flattenLift (o + s1.length) rest
        (s1 ++ s2, (c, v, i1) :: i2)

private theorem flattenTreeLSPlus_spec {n : Nat} {cnf : CNF n}
    (t : TreeLSPlusTree n) (prev : List (LSPlusDAGLine n)) (hv : t.Valid cnf) :
    (flattenTreeLSPlus prev.length t).1.length = t.size ∧
    (flattenTreeLSPlus prev.length t).2 = prev.length + t.size - 1 ∧
    lsPlusDAGStepsValid cnf prev (flattenTreeLSPlus prev.length t).1 = true ∧
    ((lsPlusDAGRun prev (flattenTreeLSPlus prev.length t).1).getD
      (flattenTreeLSPlus prev.length t).2 (.zero n)).ineq = t.conclusion ∧
    ((lsPlusDAGRun prev (flattenTreeLSPlus prev.length t).1).getD
      (flattenTreeLSPlus prev.length t).2 (.zero n)).round = t.rounds ∧
    (t.IsLinearLS → (flattenTreeLSPlus prev.length t).1.all LSPlusDAGStep.isLinearLS = true) := by
  match t with
  | .axiomClause c =>
      rw [TreeLSPlusTree.Valid] at hv
      simp only [flattenTreeLSPlus, TreeLSPlusTree.size, TreeLSPlusTree.conclusion,
        TreeLSPlusTree.rounds, List.length_singleton, lsPlusDAGStepsValid, LSPlusDAGStep.isValid,
        decide_eq_true hv, Bool.and_true, lsPlusDAGRun, List.all_cons, LSPlusDAGStep.isLinearLS,
        List.all_nil, Bool.and_self, true_and]
      have hidx : prev.length + 1 - 1 = prev.length := by omega
      rw [hidx]
      have hget : (prev ++ [LSPlusDAGStep.evalLine prev (.axiomClause c)]).getD prev.length (.zero n) =
          LSPlusDAGStep.evalLine prev (.axiomClause c) := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]
      exact ⟨rfl, rfl, rfl, fun _ => trivial⟩
  | .axiomNonneg v =>
      simp only [flattenTreeLSPlus, TreeLSPlusTree.size, TreeLSPlusTree.conclusion,
        TreeLSPlusTree.rounds, List.length_singleton, lsPlusDAGStepsValid, LSPlusDAGStep.isValid,
        Bool.and_true, lsPlusDAGRun, List.all_cons, LSPlusDAGStep.isLinearLS, List.all_nil,
        Bool.and_self, true_and]
      have hidx : prev.length + 1 - 1 = prev.length := by omega
      rw [hidx]
      have hget : (prev ++ [LSPlusDAGStep.evalLine prev (.axiomNonneg v)]).getD prev.length (.zero n) =
          LSPlusDAGStep.evalLine prev (.axiomNonneg v) := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]
      exact ⟨rfl, rfl, rfl, fun _ => trivial⟩
  | .axiomUpper v =>
      simp only [flattenTreeLSPlus, TreeLSPlusTree.size, TreeLSPlusTree.conclusion,
        TreeLSPlusTree.rounds, List.length_singleton, lsPlusDAGStepsValid, LSPlusDAGStep.isValid,
        Bool.and_true, lsPlusDAGRun, List.all_cons, LSPlusDAGStep.isLinearLS, List.all_nil,
        Bool.and_self, true_and]
      have hidx : prev.length + 1 - 1 = prev.length := by omega
      rw [hidx]
      have hget : (prev ++ [LSPlusDAGStep.evalLine prev (.axiomUpper v)]).getD prev.length (.zero n) =
          LSPlusDAGStep.evalLine prev (.axiomUpper v) := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]
      exact ⟨rfl, rfl, rfl, fun _ => trivial⟩
  | .axiomOne =>
      simp only [flattenTreeLSPlus, TreeLSPlusTree.size, TreeLSPlusTree.conclusion,
        TreeLSPlusTree.rounds, List.length_singleton, lsPlusDAGStepsValid, LSPlusDAGStep.isValid,
        Bool.and_true, lsPlusDAGRun, List.all_cons, LSPlusDAGStep.isLinearLS, List.all_nil,
        Bool.and_self, true_and]
      have hidx : prev.length + 1 - 1 = prev.length := by omega
      rw [hidx]
      have hget : (prev ++ [LSPlusDAGStep.evalLine prev .axiomOne]).getD prev.length (.zero n) =
          LSPlusDAGStep.evalLine prev .axiomOne := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]
      exact ⟨rfl, rfl, rfl, fun _ => trivial⟩
  | .combine lin lp ln sq target =>
      rw [TreeLSPlusTree.Valid] at hv
      obtain ⟨hlin, hlp, hln, hsq, heq⟩ := hv
      have hflatLin : ∀ (xs : List (ℚ × TreeLSPlusTree n)) (p : List (LSPlusDAGLine n)),
          (∀ u ∈ xs, 0 ≤ u.1 ∧ u.2.Valid cnf ∧ u.2.size < (TreeLSPlusTree.combine lin lp ln sq target).size) →
          (flattenTreeLSPlus.flattenLin p.length xs).1.length = TreeLSPlusTree.size.sumLin xs ∧
          lsPlusDAGStepsValid cnf p (flattenTreeLSPlus.flattenLin p.length xs).1 = true ∧
          (∀ w ∈ (flattenTreeLSPlus.flattenLin p.length xs).2,
            0 ≤ w.1 ∧ w.2 < p.length + (flattenTreeLSPlus.flattenLin p.length xs).1.length) ∧
          (∀ ext : List (LSPlusDAGLine n),
            linTermsPoly ((lsPlusDAGRun p (flattenTreeLSPlus.flattenLin p.length xs).1 ++ ext).map
              LSPlusDAGLine.ineq) (flattenTreeLSPlus.flattenLin p.length xs).2 = treeLinPoly xs ∧
            maxTermRound Prod.snd 0 (lsPlusDAGRun p (flattenTreeLSPlus.flattenLin p.length xs).1 ++ ext)
              (flattenTreeLSPlus.flattenLin p.length xs).2 = TreeLSPlusTree.rounds.maxLin xs) ∧
          ((∀ u ∈ xs, u.2.IsLinearLS) →
            (flattenTreeLSPlus.flattenLin p.length xs).1.all LSPlusDAGStep.isLinearLS = true) := by
        intro xs
        induction xs with
        | nil =>
            intro p _
            refine ⟨rfl, rfl, (fun _ h => by cases h), (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl)⟩
        | cons u rest ih =>
            intro p hxs
            obtain ⟨hc, huv, hszu⟩ := hxs u List.mem_cons_self
            have h1 := flattenTreeLSPlus_spec u.2 p huv
            let r1 := flattenTreeLSPlus p.length u.2
            let p1 := lsPlusDAGRun p r1.1
            have hp1_len : p1.length = p.length + r1.1.length := lsPlusDAGRun_length p r1.1
            have h2 := ih p1 (fun w hw => hxs w (List.mem_cons_of_mem _ hw))
            let r2 := flattenTreeLSPlus.flattenLin p1.length rest
            have hres_eq : flattenTreeLSPlus.flattenLin p.length (u :: rest) =
                (r1.1 ++ r2.1, (u.1, r1.2) :: r2.2) := by
              simp [flattenTreeLSPlus.flattenLin, r1, r2, hp1_len]
            rw [hres_eq]
            have hr1_len : r1.1.length = u.2.size := h1.1
            have hr1_idx : r1.2 = p.length + u.2.size - 1 := h1.2.1
            have hlen : (r1.1 ++ r2.1).length = u.2.size + TreeLSPlusTree.size.sumLin rest := by
              rw [List.length_append, hr1_len, h2.1]
            have hval : lsPlusDAGStepsValid cnf p (r1.1 ++ r2.1) = true := by
              rw [lsPlusDAGStepsValid_append, h1.2.2.1, h2.2.1]; rfl
            have hidx_lt : r1.2 < p.length + r1.1.length := by
              have := u.2.one_le_size; omega
            have hmem : ∀ w ∈ (u.1, r1.2) :: r2.2, 0 ≤ w.1 ∧ w.2 < p.length + (r1.1 ++ r2.1).length := by
              intro w hw
              rcases List.mem_cons.mp hw with rfl | hwr
              · exact ⟨hc, by dsimp only; rw [List.length_append]; omega⟩
              · obtain ⟨hw1, hw2⟩ := h2.2.2.1 w hwr
                have h2eq : (flattenTreeLSPlus.flattenLin p1.length rest).1 = r2.1 := rfl
                rw [h2eq, hp1_len] at hw2
                exact ⟨hw1, by rw [List.length_append]; omega⟩
            have hext : ∀ ext : List (LSPlusDAGLine n),
                linTermsPoly ((lsPlusDAGRun p (r1.1 ++ r2.1) ++ ext).map LSPlusDAGLine.ineq)
                  ((u.1, r1.2) :: r2.2) = treeLinPoly (u :: rest) ∧
                maxTermRound Prod.snd 0 (lsPlusDAGRun p (r1.1 ++ r2.1) ++ ext)
                  ((u.1, r1.2) :: r2.2) = TreeLSPlusTree.rounds.maxLin (u :: rest) := by
              intro ext
              have hrun_eq : lsPlusDAGRun p (r1.1 ++ r2.1) ++ ext =
                  lsPlusDAGRun p1 r2.1 ++ ext := by
                rw [lsPlusDAGRun_append]
              rw [hrun_eq]
              have hget_line : (lsPlusDAGRun p1 r2.1 ++ ext).getD r1.2 (.zero n) =
                  p1.getD r1.2 (.zero n) := by
                have hlt1 : r1.2 < (lsPlusDAGRun p1 r2.1).length := by
                  rw [lsPlusDAGRun_length, hp1_len]; omega
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
                have := lsPlusDAGRun_prefix_getD p1 r2.1 (i := r1.2) (by omega)
                simpa [List.getD_eq_getElem?_getD] using this
              have hget_ineq : ((lsPlusDAGRun p1 r2.1 ++ ext).map LSPlusDAGLine.ineq).getD r1.2 (.zero n) =
                  u.2.conclusion := by
                have hlt1 : r1.2 < (lsPlusDAGRun p1 r2.1 ++ ext).length := by
                  rw [List.length_append, lsPlusDAGRun_length, hp1_len]; omega
                have hconc1 : (p1.getD r1.2 (.zero n)).ineq = u.2.conclusion := h1.2.2.2.1
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, ← Option.map_eq_map, ← hconc1]
                let L := lsPlusDAGRun p1 r2.1 ++ ext
                have he : L[r1.2]? = some (p1.getD r1.2 (.zero n)) := by
                  dsimp only [L]; rw [← hget_line]
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]
                change (Option.map LSPlusDAGLine.ineq L[r1.2]?).getD (.zero n) = _
                rw [he]; rfl
              obtain ⟨hpol, hmax⟩ := h2.2.2.2.1 ext
              have hrnd1 : (p1.getD r1.2 (.zero n)).round = u.2.rounds := h1.2.2.2.2.1
              constructor
              · change (((((lsPlusDAGRun p1 r2.1 ++ ext).map LSPlusDAGLine.ineq).getD
                    r1.2 (.zero n)).toQMLPoly.scale u.1).add
                  (linTermsPoly ((lsPlusDAGRun p1 r2.1 ++ ext).map LSPlusDAGLine.ineq) r2.2)) = _
                rw [hget_ineq, hpol]; rfl
              · dsimp only [maxTermRound, TreeLSPlusTree.rounds.maxLin]
                rw [hget_line, hrnd1, Nat.add_zero, hmax]
            refine ⟨hlen, hval, hmem, hext, fun hL => ?_⟩
            rw [List.all_append, h1.2.2.2.2.2 (hL u List.mem_cons_self),
              h2.2.2.2.2 (fun w hw => hL w (List.mem_cons_of_mem _ hw))]; rfl
      have hflatLift : ∀ (sign : Bool) (xs : List (ℚ × Fin n × TreeLSPlusTree n))
          (p : List (LSPlusDAGLine n)),
          (∀ u ∈ xs, 0 ≤ u.1 ∧ u.2.2.Valid cnf ∧ u.2.2.size < (TreeLSPlusTree.combine lin lp ln sq target).size) →
          (flattenTreeLSPlus.flattenLift p.length xs).1.length = TreeLSPlusTree.size.sumLift xs ∧
          lsPlusDAGStepsValid cnf p (flattenTreeLSPlus.flattenLift p.length xs).1 = true ∧
          (∀ w ∈ (flattenTreeLSPlus.flattenLift p.length xs).2,
            0 ≤ w.1 ∧ w.2.2 < p.length + (flattenTreeLSPlus.flattenLift p.length xs).1.length) ∧
          (∀ ext : List (LSPlusDAGLine n),
            liftTermsPoly ((lsPlusDAGRun p (flattenTreeLSPlus.flattenLift p.length xs).1 ++ ext).map
              LSPlusDAGLine.ineq) sign (flattenTreeLSPlus.flattenLift p.length xs).2 =
              treeLiftPoly sign xs ∧
            maxTermRound (fun t => t.2.2) 1
              (lsPlusDAGRun p (flattenTreeLSPlus.flattenLift p.length xs).1 ++ ext)
              (flattenTreeLSPlus.flattenLift p.length xs).2 = TreeLSPlusTree.rounds.maxLift xs) ∧
          ((∀ u ∈ xs, u.2.2.IsLinearLS) →
            (flattenTreeLSPlus.flattenLift p.length xs).1.all LSPlusDAGStep.isLinearLS = true) := by
        intro sign xs
        induction xs with
        | nil =>
            intro p _
            refine ⟨rfl, rfl, (fun _ h => by cases h), (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl)⟩
        | cons u rest ih =>
            intro p hxs
            obtain ⟨hc, huv, hszu⟩ := hxs u List.mem_cons_self
            have h1 := flattenTreeLSPlus_spec u.2.2 p huv
            let r1 := flattenTreeLSPlus p.length u.2.2
            let p1 := lsPlusDAGRun p r1.1
            have hp1_len : p1.length = p.length + r1.1.length := lsPlusDAGRun_length p r1.1
            have h2 := ih p1 (fun w hw => hxs w (List.mem_cons_of_mem _ hw))
            let r2 := flattenTreeLSPlus.flattenLift p1.length rest
            have hres_eq : flattenTreeLSPlus.flattenLift p.length (u :: rest) =
                (r1.1 ++ r2.1, (u.1, u.2.1, r1.2) :: r2.2) := by
              simp [flattenTreeLSPlus.flattenLift, r1, r2, hp1_len]
            rw [hres_eq]
            have hr1_len : r1.1.length = u.2.2.size := h1.1
            have hr1_idx : r1.2 = p.length + u.2.2.size - 1 := h1.2.1
            have hlen : (r1.1 ++ r2.1).length = u.2.2.size + TreeLSPlusTree.size.sumLift rest := by
              rw [List.length_append, hr1_len, h2.1]
            have hval : lsPlusDAGStepsValid cnf p (r1.1 ++ r2.1) = true := by
              rw [lsPlusDAGStepsValid_append, h1.2.2.1, h2.2.1]; rfl
            have hidx_lt : r1.2 < p.length + r1.1.length := by
              have := u.2.2.one_le_size; omega
            have hmem : ∀ w ∈ (u.1, u.2.1, r1.2) :: r2.2,
                0 ≤ w.1 ∧ w.2.2 < p.length + (r1.1 ++ r2.1).length := by
              intro w hw
              rcases List.mem_cons.mp hw with rfl | hwr
              · exact ⟨hc, by dsimp only; rw [List.length_append]; omega⟩
              · obtain ⟨hw1, hw2⟩ := h2.2.2.1 w hwr
                have h2eq : (flattenTreeLSPlus.flattenLift p1.length rest).1 = r2.1 := rfl
                rw [h2eq, hp1_len] at hw2
                exact ⟨hw1, by rw [List.length_append]; omega⟩
            have hext : ∀ ext : List (LSPlusDAGLine n),
                liftTermsPoly ((lsPlusDAGRun p (r1.1 ++ r2.1) ++ ext).map LSPlusDAGLine.ineq) sign
                  ((u.1, u.2.1, r1.2) :: r2.2) = treeLiftPoly sign (u :: rest) ∧
                maxTermRound (fun t => t.2.2) 1 (lsPlusDAGRun p (r1.1 ++ r2.1) ++ ext)
                  ((u.1, u.2.1, r1.2) :: r2.2) = TreeLSPlusTree.rounds.maxLift (u :: rest) := by
              intro ext
              have hrun_eq : lsPlusDAGRun p (r1.1 ++ r2.1) ++ ext =
                  lsPlusDAGRun p1 r2.1 ++ ext := by rw [lsPlusDAGRun_append]
              rw [hrun_eq]
              have hget_line : (lsPlusDAGRun p1 r2.1 ++ ext).getD r1.2 (.zero n) =
                  p1.getD r1.2 (.zero n) := by
                have hlt1 : r1.2 < (lsPlusDAGRun p1 r2.1).length := by
                  rw [lsPlusDAGRun_length, hp1_len]; omega
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
                have := lsPlusDAGRun_prefix_getD p1 r2.1 (i := r1.2) (by omega)
                simpa [List.getD_eq_getElem?_getD] using this
              have hget_ineq : ((lsPlusDAGRun p1 r2.1 ++ ext).map LSPlusDAGLine.ineq).getD r1.2 (.zero n) =
                  u.2.2.conclusion := by
                have hlt1 : r1.2 < (lsPlusDAGRun p1 r2.1 ++ ext).length := by
                  rw [List.length_append, lsPlusDAGRun_length, hp1_len]; omega
                have hconc1 : (p1.getD r1.2 (.zero n)).ineq = u.2.2.conclusion := h1.2.2.2.1
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, ← Option.map_eq_map, ← hconc1]
                let L := lsPlusDAGRun p1 r2.1 ++ ext
                have he : L[r1.2]? = some (p1.getD r1.2 (.zero n)) := by
                  dsimp only [L]; rw [← hget_line]
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]
                change (Option.map LSPlusDAGLine.ineq L[r1.2]?).getD (.zero n) = _
                rw [he]; rfl
              obtain ⟨hpol, hmax⟩ := h2.2.2.2.1 ext
              have hrnd1 : (p1.getD r1.2 (.zero n)).round = u.2.2.rounds := h1.2.2.2.2.1
              constructor
              · change ((((QMLPoly.ofLit ⟨u.2.1, sign⟩).mul
                  (((lsPlusDAGRun p1 r2.1 ++ ext).map LSPlusDAGLine.ineq).getD r1.2 (.zero n)).toQMLPoly).scale u.1).add
                  (liftTermsPoly ((lsPlusDAGRun p1 r2.1 ++ ext).map LSPlusDAGLine.ineq) sign r2.2)) = _
                rw [hget_ineq, hpol]; rfl
              · dsimp only [maxTermRound, TreeLSPlusTree.rounds.maxLift]
                rw [hget_line, hrnd1, hmax]
            refine ⟨hlen, hval, hmem, hext, fun hL => ?_⟩
            rw [List.all_append, h1.2.2.2.2.2 (hL u List.mem_cons_self),
              h2.2.2.2.2 (fun w hw => hL w (List.mem_cons_of_mem _ hw))]; rfl
      have rLin := hflatLin lin prev (fun u hu => ⟨(hlin u hu).1, (hlin u hu).2, by
        have := mem_le_sumLin hu; dsimp only [TreeLSPlusTree.size]; omega⟩)
      let fLin := flattenTreeLSPlus.flattenLin prev.length lin
      let p1 := lsPlusDAGRun prev fLin.1
      have hp1 : p1.length = prev.length + fLin.1.length := lsPlusDAGRun_length prev fLin.1
      have rLp := hflatLift true lp p1 (fun u hu => ⟨(hlp u hu).1, (hlp u hu).2, by
        have := mem_le_sumLift hu; dsimp only [TreeLSPlusTree.size]; omega⟩)
      let fLp := flattenTreeLSPlus.flattenLift p1.length lp
      let p2 := lsPlusDAGRun p1 fLp.1
      have hp2 : p2.length = p1.length + fLp.1.length := lsPlusDAGRun_length p1 fLp.1
      have rLn := hflatLift false ln p2 (fun u hu => ⟨(hln u hu).1, (hln u hu).2, by
        have := mem_le_sumLift hu; dsimp only [TreeLSPlusTree.size]; omega⟩)
      let fLn := flattenTreeLSPlus.flattenLift p2.length ln
      let p3 := lsPlusDAGRun p2 fLn.1
      have hp3 : p3.length = p2.length + fLn.1.length := lsPlusDAGRun_length p2 fLn.1
      have hres : flattenTreeLSPlus prev.length (.combine lin lp ln sq target) =
          (fLin.1 ++ fLp.1 ++ fLn.1 ++ [.combine fLin.2 fLp.2 fLn.2 sq target],
           prev.length + fLin.1.length + fLp.1.length + fLn.1.length) := by
        simp [flattenTreeLSPlus, fLin, fLp, fLn, hp1, hp2]
      rw [hres]
      have hpre_eq : lsPlusDAGRun prev (fLin.1 ++ fLp.1 ++ fLn.1) = p3 := by
        rw [lsPlusDAGRun_append, lsPlusDAGRun_append]
      have hp3_split1 : p3 = p1 ++ (p3.drop p1.length) := by
        have : p3 = lsPlusDAGRun p1 (fLp.1 ++ fLn.1) := by rw [lsPlusDAGRun_append]
        have hpref : ∀ (a : List (LSPlusDAGLine n)) (ss : List (LSPlusDAGStep n)),
            ∃ ext, lsPlusDAGRun a ss = a ++ ext := by
          intro a ss
          induction ss generalizing a with
          | nil => exact ⟨[], (List.append_nil a).symm⟩
          | cons s rest ih =>
              obtain ⟨ext, he⟩ := ih (a ++ [s.evalLine a])
              exact ⟨s.evalLine a :: ext, by rw [lsPlusDAGRun, he, List.append_assoc]; rfl⟩
        obtain ⟨ext, he⟩ := hpref p1 (fLp.1 ++ fLn.1)
        rw [this, he, List.drop_left]
      have hp3_split2 : p3 = p2 ++ (p3.drop p2.length) := by
        have hpref : ∀ (a : List (LSPlusDAGLine n)) (ss : List (LSPlusDAGStep n)),
            ∃ ext, lsPlusDAGRun a ss = a ++ ext := by
          intro a ss
          induction ss generalizing a with
          | nil => exact ⟨[], (List.append_nil a).symm⟩
          | cons s rest ih =>
              obtain ⟨ext, he⟩ := ih (a ++ [s.evalLine a])
              exact ⟨s.evalLine a :: ext, by rw [lsPlusDAGRun, he, List.append_assoc]; rfl⟩
        obtain ⟨ext, he⟩ := hpref p2 fLn.1
        dsimp only [p3]
        rw [he, List.drop_left]
      have hpol_lin : linTermsPoly (p3.map LSPlusDAGLine.ineq) fLin.2 = treeLinPoly lin := by
        conv_lhs => rw [hp3_split1]
        exact (rLin.2.2.2.1 (p3.drop p1.length)).1
      have hmax_lin : maxTermRound Prod.snd 0 p3 fLin.2 = TreeLSPlusTree.rounds.maxLin lin := by
        conv_lhs => rw [hp3_split1]
        exact (rLin.2.2.2.1 (p3.drop p1.length)).2
      have hpol_lp : liftTermsPoly (p3.map LSPlusDAGLine.ineq) true fLp.2 = treeLiftPoly true lp := by
        conv_lhs => rw [hp3_split2]
        exact (rLp.2.2.2.1 (p3.drop p2.length)).1
      have hmax_lp : maxTermRound (fun t => t.2.2) 1 p3 fLp.2 =
          TreeLSPlusTree.rounds.maxLift lp := by
        conv_lhs => rw [hp3_split2]
        exact (rLp.2.2.2.1 (p3.drop p2.length)).2
      have hpol_ln : liftTermsPoly (p3.map LSPlusDAGLine.ineq) false fLn.2 = treeLiftPoly false ln := by
        have := (rLn.2.2.2.1 []).1
        simpa using this
      have hmax_ln : maxTermRound (fun t => t.2.2) 1 p3 fLn.2 =
          TreeLSPlusTree.rounds.maxLift ln := by
        have := (rLn.2.2.2.1 []).2
        simpa using this
      have hcomb_eq : LSPlusDAGStep.combinePoly (p3.map LSPlusDAGLine.ineq) fLin.2 fLp.2 fLn.2 sq =
          treeCombinePoly lin lp ln sq := by
        dsimp only [LSPlusDAGStep.combinePoly, treeCombinePoly]
        rw [hpol_lin, hpol_lp, hpol_ln]
      have hstep_val : (LSPlusDAGStep.combine fLin.2 fLp.2 fLn.2 sq target).isValid cnf p3 = true := by
        dsimp only [LSPlusDAGStep.isValid]
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨fun w hw => ?_, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => hsq w hw⟩, ?_⟩
        · obtain ⟨h1, h2⟩ := rLin.2.2.1 w hw
          have h2' : w.2 < prev.length + fLin.1.length := h2
          exact ⟨h1, by omega⟩
        · obtain ⟨h1, h2⟩ := rLp.2.2.1 w hw
          have h2' : w.2.2 < p1.length + fLp.1.length := h2
          exact ⟨h1, by omega⟩
        · obtain ⟨h1, h2⟩ := rLn.2.2.1 w hw
          have h2' : w.2.2 < p2.length + fLn.1.length := h2
          exact ⟨h1, by omega⟩
        · rw [hcomb_eq]
          exact (QMLPoly.equivBool_eq_true_iff _ _).mpr heq
      have hfLin_len : fLin.1.length = TreeLSPlusTree.size.sumLin lin := rLin.1
      have hfLp_len : fLp.1.length = TreeLSPlusTree.size.sumLift lp := rLp.1
      have hfLn_len : fLn.1.length = TreeLSPlusTree.size.sumLift ln := rLn.1
      have htot_len : (fLin.1 ++ fLp.1 ++ fLn.1 ++ [LSPlusDAGStep.combine fLin.2 fLp.2 fLn.2 sq target]).length =
          (TreeLSPlusTree.combine lin lp ln sq target).size := by
        simp only [List.length_append, List.length_singleton, TreeLSPlusTree.size]
        omega
      have hidx_eq : prev.length + fLin.1.length + fLp.1.length + fLn.1.length =
          prev.length + (TreeLSPlusTree.combine lin lp ln sq target).size - 1 := by
        simp only [TreeLSPlusTree.size]; omega
      have hvalid_all : lsPlusDAGStepsValid cnf prev
          (fLin.1 ++ fLp.1 ++ fLn.1 ++ [.combine fLin.2 fLp.2 fLn.2 sq target]) = true := by
        rw [lsPlusDAGStepsValid_append, lsPlusDAGStepsValid_append, lsPlusDAGStepsValid_append,
          rLin.2.1, rLp.2.1, lsPlusDAGRun_append]
        have hp2_run : lsPlusDAGRun p1 fLp.1 = p2 := rfl
        rw [hp2_run, rLn.2.1, hpre_eq]
        simp [lsPlusDAGStepsValid, hstep_val]
      have hlast_line : (lsPlusDAGRun prev
          (fLin.1 ++ fLp.1 ++ fLn.1 ++ [.combine fLin.2 fLp.2 fLn.2 sq target])).getD
            (prev.length + fLin.1.length + fLp.1.length + fLn.1.length) (.zero n) =
          (LSPlusDAGStep.combine fLin.2 fLp.2 fLn.2 sq target).evalLine p3 := by
        have hlen_pre : (fLin.1 ++ fLp.1 ++ fLn.1).length =
            fLin.1.length + fLp.1.length + fLn.1.length := by
          simp only [List.length_append]
        have h := lsPlusDAGRun_append_singleton_getD prev (fLin.1 ++ fLp.1 ++ fLn.1)
          (LSPlusDAGStep.combine fLin.2 fLp.2 fLn.2 sq target)
        rw [hpre_eq, hlen_pre] at h
        have hsum_eq : prev.length + (fLin.1.length + fLp.1.length + fLn.1.length) =
            prev.length + fLin.1.length + fLp.1.length + fLn.1.length := by omega
        rwa [hsum_eq] at h
      refine ⟨htot_len, hidx_eq, hvalid_all, ?_, ?_, fun hL => ?_⟩
      · rw [hlast_line]; rfl
      · rw [hlast_line]
        dsimp only [LSPlusDAGStep.evalLine, TreeLSPlusTree.rounds]
        rw [hmax_lin, hmax_lp, hmax_ln]
      · rw [TreeLSPlusTree.IsLinearLS] at hL
        obtain ⟨hsq0, hL1, hL2, hL3⟩ := hL
        have ha1 : fLin.1.all LSPlusDAGStep.isLinearLS = true := rLin.2.2.2.2 hL1
        have ha2 : fLp.1.all LSPlusDAGStep.isLinearLS = true := rLp.2.2.2.2 hL2
        have ha3 : fLn.1.all LSPlusDAGStep.isLinearLS = true := rLn.2.2.2.2 hL3
        simp [List.all_append, LSPlusDAGStep.isLinearLS, hsq0, ha1, ha2, ha3]
termination_by t.size

/-- Compile any `TreeLSPlusProof cnf` into an `LSPlusDAGProof cnf` with identical size and rounds. -/
def treeLSPlus_to_lsPlusDAG {n : Nat} {cnf : CNF n} (π : TreeLSPlusProof cnf) :
    LSPlusDAGProof cnf :=
  let res := flattenTreeLSPlus 0 π.tree
  have hspec := flattenTreeLSPlus_spec (cnf := cnf) π.tree [] π.valid
  { steps := res.1
    valid := hspec.2.2.1
    nonempty := by
      intro hem
      have hlen : res.1.length = π.tree.size := hspec.1
      rw [hem, List.length_nil] at hlen
      have := π.tree.one_le_size
      omega
    last_contra := by
      have hidx : res.1.length - 1 = res.2 := by
        have h1 : res.1.length = π.tree.size := hspec.1
        have h2 : res.2 = ([] : List (LSPlusDAGLine n)).length + π.tree.size - 1 := hspec.2.1
        simp only [List.length_nil] at h2
        omega
      rw [hidx]
      have hconc : ((lsPlusDAGRun [] res.1).getD res.2 (.zero n)).ineq = π.tree.conclusion :=
        hspec.2.2.2.1
      rw [hconc]
      exact π.contra }

/-- Exact size and round preservation of `treeLSPlus_to_lsPlusDAG`. -/
theorem treeLSPlus_to_lsPlusDAG_bounds {n : Nat} {cnf : CNF n} (π : TreeLSPlusProof cnf) :
    (treeLSPlus_to_lsPlusDAG π).size = π.tree.size ∧
    (treeLSPlus_to_lsPlusDAG π).rounds = π.tree.rounds := by
  have hspec := flattenTreeLSPlus_spec (cnf := cnf) π.tree [] π.valid
  dsimp only [treeLSPlus_to_lsPlusDAG, LSPlusDAGProof.size, LSPlusDAGProof.rounds]
  refine ⟨hspec.1, ?_⟩
  have hidx : (flattenTreeLSPlus 0 π.tree).1.length - 1 = (flattenTreeLSPlus 0 π.tree).2 := by
    have h1 : (flattenTreeLSPlus 0 π.tree).1.length = π.tree.size := hspec.1
    have h2 : (flattenTreeLSPlus 0 π.tree).2 = ([] : List (LSPlusDAGLine n)).length + π.tree.size - 1 := hspec.2.1
    simp only [List.length_nil] at h2
    omega
  rw [hidx]
  exact hspec.2.2.2.2.1

/-- Compile any linear `TreeLSProof cnf` into an `LSDAGProof cnf` with identical size and rounds. -/
def treeLS_to_lsDAG {n : Nat} {cnf : CNF n} (π : TreeLSProof cnf) : LSDAGProof cnf :=
  have hspec := flattenTreeLSPlus_spec (cnf := cnf) π.tree [] π.valid
  { toLSPlusDAGProof := treeLSPlus_to_lsPlusDAG π.toTreeLSPlusProof
    linear_only := hspec.2.2.2.2.2 π.linear_only }

/-- Complete tree-to-DAG simulation chain:
`Tree-LS₀ ≤_p Tree-LS ≤_p Tree-LS₊ ≤_p DAG-LS₊` and `Tree-LS ≤_p DAG-LS`. -/
theorem treeLS_simulation_chain :
    PSimulates treeLSSystem treeLS0System ∧
    PSimulates treeLSPlusSystem treeLSSystem ∧
    PSimulates lsDAGSystem treeLSSystem ∧
    PSimulates lsPlusDAGSystem treeLSPlusSystem := by
  refine ⟨⟨1, 1, fun π => ⟨π.toTreeLS, by simp [treeLSSystem, treeLS0System, TreeLS0Proof.toTreeLS]; omega⟩⟩,
    ⟨1, 1, fun π => ⟨π.toTreeLSPlusProof, by simp [treeLSPlusSystem, treeLSSystem]; omega⟩⟩,
    ⟨1, 1, fun π => ⟨treeLS_to_lsDAG π, by
      show (treeLSPlus_to_lsPlusDAG π.toTreeLSPlusProof).size ≤ _
      rw [(treeLSPlus_to_lsPlusDAG_bounds π.toTreeLSPlusProof).1]
      simp [treeLSSystem]; omega⟩⟩,
    ⟨1, 1, fun π => ⟨treeLSPlus_to_lsPlusDAG π, by
      show (treeLSPlus_to_lsPlusDAG π).size ≤ _
      rw [(treeLSPlus_to_lsPlusDAG_bounds π).1]
      simp [treeLSPlusSystem]; omega⟩⟩⟩

/-! ## Section 4: Branch-and-Project `LS₀` / `LS` / `LS₊` Refutation Trees -/

/-- Agreement of a fractional point `x : Fin n → ℚ` with a partial Boolean assignment `ρ`. -/
def AgreeOn {n : Nat} (x : Fin n → ℚ) (ρ : PartialAssign n) : Prop :=
  ∀ (v : Fin n) (b : Bool), ρ v = some b → x v = if b then 1 else 0

/-- Linear inequality `-δ + ∑_{v ∈ dom(ρ)} c_v · ℓ(v, !ρ(v)) ≥ 0` falsified on every point
agreeing with `ρ` (`δ > 0`, `c_v ≥ 0`). -/
def branchPenaltyIneq {n : Nat} (ρ : PartialAssign n) (δ : ℚ) (pen : Fin n → ℚ) : QLineq n where
  coeffs := fun v =>
    match ρ v with
    | none => 0
    | some false => pen v
    | some true => -pen v
  rhs := δ - qSum (List.finRange n) (fun v => match ρ v with | some true => pen v | _ => 0)

/-- Evaluating `branchPenaltyIneq ρ δ pen` at any point `x` agreeing with `ρ` equals `-δ`. -/
theorem branchPenaltyIneq_evalPointQ_agree {n : Nat} {ρ : PartialAssign n} {δ : ℚ}
    {pen : Fin n → ℚ} {x : Fin n → ℚ} (hag : AgreeOn x ρ) :
    evalPointQ x (branchPenaltyIneq ρ δ pen).toQMLPoly = -δ := by
  rw [qLineq_toQMLPoly_evalPointQ]
  dsimp only [QLineq.evalLHS, branchPenaltyIneq]
  have hsum : qSum (List.finRange n) (fun v => (match ρ v with
      | none => (0 : ℚ)
      | some false => pen v
      | some true => -pen v) * x v) =
      -qSum (List.finRange n) (fun v => match ρ v with | some true => pen v | _ => 0) := by
    have hgen : ∀ xs : List (Fin n),
        qSum xs (fun v => (match ρ v with
          | none => (0 : ℚ)
          | some false => pen v
          | some true => -pen v) * x v) =
        -qSum xs (fun v => match ρ v with | some true => pen v | _ => 0) := by
      intro xs
      induction xs with
      | nil => simp [qSum]
      | cons v rest ih =>
          simp only [qSum, List.foldr_cons] at ih ⊢
          cases hrv : ρ v with
          | none => simp [ih]
          | some b =>
              have hxv := hag v b hrv
              cases b
              · simp [hxv, ih]
              · simp [hxv, ih]; ring
    exact hgen (List.finRange n)
  rw [hsum]; ring

/-- Branch-and-project `LS` / `LS₊` refutation tree over `Fin n`: internal nodes branch on
`x_v = 0` vs `x_v = 1`, and leaves carry a `TreeLSPlusTree n` deriving a branch-falsified
inequality `branchPenaltyIneq ρ δ pen` (`δ > 0`, `pen ≥ 0`). -/
inductive LSBranchTree (n : Nat) where
  -- Leaf carrying a lift-and-project derivation of `branchPenaltyIneq ρ δ pen`.
  | leaf (δ : ℚ) (pen : Fin n → ℚ) (deriv : TreeLSPlusTree n)
  -- Variable split `x_v = 0` (`onFalse`) vs `x_v = 1` (`onTrue`).
  | branch (v : Fin n) (onFalse onTrue : LSBranchTree n)

/-- Number of leaves in an `LSBranchTree n`. -/
def LSBranchTree.leaves {n : Nat} : LSBranchTree n → Nat
  | .leaf _ _ _ => 1
  | .branch _ l r => l.leaves + r.leaves

/-- Total node count of an `LSBranchTree n`. -/
def LSBranchTree.size {n : Nat} : LSBranchTree n → Nat
  | .leaf _ _ _ => 1
  | .branch _ l r => 1 + l.size + r.size

/-- Branching depth of an `LSBranchTree n`. -/
def LSBranchTree.depth {n : Nat} : LSBranchTree n → Nat
  | .leaf _ _ _ => 0
  | .branch _ l r => max l.depth r.depth + 1

/-- Every `LSBranchTree` has `1 ≤ t.leaves` and `t.leaves ≤ t.size`. -/
theorem LSBranchTree.leaves_le_size {n : Nat} (t : LSBranchTree n) :
    1 ≤ t.leaves ∧ t.leaves ≤ t.size := by
  induction t with
  | leaf _ _ _ => exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | branch _ _ _ ihL ihR =>
      simp only [LSBranchTree.leaves, LSBranchTree.size]
      omega

/-- Validity of an `LSBranchTree n` at partial assignment `ρ` with `r`-round `LS₊` leaves
(when `linearOnly = false`) or `r`-round linear `LS` leaves (when `linearOnly = true`). -/
def LSBranchTree.Valid {n : Nat} (cnf : CNF n) (r : Nat) (linearOnly : Bool)
    (ρ : PartialAssign n) : LSBranchTree n → Prop
  | .leaf δ pen deriv =>
      0 < δ ∧ (∀ v : Fin n, 0 ≤ pen v) ∧
      deriv.Valid cnf ∧ deriv.rounds ≤ r ∧
      (linearOnly = true → deriv.IsLinearLS) ∧
      deriv.conclusion = branchPenaltyIneq ρ δ pen
  | .branch v l rTree =>
      ρ v = none ∧
      l.Valid cnf r linearOnly (assignSet ρ v false) ∧
      rTree.Valid cnf r linearOnly (assignSet ρ v true)

/-- Valid branch-and-project `LS₊` refutation with `≤ r`-round `LS₊` leaves. -/
structure TreeLSPlusBranchProof (r : Nat) {n : Nat} (cnf : CNF n) where
  -- Underlying branch-and-project tree.
  tree : LSBranchTree n
  -- Validity starting from `emptyAssign n`.
  valid : tree.Valid cnf r false (emptyAssign n)

/-- Valid branch-and-project linear `LS` refutation with `≤ r`-round linear `LS` leaves. -/
structure TreeLSBranchProof (r : Nat) {n : Nat} (cnf : CNF n) where
  -- Underlying branch-and-project tree.
  tree : LSBranchTree n
  -- Validity with `linearOnly = true`.
  valid : tree.Valid cnf r true (emptyAssign n)

/-- Valid branch-and-project `LS₀` (LP branch-and-bound) refutation (`r = 0`, `linearOnly = true`). -/
abbrev TreeLS0BranchProof {n : Nat} (cnf : CNF n) := TreeLSBranchProof 0 cnf

/-- Every `TreeLSBranchProof r cnf` embeds directly into `TreeLSPlusBranchProof r cnf`. -/
def TreeLSBranchProof.toLSPlus {r n : Nat} {cnf : CNF n} (π : TreeLSBranchProof r cnf) :
    TreeLSPlusBranchProof r cnf :=
  ⟨π.tree, by
    have hgen : ∀ (t : LSBranchTree n) (ρ : PartialAssign n),
        t.Valid cnf r true ρ → t.Valid cnf r false ρ := by
      intro t
      induction t with
      | leaf δ pen deriv =>
          intro ρ ⟨hδ, hpen, hdv, hdr, _, hconc⟩
          exact ⟨hδ, hpen, hdv, hdr, (fun h => by cases h), hconc⟩
      | branch v l rt ihL ihR =>
          intro ρ ⟨hnone, hl, hr⟩
          exact ⟨hnone, ihL _ hl, ihR _ hr⟩
    exact hgen π.tree (emptyAssign n) π.valid⟩

/-- **Protection-Matrix Leaf Obstruction (`treeLSPlusBranch_leaf_obstructed`):**
If `x ∈ LSPlusMatPolytope r (cnfToPolySystem cnf)` agrees with `ρ`, then no `r`-round `LS₊` leaf
is valid at `ρ`. -/
theorem treeLSPlusBranch_leaf_obstructed {n r : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {δ : ℚ} {pen : Fin n → ℚ} {deriv : TreeLSPlusTree n}
    (hv : (LSBranchTree.leaf δ pen deriv).Valid cnf r false ρ)
    {x : Fin n → ℚ} (hag : AgreeOn x ρ)
    (hx : LSPlusMatPolytope r (cnfToPolySystem cnf) x) : False := by
  obtain ⟨hδ, _, hdv, hdr, _, hconc⟩ := hv
  have hge := treeLSPlusTree_sound_lsPlusMatPolytope deriv hdv hdr hx
  rw [hconc, branchPenaltyIneq_evalPointQ_agree hag] at hge
  linarith

/-- **Linear `LS` Leaf Obstruction (`treeLSBranch_leaf_obstructed`):**
If `x ∈ LSPolytope r (cnfToPolySystem cnf)` agrees with `ρ`, then no `r`-round linear `LS` leaf
is valid at `ρ`. -/
theorem treeLSBranch_leaf_obstructed {n r : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {δ : ℚ} {pen : Fin n → ℚ} {deriv : TreeLSPlusTree n}
    (hv : (LSBranchTree.leaf δ pen deriv).Valid cnf r true ρ)
    {x : Fin n → ℚ} (hag : AgreeOn x ρ)
    (hx : LSPolytope r (cnfToPolySystem cnf) x) : False := by
  obtain ⟨hδ, _, hdv, hdr, hlin, hconc⟩ := hv
  have hge := treeLSTree_sound_lsPolytope deriv hdv (hlin rfl) hdr hx
  rw [hconc, branchPenaltyIneq_evalPointQ_agree hag] at hge
  linarith

private theorem lsBranchTree_sound_partial {n r : Nat} {cnf : CNF n} {linearOnly : Bool}
    (t : LSBranchTree n) (ρ : PartialAssign n) (hv : t.Valid cnf r linearOnly ρ)
    (a : Assignment n) (hag : AgreeOn (assignToRat a) ρ) : CNF.eval cnf a = false := by
  induction t generalizing ρ with
  | leaf δ pen deriv =>
      cases hcnf : CNF.eval cnf a with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨hδ, _, hdv, _, _, hconc⟩ := hv
          have hge := treeLSPlusTree_sound_bool deriv hdv a hcnf
          rw [hconc, QLineq.toQMLPoly_evalQ, QLineq.evalBool_eq_evalLHS] at hge
          have heq := branchPenaltyIneq_evalPointQ_agree (ρ := ρ) (δ := δ) (pen := pen) hag
          rw [qLineq_toQMLPoly_evalPointQ] at heq
          have hfun : (fun w => if a w = true then (1 : ℚ) else 0) = assignToRat a :=
            funext fun w => by cases h : a w <;> simp [assignToRat, h]
          rw [hfun] at hge
          linarith
  | branch v l rt ihL ihR =>
      obtain ⟨_, hl, hr⟩ := hv
      cases hav : a v with
      | false =>
          refine ihL (assignSet ρ v false) hl fun u b hub => ?_
          by_cases huv : u = v
          · subst huv
            simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
            subst hub; simp [assignToRat, hav]
          · simp only [assignSet, huv, ↓reduceIte] at hub
            exact hag u b hub
      | true =>
          refine ihR (assignSet ρ v true) hr fun u b hub => ?_
          by_cases huv : u = v
          · subst huv
            simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
            subst hub; simp [assignToRat, hav]
          · simp only [assignSet, huv, ↓reduceIte] at hub
            exact hag u b hub

/-- **Soundness of `TreeLSPlusBranchProof r`:** every valid branch-and-project `LS₊` refutation
certifies `cnf.Unsatisfiable`. -/
theorem treeLSPlusBranch_sound {r n : Nat} {cnf : CNF n} (π : TreeLSPlusBranchProof r cnf) :
    cnf.Unsatisfiable := by
  intro a
  exact lsBranchTree_sound_partial π.tree (emptyAssign n) π.valid a
    (fun _ _ h => by simp [emptyAssign] at h)

/-- **Soundness of `TreeLSBranchProof r`:** every valid branch-and-project `LS` refutation
certifies `cnf.Unsatisfiable`. -/
theorem treeLSBranch_sound {r n : Nat} {cnf : CNF n} (π : TreeLSBranchProof r cnf) :
    cnf.Unsatisfiable :=
  treeLSPlusBranch_sound π.toLSPlus

/-- `CNFProofSystem` instance for branch-and-project linear `LS` with `≤ r`-round leaves. -/
def treeLSBranchSystem (r : Nat) : CNFProofSystem where
  Proof := fun cnf => TreeLSBranchProof r cnf
  size := fun π => π.tree.size
  sound := fun π => treeLSBranch_sound π

/-- `CNFProofSystem` instance for branch-and-project `LS₊` with `≤ r`-round leaves. -/
def treeLSPlusBranchSystem (r : Nat) : CNFProofSystem where
  Proof := fun cnf => TreeLSPlusBranchProof r cnf
  size := fun π => π.tree.size
  sound := fun π => treeLSPlusBranch_sound π

/-- Compile a single branch-and-project node merging `branchPenaltyIneq (assignSet ρ v false) 1 a`
and `branchPenaltyIneq (assignSet ρ v true) 1 b` into `branchPenaltyIneq ρ 1 (fun u => max (a u) (b u))`
in one `LS₀` lift-and-project step. -/
def mergeBranchNode {n : Nat} (ρ : PartialAssign n) (v : Fin n)
    (a b : Fin n → ℚ) (tL tR : TreeLSPlusTree n) : TreeLSPlusTree n :=
  let m : Fin n → ℚ := fun u => max (a u) (b u)
  let padL : List (ℚ × Fin n × TreeLSPlusTree n) :=
    (List.finRange n).flatMap fun u =>
      match ρ u with
      | none => []
      | some false => [(m u - a u, v, .axiomNonneg u)]
      | some true => [(m u - a u, v, .axiomUpper u)]
  let padR : List (ℚ × Fin n × TreeLSPlusTree n) :=
    (List.finRange n).flatMap fun u =>
      match ρ u with
      | none => []
      | some false => [(m u - b u, v, .axiomNonneg u)]
      | some true => [(m u - b u, v, .axiomUpper u)]
  .combine [] ((1, v, tR) :: padR) ((1, v, tL) :: padL) [] (branchPenaltyIneq ρ 1 m)

/-- Exact validity and `IsLinearLS` preservation of `mergeBranchNode`. -/
theorem mergeBranchNode_valid {n : Nat} {cnf : CNF n} {ρ : PartialAssign n} {v : Fin n}
    (hv : ρ v = none) {a b : Fin n → ℚ} {tL tR : TreeLSPlusTree n}
    (htL : tL.Valid cnf) (htR : tR.Valid cnf)
    (hcL : tL.conclusion = branchPenaltyIneq (assignSet ρ v false) 1 a)
    (hcR : tR.conclusion = branchPenaltyIneq (assignSet ρ v true) 1 b) :
    (mergeBranchNode ρ v a b tL tR).Valid cnf ∧
    (tL.IsLinearLS → tR.IsLinearLS → (mergeBranchNode ρ v a b tL tR).IsLinearLS) := by
  let m : Fin n → ℚ := fun u => max (a u) (b u)
  let padL : List (ℚ × Fin n × TreeLSPlusTree n) :=
    (List.finRange n).flatMap fun u =>
      match ρ u with
      | none => []
      | some false => [(m u - a u, v, .axiomNonneg u)]
      | some true => [(m u - a u, v, .axiomUpper u)]
  let padR : List (ℚ × Fin n × TreeLSPlusTree n) :=
    (List.finRange n).flatMap fun u =>
      match ρ u with
      | none => []
      | some false => [(m u - b u, v, .axiomNonneg u)]
      | some true => [(m u - b u, v, .axiomUpper u)]
  have hpadL_ok : ∀ t ∈ padL, 0 ≤ t.1 ∧ t.2.2.Valid cnf ∧ t.2.2.IsLinearLS := by
    intro t ht
    simp only [padL, List.mem_flatMap, List.mem_finRange, true_and] at ht
    obtain ⟨u, hu⟩ := ht
    cases hru : ρ u with
    | none => rw [hru] at hu; cases hu
    | some s =>
        rw [hru] at hu
        cases s <;> simp only [List.mem_singleton] at hu <;> subst hu
        · exact ⟨sub_nonneg.mpr (le_max_left _ _), by rw [TreeLSPlusTree.Valid]; trivial,
            by rw [TreeLSPlusTree.IsLinearLS]; trivial⟩
        · exact ⟨sub_nonneg.mpr (le_max_left _ _), by rw [TreeLSPlusTree.Valid]; trivial,
            by rw [TreeLSPlusTree.IsLinearLS]; trivial⟩
  have hpadR_ok : ∀ t ∈ padR, 0 ≤ t.1 ∧ t.2.2.Valid cnf ∧ t.2.2.IsLinearLS := by
    intro t ht
    simp only [padR, List.mem_flatMap, List.mem_finRange, true_and] at ht
    obtain ⟨u, hu⟩ := ht
    cases hru : ρ u with
    | none => rw [hru] at hu; cases hu
    | some s =>
        rw [hru] at hu
        cases s <;> simp only [List.mem_singleton] at hu <;> subst hu
        · exact ⟨sub_nonneg.mpr (le_max_right _ _), by rw [TreeLSPlusTree.Valid]; trivial,
            by rw [TreeLSPlusTree.IsLinearLS]; trivial⟩
        · exact ⟨sub_nonneg.mpr (le_max_right _ _), by rw [TreeLSPlusTree.Valid]; trivial,
            by rw [TreeLSPlusTree.IsLinearLS]; trivial⟩
  have hpen_eval : ∀ (ρ' : PartialAssign n) (δ : ℚ) (p : Fin n → ℚ) (x : Assignment n),
      (branchPenaltyIneq ρ' δ p).toQMLPoly.evalQ x =
        qSum (List.finRange n) (fun u =>
          match ρ' u with
          | none => 0
          | some false => if x u then p u else 0
          | some true => if x u then 0 else p u) - δ := by
    intro ρ' δ p x
    rw [QLineq.toQMLPoly_evalQ]
    dsimp only [QLineq.evalBool, branchPenaltyIneq]
    have hgen : ∀ xs : List (Fin n),
        qSum xs (fun u => if x u then (match ρ' u with | none => 0 | some false => p u | some true => -p u) else 0) +
        qSum xs (fun u => match ρ' u with | some true => p u | _ => 0) =
        qSum xs (fun u => match ρ' u with
          | none => 0
          | some false => if x u then p u else 0
          | some true => if x u then 0 else p u) := by
      intro xs
      induction xs with
      | nil => simp [qSum]
      | cons u us ih =>
          simp only [qSum, List.foldr_cons] at ih ⊢
          cases ρ' u with
          | none => simp only [ite_self]; linarith
          | some s => cases s <;> cases x u <;> simp <;> linarith
    have := hgen (List.finRange n)
    linarith
  have hpad_eval : ∀ (sign : Bool) (c : Fin n → ℚ) (x : Assignment n),
      let pad := (List.finRange n).flatMap fun u =>
        match ρ u with
        | none => []
        | some false => [(m u - c u, v, TreeLSPlusTree.axiomNonneg u)]
        | some true => [(m u - c u, v, TreeLSPlusTree.axiomUpper u)]
      (treeLiftPoly sign pad).evalQ x =
        (if (Lit.eval ⟨v, sign⟩ x) then
          qSum (List.finRange n) (fun u =>
            match ρ u with
            | none => 0
            | some false => if x u then m u - c u else 0
            | some true => if x u then 0 else m u - c u)
         else 0) := by
    intro sign c x
    have hlit : (QMLPoly.ofLit ⟨v, sign⟩).evalQ x = if Lit.eval ⟨v, sign⟩ x then 1 else 0 := by
      rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
      cases Lit.eval ⟨v, sign⟩ x <;> rfl
    have hnn_ev : ∀ u : Fin n, (QLineq.varNonneg u).toQMLPoly.evalQ x = if x u then 1 else 0 := by
      intro u
      rw [QLineq.toQMLPoly_evalQ, QLineq.evalBool_eq_evalLHS]
      have hsum : (QLineq.varNonneg u).evalLHS (assignToRat x) = assignToRat x u := by
        dsimp only [QLineq.evalLHS, QLineq.varNonneg]
        have hgen : ∀ xs : List (Fin n), xs.Nodup → u ∈ xs →
            qSum xs (fun w => (if w = u then (1 : ℚ) else 0) * assignToRat x w) = assignToRat x u := by
          intro xs hnd hm
          induction xs with
          | nil => cases hm
          | cons w ws ihw =>
              obtain ⟨hwn, hws⟩ := List.nodup_cons.mp hnd
              simp only [qSum, List.foldr_cons]
              rcases List.mem_cons.mp hm with rfl | hmw
              · have hz : ∀ ys : List (Fin n), u ∉ ys →
                    ys.foldr (fun y acc => (if y = u then (1 : ℚ) else 0) * assignToRat x y + acc) 0 = 0 := by
                  intro ys hnin
                  induction ys with
                  | nil => rfl
                  | cons y ys ihy =>
                      have hne : y ≠ u := fun e => hnin (e ▸ List.mem_cons_self)
                      simp only [List.foldr_cons, hne, ↓reduceIte, zero_mul, zero_add]
                      exact ihy fun h => hnin (List.mem_cons_of_mem _ h)
                rw [hz ws hwn]; simp
              · have hne : w ≠ u := fun e => hwn (e ▸ hmw)
                simp only [hne, ↓reduceIte, zero_mul, zero_add]; exact ihw hws hmw
        exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange u)
      have hfunx : (fun w => if x w = true then (1 : ℚ) else 0) = assignToRat x :=
        funext fun w => by cases h : x w <;> simp [assignToRat, h]
      rw [hfunx, hsum]; dsimp only [QLineq.varNonneg, assignToRat]; cases x u <;> norm_num
    have hup_ev : ∀ u : Fin n, (QLineq.varUpper u).toQMLPoly.evalQ x = if x u then 0 else 1 := by
      intro u
      rw [QLineq.toQMLPoly_evalQ, QLineq.evalBool_eq_evalLHS]
      have hsum : (QLineq.varUpper u).evalLHS (assignToRat x) = -assignToRat x u := by
        dsimp only [QLineq.evalLHS, QLineq.varUpper]
        have hgen : ∀ xs : List (Fin n), xs.Nodup → u ∈ xs →
            qSum xs (fun w => (if w = u then (-1 : ℚ) else 0) * assignToRat x w) = -assignToRat x u := by
          intro xs hnd hm
          induction xs with
          | nil => cases hm
          | cons w ws ihw =>
              obtain ⟨hwn, hws⟩ := List.nodup_cons.mp hnd
              simp only [qSum, List.foldr_cons]
              rcases List.mem_cons.mp hm with rfl | hmw
              · have hz : ∀ ys : List (Fin n), u ∉ ys →
                    ys.foldr (fun y acc => (if y = u then (-1 : ℚ) else 0) * assignToRat x y + acc) 0 = 0 := by
                  intro ys hnin
                  induction ys with
                  | nil => rfl
                  | cons y ys ihy =>
                      have hne : y ≠ u := fun e => hnin (e ▸ List.mem_cons_self)
                      simp only [List.foldr_cons, hne, ↓reduceIte, zero_mul, zero_add]
                      exact ihy fun h => hnin (List.mem_cons_of_mem _ h)
                rw [hz ws hwn]; simp
              · have hne : w ≠ u := fun e => hwn (e ▸ hmw)
                simp only [hne, ↓reduceIte, zero_mul, zero_add]; exact ihw hws hmw
        exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange u)
      have hfunx : (fun w => if x w = true then (1 : ℚ) else 0) = assignToRat x :=
        funext fun w => by cases h : x w <;> simp [assignToRat, h]
      rw [hfunx, hsum]; dsimp only [QLineq.varUpper, assignToRat]; cases x u <;> norm_num
    have hgen : ∀ xs : List (Fin n),
        (treeLiftPoly sign (xs.flatMap fun u =>
          match ρ u with
          | none => []
          | some false => [(m u - c u, v, TreeLSPlusTree.axiomNonneg u)]
          | some true => [(m u - c u, v, TreeLSPlusTree.axiomUpper u)])).evalQ x =
        if Lit.eval ⟨v, sign⟩ x then
          qSum xs (fun u =>
            match ρ u with
            | none => 0
            | some false => if x u then m u - c u else 0
            | some true => if x u then 0 else m u - c u)
        else 0 := by
      intro xs
      let termFn : Fin n → ℚ := fun u =>
        match ρ u with
        | none => 0
        | some false => if x u then m u - c u else 0
        | some true => if x u then 0 else m u - c u
      change _ = if Lit.eval ⟨v, sign⟩ x then qSum xs termFn else 0
      induction xs with
      | nil => simp [treeLiftPoly, qSum]
      | cons u us ih =>
          rw [List.flatMap_cons]
          change (treeLiftPoly sign ((match ρ u with
            | none => []
            | some false => [(m u - c u, v, TreeLSPlusTree.axiomNonneg u)]
            | some true => [(m u - c u, v, TreeLSPlusTree.axiomUpper u)]) ++ _)).evalQ x =
            if Lit.eval ⟨v, sign⟩ x then termFn u + qSum us termFn else 0
          cases hru : ρ u with
          | none =>
              have htu : termFn u = 0 := by dsimp only [termFn]; rw [hru]
              rw [List.nil_append, ih, htu, zero_add]
          | some s =>
              cases s with
              | false =>
                  have htu : termFn u = if x u then m u - c u else 0 := by
                    dsimp only [termFn]; rw [hru]
                  rw [List.cons_append, List.nil_append]
                  dsimp only [treeLiftPoly] at ih ⊢
                  rw [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
                    TreeLSPlusTree.conclusion, hlit, hnn_ev u, ih, htu]
                  cases Lit.eval ⟨v, sign⟩ x <;> cases x u <;> simp
              | true =>
                  have htu : termFn u = if x u then 0 else m u - c u := by
                    dsimp only [termFn]; rw [hru]
                  rw [List.cons_append, List.nil_append]
                  dsimp only [treeLiftPoly] at ih ⊢
                  rw [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
                    TreeLSPlusTree.conclusion, hlit, hup_ev u, ih, htu]
                  cases Lit.eval ⟨v, sign⟩ x <;> cases x u <;> simp
    exact hgen (List.finRange n)
  have heq : (treeCombinePoly [] ((1, v, tR) :: padR) ((1, v, tL) :: padL) []).Equiv
      (branchPenaltyIneq ρ 1 m).toQMLPoly := by
    refine qmlPoly_equiv_of_forall_eval fun x => ?_
    dsimp only [treeCombinePoly, treeLinPoly, sqTermsPoly, List.foldr_nil]
    rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_zero,
      zero_add, add_zero]
    dsimp only [treeLiftPoly]
    rw [List.foldr_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
      QMLPoly.evalQ_scale, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, QMLPoly.evalQ_mul,
      hcL, hcR, one_mul, one_mul]
    have hpR : (padR.foldr (fun t acc =>
        (((QMLPoly.ofLit ⟨t.2.1, true⟩).mul t.2.2.conclusion.toQMLPoly).scale t.1).add acc)
        (QMLPoly.zero n)).evalQ x =
        if Lit.eval ⟨v, true⟩ x then
          qSum (List.finRange n) (fun u => match ρ u with
            | none => 0 | some false => if x u then m u - b u else 0
            | some true => if x u then 0 else m u - b u)
        else 0 := hpad_eval true b x
    have hpL : (padL.foldr (fun t acc =>
        (((QMLPoly.ofLit ⟨t.2.1, false⟩).mul t.2.2.conclusion.toQMLPoly).scale t.1).add acc)
        (QMLPoly.zero n)).evalQ x =
        if Lit.eval ⟨v, false⟩ x then
          qSum (List.finRange n) (fun u => match ρ u with
            | none => 0 | some false => if x u then m u - a u else 0
            | some true => if x u then 0 else m u - a u)
        else 0 := hpad_eval false a x
    rw [hpen_eval _ 1 b x, hpen_eval _ 1 a x, hpen_eval ρ 1 m x, hpR, hpL]
    have hlitT : (QMLPoly.ofLit ⟨v, true⟩).evalQ x = if x v then 1 else 0 := by
      rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
      cases h : x v <;> simp [Lit.eval, h]
    have hlitF : (QMLPoly.ofLit ⟨v, false⟩).evalQ x = if x v then 0 else 1 := by
      rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
      cases h : x v <;> simp [Lit.eval, h]
    rw [hlitT, hlitF]
    cases hxv : x v with
    | false =>
        simp only [Lit.eval, hxv, beq_self_eq_true, Bool.false_beq, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul, add_zero]
        have hcombine : ∀ xs : List (Fin n),
            qSum xs (fun u => match assignSet ρ v false u with
              | none => 0
              | some false => if x u then a u else 0
              | some true => if x u then 0 else a u) +
            qSum xs (fun u => match ρ u with
              | none => 0
              | some false => if x u then m u - a u else 0
              | some true => if x u then 0 else m u - a u) =
            qSum xs (fun u => match ρ u with
              | none => 0
              | some false => if x u then m u else 0
              | some true => if x u then 0 else m u) := by
          intro xs
          induction xs with
          | nil => simp [qSum]
          | cons u us ih =>
              have hstep :
                  (match assignSet ρ v false u with
                    | none => (0 : ℚ)
                    | some false => if x u then a u else 0
                    | some true => if x u then 0 else a u) +
                  (match ρ u with
                    | none => 0
                    | some false => if x u then m u - a u else 0
                    | some true => if x u then 0 else m u - a u) =
                  (match ρ u with
                    | none => 0
                    | some false => if x u then m u else 0
                    | some true => if x u then 0 else m u) := by
                by_cases huv : u = v
                · subst huv; simp [assignSet, hxv, hv]
                · simp only [assignSet, huv, ↓reduceIte]
                  cases ρ u with
                  | none => ring
                  | some s => cases s <;> cases x u <;> simp
              change _ + qSum us _ + (_ + qSum us _) = _ + qSum us _
              linarith
        have := hcombine (List.finRange n); linarith
    | true =>
        simp only [Lit.eval, hxv, beq_self_eq_true, Bool.true_beq, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul, add_zero]
        have hcombine : ∀ xs : List (Fin n),
            qSum xs (fun u => match assignSet ρ v true u with
              | none => 0
              | some false => if x u then b u else 0
              | some true => if x u then 0 else b u) +
            qSum xs (fun u => match ρ u with
              | none => 0
              | some false => if x u then m u - b u else 0
              | some true => if x u then 0 else m u - b u) =
            qSum xs (fun u => match ρ u with
              | none => 0
              | some false => if x u then m u else 0
              | some true => if x u then 0 else m u) := by
          intro xs
          induction xs with
          | nil => simp [qSum]
          | cons u us ih =>
              have hstep :
                  (match assignSet ρ v true u with
                    | none => (0 : ℚ)
                    | some false => if x u then b u else 0
                    | some true => if x u then 0 else b u) +
                  (match ρ u with
                    | none => 0
                    | some false => if x u then m u - b u else 0
                    | some true => if x u then 0 else m u - b u) =
                  (match ρ u with
                    | none => 0
                    | some false => if x u then m u else 0
                    | some true => if x u then 0 else m u) := by
                by_cases huv : u = v
                · subst huv; simp [assignSet, hxv, hv]
                · simp only [assignSet, huv, ↓reduceIte]
                  cases ρ u with
                  | none => ring
                  | some s => cases s <;> cases x u <;> simp
              change _ + qSum us _ + (_ + qSum us _) = _ + qSum us _
              linarith
        have := hcombine (List.finRange n); linarith
  dsimp only [mergeBranchNode]
  rw [TreeLSPlusTree.Valid, TreeLSPlusTree.IsLinearLS]
  refine ⟨⟨(fun _ h => by cases h), ?_, ?_, (fun _ h => by cases h), heq⟩, fun hL hR => ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | htr
    · exact ⟨zero_le_one, htR⟩
    · exact ⟨(hpadR_ok t htr).1, (hpadR_ok t htr).2.1⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | htl
    · exact ⟨zero_le_one, htL⟩
    · exact ⟨(hpadL_ok t htl).1, (hpadL_ok t htl).2.1⟩
  · refine ⟨rfl, (fun _ h => by cases h), ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htr
      · exact hR
      · exact (hpadR_ok t htr).2.2
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · exact hL
      · exact (hpadL_ok t htl).2.2

/-- Scale a `TreeLSPlusTree` deriving `branchPenaltyIneq ρ δ pen` (`δ > 0`) to derive
`branchPenaltyIneq ρ 1 (fun u => pen u / δ)`. -/
def normalizeBranchLeaf {n : Nat} (ρ : PartialAssign n) (δ : ℚ) (pen : Fin n → ℚ)
    (deriv : TreeLSPlusTree n) : TreeLSPlusTree n :=
  .combine [(1 / δ, deriv)] [] [] [] (branchPenaltyIneq ρ 1 (fun u => pen u / δ))

/-- Validity of `normalizeBranchLeaf`. -/
theorem normalizeBranchLeaf_valid {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {δ : ℚ} {pen : Fin n → ℚ} {deriv : TreeLSPlusTree n}
    (hδ : 0 < δ) (hdv : deriv.Valid cnf) (hconc : deriv.conclusion = branchPenaltyIneq ρ δ pen) :
    (normalizeBranchLeaf ρ δ pen deriv).Valid cnf ∧
    (deriv.IsLinearLS → (normalizeBranchLeaf ρ δ pen deriv).IsLinearLS) := by
  have hne : δ ≠ 0 := ne_of_gt hδ
  have heq : (treeCombinePoly [(1 / δ, deriv)] [] [] []).Equiv
      (branchPenaltyIneq ρ 1 (fun u => pen u / δ)).toQMLPoly := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    dsimp only [treeCombinePoly, treeLinPoly, treeLiftPoly, sqTermsPoly, List.foldr_cons,
      List.foldr_nil]
    rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
      QMLPoly.evalQ_scale, QMLPoly.evalQ_zero, add_zero, add_zero, add_zero, hconc]
    rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ]
    dsimp only [QLineq.evalBool, branchPenaltyIneq]
    have hq1 : ∀ xs : List (Fin n),
        (1 / δ) * qSum xs (fun u => if a u then (match ρ u with
          | none => 0 | some false => pen u | some true => -pen u) else 0) =
        qSum xs (fun u => if a u then (match ρ u with
          | none => 0 | some false => pen u / δ | some true => -(pen u / δ)) else 0) := by
      intro xs
      induction xs with
      | nil => simp [qSum]
      | cons u us ih =>
          simp only [qSum, List.foldr_cons, mul_add, ih]
          congr 1
          cases a u <;> [simp; (cases ρ u with | none => simp | some s => cases s <;> simp <;> ring)]
    have hq2 : ∀ xs : List (Fin n),
        (1 / δ) * qSum xs (fun u => match ρ u with | some true => pen u | _ => 0) =
        qSum xs (fun u => match ρ u with | some true => pen u / δ | _ => 0) := by
      intro xs
      induction xs with
      | nil => simp [qSum]
      | cons u us ih =>
          simp only [qSum, List.foldr_cons, mul_add, ih]
          congr 1
          cases ρ u with
          | none => simp
          | some s =>
              cases s
              · simp
              · simp; ring
    have h1 := hq1 (List.finRange n)
    have h2 := hq2 (List.finRange n)
    have h3 : (1 / δ) * δ = 1 := one_div_mul_cancel hne
    linarith
  dsimp only [normalizeBranchLeaf]
  rw [TreeLSPlusTree.Valid, TreeLSPlusTree.IsLinearLS]
  refine ⟨⟨(fun t ht => by
    simp only [List.mem_singleton] at ht; subst ht
    exact ⟨div_nonneg zero_le_one (le_of_lt hδ), hdv⟩),
    (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), heq⟩,
    fun hL => ⟨rfl, (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact hL),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩

/-- Compile any valid `LSBranchTree n` at `ρ` into a syntactic `TreeLSPlusTree n` deriving
`branchPenaltyIneq ρ 1 pen'`. -/
def compileLSBranch {n : Nat} (ρ : PartialAssign n) :
    LSBranchTree n → (Fin n → ℚ) × TreeLSPlusTree n
  | .leaf δ pen deriv =>
      (fun u => pen u / δ, normalizeBranchLeaf ρ δ pen deriv)
  | .branch v l r =>
      let (a, tL) := compileLSBranch (assignSet ρ v false) l
      let (b, tR) := compileLSBranch (assignSet ρ v true) r
      (fun u => max (a u) (b u), mergeBranchNode ρ v a b tL tR)

private theorem compileLSBranch_spec {n r : Nat} {cnf : CNF n} {linearOnly : Bool} :
    ∀ (t : LSBranchTree n) (ρ : PartialAssign n),
      t.Valid cnf r linearOnly ρ →
      let res := compileLSBranch ρ t
      res.2.Valid cnf ∧
      res.2.conclusion = branchPenaltyIneq ρ 1 res.1 ∧
      (linearOnly = true → res.2.IsLinearLS) := by
  intro t
  induction t with
  | leaf δ pen deriv =>
      intro ρ ⟨hδ, _, hdv, _, hlin, hconc⟩
      obtain ⟨hv, hl⟩ := normalizeBranchLeaf_valid hδ hdv hconc
      exact ⟨hv, rfl, fun ht => hl (hlin ht)⟩
  | branch v l rt ihL ihR =>
      intro ρ ⟨hnone, hl, hr⟩
      have h1 := ihL (assignSet ρ v false) hl
      have h2 := ihR (assignSet ρ v true) hr
      obtain ⟨hvm, hlm⟩ := mergeBranchNode_valid hnone h1.1 h2.1 h1.2.1 h2.2.1
      exact ⟨hvm, rfl, fun ht => hlm (h1.2.2 ht) (h2.2.2 ht)⟩

/-- Exact compilation of any `TreeLSPlusBranchProof r cnf` into a syntactic `TreeLSPlusProof cnf`
(and hence into `LSPlusDAGProof cnf` via `treeLSPlus_to_lsPlusDAG`). -/
def treeLSPlusBranch_to_treeLSPlus {r n : Nat} {cnf : CNF n}
    (π : TreeLSPlusBranchProof r cnf) : TreeLSPlusProof cnf :=
  have hspec := compileLSBranch_spec π.tree (emptyAssign n) π.valid
  { tree := (compileLSBranch (emptyAssign n) π.tree).2
    valid := hspec.1
    contra := by
      rw [hspec.2.1]
      dsimp only [QLineq.isContradiction, branchPenaltyIneq, emptyAssign]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        decide_eq_true_eq]
      refine ⟨fun _ => trivial, ?_⟩
      have hz : ∀ xs : List (Fin n), qSum xs (fun _ => (0 : ℚ)) = 0 := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [qSum, ih]
      rw [hz]; norm_num }

/-- Exact compilation of any linear `TreeLSBranchProof r cnf` into a syntactic `TreeLSProof cnf`. -/
def treeLSBranch_to_treeLS {r n : Nat} {cnf : CNF n}
    (π : TreeLSBranchProof r cnf) : TreeLSProof cnf :=
  have hspec := compileLSBranch_spec π.tree (emptyAssign n) π.valid
  { toTreeLSPlusProof := treeLSPlusBranch_to_treeLSPlus π.toLSPlus
    linear_only := hspec.2.2 rfl }

end PNP.TreeLikeLSAndProtectionMatrixCore
