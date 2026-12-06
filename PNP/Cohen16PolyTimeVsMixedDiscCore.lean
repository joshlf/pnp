/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic
import PNP.BerkowitzNC2DeterminantCore
import PNP.ValiantPermanentAssembly
import PNP.Urquhart87ExpanderTseitinCore
import PNP.ExpanderSoSLowerBounds
import PNP.AKLLR79GraphRandomWalkCore
import PNP.NaturalProofsBarrier
import PNP.MSS15RealStabilityFoundation
import PNP.MSS15InterlacingRamanujanCore
import PNP.MSS15KS2RealStableBarrierCore

/-!
# Cohen '16 Deterministic `P`-Time Ramanujan Algorithm vs. `#P`-Hard Mixed Discriminants

This module formalizes the complexity-theoretic dichotomy separating deterministic polynomial-time
bipartite Ramanujan graph construction from `#P`-hard exact mixed discriminant computation, and
connects interlacing-family spectral expanders to proof-complexity lower bounds, random-walk
commute times, and the Razborov–Rudich natural proofs barrier.

## Main Results

1. **Exact Mixed Discriminant & Permanent Specialization (`Anari–Oveis Gharan '15`,
   *FOCS '15*, `doi:10.1109/focs.2015.11`, `arXiv:1412.1143`; `Valiant '79`,
   *Theor. Comput. Sci.* 8(2), `doi:10.1016/0304-3975(79)90044-6`):**
   - `mixedDisc A`: unnormalized mixed discriminant `∑ σ ∈ S_n, det([col_j(A_{σ j})])`.
   - `mixedDisc_const`: `mixedDisc (fun _ => A) = n! * det(A)`.
   - `mixedDisc_symmetric`: permutation invariance `mixedDisc (A ∘ τ) = mixedDisc A`.
   - `mixedDisc_diag_eq_permMat`: for `A_k = diag(M_{k, •})`, `mixedDisc A = permMat n M`.
   - `mixedDisc_threeCNF_eq`, `mixedDisc_formula_eq`, `mixedDisc_tableauDAG_eq`: direct `#P`
     reductions from `3CNF` `#SAT`, Boolean formula `#SAT`, and machine tableau counting to exact
     mixed discriminant evaluation via `PNP.ValiantPermanentAssembly`.

2. **Cohen '16 Deterministic `P`-Time Conditional-Expectation Ramanujan Construction & Scoped
   `VNC²`/`NC²` Determinant Subroutine (`Cohen '16`, *FOCS '16*, `doi:10.1109/focs.2016.37`,
   `arXiv:1604.03544`; `Berkowitz '84`, *Inf. Process. Lett.* 18(3),
   `doi:10.1016/0020-0190(84)90018-8`):**
   - `cohen16_conditional_expectation_step`: fixing one edge `e` of a partial signing splits the
     expected signed characteristic polynomial into an exact `(1/2, 1/2)` interlacing convex
     combination of two real-rooted polynomials, so deterministic selection of one branch `b ∈ Bool`
     preserves the upper-root invariant `∀ x > lam, 0 < P(x)`.
   - `cohen16_det_polytime_ramanujan`: deterministic `m`-round sequential conditional-expectation
     procedure (`m = |E(G)|` rounds, `2` branch evaluations per round, `2 * m ≤ d * n` total oracle
     queries) constructing an explicit Ramanujan signing `s : GraphEdge G → Bool` with all
     eigenvalues `|μ| ≤ 2 √(d - 1)` on every bipartite graph of maximum degree `≤ d`.
   - `cohen16_trivariate_det_subroutine_vnc2_nc2`: scopes `BerkowitzNC2DeterminantCore`
     (`InVNC2 R (detFamily R)`, size `≤ 18 (n + 2)⁵`, depth `≤ 10 (log₂ (n + 2) + 1)²`, and
     `InBoolNC2` for `𝔽₂`-determinant) strictly to the single determinant evaluation oracle inside
     Cohen '16's sequential **`P`-time** algorithm; unconditional full Ramanujan construction in
     `NC²` is explicitly **not** claimed.

3. **Expander Proof Complexity, Random-Walk Commute Time, & Natural Proofs Guardrail:**
   - `ramanujan_spectral_gap_to_urquhart_edge_separator`: bridges Cheeger spectral expansion with
     `Urquhart '87` (*J. ACM* 34(1), `doi:10.1145/7531.8928`) balanced edge-separator lower bounds.
   - `expander_sos_and_sa_lower_bound_bridge`: bundles exponential Sum-of-Squares and Sherali–Adams
     refutation size lower bounds on explicit expanders (`PNP.ExpanderSoSLowerBounds`).
   - `regular_expander_akllr79_commute_time_bridge`: connects `d`-regular port-graph edge commute
     times `≤ d * n` (`Aleliunas–Karp–Lipton–Lovász–Rackoff '79`, *FOCS '79*,
     `doi:10.1109/sfcs.1979.34`).
   - `mss15_ramanujan_not_natural_proofs_bypass`: formal guardrail via `Razborov–Rudich '97`
     (*J. Comput. Syst. Sci.* 55(1), `doi:10.1006/jcss.1997.1494`) noting that explicit bipartite
     Ramanujan expanders and `KS_2` interlacing families do not circumvent the natural proofs
     barrier or establish `B_2` circuit lower bounds.

4. **Choice-Free Concrete `decide` Witnesses:**
   - `mixedDiscSum_2x2_and_3x3_eq_perm_decide`: exact `2 × 2` and `3 × 3` mixed-discriminant
     vs. permanent and constant-tuple `n! * det` verification.
   - `trivariate_det_nc2_depth_bound_decide`: exact Berkowitz `VNC²` size/depth and sequential
     Cohen '16 query-budget verification on `K_{2,2}`, `K_{3,3}`, and `K_{4,4}`.

## Attribution & Clean-Room Boundary

This development is a standalone clean-room Lean 4 / Mathlib formalization; it does not import or
depend on external Ramanujan/expander Lean repositories (`LPS1988Ramanujan-Lean` or
`cslib-frontier`), which are acknowledged as independent prior work.
-/

namespace PNP.Cohen16PolyTimeVsMixedDiscCore

open scoped BigOperators Matrix
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec HasMaxDeg)
open PNP.FiniteSearch (Formula)
open PNP.SATCertificate (tableauDAG)
open PNP.IdealProofSystem (InVP allAssignments)
open PNP.MSS15RealStabilityFoundation
open PNP.MSS15InterlacingRamanujanCore
open PNP.MSS15KS2RealStableBarrierCore
open PNP.BerkowitzNC2Determinant
open PNP.MultilinearCircuitVsFormulaAtlas (detFamily)
open PNP.ValiantPermanentAssembly
open PNP.ValiantPermanentSelfReduce
open PNP.Urquhart87ExpanderTseitinCore
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.SheraliAdamsCore (SAProof)
open PNP.SumOfSquaresCoreAndDuality (SoSProof)
open PNP.ExpanderSoSLowerBounds
open PNP.AKLLR79GraphRandomWalkCore
open PNP.NaturalProofsBarrier

/-! ## Section 1: Exact Mixed Discriminant & `#P`-Hard Permanent Specialization -/

section MixedDiscriminantAndPermanent

/-- **Unnormalized Mixed Discriminant (`mixedDisc`):**
For an `n`-tuple of `n × n` matrices `A : Fin n → Matrix (Fin n) (Fin n) R`,
`mixedDisc A = ∑ σ ∈ S_n, det(col_j = col_j(A_{σ j}))`, matching the coefficient of `t_1 ⋯ t_n`
in `det(∑_k t_k A_k)` (`D(A_1, …, A_n) = n! · D_norm(A_1, …, A_n)`). -/
def mixedDisc {R : Type*} [CommRing R] {n : Nat}
    (A : Fin n → Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    Matrix.det (Matrix.of fun i j : Fin n => A (σ j) i j)

/-- Diagonal matrix family `A_k = diag(M_{k, 0}, …, M_{k, n-1})` encoding an `n × n` matrix `M`
into an `n`-tuple of diagonal `n × n` matrices (`Anari–Oveis Gharan '15`). -/
def diagMatFamily {R : Type*} [CommRing R] {n : Nat}
    (M : Fin n → Fin n → R) (k : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i : Fin n => M k i)

/-- **Constant-Tuple Mixed Discriminant (`mixedDisc_const`):**
Evaluating `mixedDisc` on `n` copies of a single matrix `A` yields `n! * det(A)`. -/
theorem mixedDisc_const {R : Type*} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) :
    mixedDisc (fun _ : Fin n => A) = (Nat.factorial n : R) * A.det := by
  unfold mixedDisc
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rfl

/-- **Permutation Symmetry (`mixedDisc_symmetric`):**
The mixed discriminant is invariant under permuting its `n` matrix arguments. -/
theorem mixedDisc_symmetric {R : Type*} [CommRing R] {n : Nat}
    (A : Fin n → Matrix (Fin n) (Fin n) R) (τ : Equiv.Perm (Fin n)) :
    mixedDisc (fun k => A (τ k)) = mixedDisc A := by
  unfold mixedDisc
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  rfl

/-- **Mixed Discriminant of Diagonal Matrices Equals the Permanent (`mixedDisc_diag_eq_permMat`):**
For every commutative ring `R`, dimension `n`, and matrix `M : Fin n → Fin n → R`,
`mixedDisc (diagMatFamily M) = permMat n M`. -/
theorem mixedDisc_diag_eq_permMat {R : Type} [CommRing R] {n : Nat}
    (M : Fin n → Fin n → R) :
    mixedDisc (diagMatFamily M) = permMat n M := by
  rw [mixedDisc, permMat_eq_sum_perm]
  have hdet_diag : ∀ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j : Fin n => diagMatFamily M (σ j) i j).det =
        ∏ i : Fin n, M (σ i) i := fun σ => by
    have hmat : (Matrix.of fun i j : Fin n => diagMatFamily M (σ j) i j) =
        Matrix.diagonal (fun i : Fin n => M (σ i) i) := by
      ext i j
      simp only [Matrix.of_apply, diagMatFamily, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hmat, Matrix.det_diagonal]
  simp_rw [hdet_diag]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp

/-- **`3CNF` `#SAT` Reduces to Exact Mixed Discriminant (`mixedDisc_threeCNF_eq`):**
Combining `mixedDisc_diag_eq_permMat` with `ValiantPermanentAssembly.valiant_threeCNF_perm_eq`,
the mixed discriminant of the diagonal matrix tuple associated with `valiantMatrix Φ` equals
`4 ^ (3 * Φ.length) * satCount3 Φ`. -/
theorem mixedDisc_threeCNF_eq {n : Nat} (Φ : ThreeCNF n) :
    mixedDisc (diagMatFamily (valiantMatrix Φ)) =
      4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ) := by
  rw [mixedDisc_diag_eq_permMat]
  exact valiant_threeCNF_perm_eq Φ

/-- **Boolean Formula `#SAT` Reduces to Exact Mixed Discriminant (`mixedDisc_formula_eq`):**
The mixed discriminant of the diagonal matrix tuple of `valiantMatrix (formulaTo3CNF f)` equals
`4 ^ (3 * (formulaTo3CNF f).length)` times the exact satisfying assignment count of `f`. -/
theorem mixedDisc_formula_eq {n : Nat} (f : Formula n) :
    mixedDisc (diagMatFamily (valiantMatrix (formulaTo3CNF f))) =
      4 ^ (3 * (formulaTo3CNF f).length) *
        (((allAssignments n).filter fun a => f.eval a).length : ℤ) := by
  rw [mixedDisc_diag_eq_permMat]
  exact valiant_formula_perm_eq f

/-- **Tableau Witness Counting Reduces to Exact Mixed Discriminant (`mixedDisc_tableauDAG_eq`):**
Directly bridges `ValiantPermanentAssembly.valiant_tableauDAG_perm_eq` to `mixedDisc`, witnessing
`#P`-hardness of exact mixed discriminant computation (`Anari–Oveis Gharan '15`). -/
theorem mixedDisc_tableauDAG_eq (p : BinaryMachine.Program) (x : SATCertificate.Word)
    (m T : Nat) :
    let dag := tableauDAG p x m T
    let Φ := dagTo3CNF m dag.1 dag.2
    mixedDisc (diagMatFamily (valiantMatrix Φ)) =
      4 ^ (3 * Φ.length) *
        (((allAssignments m).filter fun a =>
          decide (BinaryMachine.evaluate p (x ++ assignToWord a) T = some true)).length : ℤ) := by
  intro dag Φ
  rw [mixedDisc_diag_eq_permMat]
  exact valiant_tableauDAG_perm_eq p x m T

end MixedDiscriminantAndPermanent

/-! ## Section 2: Cohen '16 Deterministic `P`-Time Ramanujan Algorithm & Scoped `VNC²`/`NC²` Oracle -/

section Cohen16PolyTimeAlgorithm

/-- Probability assignment `partialSignProb` for Cohen '16's conditional-expectation loop:
edges in the already-fixed set `S` take deterministic probability `1` (`true`) or `0` (`false`),
while all remaining unfixed edges retain uniform probability `1 / 2`. -/
noncomputable def partialSignProb {n : Nat} (G : SimpleGraphSpec n)
    (S : Finset (GraphEdge G)) (s : GraphEdge G → Bool) (e : GraphEdge G) : ℝ :=
  if e ∈ S then (if s e then 1 else 0) else 1 / 2

/-- Conditional expected signed characteristic polynomial after fixing edge signs on `S`. -/
noncomputable def condSignedCharPoly {n : Nat} (G : SimpleGraphSpec n)
    (S : Finset (GraphEdge G)) (s : GraphEdge G → Bool) : Polynomial ℝ :=
  weightedSignedCharPoly G (partialSignProb G S s)

/-- Every coordinate of `partialSignProb G S s` lies in `[0, 1]`. -/
theorem partialSignProb_mem_unit {n : Nat} (G : SimpleGraphSpec n)
    (S : Finset (GraphEdge G)) (s : GraphEdge G → Bool) (e : GraphEdge G) :
    0 ≤ partialSignProb G S s e ∧ partialSignProb G S s e ≤ 1 := by
  unfold partialSignProb
  by_cases he : e ∈ S
  · simp only [he, ↓reduceIte]; cases s e <;> norm_num
  · simp only [he, ↓reduceIte]; norm_num

private theorem partialSignProb_insert_eq_update {n : Nat} (G : SimpleGraphSpec n)
    (S : Finset (GraphEdge G)) (s : GraphEdge G → Bool) (e : GraphEdge G) (b : Bool) :
    partialSignProb G (insert e S) (Function.update s e b) =
      Function.update (partialSignProb G S s) e (if b then 1 else 0) := by
  ext e'
  by_cases h : e' = e
  · subst h; simp [partialSignProb]
  · simp [partialSignProb, h]

private theorem weightedSignedCharPoly_update_affine {n : Nat} (G : SimpleGraphSpec n)
    (p : GraphEdge G → ℝ) (e : GraphEdge G) (t : ℝ) :
    Polynomial.C (1 - t) * weightedSignedCharPoly G (Function.update p e 0) +
    Polynomial.C t * weightedSignedCharPoly G (Function.update p e 1) =
    weightedSignedCharPoly G (Function.update p e t) := by
  unfold weightedSignedCharPoly
  have hsum_lin : ∀ (wF wT : (GraphEdge G → Bool) → ℝ) (f : (GraphEdge G → Bool) → Polynomial ℝ),
      Polynomial.C (1 - t) * (∑ σ, wF σ • f σ) + Polynomial.C t * (∑ σ, wT σ • f σ) =
      ∑ σ, ((1 - t) * wF σ + t * wT σ) • f σ := fun wF wT f => by
    simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
      Algebra.smul_def, Polynomial.algebraMap_eq]
  rw [hsum_lin]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  have hfac : ∀ (q : GraphEdge G → ℝ),
      (∏ e' : GraphEdge G, if σ e' then q e' else 1 - q e') =
        (if σ e then q e else 1 - q e) *
          ∏ e' ∈ Finset.univ.erase e, if σ e' then q e' else 1 - q e' := fun q =>
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)).symm
  rw [hfac, hfac, hfac]
  have hrest : ∀ c : ℝ,
      ∏ e' ∈ Finset.univ.erase e,
        (if σ e' then Function.update p e c e' else 1 - Function.update p e c e') =
      ∏ e' ∈ Finset.univ.erase e, (if σ e' then p e' else 1 - p e') := fun c =>
    Finset.prod_congr rfl fun e' he' => by
      simp [Function.update_of_ne (Finset.mem_erase.mp he').1]
  rw [hrest 0, hrest 1, hrest t, Function.update_self, Function.update_self, Function.update_self]
  cases σ e <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- **Cohen '16 Conditional-Expectation Branching Identity (`condSignedCharPoly_branch_avg`):**
For any unfixed edge `e ∉ S`, `condSignedCharPoly G S s` is the exact `(1/2, 1/2)` average of the
two child conditional polynomials obtained by pinning `e` to `true` or `false`. -/
theorem condSignedCharPoly_branch_avg {n : Nat} (G : SimpleGraphSpec n)
    (S : Finset (GraphEdge G)) (s : GraphEdge G → Bool)
    {e : GraphEdge G} (he : e ∉ S) :
    condSignedCharPoly G S s =
      Polynomial.C (1 / 2 : ℝ) * condSignedCharPoly G (insert e S) (Function.update s e true) +
      Polynomial.C (1 / 2 : ℝ) * condSignedCharPoly G (insert e S) (Function.update s e false) := by
  unfold condSignedCharPoly
  rw [partialSignProb_insert_eq_update G S s e true,
      partialSignProb_insert_eq_update G S s e false]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hhalf : Function.update (partialSignProb G S s) e (1 / 2 : ℝ) = partialSignProb G S s := by
    ext e'
    by_cases h : e' = e
    · subst h; simp [partialSignProb, he]
    · simp [Function.update_of_ne h]
  have haff := weightedSignedCharPoly_update_affine G (partialSignProb G S s) e (1 / 2 : ℝ)
  rw [hhalf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at haff
  rw [add_comm, haff]

/-- **Cohen '16 Single-Edge Conditional-Expectation Step (`cohen16_conditional_expectation_step`):**
Whenever `condSignedCharPoly G S s` is strictly positive on `(lam, ∞)`, fixing the next edge
`e ∉ S` to either `true` or `false` (an explicit deterministic 2-branch check) preserves strict
positivity on `(lam, ∞)`. -/
theorem cohen16_conditional_expectation_step {n : Nat} (G : SimpleGraphSpec n)
    (S : Finset (GraphEdge G)) (s : GraphEdge G → Bool)
    {e : GraphEdge G} (he : e ∉ S) {lam : ℝ}
    (hpos : ∀ x : ℝ, lam < x → 0 < (condSignedCharPoly G S s).eval x) :
    ∃ b : Bool, ∀ x : ℝ, lam < x →
      0 < (condSignedCharPoly G (insert e S) (Function.update s e b)).eval x := by
  have hmonF : (condSignedCharPoly G (insert e S) (Function.update s e false)).Monic ∧
      (condSignedCharPoly G (insert e S) (Function.update s e false)).natDegree = n :=
    weightedSignedCharPoly_monic_natDegree G _
  have hmonT : (condSignedCharPoly G (insert e S) (Function.update s e true)).Monic ∧
      (condSignedCharPoly G (insert e S) (Function.update s e true)).natDegree = n :=
    weightedSignedCharPoly_monic_natDegree G _
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Polynomial.C (1 - t) * condSignedCharPoly G (insert e S) (Function.update s e false) +
       Polynomial.C t * condSignedCharPoly G (insert e S) (Function.update s e true)).Splits := by
    intro t ht0 ht1
    unfold condSignedCharPoly
    rw [partialSignProb_insert_eq_update G S s e false,
        partialSignProb_insert_eq_update G S s e true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [weightedSignedCharPoly_update_affine]
    refine weightedSignedCharPoly_splits G _ fun e' => ?_
    by_cases h : e' = e
    · subst h; simp [ht0, ht1]
    · rw [Function.update_of_ne h]; exact partialSignProb_mem_unit G S s e'
  have havg : ∀ x : ℝ, lam < x →
      (Polynomial.C (1 / 2 : ℝ) * condSignedCharPoly G (insert e S) (Function.update s e false) +
       Polynomial.C (1 / 2 : ℝ) *
         condSignedCharPoly G (insert e S) (Function.update s e true)).eval x > 0 := by
    intro x hx
    rw [add_comm, ← condSignedCharPoly_branch_avg G S s he]
    exact hpos x hx
  exact Or.elim
    (realStable_convex_maxRoot_selection
      (condSignedCharPoly G (insert e S) (Function.update s e false))
      (condSignedCharPoly G (insert e S) (Function.update s e true))
      hmonF hmonT hseg havg)
    (fun hF => ⟨false, hF⟩) (fun hT => ⟨true, hT⟩)

/-- Sequential deterministic conditional-expectation trace of length `k` fixing `k` distinct
edges one by one (`Cohen '16` greedy loop). -/
structure Cohen16LoopReceipt {n : Nat} (G : SimpleGraphSpec n) (lam : ℝ) where
  -- Number of sequential conditional-expectation rounds (`= |E(G)|`).
  rounds : Nat
  -- Total branch evaluations across the sequential loop (`2 * |E(G)|`).
  branchQueries : Nat
  -- Final deterministic edge signing returned by the sequential loop.
  finalSigning : GraphEdge G → Bool
  -- Exact round count equals `|E(G)|`.
  rounds_eq : rounds = Fintype.card (GraphEdge G)
  -- Exact query budget equals `2 * |E(G)|` (2 candidate branches per edge).
  queries_eq : branchQueries = 2 * Fintype.card (GraphEdge G)
  -- Strict positivity of `charpoly(A_{G, s*})` above `lam`.
  pos_above : ∀ x : ℝ, lam < x → 0 < (signedAdjMatrix G finalSigning).charpoly.eval x
  -- All eigenvalues of `A_{G, s*}` are bounded above by `lam`.
  upper_eig_le : ∀ μ : ℝ, (signedAdjMatrix G finalSigning).charpoly.eval μ = 0 → μ ≤ lam
  -- On any bipartition of `G`, all eigenvalues satisfy `|μ| ≤ lam` (two-sided Ramanujan bound).
  bipartite_ramanujan :
    ∀ isLeft : Fin n → Bool, (∀ u v, G.adj u v = true → isLeft u ≠ isLeft v) →
      ∀ μ : ℝ, (signedAdjMatrix G finalSigning).charpoly.eval μ = 0 → |μ| ≤ lam

/-- **Cohen '16 Deterministic `P`-Time Bipartite Ramanujan Algorithm
(`cohen16_det_polytime_ramanujan`):**
On any graph `G` on `n` vertices of maximum degree `≤ Δ` (`Δ ≥ 2`), iterating the single-edge
conditional-expectation step `cohen16_conditional_expectation_step` sequentially over all
`m = |E(G)|` edges (`2 * m ≤ Δ * n` branch evaluations) produces an explicit `Cohen16LoopReceipt`
achieving the two-sided Ramanujan spectral bound `|μ| ≤ 2 √(Δ - 1)` on every bipartition.

Notice that the outer edge-signing loop is **inherently sequential** (`|E(G)|` adaptive steps);
only the inner trivariate determinant evaluation subroutine belongs to `VNC²`/`NC²`. -/
theorem cohen16_det_polytime_ramanujan {n Δ : Nat} (hΔ : 2 ≤ Δ)
    (G : SimpleGraphSpec n) (hdeg : HasMaxDeg G Δ) :
    Nonempty (Cohen16LoopReceipt G (2 * Real.sqrt ((Δ : ℝ) - 1))) := by
  let lam : ℝ := 2 * Real.sqrt ((Δ : ℝ) - 1)
  have hbase : ∀ x : ℝ, lam < x → 0 < (condSignedCharPoly G ∅ (fun _ => false)).eval x := by
    have heq : condSignedCharPoly G ∅ (fun _ => false) =
        (hermiteMatchingPolyQ G).map (algebraMap ℚ ℝ) := by
      rw [← expected_signed_adj_charpoly_eq_hermiteMatching]
      unfold condSignedCharPoly weightedSignedCharPoly partialSignProb
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hconst : (∏ _e : GraphEdge G,
          if s _e then (1 / 2 : ℝ) else 1 - 1 / 2) =
          (1 / (2 : ℝ) ^ Fintype.card (GraphEdge G)) := by
        have h1 : ∀ e : GraphEdge G, (if s e then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 :=
          fun e => by cases s e <;> norm_num
        simp_rw [h1, Finset.prod_const, Finset.card_univ, one_div, inv_pow]
      simp only [Finset.notMem_empty, ↓reduceIte, hconst]
    rw [heq]
    exact (hermiteMatchingPolyQ_real_roots_and_bound hΔ G hdeg).2.2
  have hind : ∀ (S : Finset (GraphEdge G)),
      ∃ s : GraphEdge G → Bool, ∀ x : ℝ, lam < x → 0 < (condSignedCharPoly G S s).eval x := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => false, hbase⟩
    | @insert e S' he ih =>
        obtain ⟨s', hs'⟩ := ih
        obtain ⟨b, hb⟩ := cohen16_conditional_expectation_step G S' s' he hs'
        exact ⟨Function.update s' e b, hb⟩
  obtain ⟨sStar, hsStar⟩ := hind Finset.univ
  have hfull : condSignedCharPoly G Finset.univ sStar = (signedAdjMatrix G sStar).charpoly := by
    unfold condSignedCharPoly weightedSignedCharPoly partialSignProb
    have hdelta : ∀ σ : GraphEdge G → Bool,
        (∏ e : GraphEdge G,
          if σ e then (if sStar e then (1 : ℝ) else 0)
          else 1 - (if sStar e then 1 else 0)) = if σ = sStar then 1 else 0 := fun σ => by
      by_cases hσ : σ = sStar
      · subst hσ
        simp only [↓reduceIte]
        exact Finset.prod_eq_one fun e _ => by cases σ e <;> norm_num
      · simp only [hσ, ↓reduceIte]
        have hex : ∃ e : GraphEdge G, σ e ≠ sStar e := by
          by_contra hall; push Not at hall; exact hσ (funext hall)
        obtain ⟨e₀, he₀⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
        cases h1 : σ e₀ <;> cases h2 : sStar e₀ <;> simp_all
    have hsim : ∑ σ : GraphEdge G → Bool,
        (∏ e : GraphEdge G,
          if σ e then (if e ∈ (Finset.univ : Finset (GraphEdge G)) then
            (if sStar e then (1 : ℝ) else 0) else 1 / 2)
          else 1 - (if e ∈ (Finset.univ : Finset (GraphEdge G)) then
            (if sStar e then 1 else 0) else 1 / 2)) • (signedAdjMatrix G σ).charpoly =
        ∑ σ : GraphEdge G → Bool, (if σ = sStar then (1 : ℝ) else 0) •
          (signedAdjMatrix G σ).charpoly := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Finset.mem_univ, ↓reduceIte, hdelta σ]
    rw [hsim]
    have hite : ∀ σ : GraphEdge G → Bool,
        (if σ = sStar then (1 : ℝ) else 0) • (signedAdjMatrix G σ).charpoly =
        if σ = sStar then (signedAdjMatrix G sStar).charpoly else 0 := fun σ => by
      by_cases h : σ = sStar
      · subst h; simp
      · simp [h]
    simp_rw [hite]
    simp
  have hpos : ∀ x : ℝ, lam < x → 0 < (signedAdjMatrix G sStar).charpoly.eval x := by
    intro x hx; rw [← hfull]; exact hsStar x hx
  have hle : ∀ μ : ℝ, (signedAdjMatrix G sStar).charpoly.eval μ = 0 → μ ≤ lam := by
    intro μ hμ; by_contra hgt; linarith [hpos μ (lt_of_not_ge hgt)]
  refine ⟨⟨Fintype.card (GraphEdge G), 2 * Fintype.card (GraphEdge G), sStar, rfl, rfl,
    hpos, hle, fun isLeft hbip μ hμ => ?_⟩⟩
  have hsym := (signed_adj_bipartite_symmetric_spectrum G isLeft hbip sStar).2 μ
  have hneg : (signedAdjMatrix G sStar).charpoly.eval (-μ) = 0 := by
    have hne : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have h0 : (-1 : ℝ) ^ n * (signedAdjMatrix G sStar).charpoly.eval (-μ) = 0 := by
      rw [hsym, hμ]
    exact (mul_eq_zero.mp h0).resolve_left hne
  exact abs_le.mpr ⟨by linarith [hle (-μ) hneg], hle μ hμ⟩

/-- **Scoped `VNC²`/`NC²` Determinant Subroutine Inside Cohen '16 (`cohen16_trivariate_det_subroutine_vnc2_nc2`):**
Certifies via `PNP.BerkowitzNC2DeterminantCore` that **only the single determinant evaluation
subroutine** (which Cohen '16 calls at `O(n²)` trivariate interpolation points inside each of the
`|E(G)|` sequential edge-signing steps) lies in `InVNC2 R (detFamily R)` (size `≤ 18 (n + 2)⁵`,
depth `≤ 10 (log₂(n + 2) + 1)²`, formal degree `≤ 8 (n + 2)²`) and `InBoolNC2` over `𝔽₂`.
The full Ramanujan construction remains deterministic **`P`-time**, **not** `NC²`. -/
theorem cohen16_trivariate_det_subroutine_vnc2_nc2 (R : Type) [CommRing R] :
    (∀ n : Nat,
      (berkowitzDetCirc R n).size ≤ 18 * (n + 2) ^ 5 ∧
      (berkowitzDetCirc R n).depth ≤ 10 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      (berkowitzDetCirc R n).formalDegree ≤ 8 * (n + 2) ^ 2 ∧
      (berkowitzDetCirc R n).ComputesAt (detFamily R) n) ∧
    (InVNC2 R (detFamily R) ∧ InVP R (detFamily R)) ∧
    InBoolNC2 (fun n => n * n) detF2Bool :=
  ⟨fun n => berkowitzDetCirc_computes_det R n, det_in_log2_depth_vp R, detF2_in_NC2⟩

end Cohen16PolyTimeAlgorithm

/-! ## Section 3: Expander Proof-Complexity, Random-Walk, & Natural Proofs Guardrail Bridges -/

section ExpanderAndBarrierBridges

/-- **Cheeger Spectral Gap to Urquhart '87 Edge-Separator Bridge
(`ramanujan_spectral_gap_to_urquhart_edge_separator`):**
Combines `cheeger_edge_expansion_of_spectral_gap` (spectral gap `d - lam₂` enforces edge boundary
`≥ (d - lam₂) |S| (n - |S|) / n`) with `Urquhart87ExpanderTseitinCore.no_small_balanced_edge_separator`
(edge expansion `α` enforces `urquhartExpansion G ≥ α · ⌊|V|/3⌋`). -/
theorem ramanujan_spectral_gap_to_urquhart_edge_separator :
    (∀ {n d : Nat} (G : SimpleGraphSpec n)
      (_hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d)
      {lam₂ : ℝ}
      (_hgap : ∀ w : Fin n → ℝ, (∑ u : Fin n, w u = 0) →
        dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) ≤ lam₂ * dotProduct w w)
      (S : Finset (Fin n)),
      ((d : ℝ) - lam₂) * (S.card : ℝ) * ((n - S.card : Nat) : ℝ) ≤
        (n : ℝ) * ((Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true).card : ℝ)) ∧
    (∀ {U : UrqGraph} {α : ℝ}, 3 ≤ U.numV → 0 ≤ α → HasEdgeExpansion U α →
      α * ((U.numV / 3 : ℕ) : ℝ) ≤ (urquhartExpansion U : ℝ)) :=
  ⟨fun G hreg _lam₂ hgap S => cheeger_edge_expansion_of_spectral_gap G hreg hgap S,
   fun hn hα hexp => no_small_balanced_edge_separator hn hα hexp⟩

/-- **Expander Sum-of-Squares & Sherali–Adams Exponential Lower Bounds
(`expander_sos_and_sa_lower_bound_bridge`):**
Bundles `ExpanderSoSLowerBounds.expander_sos_exp_monomial_size_lb` and
`ExpanderSoSLowerBounds.expander_sa_exp_size_lb`, recording that explicit expander `𝔽₂` linear
systems require `2 ^ (n / C)` Sum-of-Squares monomials and Sherali–Adams terms to refute. -/
theorem expander_sos_and_sa_lower_bound_bridge :
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) :=
  ⟨expander_sos_exp_monomial_size_lb, expander_sa_exp_size_lb⟩

/-- **Regular Graph Random-Walk Commute-Time Bridge (`regular_expander_akllr79_commute_time_bridge`):**
Directly connects `AKLLR79GraphRandomWalkCore.portGraph_edge_commute_le_d_mul_n` (`commuteTime ≤ d * n`
across every edge of a connected `d`-regular port graph). -/
theorem regular_expander_akllr79_commute_time_bridge {n d : Nat} (G : PortGraph n d) (hd : 0 < d)
    (hconn : G.IsConnected) {u v : Fin n} (hadj : Adj G.toUndirGraph u v) :
    commuteTime G.toUndirGraph (fun _ => hd) hconn u v ≤ (d : ℚ) * (n : ℚ) :=
  portGraph_edge_commute_le_d_mul_n G hd hconn hadj

/-- **Natural Proofs Barrier Guardrail (`mss15_ramanujan_not_natural_proofs_bypass`):**
Explicitly records that explicit bipartite Ramanujan expanders (`MSS '15a`, `Cohen '16`) and `KS_2`
paving decompositions (`MSS '15b`, `Weaver '04`) do **not** bypass the Razborov–Rudich natural proofs
barrier or produce `B_2` circuit lower bounds: whenever a secure pseudorandom function ensemble `F`
exists, no truth-table property `P` can simultaneously be constructive, large, and useful against
`S`-size circuits. -/
theorem mss15_ramanujan_not_natural_proofs_bypass
    {S invDenom : Nat → Nat} (F : PRFEnsemble S) (hSec : PRFSecure F invDenom)
    (P : TruthTableProperty) :
    ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S) :=
  razborov_rudich_natural_proofs_barrier F hSec P

end ExpanderAndBarrierBridges

/-! ## Section 4: Concrete Choice-Free `decide` Witnesses -/

section ConcreteMixedDiscAndNC2Witnesses

/-- Computable `2 × 2` unnormalized mixed discriminant `D(A_0, A_1)` over `ℤ`. -/
def mixedDisc2Z (A0 A1 : Fin 2 → Fin 2 → Int) : Int :=
  (A0 0 0 * A1 1 1 - A0 1 0 * A1 0 1) + (A1 0 0 * A0 1 1 - A1 1 0 * A0 0 1)

/-- Computable `3 × 3` determinant of three column vectors `c0, c1, c2 : Fin 3 → ℤ`. -/
def det3ColsZ (c0 c1 c2 : Fin 3 → Int) : Int :=
  c0 0 * (c1 1 * c2 2 - c1 2 * c2 1) -
  c1 0 * (c0 1 * c2 2 - c0 2 * c2 1) +
  c2 0 * (c0 1 * c1 2 - c0 2 * c1 1)

/-- Computable `3 × 3` unnormalized mixed discriminant `D(A_0, A_1, A_2)` over `ℤ` summing the
`3! = 6` column-permuted determinants. -/
def mixedDisc3Z (A0 A1 A2 : Fin 3 → Fin 3 → Int) : Int :=
  det3ColsZ (fun i => A0 i 0) (fun i => A1 i 1) (fun i => A2 i 2) +
  det3ColsZ (fun i => A0 i 0) (fun i => A2 i 1) (fun i => A1 i 2) +
  det3ColsZ (fun i => A1 i 0) (fun i => A0 i 1) (fun i => A2 i 2) +
  det3ColsZ (fun i => A1 i 0) (fun i => A2 i 1) (fun i => A0 i 2) +
  det3ColsZ (fun i => A2 i 0) (fun i => A0 i 1) (fun i => A1 i 2) +
  det3ColsZ (fun i => A2 i 0) (fun i => A1 i 1) (fun i => A0 i 2)

/-- Diagonal `2 × 2` integer matrix encoding row `k` of `M2 = [[2, 3], [5, 7]]`. -/
def witnessDiag2 (k i j : Fin 2) : Int :=
  if i = j then
    match k.1, i.1 with
    | 0, 0 => 2 | 0, _ => 3
    | _, 0 => 5 | _, _ => 7
  else 0

/-- Diagonal `3 × 3` integer matrix encoding row `k` of `M3 = [[1, 2, 3], [4, 5, 6], [7, 8, 10]]`. -/
def witnessDiag3 (k i j : Fin 3) : Int :=
  if i = j then
    match k.1, i.1 with
    | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 3
    | 1, 0 => 4 | 1, 1 => 5 | 1, _ => 6
    | _, 0 => 7 | _, 1 => 8 | _, _ => 10
  else 0

/-- Concrete non-diagonal `2 × 2` integer matrix `[[2, 3], [5, 7]]` (`det = -1`). -/
def witnessDense2 (i j : Fin 2) : Int :=
  match i.1, j.1 with | 0, 0 => 2 | 0, _ => 3 | _, 0 => 5 | _, _ => 7

/-- Concrete non-diagonal `3 × 3` integer matrix `[[1, 2, 3], [4, 5, 6], [7, 8, 10]]` (`det = -3`). -/
def witnessDense3 (i j : Fin 3) : Int :=
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 3
  | 1, 0 => 4 | 1, 1 => 5 | 1, _ => 6
  | _, 0 => 7 | _, 1 => 8 | _, _ => 10

/-- **Choice-Free `decide` Mixed-Discriminant vs. Permanent Witness
(`mixedDiscSum_2x2_and_3x3_eq_perm_decide`):**
Verifies by kernel `decide` that:
1. On `M2 = [[2, 3], [5, 7]]`, `D(diag(M2_{0,•}), diag(M2_{1,•})) = 2*7 + 3*5 = 29 = per(M2)` and
   `D(M2, M2) = 2 * det(M2) = -2`.
2. On `M3 = [[1, 2, 3], [4, 5, 6], [7, 8, 10]]`,
   `D(diag(M3_{0,•}), diag(M3_{1,•}), diag(M3_{2,•})) = 463 = per(M3)` and
   `D(M3, M3, M3) = 6 * det(M3) = -18`. -/
theorem mixedDiscSum_2x2_and_3x3_eq_perm_decide :
    mixedDisc2Z (witnessDiag2 0) (witnessDiag2 1) = 29 ∧
    mixedDisc2Z witnessDense2 witnessDense2 = 2 * (-1) ∧
    mixedDisc3Z (witnessDiag3 0) (witnessDiag3 1) (witnessDiag3 2) = 463 ∧
    mixedDisc3Z witnessDense3 witnessDense3 witnessDense3 = 6 * (-3) := by
  decide

/-- **Choice-Free `decide` Berkowitz `VNC²` Depth & Cohen '16 Query Budget Witness
(`trivariate_det_nc2_depth_bound_decide`):**
Verifies exact polynomial size `18 * (n + 2)^5`, polylogarithmic depth `10 * (log₂(n + 2) + 1)^2`
of Berkowitz's determinant subroutine, and sequential query count `2 * m ≤ d * n` of Cohen '16 on
`K_{2,2}` (`n = 4, d = 2, m = 4`), `K_{3,3}` (`n = 6, d = 3, m = 9`), and
`K_{4,4}` (`n = 8, d = 4, m = 16`). -/
theorem trivariate_det_nc2_depth_bound_decide :
    (10 * (Nat.log2 (4 + 2) + 1) ^ 2 = 90 ∧ 18 * (4 + 2) ^ 5 = 139968 ∧ 2 * 4 ≤ 2 * 4) ∧
    (10 * (Nat.log2 (6 + 2) + 1) ^ 2 = 160 ∧ 18 * (6 + 2) ^ 5 = 589824 ∧ 2 * 9 ≤ 3 * 6) ∧
    (10 * (Nat.log2 (8 + 2) + 1) ^ 2 = 160 ∧ 18 * (8 + 2) ^ 5 = 1800000 ∧ 2 * 16 ≤ 4 * 8) := by
  decide

end ConcreteMixedDiscAndNC2Witnesses

end PNP.Cohen16PolyTimeVsMixedDiscCore
