/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.PudlakSgallSpanProgramCore
import PNP.PudlakSgallNSInterpolationTheorem
import PNP.PudlakSgallPCInterpolationAndBounds
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.ModalMonotoneFeasibleInterpolation
import PNP.PolynomialCalculusSizeDegreeAtlas

/-!
# Grand Algebraic Proof Interpolation & Span-Program Atlas

Unifies the four-module mechanization of:

- **Pavel Pudlák & Jiří Sgall (1997)**, *"Algebraic models of computation and interpolation for
  algebraic proof systems"*, in *Proof Complexity and Feasible Arithmetics*, DIMACS Series in
  Discrete Mathematics and Theoretical Computer Science **39**:279–295,
  `doi:10.1090/dimacs/039/15`,

with the published `PNP.*` proof-complexity stack (`CuttingPlanesRealInterpolationAtlas`,
`ModalMonotoneFeasibleInterpolation`, and `PolynomialCalculusSizeDegreeAtlas`):

1. **Span Program & Monotone Span Program Theory (`PudlakSgallSpanProgramPackage`):**
   - Exact dual/orthogonal-complement rejection criteria over any field `F`
     (`sp_rejects_iff_dual`, `msp_rejects_iff_dual`);
   - Always-active row quotienting (`spQuotientAlwaysActive_spec`, `mspQuotientAlwaysActive_spec`)
     and exact size-preserving complementation / duality (`spComplement_spec`, `mspDual_spec`);
   - Exact linear `AND`/`OR` closure and linear formula compilers (`compileBoolFormulaToSP_spec`,
     `compileMonoFormulaToMSP_spec`);
   - Matrix-rank acceptance characterization (`sp_accepts_iff_rank_eq`), column compression
     (`spCompressCols_spec`), constructive `SP_{𝔽₂} ⊆ P/poly` (`spF2_to_compressed_generalCircuit`),
     and linear-size (`2 * k`) `MOD_p`/`Parity` span programs (`modPSpanProgram_spec`,
     `modPDualRailMSP_spec`).

2. **Nullstellensatz (`NS_F`) Feasible Interpolation (`PudlakSgallNSInterpolationPackage`):**
   - General `NS_F` → `SP_F` feasible interpolation over every field `F` with exact size bound
     `SP.size ≤ 2 * pVarOccurrences (nsPartA S π) ≤ 2 * π.size * π.deg`
     (`ns_feasible_interpolation_spanProgram`);
   - Symmetric monotone `NS_F` → `mSP_F` feasible interpolation under EITHER `IsMonotoneNegB S` OR
     `IsMonotonePosA S` with exact linear size `P.size ≤ π.size` over every field `F`
     (`ns_monotone_feasible_interpolation_mSP`);
   - Multi-variable monotone `NS_F` → `mSP_F` interpolation with positive telescoping chains of size
     `≤ dB * π.size` (`ns_monotone_multi_feasible_interpolation`).

3. **Polynomial Calculus (`PC_F`) Interpolation, Rank Bounds, & `mSP_{𝔽₂} ⊈ mP`
   (`PudlakSgallPCAndBoundsPackage`):**
   - General & monotone DAG-like `PC_F` subspace-closure feasible interpolation over every field `F`
     inside an explicit ambient subspace of dimension `≤ (pcRMonos S π).card ≤ π.size` (with basis
     monomials of degree `≤ π.deg`), stabilizing within `≤ π.size` rounds
     (`pc_subspace_closure_interpolation`, `pcTrackerAccepts_monotone`);
   - Tree-like `PC_F` compilation into `AlgNSRefutation`, `SpanProgram`, and `MonotoneSpanProgram`
     (`treePC_feasible_interpolation_spanProgram`, `treePC_monotone_feasible_interpolation_mSP`);
   - Gál–Razborov rank criterion for `mSP_F`, `SP_F`, monotone `NS_F`, and `TreePC_F`
     (`msp_rank_criterion`, `spanProgram_rank_criterion`, `ns_monotone_rank_criterion_lb`,
     `treePC_monotone_rank_criterion_lb`);
   - Unconditional all-field lower bound `ccOuterPairCount m k = (m - (k - 2)) * (m - (k - 2) - 1) / 2`
     for `mSP_F`, `NS_F`, and `TreePC_F` on explicit `cliqueColorSplitSys F m k`
     (`cliqueColor_msp_quadratic_lb`, `cliqueColor_ns_quadratic_lb`,
     `cliqueColor_treePC_quadratic_lb`);
   - Conditional non-monotone `DisjNP` lower bounds from `SP_F` and `P/poly` hardness
     (`disjNP_sp_hard_implies_ns_superpoly`, `disjNP_ppoly_hard_implies_ns_f2_superpoly`), plus
     the `mSP_{𝔽₂} ⊈ mP` and linear-size `MOD_p`/`Parity` contrast
     (`msp_f2_not_subset_mP_and_modP_contrast`).

4. **Cross-System Feasible-Interpolation & Algebraic Lower-Bound Bridges
   (`CrossSystemInterpolationBridgePackage`):**
   - Cutting Planes monotone real interpolation & random-SAT atlas
     (`CuttingPlanesRealInterpolationAtlas.cutting_planes_real_interpolation_and_random_sat_atlas`);
   - Hrubeš modal monotone feasible interpolation for `GL-Frege`, `K4-Frege`, and `K-Frege`
     (`ModalMonotoneFeasibleInterpolation.{glFrege_monotone_interpolation,
       k4Frege_monotone_interpolation, kFrege_monotone_interpolation}`);
   - Impagliazzo–Pudlák–Sgall `PC_F` / `PCR_F` size–degree trade-offs and unconditional exponential
     `2 ^ Ω(n)` algebraic refutation size lower bounds on Knapsack and expanders
     (`PolynomialCalculusSizeDegreeAtlas.polynomial_calculus_size_degree_grand_atlas`).

## Scope & Transparency Notes

- **General DAG `PC_F` vs. `NS_F` / `TreePC_F`:** Static `NS_F` and `TreePC_F` extract explicit
  `SpanProgram F` / `MonotoneSpanProgram F` interpolants; general DAG `PC_F` extracts an explicit
  linear-algebraic subspace-closure interpolant (`pcTrackerAccepts S π`) of ambient dimension
  `≤ (pcRMonos S π).card ≤ π.size` (monomials of degree `≤ π.deg`), which is monotone under
  `IsMonotoneNegB S`.
- **Rank-criterion explicit lower bounds vs. exponential `PC_F`/`PCR_F` lower bounds:**
  The self-contained rank-criterion lower bound on `cliqueColorSplitSys F m k` establishes an
  unconditional `Ω(m²)` lower bound in vertex count `m` (linear in the `m²` edge variables) over
  every field `F`; unconditional exponential `2 ^ Ω(n)` `PC_F` / `PCR_F` size lower bounds are
  supplied via the bridged `PolynomialCalculusSizeDegreeAtlasPackage`, and exponential `mSP_{𝔽₂}`
  vs. `mP` separation is supplied via `msp_f2_not_subset_mP_and_modP_contrast`.
-/

namespace PNP.AlgebraicProofInterpolationAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.MonotoneNCHierarchyCore
open PNP.MonotoneCircuitFromResolutionLB (liftedInputLen)
open PNP.GKRSMonotoneCircuitFromTFNP
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps
open PNP.TardosNonMonotonePolyCircuitAndGap
open PNP.AlgebraicProofCore
open PNP.PudlakSgallSpanProgramCore
open PNP.PudlakSgallNSInterpolationTheorem
open PNP.PudlakSgallPCInterpolationAndBounds
open PNP.CuttingPlanesRealInterpolationAtlas
open PNP.Modal
open PNP.PolynomialCalculusSizeDegreeAtlas

/-- Bundled theorem package for Pudlák–Sgall (1997) span-program and monotone span-program core
theory over arbitrary fields. -/
structure PudlakSgallSpanProgramPackage : Prop where
  -- Exact orthogonal-complement duality for general span-program rejection over any field.
  sp_dual :
    ∀ {F : Type} [Field F] {n : Nat} (S : SpanProgram F n) (x : Assignment n),
      ¬ spAccepts S x ↔
        ∃ w : Fin S.cols → F,
          vecDot S.target w = 1 ∧
          ∀ i : Fin S.rows, (S.label i).eval x = true → vecDot (S.mat i) w = 0
  -- Exact orthogonal-complement duality for monotone span-program rejection over any field.
  msp_dual :
    ∀ {F : Type} [Field F] {n : Nat} (P : MonotoneSpanProgram F n) (x : Assignment n),
      ¬ mspAccepts P x ↔
        ∃ w : Fin P.cols → F,
          vecDot P.target w = 1 ∧
          ∀ i : Fin P.rows, x (P.label i) = true → vecDot (P.mat i) w = 0
  -- Size-preserving span-program complementation and monotone span-program duality.
  complement_and_dual :
    (∀ {F : Type} [Field F] {n : Nat} (S : SpanProgram F n),
      (spComplement S).size = S.size ∧
      ∀ x : Assignment n, spAccepts (spComplement S) x ↔ ¬ spAccepts S x) ∧
    (∀ {F : Type} [Field F] {n : Nat} (P : MonotoneSpanProgram F n),
      (mspDual P).size = P.size ∧
      ∀ x : Assignment n, mspAccepts (mspDual P) x ↔ ¬ mspAccepts P (fun i => !x i))
  -- Exact linear compilation of Boolean formulas into `SpanProgram F` and monotone formulas into `mSP_F`.
  formula_compilers :
    (∀ (F : Type) [Field F] {n : Nat} (φ : BoolFormula n),
      ∃ S : SpanProgram F n, S.size ≤ φ.leafCount ∧
        ∀ x : Assignment n, spAccepts S x ↔ φ.eval x = true) ∧
    (∀ (F : Type) [Field F] {n : Nat} (φ : MonoFormula n),
      ∃ P : MonotoneSpanProgram F n, P.size ≤ monoFormulaLeafCount φ ∧
        ∀ x : Assignment n, mspAccepts P x ↔ φ.eval x = true)
  -- Matrix-rank acceptance characterization and constructive `SP_{𝔽₂} ⊆ P/poly`.
  rank_and_f2_ppoly :
    (∀ {F : Type} [Field F] {n : Nat} (S : SpanProgram F n) (x : Assignment n),
      spAccepts S x ↔ (activeColMat S x).rank = (augmentedColMat S x).rank) ∧
    (∀ {n : Nat} (S : SpanProgram (ZMod 2) n),
      ∃ C : InterpCircuit n, C.WellFormed ∧
        C.size ≤ (S.size + 2) * (9 * (S.size + 1) ^ 2 + 6 * (S.size + 1)) + S.size + 2 ∧
        ∀ x : Assignment n, C.eval x = spEvalBool S x)
  -- Linear-size (`2 * k`) `MOD_p` / `Parity` span programs and dual-rail monotone span programs.
  modP_linear :
    ∀ (p k : Nat), 2 ≤ p →
      (modPSpanProgram p k).size = 2 * k ∧
      (∀ x : Assignment k, spAccepts (modPSpanProgram p k) x ↔
        (∑ i : Fin k, if x i then (1 : ZMod p) else 0) = 1) ∧
      (modPDualRailMSP p k).size = 2 * k ∧
      (∀ x : Assignment k, mspAccepts (modPDualRailMSP p k) (dualRailAssign x) ↔
        (∑ i : Fin k, if x i then (1 : ZMod p) else 0) = 1)

/-- Bundled theorem package for Pudlák–Sgall (1997) Nullstellensatz (`NS_F`) feasible interpolation
(general, symmetric monotone, and multi-variable monotone regimes). -/
structure PudlakSgallNSInterpolationPackage : Prop where
  -- General `NS_F` → `SP_F` feasible interpolation (`SP.size ≤ 2 * pVarOccurrences ≤ 2 * π.size * π.deg`).
  general_ns_to_sp :
    ∀ {F : Type} [Field F] {nP nQ nR : Nat}
      (S : SplitPolySystem F nP nQ nR) (π : AlgNSRefutation F S.toAxioms),
      ∃ SP : SpanProgram F nP,
        SP.size ≤ 2 * pVarOccurrences (nsPartA S π) ∧
        SP.size ≤ 2 * π.size * π.deg ∧
        (∀ p : Assignment nP, S.SatA p → spAccepts SP p) ∧
        (∀ p : Assignment nP, S.SatB p → ¬ spAccepts SP p)
  -- Symmetric monotone `NS_F` → `mSP_F` interpolation (`P.size ≤ π.size`) under `IsMonotoneNegB ∨ IsMonotonePosA`.
  monotone_ns_to_msp :
    ∀ {F : Type} [Field F] {nP nQ nR : Nat}
      (S : SplitPolySystem F nP nQ nR), (IsMonotoneNegB S ∨ IsMonotonePosA S) →
      ∀ π : AlgNSRefutation F S.toAxioms,
        ∃ P : MonotoneSpanProgram F nP,
          P.size ≤ π.size ∧
          (∀ p : Assignment nP, S.SatA p → mspAccepts P p) ∧
          (∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p)
  -- Multi-variable monotone `NS_F` → `mSP_F` interpolation (`P.size ≤ dB * π.size`).
  monotone_multi_ns_to_msp :
    ∀ {F : Type} [Field F] {nP nQ nR dB : Nat}
      (S : SplitPolySystem F nP nQ nR), IsMonotoneMultiNegB S dB →
      ∀ π : AlgNSRefutation F S.toAxioms,
        ∃ P : MonotoneSpanProgram F nP,
          P.size ≤ dB * π.size ∧
          (∀ p : Assignment nP, S.SatA p → mspAccepts P p) ∧
          (∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p)

/-- Bundled theorem package for `PC_F` subspace-closure interpolation, `TreePC_F` span-program
interpolation, Gál–Razborov rank bounds, unconditional all-field `Clique–Coloring` lower bounds,
conditional `DisjNP` transfers, and `mSP_{𝔽₂} ⊈ mP`. -/
structure PudlakSgallPCAndBoundsPackage : Prop where
  -- General DAG `PC_F` subspace-closure interpolation (`finrank U ≤ (pcRMonos S π).card ≤ π.size`).
  dag_pc_subspace_interp :
    ∀ {F : Type} [Field F] {nP nQ nR : Nat}
      (S : SplitPolySystem F nP nQ nR) (π : PCProof F S.toAxioms),
      Module.Finite F (pcAmbientSubspace S π) ∧
      Module.finrank F (pcAmbientSubspace S π) ≤ (pcRMonos S π).card ∧
      (pcRMonos S π).card ≤ π.size ∧
      (∀ β ∈ pcRMonos S π, monoDeg β ≤ π.deg) ∧
      (∀ p : Assignment nP, S.SatA p → pcTrackerAccepts S π p) ∧
      (∀ p : Assignment nP, S.SatB p → ¬ pcTrackerAccepts S π p)
  -- Monotonicity of `pcTrackerAccepts S π` under `IsMonotoneNegB S`.
  dag_pc_monotone :
    ∀ {F : Type} [Field F] {nP nQ nR : Nat}
      (S : SplitPolySystem F nP nQ nR), IsMonotoneNegB S →
      ∀ (π : PCProof F S.toAxioms) {p₁ p₂ : Assignment nP},
        (∀ i : Fin nP, p₁ i = true → p₂ i = true) →
        pcTrackerAccepts S π p₁ → pcTrackerAccepts S π p₂
  -- Tree-like `PC_F` general and monotone span-program feasible interpolation.
  tree_pc_interp :
    (∀ {F : Type} [Field F] {nP nQ nR : Nat}
      (S : SplitPolySystem F nP nQ nR) (τ : TreePCProof F S.toAxioms),
      ∃ SP : SpanProgram F nP,
        SP.size ≤ 2 * (τ.leafSize * maxAxPolySize S.toAxioms + 1) *
          (τ.mulDepth + maxAxPolyDeg S.toAxioms) ∧
        (∀ p : Assignment nP, S.SatA p → spAccepts SP p) ∧
        (∀ p : Assignment nP, S.SatB p → ¬ spAccepts SP p)) ∧
    (∀ {F : Type} [Field F] {nP nQ nR : Nat}
      (S : SplitPolySystem F nP nQ nR), (IsMonotoneNegB S ∨ IsMonotonePosA S) →
      ∀ τ : TreePCProof F S.toAxioms,
        ∃ P : MonotoneSpanProgram F nP,
          P.size ≤ τ.leafSize * maxAxPolySize S.toAxioms + 1 ∧
          (∀ p : Assignment nP, S.SatA p → mspAccepts P p) ∧
          (∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p))
  -- Gál–Razborov rank criterion for `mSP_F` and monotone `NS_F`.
  rank_criterion :
    (∀ {F : Type} [Field F] {a b n : Nat} (P : MonotoneSpanProgram F n)
      (U : Fin a → Assignment n) (V : Fin b → Assignment n),
      (∀ u, mspAccepts P (U u)) → (∀ v, ¬ mspAccepts P (V v)) →
      ∀ A : Matrix (Fin a) (Fin b) F,
        A.rank ≤ P.size * Finset.univ.sup (fun i : Fin n => (rectRestrictMat A U V i).rank)) ∧
    (∀ {F : Type} [Field F] {a b nP nQ nR : Nat}
      (S : SplitPolySystem F nP nQ nR), (IsMonotoneNegB S ∨ IsMonotonePosA S) →
      ∀ (U : Fin a → Assignment nP) (V : Fin b → Assignment nP),
        (∀ u, S.SatA (U u)) → (∀ v, S.SatB (V v)) →
        ∀ (A : Matrix (Fin a) (Fin b) F) (π : AlgNSRefutation F S.toAxioms),
          A.rank ≤ π.size * Finset.univ.sup (fun i : Fin nP => (rectRestrictMat A U V i).rank))
  -- Unconditional all-field `Ω(m²)` lower bounds on explicit `cliqueColorSplitSys F m k`.
  clique_coloring_all_field_lb :
    ∀ {F : Type} [Field F] {m k : Nat}, 2 ≤ k →
      (∀ P : MonotoneSpanProgram F (m * m),
        (∀ p, (cliqueColorSplitSys F m k).SatA p → mspAccepts P p) →
        (∀ p, (cliqueColorSplitSys F m k).SatB p → ¬ mspAccepts P p) →
        ccOuterPairCount m k ≤ P.size) ∧
      (∀ π : AlgNSRefutation F (cliqueColorSplitSys F m k).toAxioms,
        ccOuterPairCount m k ≤ π.size) ∧
      (∀ τ : TreePCProof F (cliqueColorSplitSys F m k).toAxioms,
        ccOuterPairCount m k ≤
          τ.leafSize * maxAxPolySize (cliqueColorSplitSys F m k).toAxioms + 1)
  -- Conditional non-monotone `DisjNP` hardness transfers for `NS_F` (from `SP_F` and `P/poly`).
  conditional_disjNP_lb :
    (∀ {F : Type} [Field F] (Fam : SplitPolyFamily F),
      ¬ Fam.HasPolySpanProgramInterp → ¬ Fam.HasPolyNSRefutations) ∧
    (∀ (Fam : SplitPolyFamily (ZMod 2)),
      ¬ Fam.HasPolyGeneralCircuitInterp → ¬ Fam.HasPolyNSRefutations)
  -- Unconditional `mSP_{𝔽₂} ⊈ mP` exponential separation and `mP ⊊ P/poly` contrast.
  msp_f2_not_subset_mP :
    (∀ (g : Nat) (hg : 4 ≤ g),
      let hg2 : 2 ≤ g := by omega
      let N := (grid4Graph g hg2).numE
      let M := 512 * N
      let m := M ^ 5
      let d := (g ^ 3 / 9 - 1) / 3
      ∃ P : MonotoneSpanProgram (ZMod 2) (liftedInputLen (gridTseitinCNF g hg2) m),
        liftedInputLen (gridTseitinCNF g hg2) m ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
        P.size ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
        (∀ u v, (∀ q, u q = true → v q = true) →
          mspEvalBool P u = true → mspEvalBool P v = true) ∧
        SeparatesGKRS (gridTseitinCNF g hg2) m (mspEvalBool P) ∧
        (∀ C : MonotoneCircuit (liftedInputLen (gridTseitinCNF g hg2) m),
          C.WellFormed →
          ((∀ u, C.eval u = mspEvalBool P u) ∨
           SeparatesGKRS (gridTseitinCNF g hg2) m C.eval) →
          M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1))) ∧
    ((∀ F : MonotoneNCHierarchyCore.BoolFamily, InMonotoneP F → InGeneralPPoly F) ∧
      ∃ F : MonotoneNCHierarchyCore.BoolFamily,
        IsMonotoneFamily F ∧ InGeneralPPoly F ∧ ¬ InMonotoneP F)

/-- Cross-system bridge package linking algebraic proof interpolation to Cutting Planes monotone
real interpolation, Hrubeš modal Frege monotone interpolation, and Impagliazzo–Pudlák–Sgall
exponential `PC_F`/`PCR_F` size–degree lower bounds. -/
structure CrossSystemInterpolationBridgePackage : Prop where
  -- Cutting Planes monotone real interpolation, explicit BMS/Clique–Coloring LBs, and random-SAT LBs.
  cutting_planes_real_atlas : CuttingPlanesRealInterpolationAtlasPackage
  -- Hrubeš modal monotone feasible interpolation for `GL-Frege`, `K4-Frege`, and `K-Frege`.
  modal_monotone_interp :
    (∀ {m : Nat} (p q : Fin m → Nat),
      Function.Injective p → (∀ i j : Fin m, p i ≠ q j) →
      ∀ (A B : ModalForm), A.isBoxFree = true → B.isBoxFree = true →
        (∀ j : Fin m, q j ∉ A.vars) → (∀ i : Fin m, p i ∉ B.vars) →
        ∀ π : GLFrege [] (modalSplitGoal p q A B),
          ∃ C : MonotoneCircuit m, C.WellFormed ∧ C.size ≤ 32 * (π.lines + 1) ^ 3 + 4 ∧
            (∀ (a : Assignment m) (v : Nat → Bool),
              (∀ i : Fin m, v (p i) = a i) → A.classicalEval v = false → C.eval a = false) ∧
            (∀ (a : Assignment m) (v : Nat → Bool),
              (∀ j : Fin m, v (q j) = !(a j)) → B.classicalEval v = false → C.eval a = true)) ∧
    (∀ {m : Nat} (p q : Fin m → Nat),
      Function.Injective p → (∀ i j : Fin m, p i ≠ q j) →
      ∀ (A B : ModalForm), A.isBoxFree = true → B.isBoxFree = true →
        (∀ j : Fin m, q j ∉ A.vars) → (∀ i : Fin m, p i ∉ B.vars) →
        ∀ π : K4Frege [] (modalSplitGoal p q A B),
          ∃ C : MonotoneCircuit m, C.WellFormed ∧ C.size ≤ 32 * (π.lines + 1) ^ 3 + 4 ∧
            (∀ (a : Assignment m) (v : Nat → Bool),
              (∀ i : Fin m, v (p i) = a i) → A.classicalEval v = false → C.eval a = false) ∧
            (∀ (a : Assignment m) (v : Nat → Bool),
              (∀ j : Fin m, v (q j) = !(a j)) → B.classicalEval v = false → C.eval a = true)) ∧
    (∀ {m : Nat} (p q : Fin m → Nat),
      Function.Injective p → (∀ i j : Fin m, p i ≠ q j) →
      ∀ (A B : ModalForm), A.isBoxFree = true → B.isBoxFree = true →
        (∀ j : Fin m, q j ∉ A.vars) → (∀ i : Fin m, p i ∉ B.vars) →
        ∀ π : KFrege [] (modalSplitGoal p q A B),
          ∃ C : MonotoneCircuit m, C.WellFormed ∧ C.size ≤ 32 * (π.lines + 1) ^ 3 + 4 ∧
            (∀ (a : Assignment m) (v : Nat → Bool),
              (∀ i : Fin m, v (p i) = a i) → A.classicalEval v = false → C.eval a = false) ∧
            (∀ (a : Assignment m) (v : Nat → Bool),
              (∀ j : Fin m, v (q j) = !(a j)) → B.classicalEval v = false → C.eval a = true))
  -- Impagliazzo–Pudlák–Sgall `PC_F`/`PCR_F` size–degree trade-offs and exponential lower bounds.
  pc_size_degree_atlas : PolynomialCalculusSizeDegreeAtlasPackage

/-- Grand Algebraic Proof Interpolation Atlas package uniting all four domain packages. -/
structure AlgebraicProofInterpolationAtlasPackage : Prop where
  spanProgramCore : PudlakSgallSpanProgramPackage
  nsInterpolation : PudlakSgallNSInterpolationPackage
  pcAndBounds : PudlakSgallPCAndBoundsPackage
  crossSystemBridges : CrossSystemInterpolationBridgePackage

/-- Constructive instantiation of `PudlakSgallSpanProgramPackage`. -/
theorem pudlak_sgall_span_program_package : PudlakSgallSpanProgramPackage where
  sp_dual := fun {_} _ {_} S x => sp_rejects_iff_dual S x
  msp_dual := fun {_} _ {_} P x => msp_rejects_iff_dual P x
  complement_and_dual := ⟨fun {_} _ {_} S => spComplement_spec S,
    fun {_} _ {_} P => mspDual_spec P⟩
  formula_compilers :=
    ⟨fun F _ {_} φ => ⟨compileBoolFormulaToSP F φ, compileBoolFormulaToSP_spec F φ⟩,
     fun F _ {_} φ => ⟨compileMonoFormulaToMSP F φ, compileMonoFormulaToMSP_spec F φ⟩⟩
  rank_and_f2_ppoly :=
    ⟨fun {_} _ {_} S x => sp_accepts_iff_rank_eq S x,
     fun {_} S => spF2_to_compressed_generalCircuit S⟩
  modP_linear := fun p k hp => msp_f2_not_subset_mP_and_modP_contrast.1 p k hp

/-- Constructive instantiation of `PudlakSgallNSInterpolationPackage`. -/
theorem pudlak_sgall_ns_interpolation_package : PudlakSgallNSInterpolationPackage where
  general_ns_to_sp := fun {_} _ {_ _ _} S π => ns_feasible_interpolation_spanProgram S π
  monotone_ns_to_msp := fun {_} _ {_ _ _} S hmono π =>
    ns_monotone_feasible_interpolation_mSP S hmono π
  monotone_multi_ns_to_msp := fun {_} _ {_ _ _ _} S hmono π =>
    ns_monotone_multi_feasible_interpolation S hmono π

/-- Constructive instantiation of `PudlakSgallPCAndBoundsPackage`. -/
theorem pudlak_sgall_pc_and_bounds_package : PudlakSgallPCAndBoundsPackage where
  dag_pc_subspace_interp := fun {_} _ {_ _ _} S π => pc_subspace_closure_interpolation S π
  dag_pc_monotone := fun {_} _ {_ _ _} S hmono π {_ _} hle =>
    pcTrackerAccepts_monotone S hmono π hle
  tree_pc_interp :=
    ⟨fun {_} _ {_ _ _} S τ => treePC_feasible_interpolation_spanProgram S τ,
     fun {_} _ {_ _ _} S hmono τ => treePC_monotone_feasible_interpolation_mSP S hmono τ⟩
  rank_criterion :=
    ⟨fun {_} _ {_ _ _} P U V hU hV A => msp_rank_criterion P U V hU hV A,
     fun {_} _ {_ _ _ _ _} S hmono U V hU hV A π =>
       ns_monotone_rank_criterion_lb S hmono U V hU hV A π⟩
  clique_coloring_all_field_lb := fun {_} _ {_ _} hk =>
    ⟨fun P hA hB => cliqueColor_msp_quadratic_lb hk P hA hB,
     fun π => cliqueColor_ns_quadratic_lb hk π,
     fun τ => cliqueColor_treePC_quadratic_lb hk τ⟩
  conditional_disjNP_lb :=
    ⟨fun {_} _ Fam hhard => disjNP_sp_hard_implies_ns_superpoly Fam hhard,
     fun Fam hhard => disjNP_ppoly_hard_implies_ns_f2_superpoly Fam hhard⟩
  msp_f2_not_subset_mP :=
    ⟨msp_f2_not_subset_mP_and_modP_contrast.2.2.1,
     msp_f2_not_subset_mP_and_modP_contrast.2.2.2⟩

/-- Constructive instantiation of `CrossSystemInterpolationBridgePackage`. -/
theorem cross_system_interpolation_bridge_package : CrossSystemInterpolationBridgePackage where
  cutting_planes_real_atlas := cutting_planes_real_interpolation_and_random_sat_atlas
  modal_monotone_interp :=
    ⟨fun {_} p q hp hpq A B hA hB hqA hpB π =>
      glFrege_monotone_interpolation p q hp hpq A B hA hB hqA hpB π,
     fun {_} p q hp hpq A B hA hB hqA hpB π =>
      k4Frege_monotone_interpolation p q hp hpq A B hA hB hqA hpB π,
     fun {_} p q hp hpq A B hA hB hqA hpB π =>
      kFrege_monotone_interpolation p q hp hpq A B hA hB hqA hpB π⟩
  pc_size_degree_atlas := polynomial_calculus_size_degree_grand_atlas

/-- **Grand Algebraic Proof Interpolation & Span-Program Atlas
(`algebraic_proof_interpolation_grand_atlas`):**
Master Lean 4 unification of Pudlák & Sgall (1997, *DIMACS Series* 39:279–295,
`doi:10.1090/dimacs/039/15`):
1. Complete `SpanProgram F` and `MonotoneSpanProgram F` core theory over arbitrary fields (duality,
   always-active quotienting, complementation, linear formula compilers, matrix-rank equivalence,
   constructive `SP_{𝔽₂} ⊆ P/poly`, and linear-size `MOD_p`/`Parity`);
2. General (`≤ 2 * size * deg`), symmetric monotone (`≤ size`), and multi-variable monotone
   (`≤ dB * size`) `NS_F` feasible interpolation over every field `F`;
3. General & monotone DAG `PC_F` subspace-closure feasible interpolation (`dim U ≤ π.size`,
   monomial degree `≤ π.deg`), `TreePC_F` span-program interpolation, Gál–Razborov rank bounds,
   unconditional all-field `Ω(m²)` `Clique–Coloring` lower bounds for `mSP_F`/`NS_F`/`TreePC_F`,
   conditional non-monotone `DisjNP` transfers, and the `mSP_{𝔽₂} ⊈ mP` separation;
4. Cross-system bridges to Cutting Planes monotone real interpolation, Hrubeš modal Frege monotone
   interpolation, and Impagliazzo–Pudlák–Sgall exponential `PC_F`/`PCR_F` size–degree bounds. -/
theorem algebraic_proof_interpolation_grand_atlas :
    AlgebraicProofInterpolationAtlasPackage where
  spanProgramCore := pudlak_sgall_span_program_package
  nsInterpolation := pudlak_sgall_ns_interpolation_package
  pcAndBounds := pudlak_sgall_pc_and_bounds_package
  crossSystemBridges := cross_system_interpolation_bridge_package

end PNP.AlgebraicProofInterpolationAtlas
