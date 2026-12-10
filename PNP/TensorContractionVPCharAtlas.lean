/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CDM13TensorContractionCore
import PNP.CDM13TamenessAndUnboundedInputCore
import PNP.CDM13VPCaptureCore
import PNP.CDM13VectorDichotomyCore
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# CDM '13 Tensor-Contraction `VP` & `VBP` Characterization Atlas

This zero-direct-Mathlib-import atlas module unifies the complete formalization of:

- Florent Capelli, Arnaud Durand, and Stefan Mengel, *The Arithmetic Complexity of Tensor
  Contractions*, *STACS 2013*, LIPIcs Vol. 20, pp. 365–376,
  `https://doi.org/10.4230/LIPIcs.STACS.2013.365` (journal version: *Theory of Computing Systems*
  58(4), pp. 506–527, 2016, `https://doi.org/10.1007/s00224-015-9630-8`),

uniformly over every commutative ring `[CommRing R]`, and connects it to the algebraic
natural-proofs and multi-barrier landscape in `PNP`.

## Scope & Verified Repairs

- **Tensor-Contraction Algebra & Zero-Blowup Total Tameness (`PNP.CDM13TensorContractionCore`,
  `PNP.CDM13TamenessAndUnboundedInputCore`):**
  Native `dim = 0` scalar tensors (`dims = []`), generalized `*_{i,j}` and standard `*`
  contractions, `Proposition 2` (`dim(G) ≥ 2` associativity), `Observation 3` (`dim(G) = 1`
  non-associativity over every nontrivial `[CommRing R]`), complete mutual structural induction
  `tameContractVec` + `makeTotallyTame` establishing `Theorem 20`, `Proposition 14`, and `Lemma 13`
  with exact size preservation (`|F'| = |F|`), exact `Proposition 16` raw size
  `r + 1 + 2 L + L^2 ∑ nᵢ` alongside counterexamples (`24 > 22` and `23 > 14`) refuting the
  published `r + 1 + L + 2 L^3` bound when `nᵢ = 1`, and representation size `repSize` repairing
  the `List.replicate r 1` trivial-axis blowup.
- **Exact `VP` Capture & Vector-Free `VBP = VP_{ws}` Dichotomy (`PNP.CDM13VPCaptureCore`,
  `PNP.CDM13VectorDichotomyCore`):**
  `VSBR`-backed common-tree compilation `cdm13_prop_7_vp_common_tree` into `commonTree B h B` of
  polynomial node count `(B + 1) * (2 ^ (h + 1) - 1)`, repaired `Lemma 8` (`e_out` root selector
  and duplicate-child `+`-gate multiplicity `M`, plus counterexamples over every nontrivial
  `[CommRing R]` including `ZMod 2`), `Theorem 6`, `Proposition 9`, `Corollary 10`,
  `Theorems 15, 17, 20`, `cdm13_vp_characterization`, sharpened `Proposition 18`
  (`≤ 2 * F.maxOrder ^ 2 * F.rawSize` weakly skew gates), and `Theorem 19`
  (`InTensorVectorFree R P ↔ InVPws R P ↔ InVBP R P`).
- **Consistency Hygiene:** All CDM '13 theorems and the five-barriers synthesis are completely
  unconditional; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated solely
  in the final capstone `cdm13_peano_consistent_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.TensorContractionVPCharAtlas

open PNP.CDM13TensorContractionCore
open PNP.CDM13TamenessAndUnboundedInputCore
open PNP.CDM13VPCaptureCore
open PNP.CDM13VectorDichotomyCore
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRMainTheorem
open PNP.MultDisjointCircuitEquivCore
open PNP.WeaklySkewAndABPEquivCore

/-! ## Section 1: Concrete Choice-Free `decide` & Nontrivial-Ring Witnesses -/

/-- **Choice-Free Finite `decide` Witnesses for CDM '13 Tameness, `Proposition 16`, Sharpened
`Proposition 18`, and `ABP → VectorFree → WeaklySkew` Compilation:**
1. **Zero-Blowup Total Tameness (`makeTotallyTame`):** Contracting two `[2, 1, 2]` `3D` leaves
   `A * B` (`dim = 4`) and collapsing all `4` axes with `1D` vectors has untamed `maxdim = 4`,
   whereas `makeTotallyTame` drops `maxdim` strictly from `4` to `3` while keeping `rawSize = 19`
   and `repSize = 29` unchanged.
2. **`Proposition 16` Published-Bound Counterexamples:** `[1, 1, 2]` gives exact raw size
   `24 > 22`, and `List.replicate 10 1` gives exact raw size `23 > 14`.
3. **Sharpened `Proposition 18` & `Theorem 19` Finite `decide` Witnesses:** On a `2 × 2`
   vector-free formula `M₁ * M₂` (`rawSize = 9, maxOrder = 2`), `compileVectorFreeEntry` emits
   `7 ≤ 72` weakly skew (`dagIsWeaklySkew = true`), multiplicatively disjoint
   (`dagIsMultDisjoint = true`) gates evaluating to `17` at `(3, 5)`; and compiling the `2`-vertex
   `ABP Int 2` (`0 → 1` labeled `x₀`) via `abpToVectorFreeFormula` and `compileVectorFreeEntry`
   evaluates to `3` at `(3, 5)`. -/
theorem cdm13_finite_decide_witnesses :
    let v2 : InputTensor Int 2 := ⟨[2], fun _ => .const 1⟩
    let v1 : InputTensor Int 2 := ⟨[1], fun _ => .const 1⟩
    let tA : InputTensor Int 2 :=
      ⟨[2, 1, 2], fun idx => if idx = [0, 0, 0] then .var ⟨0, by decide⟩ else .const 1⟩
    let tB : InputTensor Int 2 :=
      ⟨[2, 1, 2], fun idx => if idx = [0, 0, 0] then .var ⟨1, by decide⟩ else .const 1⟩
    let untamed : GenTensorFormula Int 2 :=
      ((((GenTensorFormula.leaf tA).stdContract (.leaf tB)).stdContract (.leaf v2)).stdContract
        (.leaf v1)).stdContract (.leaf v1) |> fun G => G.stdContract (.leaf v2)
    let tamed := makeTotallyTame untamed
    let x : Fin 2 → Int := fun i => if i.val = 0 then 3 else 5
    let mA : InputTensor Int 2 :=
      ⟨[2, 2], fun idx => if idx = [0, 0] then .var 0 else .const 1⟩
    let mB : InputTensor Int 2 :=
      ⟨[2, 2], fun idx => if idx = [0, 0] then .var 1 else .const 2⟩
    let F_vf := (GenTensorFormula.leaf mA).stdContract (.leaf mB)
    let C_vf := compileVectorFreeEntry F_vf [0, 0]
    let A : ABP Int 2 :=
      { numVerts := 2, src := 0, snk := 1, edges := [{ u := 0, v := 1, label := .var 0 }] }
    let F_abp := abpToVectorFreeFormula A
    -- (1) Total tameness drops maxdim 4 -> 3 with zero rawSize/repSize blowup
    (untamed.WellFormed = true ∧ untamed.IsStdFormula = true ∧
      untamed.maxdim = 4 ∧ tamed.maxdim = 3 ∧
      tamed.rawSize = untamed.rawSize ∧ tamed.rawSize = 19 ∧
      tamed.repSize = untamed.repSize ∧ tamed.repSize = 29) ∧
    -- (2) Proposition 16 published-bound counterexamples (24 > 22 and 23 > 14)
    ((prop16Formula (⟨[1, 1, 2], fun _ => .const 1⟩ : InputTensor Int 0)).rawSize = 24 ∧
      (prop16Formula (⟨List.replicate 10 1, fun _ => .const 1⟩ : InputTensor Int 0)).rawSize = 23) ∧
    -- (3) Prop 18 (7 <= 72 weakly-skew gates, eval = 17) & ABP -> VectorFree -> WeaklySkew (= 3)
    (F_vf.IsVectorFree = true ∧ dagIsWeaklySkew C_vf = true ∧ dagIsMultDisjoint C_vf = true ∧
      C_vf.size = 7 ∧ C_vf.size ≤ 2 * F_vf.maxOrder ^ 2 * F_vf.rawSize ∧
      C_vf.evalRing (RingHom.id Int) x = 17 ∧
      A.WellFormed = true ∧ F_abp.IsVectorFree = true ∧
      A.evalRing (RingHom.id Int) x = 3 ∧
      (compileVectorFreeEntry F_abp [2, 1]).evalRing (RingHom.id Int) x = 3) :=
  ⟨cdm13_vector_free_and_tameness_decide_witness.1,
   ⟨cdm13_prop_16_published_bound_counterexample.2.2.1,
    cdm13_prop_16_published_bound_counterexample.2.2.2.2.2.1⟩,
   cdm13_vector_free_and_tameness_decide_witness.2⟩

/-! ## Section 2: Unconditional CDM '13 `VP` & `VBP` Master Atlas -/

/-- **Unconditional CDM '13 Master Atlas (`cdm13_tensor_contraction_vp_vbp_master_atlas`):**
Packages the complete verified theorem graph of CDM '13 uniformly over every `[CommRing R]` with
zero consistency assumptions:
1. **Contraction Associativity vs. `1D` Non-Associativity (`Proposition 2`, `Observation 3`):**
   `(T * G) * H = T * (G * H)` for `dim(G) ≥ 2`, whereas `((A * v) * B) ≠ (A * (v * B))` at
   `dim(v) = 1` over every nontrivial `[CommRing R]` (including `ZMod 2`).
2. **Unified Zero-Blowup Total Tameness & Repaired `Proposition 16` (`Theorem 20`, `Proposition 14`,
   `Proposition 16`):**
   `makeTotallyTame` makes any well-formed `{*_{i,j}}`-formula totally tame with exact tensor
   equality, exact `rawSize`, and exact `repSize`, preserving `{*}`-formulas; `prop16Formula`
   achieves exact raw size `r + 1 + 2 L + L^2 ∑ nᵢ` (with formalized counterexamples to the
   published `r + 1 + L + 2 L^3` bound and the `List.replicate r 1` `rawSize = 1` blowup).
3. **`VSBR` Common-Tree Compilation, Repaired `Lemma 8`, and `VP` Characterizations
   (`Proposition 7`, `Lemma 8`, `Theorem 6`, `Proposition 9`, `cdm13_vp_characterization`):**
   `InVP R` compiles into `commonTree` parse shapes (`cdm13_prop_7_vp_common_tree`) and repaired
   `maxdim ≤ 3` `{*}`-formulas (`cdm13_lem_8`, alongside both nontrivial-ring counterexamples to
   the published `E * F_root * E` and indicator-`M` definitions), establishing
   `InVP R ↔ InVPmd R ↔ InTensorStdMaxDim R 3 ↔ InTensorStdInputDim R 3 ↔ InTensorStd R ↔
   InTensorGen R`.
4. **Sharpened `Proposition 18` (`≤ 2 n^2 |F|`) & `Theorem 19` Vector-Free Dichotomy:**
   Every vector-free `{*}`-formula entry compiles to a weakly skew circuit of size
   `≤ 2 * F.maxOrder ^ 2 * F.rawSize`, and `InTensorVectorFree R P ↔ InVPws R P ↔ InVBP R P`. -/
theorem cdm13_tensor_contraction_vp_vbp_master_atlas :
    -- (1) Prop 2 associativity (dim G ≥ 2) & Obs 3 non-associativity over every nontrivial ring
    ((∀ {R : Type} [CommRing R] (T G H : Tensor R),
        1 ≤ T.dim → 2 ≤ G.dim → T.dims.getD (T.dim - 1) 0 = G.dims.getD 0 0 →
        contractStd (contractStd T G) H = contractStd T (contractStd G H)) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        contractStd (contractStd (obs3MatA R) (obs3VecV R)) (obs3MatB R) ≠
          contractStd (obs3MatA R) (contractStd (obs3VecV R) (obs3MatB R)))) ∧
    -- (2) Unified zero-blowup total tameness (Thm 20 / Prop 14) & Prop 16 exact size + errata
    ((∀ {R : Type} [CommRing R] {v : Nat} (F : GenTensorFormula R v),
        F.WellFormed = true →
        let F' := makeTotallyTame F
        F'.WellFormed = true ∧ F'.dims = F.dims ∧ IsTotallyTame F' ∧
        F'.rawSize = F.rawSize ∧ F'.repSize = F.repSize ∧
        (F.IsStdFormula = true → F'.IsStdFormula = true) ∧
        (∀ (φ : R →+* R) (x : Fin v → R), F'.eval φ x = F.eval φ x)) ∧
      (∀ {R : Type} [CommRing R] {v : Nat} (T : InputTensor R v),
        T.WellFormed = true → 1 ≤ T.dims.length →
        (prop16Formula T).IsStdFormula = true ∧
        (prop16Formula T).inputDim ≤ 3 ∧
        (prop16Formula T).rawSize =
          T.dims.length + 1 + 2 * T.dims.prod + T.dims.prod ^ 2 * T.dims.sum) ∧
      (∀ r : Nat, 1 ≤ r →
        let T : InputTensor Int 0 := ⟨List.replicate r 1, fun _ => .const 1⟩
        (GenTensorFormula.leaf T).rawSize = 1 ∧ (prop16Formula T).rawSize = 2 * r + 3)) ∧
    -- (3) Prop 7 VSBR common tree, repaired Lem 8 + [CDM13-E6/E7] counterexamples (incl. ZMod 2),
    --     and headline 6-way VP characterization
    ((∀ {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R},
        PNP.IdealProofSystem.InVP R P →
        ∃ (C' : (n : Nat) → ArithDAG R (P.numVars n)) (T : Nat → ParseTreeShape)
          (cC kC cT kT : Nat),
          (∀ n, (C' n).WellFormed) ∧ (∀ n, HasShape (C' n) (C' n).output (T n)) ∧
          (∀ n, (C' n).size ≤ cC * (n + 2) ^ kC) ∧ (∀ n, (T n).size ≤ cT * (n + 2) ^ kT) ∧
          (∀ (n : Nat) (x : Fin (P.numVars n) → R),
            (C' n).evalRing (RingHom.id R) x = P.evalHom (RingHom.id R) n x)) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        let C₁ : ArithDAG R 2 := ⟨[.var 0, .var 1], 1⟩
        let F_pub₁ := GenTensorFormula.stdContract
          (GenTensorFormula.stdContract (.leaf (lem8VecE R 2 2)) (lem8MatrixFormula C₁ .leaf))
          (.leaf (lem8VecE R 2 2))
        let x₁ : Fin 2 → R := fun i => if i.val = 0 then 1 else 0
        let C₂ : ArithDAG R 1 := ⟨[.var 0, .add 0 0], 1⟩
        let F_pub₂ := GenTensorFormula.stdContract
          (GenTensorFormula.stdContract (.leaf (lem8VecEOut R 1 2 1))
            (GenTensorFormula.stdContract (.leaf (lem8VecE R 1 2))
              (GenTensorFormula.stdContract (lem8MatrixFormula C₂ .leaf)
                (.leaf (lem8PubAddTensor C₂)))))
          (.leaf (lem8VecE R 1 2))
        let x₂ : Fin 1 → R := fun _ => 1
        F_pub₁.evalScalar (RingHom.id R) x₁ ≠ C₁.evalRing (RingHom.id R) x₁ ∧
        F_pub₂.evalScalar (RingHom.id R) x₂ ≠ C₂.evalRing (RingHom.id R) x₂) ∧
      (∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
        (PNP.IdealProofSystem.InVP R P ↔ InVPmd R P) ∧
        (PNP.IdealProofSystem.InVP R P ↔ InTensorStdMaxDim R 3 P) ∧
        (PNP.IdealProofSystem.InVP R P ↔ InTensorStdInputDim R 3 P) ∧
        (PNP.IdealProofSystem.InVP R P ↔ InTensorStd R P) ∧
        (PNP.IdealProofSystem.InVP R P ↔ InTensorGen R P))) ∧
    -- (4) Sharpened Prop 18 (≤ 2 n^2 |F|) & Thm 19 VectorFree = VP_{ws} = VBP dichotomy
    ((∀ {R : Type} [CommRing R] {v : Nat} (F : GenTensorFormula R v) (e : List Nat),
        F.IsVectorFree = true → ValidIdx F.dims e →
        let C := compileVectorFreeEntry F e
        dagIsWeaklySkew C = true ∧
        C.size ≤ 2 * F.maxOrder ^ 2 * F.rawSize ∧
        (∀ (φ : R →+* R) (x : Fin v → R), C.evalRing φ x = (F.eval φ x).entry e)) ∧
      (∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
        (InTensorVectorFree R P ↔ InVPws R P) ∧
        (InTensorVectorFree R P ↔ InVBP R P))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro R _ T G H hT hG hm; exact cdm13_prop_2 T G H hT hG hm
  · intro R _ _; exact (cdm13_obs_3_nonassoc R).2.2.2.2
  · intro R _ v F hwf
    have h := cdm13_thm_20_tameness F hwf
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      fun φ x => h.2.2.2.2.2.2.2.2 φ x⟩
  · intro R _ v T hwf hr
    have h := cdm13_prop_16 T hwf hr
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩
  · intro r hr
    have h := cdm13_def_5_trivial_axis_blowup r hr
    exact ⟨h.2.1, h.2.2.2⟩
  · intro R _ P hVP
    obtain ⟨C', T, cC, kC, cT, kT, h1, h2, h3, h4, h5⟩ := cdm13_prop_7_vp_common_tree hVP
    exact ⟨C', T, cC, kC, cT, kT, h1, h2, h3, h4, fun n x => h5 (RingHom.id R) n x⟩
  · intro R _ _
    exact ⟨(cdm13_lem_8_root_selector_counterexample R).2.2.2,
      (cdm13_lem_8_dup_add_counterexample R).2.2.2⟩
  · exact cdm13_vp_characterization
  · intro R _ v F e hvf he
    have h := cdm13_prop_18_sharpened F hvf e he
    exact ⟨h.1, h.2.1, fun φ x => h.2.2 φ x⟩
  · exact cdm13_thm_19_vector_free_dichotomy

/-! ## Section 3: Five-Barriers Grand Synthesis & Isolated `Peano` Capstone -/

/-- **Unconditional CDM '13 & Five-Barriers Grand Synthesis (Zero Consistency Assumptions):**
Unifies the CDM '13 tensor-contraction characterizations of `InVP R` and `InVBP R = InVPws R`
(including the vector-contraction non-associativity separation) with the unconditional barrier
syntheses across Relativization, Boolean Natural Proofs, Algebrization, Bounded Arithmetic
(`V⁰`, `VTC⁰`, `VNC¹`), and Algebraic Natural Proofs. -/
theorem cdm13_five_barriers_grand_synthesis :
    -- (1) Universal [CommRing R] 6-way VP characterization & 3-way VectorFree/VP_{ws}/VBP dichotomy
    ((∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
        ((PNP.IdealProofSystem.InVP R P ↔ InVPmd R P) ∧
          (PNP.IdealProofSystem.InVP R P ↔ InTensorStdMaxDim R 3 P) ∧
          (PNP.IdealProofSystem.InVP R P ↔ InTensorStdInputDim R 3 P) ∧
          (PNP.IdealProofSystem.InVP R P ↔ InTensorStd R P) ∧
          (PNP.IdealProofSystem.InVP R P ↔ InTensorGen R P)) ∧
        ((InTensorVectorFree R P ↔ InVPws R P) ∧
          (InTensorVectorFree R P ↔ InVBP R P))) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        contractStd (contractStd (obs3MatA R) (obs3VecV R)) (obs3MatB R) ≠
          contractStd (obs3MatA R) (contractStd (obs3VecV R) (obs3MatB R)))) ∧
    -- (2) Sharpened Prop 18 weakly-skew compilation bound (≤ 2 n^2 |F|) & zero-blowup Thm 20
    ((∀ {R : Type} [CommRing R] {v : Nat} (F : GenTensorFormula R v) (e : List Nat),
        F.IsVectorFree = true → ValidIdx F.dims e →
        dagIsWeaklySkew (compileVectorFreeEntry F e) = true ∧
        (compileVectorFreeEntry F e).size ≤ 2 * F.maxOrder ^ 2 * F.rawSize) ∧
      (∀ {R : Type} [CommRing R] {v : Nat} (F : GenTensorFormula R v),
        F.WellFormed = true →
        IsTotallyTame (makeTotallyTame F) ∧
        (makeTotallyTame F).rawSize = F.rawSize ∧
        (makeTotallyTame F).repSize = F.repSize)) ∧
    -- (3) Unconditional five classical/algebraic/bounded-arithmetic barriers
    (PNP.RazborovUnprovability.BoundedArithmeticBarrier ∧
      (∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
        ∀ P_b : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_b ∧
              PNP.NaturalProofsBarrier.LargeDensity P_b invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P_b S)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat) (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) :=
  let hm := cdm13_tensor_contraction_vp_vbp_master_atlas
  let h5 := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  let hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  ⟨⟨fun R _ P => ⟨cdm13_vp_characterization R P, cdm13_thm_19_vector_free_dichotomy R P⟩,
    hm.1.2⟩,
   ⟨fun F e hvf he => ⟨(cdm13_prop_18_sharpened F hvf e he).1,
      (cdm13_prop_18_sharpened F hvf e he).2.1⟩,
    fun F hwf =>
      let ht := cdm13_thm_20_tameness F hwf
      ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1⟩⟩,
   ⟨h5.1.2.2.2, h5.1.2.1, h5.1.2.2.1.2, h5.2.2.2.2.2.1, hv.1.2.2.2.2.2, hv.1.2.2.2.1⟩⟩

/-- **Isolated `Peano`-Consistent Grand-Barrier Capstone:**
Combines `cdm13_five_barriers_grand_synthesis` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under the single isolated
assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem cdm13_peano_consistent_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
        (PNP.IdealProofSystem.InVP R P ↔ InTensorGen R P) ∧
        (InTensorVectorFree R P ↔ InVBP R P)) ∧
    ((prop16Formula (⟨[1, 1, 2], fun _ => .const 1⟩ : InputTensor Int 0)).rawSize = 24 ∧
      (prop16Formula (⟨List.replicate 10 1, fun _ => .const 1⟩ : InputTensor Int 0)).rawSize = 23) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) :=
  let hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  let h5 := cdm13_five_barriers_grand_synthesis
  let hd := cdm13_finite_decide_witnesses
  ⟨fun R _ P => ⟨(h5.1.1 R P).1.2.2.2.2, (h5.1.1 R P).2.2⟩,
   hd.2.1,
   ⟨hg.1.1.1, hg.1.1.2.2.2.2.2.2⟩,
   hg.2.2.2.1,
   hg.2.2.2.2.2.1⟩

end PNP.TensorContractionVPCharAtlas
