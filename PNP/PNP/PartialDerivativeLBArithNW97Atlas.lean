/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NW97PartialDerivativeDimCore
import PNP.NW97HomogDepth3SymPolyLBCore
import PNP.NW97Depth3AndMonotoneArithLBTheorem
import PNP.SWPartialDerivativeLinearRankCore
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.IdealProofSystemAndValiant
import PNP.AlgebraicFormulaVsMonomialGrandAtlas
import PNP.PartialDerivativeDepth3BarrierAtlas

/-!
# Nisan–Wigderson (1996) Partial-Derivative Arithmetic Circuit Lower-Bound Atlas

This capstone atlas synthesizes our formalization of Noam Nisan and Avi Wigderson's
(*FOCS* 1995, pp. 16–25, `doi:10.1109/sfcs.1995.492458`; *Comput. Complex.* 6(3):217–234, 1996,
`doi:10.1007/bf01294256`) partial-derivative method for depth-3 (`ΣΠΣ`), set-multilinear, and
monotone arithmetic circuits, bridging across five published algebraic-complexity and
proof-complexity modules:

1. **`PNP.SWPartialDerivativeLinearRankCore` (`nw97_sw_affine_pdDim_bridge`):**
   - Combines our characteristic-free affine-substitution monotonicity (`pdDimEq_substLinearForm_le`,
     `pdDimAll_substLinearForm_le`) with Shpilka–Wigderson's affine-projection rank preservation
     (`sw_esym_affine_pdDimEq_lb`) and quadratic unrestricted `ΣΠΣ` lower bound (`Ω(n²)`),
     contrasting tight `Θ(n²)` non-homogeneous complexity against Nisan–Wigderson's `2^{Ω(n)}`
     homogeneous lower bound on `e_d^n`.
2. **`PNP.EGOWSubadditiveRankMeasureCore` (`nw97_egow_subadditive_measure_bridge`):**
   - Connects the packaged partial-derivative `SubadditiveMeasure` instances (`pdDimEqMeasure`,
     `pdDimAllMeasure`) and set-multilinear bipartition rank bounds
     (`setMultilinearDepth3_bipartite_rank_le`) with EGOW's `LinearRankMeasure` framework and
     `egow_3tensor_rank_ceiling` barrier.
3. **`PNP.AlgebraicChasmAndVPBarrierAtlas` & `PNP.IdealProofSystemAndValiant`
   (`nw97_chasm_and_valiant_ips_bridge`):**
   - Pairs Nisan–Wigderson's characteristic-free `C(n, ⌊n/2⌋)` homogeneous depth-3 lower bound and
     plain partial-derivative barrier (`pdDimEq`, `pdDim`, and `pdDimAll` identical on `Det_n` and
     `Perm_n`, both `C(n, k)²` and `C(2n, n)`) with the characteristic-`0` GKKS depth-3 chasm
     (proving formal product fan-in must exceed `n` via cancellation), Valiant's `VP ⊆ VNP` and
     `Perm ∈ VNP`, and Grochow–Pitassi's `IPS` → `VP ≠ VNP` conditional bridge.
4. **`PNP.AlgebraicFormulaVsMonomialGrandAtlas` (`nw97_proof_complexity_landscape_bridge`):**
   - Places depth-3 partial-derivative circuit lower bounds alongside the algebraic proof-complexity
     hierarchy (`NS_F ⊊_p PC_F ≤_p PCR_F ⊊_p ExtPC_F ≤_p IPS_LIN,F ≤_p IPS_F`, plus strict
     dominance of `IPS_LIN,ℚ` over `Depth3-ΣΠΣ-IPS_LIN,ℚ(d)` and `Multilinear-ΣΠΣ-IPS_LIN,ℚ`).

## Honest Scope Notes

- **Characteristic-Free vs. Characteristic-Zero Scope:**
  - `Det_n` and `Perm_n` exact partial-derivative dimensions (`pdDimEq = C(n, k)²`,
    `pdDimAll = C(2n, n)`), homogeneous depth-3 lower bounds (`C.size ≥ C(n, ⌊n/2⌋) ≥ 2^n/(n+1)`),
    set-multilinear `IMM_{n, 2k}` lower bounds (`C.size ≥ n^(2k-1)`), and `e_d^n` order-reflection
    duality (`pdDimEq F k = pdDimEq F (d - k)`) hold over **every** field `[Field F]` of
    **arbitrary characteristic**.
  - For `e_d^n`, exact full rank `pdDimEq F k = C(n, min k (d - k))` and `(n / d)^(d/2) ≤ C.size`
    require `[CharZero F]` (positive-characteristic rank drops genuinely occur, witnessed by
    `esym_4_2_zmod3_pderiv_sum_zero` over `ZMod 3`), whereas the ballot-reflection bound
    `(n / (2 * d))^(d/2) ≤ 2 * C.size` (`2 ≤ d, 2 * d ≤ n`) and `2^(d/2 - 1) ≤ C.size` (`n = 2d`)
    hold over **every** field `[Field F]` of arbitrary characteristic.
  - Ben-Or's `O(n²)` non-homogeneous `ΣΠΣ` upper bound requires `|F| > n` (explicitly parametrized
    by an injection `Fin (n + 1) ↪ F`, automatically satisfied over `[CharZero F]` or finite fields
    with `n < Fintype.card F`).
  - Monotone unrestricted depth-3 collapse (`monotone_depth3_homog_collapse`) and the resulting
    exponential monotone unrestricted depth-3 lower bounds require an ordered field
    (`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, e.g. `ℚ`).
- **Next Layers Beyond Plain Partial Derivatives:**
  - Plain partial-derivative dimensions (`pdDimEq`, `pdDim`, `pdDimAll`) cannot separate `Det_n`
    from `Perm_n` (`plain_pdDim_cannot_separate_det_perm`, `detPoly_pdDimAll_eq_permPoly`);
    non-homogeneous depth-3 `Ω(n²)` bounds require affine gate elimination
    (`PNP.SWPartialDerivativeLinearRankCore`, `PNP.ShpilkaWigdersonQuadraticDepth3LB`), and depth-4
    lower bounds motivate shifted / projected shifted partial derivatives (Kayal–Saha–Tavenas,
    `PNP.ShiftedPartialDerivativesCore`, `PNP.ProjectedShiftedPartialDerivsCore`).
-/

namespace PNP.PartialDerivativeLBArithNW97Atlas

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.MultilinearFormulaAndLogProdCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.SWPartialDerivativeLinearRankCore
open PNP.ShpilkaWigdersonQuadraticDepth3LB
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.IdealProofSystem
open PNP.AlgebraicFormulaVsMonomialGrandAtlas
open PNP.ExtendedPolynomialCalculus
open PNP.FunctionalLowerBoundMethodIPS
open PNP.RestrictedVsGeneralIPSSeparations
open PNP.PartialDerivativeDepth3BarrierAtlas
open PNP.MonotoneAlgebraicCore
open PNP.JerrumSnirMonotoneSeparations
open PNP.NW97PartialDerivativeDimCore
open PNP.NW97HomogDepth3SymPolyLBCore
open PNP.NW97Depth3AndMonotoneArithLBTheorem

/-! ## Section 1: Bridge to `SWPartialDerivativeLinearRankCore` (Affine Substitutions & `Θ(n²)`) -/

/-- **Nisan–Wigderson × Shpilka–Wigderson Affine Partial-Derivative Bridge
(`nw97_sw_affine_pdDim_bridge`):**
Connects characteristic-free affine-substitution monotonicity (`pdDimEq_substLinearForm_le`,
`pdDimAll_substLinearForm_le`) with Shpilka–Wigderson's characteristic-zero affine-projection
`pdDimEq` lower bound (`sw_esym_affine_pdDimEq_lb`) and the sharp contrast between `2^{Ω(n)}`
homogeneous `ΣΠΣ` complexity and tight `Θ(n²)` unrestricted non-homogeneous `ΣΠΣ` complexity on
`e_{n/2}^n`. -/
theorem nw97_sw_affine_pdDim_bridge :
    (∀ (F : Type) [Field F] {n m : Nat} (φ : Fin n → LinearForm F m)
      (f : MvPolynomial (Fin n) F),
      (∀ k : Nat, pdDimEq F k (substLinearForm φ f) ≤ pdDimEq F k f) ∧
      pdDimAll F (substLinearForm φ f) ≤ pdDimAll F f) ∧
    (∀ (F : Type) [Field F] [CharZero F] {n m d k : Nat}
      (freeIdx : Fin m ↪ Fin n) (φ : Fin n → LinearForm F m),
      (∀ j : Fin m, φ (freeIdx j) = varLinearForm F j) →
      n - m ≤ n - d → 2 * k + 2 * (n - m) ≤ d → d ≤ n →
      Nat.choose (n - 2 * (n - m)) k ≤ pdDimEq F k (substLinearForm φ (esym F n d))) ∧
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {n : Nat}, 4 ≤ n →
      (∃ C : SigmaPiSigma F n,
        C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 2) ∧
        sigmaPiSigmaTotalSize C = (n + 1) ^ 2) ∧
      (∀ C : SigmaPiSigma F n,
        C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 2) →
        n ^ 2 ≤ 640 * sigmaPiSigmaTotalSize C)) := by
  refine ⟨fun F _ n m φ f => ⟨fun k => pdDimEq_substLinearForm_le F φ k f,
      pdDimAll_substLinearForm_le F φ f⟩,
    fun F _ _ n m d k freeIdx φ hfree hr hkd hdn =>
      sw_esym_affine_pdDimEq_lb freeIdx φ hfree hr hkd hdn,
    fun F _ _ _ n hn => (nw97_homog_vs_nonhomog_depth3_separation.2 F).2 n hn⟩

/-! ## Section 2: Bridge to `EGOWSubadditiveRankMeasureCore` (Subadditive & Rank Measures) -/

/-- **Nisan–Wigderson × EGOW Subadditive Measure & Matrix-Rank Bridge
(`nw97_egow_subadditive_measure_bridge`):**
Connects the partial-derivative `SubadditiveMeasure` instances (`pdDimEqMeasure`,
`pdDimAllMeasure`) and set-multilinear bipartition rank ceilings
(`setMultilinearDepth3_bipartite_rank_le`) with EGOW's `LinearRankMeasure` barrier for 3-tensors
(`egow_3tensor_rank_ceiling`). -/
theorem nw97_egow_subadditive_measure_bridge :
    (∀ (F : Type) [Field F] {n : Nat} (f g : MvPolynomial (Fin n) F),
      (∀ k : Nat, (pdDimEqMeasure F n k).val (f + g) ≤
        (pdDimEqMeasure F n k).val f + (pdDimEqMeasure F n k).val g) ∧
      (pdDimAllMeasure F n).val (f + g) ≤
        (pdDimAllMeasure F n).val f + (pdDimAllMeasure F n).val g ∧
      pdDimAll F (f * g) ≤ pdDimAll F f * pdDimAll F g) ∧
    (∀ (F : Type) [Field F] {k n : Nat}, 1 ≤ k → ∀ (hn : 0 < n)
      (C : SetMultilinearDepth3 F (2 * k) (n * n)),
      C.eval = immPoly F k n hn → n ^ (2 * k - 1) ≤ C.size) ∧
    (∀ {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {n r : Nat} (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
      (∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ r) →
      (Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) →
      ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * r) :=
  ⟨fun F _ _ f g => ⟨fun k => (pdDimEqMeasure F _ k).add_le f g,
      (pdDimAllMeasure F _).add_le f g, pdDimAll_mul_le F f g⟩,
   fun F _ _ _ hk hn C hC => nw97_set_multilinear_depth3_imm_lb F hk hn C hC,
   fun M hrank hF T => egow_3tensor_rank_ceiling M hrank hF T⟩

/-! ## Section 3: Bridge to `AlgebraicChasmAndVPBarrierAtlas` & `IdealProofSystemAndValiant` -/

/-- **Nisan–Wigderson × Algebraic Chasm, Valiant `VP`/`VNP`, & Grochow–Pitassi `IPS` Bridge
(`nw97_chasm_and_valiant_ips_bridge`):**
Connects:
1. The plain partial-derivative barrier (`pdDimEq`, `pdDim`, and `pdDimAll` coincide identically on
   `Det_n` and `Perm_n` over every `[Field F]`, with `pdDimAll = C(2n, n)`),
2. The GKKS characteristic-`0` depth-3 chasm for `Det_n` vs. NW96's formal-degree obstruction
   (sub-exponential depth-3 circuits for `Det_n` must violate `HasProdDegreeBound n`),
3. Valiant's `VP ⊆ VNP`, `permanentFamily R ∈ VNP`, and Grochow–Pitassi's conditional
   `IPS` → `VP ≠ VNP` trigger, and
4. Monotone depth-3 exponential lower bounds paired with Jerrum–Snir's `mVP ⊊ mVNP` and
   `mVP ⊊ VP`. -/
theorem nw97_chasm_and_valiant_ips_bridge :
    (∀ (F : Type) [Field F] (n : Nat),
      (∀ k : Nat, pdDimEq F k (detPoly F n) = pdDimEq F k (permPoly F n)) ∧
      pdDimAll F (detPoly F n) = Nat.choose (2 * n) n ∧
      pdDimAll F (permPoly F n) = Nat.choose (2 * n) n) ∧
    (∀ n : Nat, ∃ C3 : Depth3SPS ℚ (n * n),
      C3.toMvPoly = detPoly ℚ n ∧
      C3.HasProdDegreeBound (((birdDetDAG ℚ n).size + n + 2) ^ (190 * (Nat.sqrt n + 1))) ∧
      C3.size ≤ ((birdDetDAG ℚ n).size + n + 2) ^ (600 * (Nat.sqrt n + 1))) ∧
    (∀ (F : Type) [Field F] {n : Nat} (C : Depth3SPS F (n * n)),
      C.toMvPoly = detPoly F n → C.size < Nat.choose n (n / 2) → ¬ C.HasProdDegreeBound n) ∧
    (∀ (R : Type) [CommRing R],
      (∀ P : PNP.IdealProofSystem.PolyFamily R,
        PNP.IdealProofSystem.InVP R P → PNP.IdealProofSystem.InVNP R P) ∧
      PNP.IdealProofSystem.InVNP R (permanentFamily R) ∧
      ∀ F : ExplicitUnsatCNFFamily,
        RequiresSuperpolyIPS R F → VNPNotInAlgPolySize R ∧ VPNeVNP R) ∧
    ((∀ F : PNP.MonotoneAlgebraicCore.PolyFamily, InMVP F → InVP F) ∧
      ∃ F : PNP.MonotoneAlgebraicCore.PolyFamily, F.IsMonotone ∧ InVP F ∧ ¬ InMVP F) := by
  have hchasm := depth3_homogenization_vs_gkks_chasm_atlas
  refine ⟨fun F _ n => ⟨fun k => detPoly_pdDimEq_eq_permPoly F n k,
      detPoly_pdDimAll_eq F n, permPoly_pdDimAll_eq F n⟩,
    hchasm.2.1,
    hchasm.2.2.1,
    fun R _ => ⟨fun _ h => inVP_subset_inVNP h, permanent_in_vnp R,
      fun F => grochow_pitassi_ips_lb_implies_vp_ne_vnp R F⟩,
    mvp_strict_subset_vp⟩

/-! ## Section 4: Bridge to `AlgebraicFormulaVsMonomialGrandAtlas` -/

/-- **Nisan–Wigderson × Algebraic Proof-Complexity Landscape Bridge
(`nw97_proof_complexity_landscape_bridge`):**
Connects Nisan–Wigderson's depth-3 partial-derivative bounds with the algebraic formula-versus-
monomial proof-complexity hierarchy in `PNP.AlgebraicFormulaVsMonomialGrandAtlas`:
- All-field strict monomial-to-formula hierarchy `NS_F ⊊_p PC_F ≤_p PCR_F ⊊_p ExtPC_F ≤_p IPS_LIN,F ≤_p IPS_F`,
- Strict `p`-dominance of `IPS_LIN,ℚ` over depth-3 `Depth3-ΣΠΣ-IPS_LIN,ℚ(d)` and multilinear
  `Multilinear-ΣΠΣ-IPS_LIN,ℚ`, and
- The `IPS` propositional simulation and Cook–Reckhow optimality bridge. -/
theorem nw97_proof_complexity_landscape_bridge :
    (∀ (F : Type) [Field F],
      PNP.BussFregePHP.PSimulates (PNP.AlgebraicProofCore.pcCNFSystem F)
        (PNP.AlgebraicProofCore.algNSCNFSystem F) ∧
      ¬ PNP.BussFregePHP.PSimulates (PNP.AlgebraicProofCore.algNSCNFSystem F)
        (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
      PNP.BussFregePHP.PSimulates (extPCCNFSystem F)
        (PNP.AlgebraicProofCore.pcrCNFSystem F) ∧
      ¬ PNP.BussFregePHP.PSimulates (PNP.AlgebraicProofCore.pcrCNFSystem F)
        (extPCCNFSystem F) ∧
      PNP.BussFregePHP.PSimulates (ipsCNFSystem F) (extPCCNFSystem F)) ∧
    ((∀ d : Nat,
        StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (depth3SPSIPSLinCircuitSystem ℚ d)) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ)
        (multilinearSPSIPSLinCircuitSystem ℚ)) := by
  have hgrand := algebraic_formula_vs_monomial_grand_atlas
  refine ⟨fun F _ => ?_, hgrand.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1, hgrand.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2⟩
  have hF := hgrand.1 F
  exact ⟨hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.2.2.1⟩

/-! ## Section 5: Unified Capstone Atlas (`partial_derivative_lb_arith_nw97_atlas`) -/

/-- **Unified Nisan–Wigderson (1996) Partial-Derivative Arithmetic Lower-Bound Atlas
(`partial_derivative_lb_arith_nw97_atlas`):**
Assembles the complete 4-module formalization of Nisan & Wigderson (*Comput. Complex.* 6(3):217–234,
1996; *FOCS* 1995) together with all five live algebraic-complexity and proof-complexity bridges:

1. **M1 (`NW97PartialDerivativeDimCore`) — Subadditivity, Product Ceilings, & Affine Monotonicity:**
   Over every `[Field F]`, `pdDimEq` and `pdDimAll` are subadditive, `pdDimAll (f * g) ≤ pdDimAll f *
   pdDimAll g`, every product of `d` affine linear forms satisfies `pdDimEq ≤ C(d, k)` and
   `pdDimAll ≤ 2^d`, every `HomogSigmaPiSigma F n d` obeys `pdDimEq ≤ C.size * C(d, k)` and
   `pdDimAll ≤ C.size * 2^d`, and affine substitutions never increase `pdDimEq` or `pdDimAll`.
2. **M2 (`NW97HomogDepth3SymPolyLBCore`) — Exact Profiles for `e_d^n`, `Det_n`, and `Perm_n`:**
   Characteristic-free subset derivative `∂_T(e_d^n) = e_{d-|T|}(univ \ T)` and disjointness-matrix
   transpose duality `pdDimEq F k (e_d^n) = pdDimEq F (d - k) (e_d^n)`; exact `[CharZero F]`
   formulas `pdDimEq F k (e_d^n) = C(n, min k (d - k))` and
   `pdDimAll F (e_d^n) = ∑ r ≤ d, C(n, min r (d - r))`; and characteristic-free `Det_n`/`Perm_n`
   dimensions `pdDimEq = C(n, k)²` and `pdDimAll = C(2n, n)`.
3. **M3 (`NW97Depth3AndMonotoneArithLBTheorem`) — Headline Depth-3, Set-Multilinear, & Monotone LBs:**
   - Characteristic-free `C(n, ⌊n/2⌋)` top fan-in and `2^n` total-size homogeneous `ΣΠΣ` lower
     bounds for `Det_n` and `Perm_n`;
   - `[CharZero F]` `(n / d)^{⌊d/2⌋}` and arbitrary-field `(n / (2d))^{⌊d/2⌋} / 2` homogeneous
     `ΣΠΣ` lower bounds for `e_d^n`;
   - Ben-Or's `O(n²)` non-homogeneous `ΣΠΣ` upper bound (`|F| > n`) giving an unconditional
     `O(d²)` vs. `2^{Ω(d)}` homogeneity separation;
   - Characteristic-free set-multilinear depth-3 lower bounds `n^{2k-1}` for `IMM_{n, 2k}` and
     `C(n, ⌊n/2⌋)` for `Det_n` and `Perm_n`;
   - Ordered-field monotone unrestricted depth-3 collapse yielding `O(d²)` vs. `2^{Ω(d)}`
     general-vs-monotone depth-3 separation alongside Jerrum–Snir's `mVP ⊊ mVNP` and `mVP ⊊ VP`.
4. **Live Bridges (`SW`, `EGOW`, `AlgebraicChasm`, `IdealProofSystem`, `FormulaVsMonomial`):**
   Unifies affine gate elimination (`Θ(n²)` non-homogeneous `e_{n/2}^n`), EGOW subadditive/rank
   measures, GKKS depth-3 chasm formal-degree necessity, Valiant `VP`/`VNP` + `IPS` triggers, and
   the algebraic proof-complexity lattice. -/
theorem partial_derivative_lb_arith_nw97_atlas :
    -- Pillar I (M1): Subadditivity, product rule, & homogeneous `ΣΠΣ` `C(d, k)` / `2^d` ceilings
    (∀ (F : Type) [Field F] {n d : Nat} (C : HomogSigmaPiSigma F n d),
      (∀ k : Nat, pdDimEq F k C.eval ≤ C.size * Nat.choose d k) ∧
      pdDimAll F C.eval ≤ C.size * 2 ^ d) ∧
    -- Pillar II (M2): Exact `e_d^n` duality & `CharZero` profile + characteristic-free `C(2n, n)`
    ((∀ (F : Type) [Field F] {n d k : Nat}, k ≤ d →
        pdDimEq F k (MvPolynomial.esymm (Fin n) F d) =
          pdDimEq F (d - k) (MvPolynomial.esymm (Fin n) F d)) ∧
      (∀ (F : Type) [Field F] [CharZero F] {n d k : Nat}, k ≤ d → d ≤ n →
        pdDimEq F k (MvPolynomial.esymm (Fin n) F d) = Nat.choose n (min k (d - k))) ∧
      (∀ (F : Type) [Field F] (n : Nat),
        pdDimAll F (detPoly F n) = Nat.choose (2 * n) n ∧
        pdDimAll F (permPoly F n) = Nat.choose (2 * n) n)) ∧
    -- Pillar III (M3): `Det`/`Perm` `2^{Ω(n)}`, `e_d^n` `Ω((n/(2d))^{⌊d/2⌋})`, Ben-Or `O(n²)`
    -- separation, set-multilinear `IMM` `n^{2k-1}`, and monotone unrestricted depth-3 separation
    ((∀ (F : Type) [Field F] (n : Nat),
        (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = detPoly F n →
          Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma) ∧
        (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = permPoly F n →
          Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma)) ∧
      (∀ (F : Type) [Field F] [CharZero F] {n d : Nat}, 1 ≤ d → d ≤ n →
        ∀ C : HomogSigmaPiSigma F n d, C.eval = MvPolynomial.esymm (Fin n) F d →
          (n / d) ^ (d / 2) ≤ C.size) ∧
      (∀ (F : Type) [Field F] {n d : Nat}, 2 ≤ d → 2 * d ≤ n →
        ∀ C : HomogSigmaPiSigma F n d, C.eval = MvPolynomial.esymm (Fin n) F d →
          (n / (2 * d)) ^ (d / 2) ≤ 2 * C.size) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {d : Nat}, 2 ≤ d →
        (Fin (2 * d + 1) ↪ F) →
        (∃ C : SigmaPiSigma F (2 * d),
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          sigmaPiSigmaTotalSize C = (2 * d + 1) ^ 2) ∧
        (∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          2 ^ (d / 2 - 1) ≤ H.size)) ∧
      (∀ (F : Type) [Field F] {k n : Nat}, 1 ≤ k → ∀ (hn : 0 < n)
        (C : SetMultilinearDepth3 F (2 * k) (n * n)),
        C.eval = immPoly F k n hn → n ^ (2 * k - 1) ≤ C.size) ∧
      (∀ d : Nat, 2 ≤ d →
        (∃ C : SigmaPiSigma ℚ (2 * d),
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) ℚ d ∧
          sigmaPiSigmaTotalSize C = (2 * d + 1) ^ 2) ∧
        (∀ C : SigmaPiSigma ℚ (2 * d), IsMonotoneDepth3SPS C →
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) ℚ d →
          2 ^ (d / 2 - 1) ≤ C.size))) ∧
    -- Pillar IV: Live bridges across SW, EGOW, GKKS/Valiant/IPS, and Algebraic Proof Complexity
    ((∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {n : Nat}, 4 ≤ n →
        ∀ C : SigmaPiSigma F n, C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 2) →
          n ^ 2 ≤ 640 * sigmaPiSigmaTotalSize C) ∧
      (∀ (F : Type) [Field F] {n : Nat} (C : Depth3SPS F (n * n)),
        C.toMvPoly = detPoly F n → C.size < Nat.choose n (n / 2) → ¬ C.HasProdDegreeBound n) ∧
      (∀ (R : Type) [CommRing R],
        PNP.IdealProofSystem.InVNP R (permanentFamily R) ∧
        ∀ F : ExplicitUnsatCNFFamily,
          RequiresSuperpolyIPS R F → VNPNotInAlgPolySize R ∧ VPNeVNP R) ∧
      (∀ d : Nat,
        StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ)
          (depth3SPSIPSLinCircuitSystem ℚ d))) := by
  have hsw := nw97_sw_affine_pdDim_bridge
  have hchasm := nw97_chasm_and_valiant_ips_bridge
  have hpc := nw97_proof_complexity_landscape_bridge
  have hmono := nw97_monotone_vs_general_arith_bridge
  refine ⟨fun F _ n d C => homogSigmaPiSigma_pdDim_ceilings F C,
    ⟨fun F _ n d k hkd => nw97_esym_pdDimEq_symm F hkd,
     fun F _ _ n d k hkd hdn => nw97_esym_pdDimEq_exact_charZero F hkd hdn,
     fun F _ n => ⟨detPoly_pdDimAll_eq F n, permPoly_pdDimAll_eq F n⟩⟩,
    ⟨fun F _ n => ⟨fun C hC =>
        let h := (nw97_homog_depth3_det_perm_exp_lb F n).1 C hC
        ⟨h.1, h.2.2.2.2⟩,
      fun C hC =>
        let h := (nw97_homog_depth3_det_perm_exp_lb F n).2.1 C hC
        ⟨h.1, h.2.2.2.2⟩⟩,
     fun F _ _ n d hd hdn C hC => (nw97_homog_depth3_elemSym_lb.1 F hd hdn C hC).2.1,
     fun F _ n d hd h2dn C hC => nw97_homog_depth3_elemSym_lb.2.2.1 F hd h2dn C hC,
     fun F _ _ d hd α =>
       let h := nw97_homog_vs_nonhomog_depth3_separation.1 F hd α
       ⟨let ⟨C, h1, _, h3⟩ := h.1; ⟨C, h1, h3⟩, fun H hH => (h.2 H hH).2⟩,
     fun F _ k n hk hn C hC => nw97_set_multilinear_depth3_imm_lb F hk hn C hC,
     hmono.1⟩,
    ⟨fun F _ _ _ n hn C hC => (hsw.2.2 F hn).2 C hC,
     hchasm.2.2.1,
     fun R _ => ⟨(hchasm.2.2.2.1 R).2.1, (hchasm.2.2.2.1 R).2.2⟩,
     hpc.2.1⟩⟩

end PNP.PartialDerivativeLBArithNW97Atlas
