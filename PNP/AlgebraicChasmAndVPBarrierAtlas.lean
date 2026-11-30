/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneAlgebraicCore
import PNP.JerrumSnirMonotoneSeparations
import PNP.IdealProofSystemCore
import PNP.IdealProofSystemAndValiant
import PNP.AlgebraicNaturalProofsCore
import PNP.AlgebraicNaturalProofsBarrier
import PNP.VSBRDepthReductionCore
import PNP.VSBRFrontierDecomp
import PNP.VSBRBalancedCompilation
import PNP.VSBRMainTheorem
import PNP.AgrawalVinayTavenasDepth4Chasm
import PNP.GKKSFischerDepth3Chasm

/-!
# Grand Algebraic Complexity Chasm & `VP` vs. `VNP` Barrier Atlas

This atlas unifies the algebraic complexity formalization across six complementary pillars:

1. **Monotone vs. Non-Monotone Algebraic Separations (`PNP.MonotoneAlgebraicCore`,
   `PNP.JerrumSnirMonotoneSeparations`):**
   - `mVP ⊊ mVNP` witnessed by Valiant's Permanent family `permFamily` (`2 ^ ((n + 2) / 3)`
     monotone gate lower bound, Jerrum–Snir 1982);
   - `mVP ⊊ VP` witnessed by the directed spanning arborescence polynomial `arborescenceFamily`,
     which admits an `O(n^4)`-gate general circuit using subtraction (Bird's determinant / Tutte's
     Directed Matrix-Tree Theorem) yet requires `2 ^ (n / 3)` monotone gates (`mvp_strict_subset_vp`).
2. **Valiant's Classes & Grochow–Pitassi `IPS` Bridge (`PNP.IdealProofSystemAndValiant`):**
   - `VP ⊆ VNP` (`inVP_subset_inVNP`) and `permanentFamily R ∈ VNP` (`permanent_in_vnp`);
   - Unconditional `IPS` `p`-simulation of `EF` / `Frege` / `PK` and strict separation over
     `treeResSystem`, `dagResSystem` (`ZMod 2`), and `ac0PKFregeSystem d` (`Rat`);
   - Superpolynomial `IPS` (or polynomial-degree `IPS`) refutation lower bounds on any explicit
     `UNSAT` CNF family imply `VP ≠ VNP` (`grochow_pitassi_ips_lb_implies_vp_ne_vnp`).
3. **Unconditional Rank Lower Bounds & Algebraic Natural Proofs Barrier
   (`PNP.AlgebraicNaturalProofsBarrier`):**
   - Unconditional `2^k` lower bounds for set-multilinear circuits (`diagProdPoly`) and
     homogeneous depth-3 `ΣΠΣ` circuits (`blockInnerProdPoly`), explicitly naturalized into
     `AlgNaturalProof` (`setMultilinearRank_algNaturalProof`);
   - The Forbes–Shpilka–Volk / GKSS Algebraic Natural Proofs barrier
     (`vp_algebraic_natural_proofs_barrier`), Win–Win PIT dichotomy
     (`alg_natural_proof_iff_no_universal_hitting_set`), `ZMod p` Schwartz–Zippel density bridge,
     and sparse evasion (`singleton_diagProd_useful_yet_evades_alg_natural_proof`).
4. **VSBR Logarithmic-Depth Reduction (`PNP.VSBRMainTheorem`):**
   - Valiant–Skyum–Berkowitz–Rackoff (*SICOMP* 1983) compilation of any size-`s`, degree-`d`
     homogeneous arithmetic DAG (and, via Strassen homogenization, any `ArithDAG` or `AlgCircuit`)
     to an equivalent circuit of multiplicative depth `≤ 3 * ceilLog2 d + 1`, binary depth
     `O(log d · log(s · d))`, and polynomial size `poly(s, d)`.
5. **Agrawal–Vinay / Koiran / Tavenas Depth-4 `ΣΠΣΠ` Chasm (`PNP.AgrawalVinayTavenasDepth4Chasm`):**
   - Agrawal–Vinay (*FOCS* 2008), Koiran (*TCS* 2012), and Tavenas (*MFCS* 2013 / *I&C* 2015)
     chasm collapsing any size-`s`, degree-`d` arithmetic circuit into a homogeneous `Depth4SPSP`
     formula of top fan-in `≤ 2 * √d + 6`, bottom fan-in `≤ √d + 1`, and size
     `≤ (s + d + 2) ^ (180 * (√d + 1))`, showing any `> (N + d + 2) ^ (c * (√d + 1))` lower
     bound at depth 4 implies `VP ≠ VNP` (`chasm_at_depth4_implies_vp_ne_vnp`).
   - Bibliographic distinction on Koiran (2012): arithmetic circuit depth-4 chasm vs. Koiran's
     real univariate root-separation sequence — the latter is independently mechanized in
     `cslib-frontier` `#9213` (`KoiranSequence.lean`), which we constructively acknowledge here.
6. **GKKS Characteristic-`0` Depth-3 `ΣΠΣ` Chasm (`PNP.GKKSFischerDepth3Chasm`):**
   - Gupta–Kamath–Kayal–Saptharishi (*FOCS* 2013 / *SICOMP* 2016) polarization (`ryser_prod_identity`,
     `fischer_prod_identity`), Saxena duality (`saxena_power_sum_duality`), cyclotomic–radical
     tower (`GKKSField`), primitive-element field descent (`gkks_field_descent`), and depth-4 →
     depth-3 collapse over `ℚ` (`gkks_depth3_chasm_over_rat`, `gkks_nonhomog_depth3_chasm_over_rat`)
     giving `Depth3SPS ℚ n` size `≤ (s + d + 2) ^ (600 * (√d + 1))`, so any
     `> (N + d + 2) ^ (c * (√d + 1))` lower bound for `Depth3SPS` (or `depth3WireSize`) over `ℚ`
     implies `VP ≠ VNP` (`gkks_depth3_chasm_implies_vp_ne_vnp`,
     `gkks_wireSize_chasm_implies_vp_ne_vnp`).
-/

namespace PNP.AlgebraicChasmAndVPBarrierAtlas

open PNP.MonotoneAlgebraicCore
open PNP.JerrumSnirMonotoneSeparations
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.AlgebraicNaturalProofs
open PNP.VSBRDepthReduction
open PNP.VSBRBalancedCompilation
open PNP.VSBRMainTheorem
open PNP.BussFregePHP (PSimulates pkFregeSystem treeResSystem)
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.AgrawalVinayDepth4Chasm
open PNP.GKKSFischerDepth3Chasm

/-! ## Section 1: End-to-End Compilation Bridge (`AlgCircuit` → `VSBR` → `Depth4SPSP` → `Depth3SPS`) -/

/-- **End-to-End Algebraic Depth-Reduction Pipeline over `ℚ` (`algCircuit_depth_reduction_cascade`):**
Given any well-formed `AlgCircuit ℚ n` `C` computing a homogeneous degree-`d` polynomial, extracts
simultaneously:
1. the logarithmic-depth VSBR binary `ArithDAG ℚ n` compilation (`vsbr_alg_circuit_log_depth_reduction`),
2. the homogeneous `Depth4SPSP ℚ n` `ΣΠΣΠ^{[√d]}` chasm formula (`agrawal_vinay_tavenas_sqrt_chasm`), and
3. the characteristic-`0` `Depth3SPS ℚ n` `ΣΠΣ` chasm circuit (`gkks_depth3_chasm_over_rat`),
all computing the exact same `MvPolynomial (Fin n) ℚ` as `C.toMvPoly`. -/
theorem algCircuit_depth_reduction_cascade {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit ℚ n) (hWF : C.WellFormed = true)
    (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d) :
    let A := algCircuitToArithDAG C
    let H := strassenHomogenizeAt A d d
    let D := balancedHomogToArithDAG (vsbrCompile H)
    let t := max 1 (Nat.sqrt d)
    let D4 := balancedHomogToDepth4 (vsbrCompile H) t
    (D.WellFormed ∧
      D.size ≤ (H.size + H.size ^ 2) * (9 * (H.size ^ 4 + H.size ^ 2 + H.size + 1) + 9) ∧
      H.size ≤ C.numGates * (d + 1) ^ 2 + 1 ∧
      arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
      D.toMvPoly = C.toMvPoly) ∧
    (D4.IsHomogeneous d ∧
      D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
      D4.size ≤ (C.numGates + d + 2) ^ (180 * (Nat.sqrt d + 1)) ∧
      D4.toMvPoly = C.toMvPoly) ∧
    (∃ C3 : Depth3SPS ℚ n,
      C3.toMvPoly = C.toMvPoly ∧
      C3.HasProdDegreeBound ((C.numGates + d + 2) ^ (190 * (Nat.sqrt d + 1))) ∧
      C3.size ≤ (C.numGates + d + 2) ^ (600 * (Nat.sqrt d + 1))) := by
  have hvsbr := vsbr_alg_circuit_log_depth_reduction C hWF d hhom
  dsimp only at hvsbr
  obtain ⟨hD_wf, hD_sz, hH_sz, hD_md, _, hD_pol⟩ := hvsbr
  obtain ⟨hA_wf, hA_sz, _, _, hA_pol⟩ := algCircuitToArithDAG_spec C
  have hhomA : (algCircuitToArithDAG C).toMvPoly.IsHomogeneous d := hA_pol ▸ hhom
  have hd4 := agrawal_vinay_tavenas_sqrt_chasm (algCircuitToArithDAG C) (hA_wf hWF) d hhomA
  dsimp only at hd4
  obtain ⟨h4_hom, h4_fan, h4_sz, _, h4_pol⟩ := hd4
  obtain ⟨C3, h3_pol, h3_deg, h3_sz⟩ :=
    gkks_depth3_chasm_over_rat (algCircuitToArithDAG C) (hA_wf hWF) d hhomA
  rw [hA_sz] at h4_sz h3_deg h3_sz
  exact ⟨⟨hD_wf, hD_sz, hH_sz, hD_md, hD_pol⟩,
    ⟨h4_hom, h4_fan, h4_sz, h4_pol.trans hA_pol⟩,
    ⟨C3, h3_pol.trans hA_pol, h3_deg, h3_sz⟩⟩

/-! ## Section 2: Unconditional Algebraic Chasm vs. Rank / Natural-Proofs Synthesis -/

/-- **Conditional `VP ≠ VNP` Trigger Hierarchy (`vp_ne_vnp_conditional_chasm_suite`):**
Collects all five formal conditional `VP ≠ VNP` triggers established across the algebraic proof
and depth-chasm stack over `ℚ`:
1. Superpolynomial unrestricted `IPS` lower bounds on any `ExplicitUnsatCNFFamily`;
2. Superpolynomial polynomial-formal-degree `IPS` lower bounds on any `ExplicitUnsatCNFFamily`;
3. Super-`2^{c √d log(N+d)}` homogeneous depth-4 `ΣΠΣΠ^{[√d]}` lower bounds (`tavenas` chasm);
4. Super-`2^{c √d log(N+d)}` depth-3 `Depth3SPS` gate-count lower bounds over `ℚ` (`GKKS` chasm);
5. Super-`2^{c √d log(N+d)}` depth-3 `depth3WireSize` lower bounds over `ℚ` (`GKKS` wire chasm). -/
theorem vp_ne_vnp_conditional_chasm_suite :
    (∀ F : ExplicitUnsatCNFFamily,
      RequiresSuperpolyIPS ℚ F → VNPNotInAlgPolySize ℚ ∧ VPNeVNP ℚ) ∧
    (∀ F : ExplicitUnsatCNFFamily,
      RequiresSuperpolyPolyDegIPS ℚ F → VPNeVNP ℚ) ∧
    (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
      PNP.IdealProofSystem.InVNP ℚ P →
      ∀ (d : Nat → Nat),
      (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)) →
      (∀ c : Nat, ∃ N : Nat, ∀ D4 : Depth4SPSP ℚ (P.numVars N),
        D4.IsHomogeneous (d N) →
        D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
        D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
        (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size) →
      ¬ PNP.IdealProofSystem.InVP ℚ P ∧ VPNeVNP ℚ) ∧
    (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
      PNP.IdealProofSystem.InVNP ℚ P →
      ∀ (d : Nat → Nat),
      (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
      (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
        C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
        (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < C3.size) →
      ¬ PNP.IdealProofSystem.InVP ℚ P ∧ VPNeVNP ℚ) ∧
    (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
      PNP.IdealProofSystem.InVNP ℚ P →
      ∀ (d : Nat → Nat),
      (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
      (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
        C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
        (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < depth3WireSize C3) →
      ¬ PNP.IdealProofSystem.InVP ℚ P ∧ VPNeVNP ℚ) :=
  ⟨grochow_pitassi_ips_lb_implies_vp_ne_vnp ℚ,
   grochow_pitassi_polyDeg_ips_lb_implies_vp_ne_vnp ℚ,
   fun P hVNP d hhom hlb => chasm_at_depth4_implies_vp_ne_vnp P hVNP d hhom hlb,
   fun P hVNP d hdeg hlb => gkks_nonhomog_depth3_chasm_implies_vp_ne_vnp P hVNP d hdeg hlb,
   fun P hVNP d hdeg hlb => gkks_wireSize_chasm_implies_vp_ne_vnp P hVNP d hdeg hlb⟩

/-! ## Section 3: Grand Algebraic Chasm & `VP vs VNP` Barrier Atlas -/

/-- **Grand Algebraic Chasm & `VP vs VNP` Barrier Atlas (`algebraic_chasm_and_vp_vnp_horizon_atlas`):**
Master synthesis theorem connecting every pillar of our algebraic complexity and proof-complexity
hierarchy in one verified statement:
1. **Monotone vs. Non-Monotone Algebraic Complexity (`JerrumSnirMonotoneSeparations`):**
   unconditional separations `mVP ⊊ mVNP` (Permanent) and `mVP ⊊ VP` (Spanning Arborescence),
   contrasted with `2 ^ ((n + 2) / 3)` monotone vs. `O(n^4)` general cancellation power.
2. **Valiant Classes, Permanent in `VNP`, & `IPS` Dominance (`IdealProofSystemAndValiant`):**
   `VP ⊆ VNP`, `permanentFamily R ∈ VNP` over every `CommRing R`, `IPS` `p`-simulation of
   `EF`/`Frege`/`PK`, and strict dominance over `treeResSystem`, `dagResSystem` (`ZMod 2`),
   and `ac0PKFregeSystem d` (`Rat`).
3. **Algebraic Natural Proofs Barrier & Rank Lower Bounds (`AlgebraicNaturalProofsBarrier`):**
   exponential lower bounds for set-multilinear and homogeneous `Depth3SPS` circuits alongside
   their explicit algebraic naturalization (`setMultilinearRank_algNaturalProof`), the
   `vp_algebraic_natural_proofs_barrier`, Win–Win PIT dichotomy, `ZMod p` Schwartz–Zippel density
   bridge, and sparse evasion (`singleton_diagProd_useful_yet_evades_alg_natural_proof`).
4. **VSBR Logarithmic-Depth Reduction (`VSBRMainTheorem`):**
   arbitrary homogeneous `HomogArithDAG F n`, `ArithDAG F n`, and `AlgCircuit F n` compile to
   binary multiplicative depth `≤ 3 * ceilLog2 d + 1` and polynomial size.
5. **Agrawal–Vinay / Koiran / Tavenas Homogeneous Depth-4 Chasm (`AgrawalVinayDepth4Chasm`):**
   homogeneous and general degree-`≤ d` circuits compile to `Depth4SPSP` formulas with fan-in
   bounds `(2 * √d + 6, √d + 1)` and size `2^{O(√d · log(s + d))}`.
6. **GKKS Characteristic-`0` Depth-3 Chasm (`GKKSFischerDepth3Chasm`):**
   Ryser/Fischer polarization, Saxena duality, cyclotomic–radical field descent, and `Depth4SPSP`
   → `Depth3SPS ℚ n` collapse (`gkks_depth3_chasm_over_rat`, `gkks_nonhomog_depth3_chasm_over_rat`).
7. **Unified Conditional `VP ≠ VNP` Trigger Suite:**
   `IPS`, depth-4 `ΣΠΣΠ^{[√d]}`, and depth-3 `ΣΠΣ` (`Depth3SPS` / `depth3WireSize`) triggers. -/
theorem algebraic_chasm_and_vp_vnp_horizon_atlas :
    -- Pillar I: Unconditional monotone algebraic separations (`mVP ⊊ mVNP` & `mVP ⊊ VP`)
    (((∀ F : PNP.MonotoneAlgebraicCore.PolyFamily, InMVP F → InMVNP F) ∧
        (∃ F : PNP.MonotoneAlgebraicCore.PolyFamily, F.IsMonotone ∧ InMVNP F ∧ ¬ InMVP F)) ∧
      ((∀ F : PNP.MonotoneAlgebraicCore.PolyFamily, InMVP F →
          PNP.MonotoneAlgebraicCore.InVP F) ∧
        (∃ F : PNP.MonotoneAlgebraicCore.PolyFamily,
          F.IsMonotone ∧ PNP.MonotoneAlgebraicCore.InVP F ∧ ¬ InMVP F)) ∧
      (∀ n : Nat, (arborescenceGenCirc n).WellFormed ∧
        (arborescenceGenCirc n).size ≤ 8 * (n + 1) ^ 4 ∧
        ∀ x : Fin (n * (n + 1)) → Int,
          evalGen (arborescenceGenCirc n) x = arborescenceFamily.eval n x)) ∧
    -- Pillar II: Valiant `VP ⊆ VNP`, Permanent in `VNP`, and `IPS` dominance
    ((∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
        PNP.IdealProofSystem.InVP R P → PNP.IdealProofSystem.InVNP R P) ∧
      (∀ (R : Type) [CommRing R], PNP.IdealProofSystem.InVNP R (permanentFamily R)) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        PSimulates (ipsCNFSystem R) efSymbolSystem ∧
        PSimulates (ipsCNFSystem R) fregeSymbolSystem ∧
        PSimulates (ipsCNFSystem R) pkFregeSystem) ∧
      (PSimulates (ipsCNFSystem Rat) treeResSystem ∧
        ¬ PSimulates treeResSystem (ipsCNFSystem Rat)) ∧
      (PSimulates (ipsCNFSystem (ZMod 2)) dagResSystem ∧
        ¬ PSimulates dagResSystem (ipsCNFSystem (ZMod 2))) ∧
      (∀ d : Nat, PSimulates (ipsCNFSystem Rat) (ac0PKFregeSystem d) ∧
        ¬ PSimulates (ac0PKFregeSystem d) (ipsCNFSystem Rat))) ∧
    -- Pillar III: Algebraic rank lower bounds, Algebraic Natural Proofs barrier, & sparse evasion
    ((∀ (F : Type) [Field F],
        (∀ (k : Nat) (C : SetMultilinearCirc F k),
          C.toMvPoly = diagProdPoly k F → 2 ^ k ≤ C.size) ∧
        (∀ (k : Nat) (C : Depth3SPS F (2 * (8 * k))),
          C.HasProdDegreeBound (2 * k) → C.toMvPoly = blockInnerProdPoly k F → 2 ^ k ≤ C.size)) ∧
      (∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        SuccinctHittingSet F n d (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D) →
        IsEmpty (AlgNaturalProof F n d (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D))) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat) (C : PolyClass F n)
          (D_class : DistinguisherClass F n d),
        Nonempty (AlgNaturalProof F n d C D_class) ↔ ¬ UniversalHittingSet F n d C D_class) ∧
      (∀ (k d r p : Nat) [Fact p.Prime] (_hk : 1 ≤ k) (_hd : 2 * k ≤ d)
          (_hr : r < 2 ^ k) (_hp : 3 ≤ p)
          {D : MvPolynomial (MonomialBound (2 * k) d) (ZMod p)},
        D ≠ 0 → D.totalDegree ≤ p - 2 →
        (∀ P ∈ SetMultilinearSizeClass (ZMod p) k r, P ≠ diagProdPoly k (ZMod p)) ∧
        ¬ (∀ c : MonomialBound (2 * k) d → ZMod p,
            MvPolynomial.eval c D ≠ 0 → polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p)))) ∧
    -- Pillar IV: VSBR (1983) logarithmic-depth reduction (homogeneous & general `ArithDAG`/`AlgCircuit`)
    ((∀ {F : Type} [CommSemiring F] {n : Nat} (C : HomogArithDAG F n),
        C.WellFormed = true →
        let D := balancedHomogToArithDAG (vsbrCompile C)
        D.WellFormed ∧
        D.size ≤ (C.size + C.size ^ 2) * (9 * (C.size ^ 4 + C.size ^ 2 + C.size + 1) + 9) ∧
        arithDAGMultDepth D ≤ 3 * ceilLog2 C.degree + 1 ∧
        D.toMvPoly = C.toMvPoly) ∧
      (∀ {F : Type} [CommRing F] {n : Nat} (C : ArithDAG F n),
        C.WellFormed → ∀ d : Nat, C.toMvPoly.IsHomogeneous d →
        let H := strassenHomogenizeAt C d d
        let D := balancedHomogToArithDAG (vsbrCompile H)
        D.WellFormed ∧
        H.size ≤ C.size * (d + 1) ^ 2 + 1 ∧
        arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
        D.toMvPoly = C.toMvPoly) ∧
      (∀ {F : Type} [CommRing F] {n : Nat} (C : PNP.IdealProofSystem.AlgCircuit F n),
        C.WellFormed = true → ∀ d : Nat, C.toMvPoly.IsHomogeneous d →
        let H := strassenHomogenizeAt (algCircuitToArithDAG C) d d
        let D := balancedHomogToArithDAG (vsbrCompile H)
        D.WellFormed ∧
        H.size ≤ C.numGates * (d + 1) ^ 2 + 1 ∧
        arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
        D.toMvPoly = C.toMvPoly)) ∧
    -- Pillar V: Agrawal–Vinay / Koiran / Tavenas homogeneous depth-4 `ΣΠΣΠ^{[√d]}` chasm
    ((∀ {F : Type} [CommRing F] {n : Nat} (C : ArithDAG F n),
        C.WellFormed → ∀ (d t : Nat), C.toMvPoly.IsHomogeneous d → 1 ≤ t →
        let D4 := balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d d)) t
        D4.IsHomogeneous d ∧
        D4.HasFaninBounds (2 * d / t + 2) t ∧
        D4.size ≤ (C.size + d + 2) ^ (48 * (d / t) + 24 * t + 60) ∧
        D4.toMvPoly = C.toMvPoly) ∧
      (∀ {F : Type} [CommRing F] {n : Nat} (C : ArithDAG F n),
        C.WellFormed → ∀ d : Nat, C.toMvPoly.IsHomogeneous d →
        let D4 := balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt C d d))
          (max 1 (Nat.sqrt d))
        D4.IsHomogeneous d ∧
        D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
        D4.size ≤ 2 ^ (180 * (Nat.sqrt d + 1) * ceilLog2 (C.size + d + 2)) ∧
        D4.toMvPoly = C.toMvPoly) ∧
      (∀ {F : Type} [CommRing F] {n : Nat} (C : ArithDAG F n),
        C.WellFormed → ∀ (d t : Nat), C.toMvPoly.totalDegree ≤ d → 1 ≤ t →
        let D4 := nonhomogArithDAGToDepth4 C d t
        D4.HasFaninBounds (2 * d / t + 2) t ∧
        D4.size ≤ (d + 1) * (C.size + d + 2) ^ (48 * (d / t) + 24 * t + 60) + 1 ∧
        D4.toMvPoly = C.toMvPoly)) ∧
    -- Pillar VI: GKKS characteristic-`0` (`ℚ`) Fischer/Saxena collapse & depth-3 `ΣΠΣ` chasm
    ((∀ {k : Nat} {R : Type} [CommRing R] [Algebra ℚ R] (p : Fin k → R),
        ((k.factorial : ℚ) • ∏ i : Fin k, p i) =
          ∑ S : Finset (Fin k), ((-1 : ℚ) ^ (k - S.card)) • (∑ i ∈ S, p i) ^ k) ∧
      (∀ {k : Nat} {R : Type} [CommRing R] [Algebra ℚ R] (p : Fin k → R),
        (((2 ^ k * k.factorial : Nat) : ℚ) • ∏ i : Fin k, p i) =
          ∑ ε : Fin k → Bool,
            (∏ i : Fin k, if ε i then (1 : ℚ) else -1) •
              (∑ i : Fin k, (if ε i then (1 : ℚ) else -1) • p i) ^ k) ∧
      (∀ (a b : Nat) (hb : 1 ≤ b),
        Module.finrank ℚ (GKKSField a b hb) ≤ 2 * b * a.factorial * b ^ a) ∧
      (∀ {n a b : Nat} (D4 : Depth4SPSP ℚ n),
        D4.HasFaninBounds a b →
        ∃ C3 : Depth3SPS ℚ n,
          C3.toMvPoly = D4.toMvPoly ∧
          C3.HasProdDegreeBound ((D4.size + max 1 a) * 2 ^ max 1 b * (max 1 a * max 1 b))) ∧
      (∀ {n : Nat} (C : ArithDAG ℚ n),
        C.WellFormed → ∀ d : Nat, C.toMvPoly.totalDegree ≤ d →
        ∃ C3 : Depth3SPS ℚ n,
          C3.toMvPoly = C.toMvPoly ∧
          C3.HasProdDegreeBound ((C.size + d + 2) ^ (190 * (Nat.sqrt d + 1))) ∧
          C3.size ≤ (C.size + d + 2) ^ (600 * (Nat.sqrt d + 1)))) ∧
    -- Pillar VII: Conditional `VP ≠ VNP` triggers across `IPS`, depth-4 `ΣΠΣΠ`, & depth-3 `ΣΠΣ`
    ((∀ F : ExplicitUnsatCNFFamily,
        RequiresSuperpolyIPS ℚ F → VNPNotInAlgPolySize ℚ ∧ VPNeVNP ℚ) ∧
      (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
        PNP.IdealProofSystem.InVNP ℚ P →
        ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)) →
        (∀ c : Nat, ∃ N : Nat, ∀ D4 : Depth4SPSP ℚ (P.numVars N),
          D4.IsHomogeneous (d N) →
          D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
          D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size) →
        ¬ PNP.IdealProofSystem.InVP ℚ P ∧ VPNeVNP ℚ) ∧
      (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
        PNP.IdealProofSystem.InVNP ℚ P →
        ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
        (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
          C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < C3.size) →
        ¬ PNP.IdealProofSystem.InVP ℚ P ∧ VPNeVNP ℚ) ∧
      (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
        PNP.IdealProofSystem.InVNP ℚ P →
        ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
        (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
          C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < depth3WireSize C3) →
        ¬ PNP.IdealProofSystem.InVP ℚ P ∧ VPNeVNP ℚ)) := by
  have hmono := monotone_vs_general_boolean_and_algebraic_synthesis
  have hips := ips_hierarchy_synthesis
  have hbar := five_barriers_p_vs_np_and_vp_synthesis
  have htrig := vp_ne_vnp_conditional_chasm_suite
  refine ⟨⟨⟨hmono.2.2.1.1, hmono.2.2.1.2.1⟩,
      ⟨hmono.2.2.2.1, hmono.2.2.2.2.1⟩, hmono.2.2.2.2.2.1⟩,
    ⟨fun _ _ _ h => inVP_subset_inVNP h, hips.2.2.2.2.2.1, hips.1,
      hips.2.2.1, hips.2.2.2.1, hips.2.2.2.2.1⟩,
    ⟨hbar.2.2.1, hbar.2.2.2.2.1, hbar.2.2.2.2.2.1, ?_⟩,
    ⟨fun C hWF => let h := vsbr_log_depth_reduction C hWF; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
      fun C hWF d hhom =>
        let h := vsbr_general_circuit_log_depth_reduction C hWF d hhom
        ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
      fun C hWF d hhom =>
        let h := vsbr_alg_circuit_log_depth_reduction C hWF d hhom
        ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩⟩,
    ⟨fun C hWF d t hhom ht => tavenas_depth4_chasm C hWF d hhom t ht,
      fun C hWF d hhom =>
        let h := agrawal_vinay_tavenas_sqrt_chasm C hWF d hhom
        ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩,
      fun C hWF d t hdeg ht => tavenas_nonhomog_depth4_chasm C hWF d hdeg t ht⟩,
    ⟨fun p => ryser_prod_identity p,
      fun p => fischer_prod_identity p,
      gkksField_finrank_le,
      fun D4 hfan =>
        let ⟨C3, hp, hd, _⟩ := gkks_depth4_to_depth3_collapse D4 hfan
        ⟨C3, hp, hd⟩,
      fun C hWF d hdeg => gkks_nonhomog_depth3_chasm_over_rat C hWF d hdeg⟩,
    ⟨htrig.1, htrig.2.2.1, htrig.2.2.2.1, htrig.2.2.2.2⟩⟩
  intro k d r p _ hk hd hr hp D hD hdeg
  exact singleton_diagProd_useful_yet_evades_alg_natural_proof hk hd hr hp hD hdeg

end PNP.AlgebraicChasmAndVPBarrierAtlas
