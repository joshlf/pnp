/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ReciprocalLaurentElimCore
import PNP.MonotoneArithReciprocalTheorem
import PNP.TropicalReciprocalElimTheorem
import PNP.FiniteSearch
import PNP.NearMaxCircuitAndLinearBounds
import PNP.ACDM18UniformBMWordArithCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Arithmetic & Tropical Reciprocal Circuit Atlas (`TR20-178`)

Zero-black-box synthesis of Stasys Jukna, Hannes Seiwert, and Igor Sergeev,
*Reciprocal Inputs in Arithmetic and Tropical Circuits* (*ECCC* `TR20-178`,
`https://eccc.weizmann.ac.il/report/2020/178/` , DOI `10.20948/mvk-2022-61`), built with zero
direct `Mathlib` imports (`PNP.*` only) and uniting:

1. **Section 1 — Executable Kernel Sanity Witnesses:**
   Concrete `decide` checks for `LaurentMonom` cancellation, Property `(*)` failure under integer
   subtraction, `Fig. 2` circuit sizes (`6` vs `7`), and Proposition `2` dual Boolean compilation.
2. **Section 2 — Peano-Free Reciprocal Elimination Atlas (`ReciprocalCircuitAtlasPackage`):**
   Packages Lemmas `1–3`, Property `(*)`, monotone arithmetic Theorem `1` + Corollary `1` (`co-P`) +
   Proposition `1` (`⊕` & `x_i = 0` boundary), exponential `(+, ·, x_i⁻¹)` permanent and
   arborescence lower bounds (`InRecipMVP ⊊ InVP`), tropical `(min, +, -x_i)` Theorem `2` +
   homogeneous `(max, +, -x_i)` Lemma `4` & Theorem `3`, Boolean-cube duals (`Cors 2–3`), tropical
   Proposition `1` & Fig. `2` counterexample, Proposition `2` Clique `2^Ω(n^{1/8})` `(min, +, max)`
   lower bound, `(min, +, -x_i)` Permanent lower bound, and cubic tropical BMM separations.
3. **Section 3 — `monoCircuitToB2`, Clocked `Type 0` Checker, & Peano-Free Four-Barrier Fence:**
   Constructs `monoCircuitToB2` converting arbitrary `MonotoneCircuit n` (including Proposition `2`
   duals) into well-formed full-basis `B2Circuit`s of size `≤ C.size`, establishes clocked
   `Type 0` `CorePolyTimeFn` / `BMPolyTimeFn` / `BMDecidableInP` membership for non-negative Laurent
   exponent sign-word verification (`tr20NonNegExpWordCheckW`), and proves unconditional Peano-free
   four-barrier separation (`unconditional_constructive_separations_choice_free`, Algebrization,
   Pich `V⁰ ⊊ VTC⁰`, and Heyting `CorePolyTimeFn ↔ BMPolyTimeFn`).
4. **Section 4 — Isolated `Peano`-Consistent Capstone (`reciprocal_circuit_atlas_capstone`):**
   Composes `ReciprocalCircuitAtlasPackage` and `Type 0` witnesses with the sole
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` four-barrier capstone.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ReciprocalCircuitAtlas

open PNP.ReciprocalLaurentElimCore
open PNP.MonotoneArithReciprocalTheorem
open PNP.TropicalReciprocalElimTheorem
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
  (MonoWire MonoGate MonotoneCircuit evalMonoGates evalMonoGates_length)
open PNP.MonotoneAlgebraicCore (PolyFamily InMVP InMVNP InVP)
open PNP.JerrumSnirMonotoneSeparations (permFamily arborescenceFamily)
open PNP.TropicalSemiring (TropCirc FinTropCirc)
open PNP.HeytingRefutationLattice (Word)
open PNP.NearMaxCircuitAndLinearBounds
  (B2Op B2Out B2Gate B2Circuit evalB2Gates padInput ComputesB2Slice
   padInput_length lookup_padInput evalB2Gates_length lookup_eq_getElem lookup_append_left_lt
   lookup_append_singleton_eq)

/-! ## Section 1: Concrete Computable Kernel Sanity Witnesses -/

/-- Concrete `decide` witness verifying `LaurentMonom` unit/negation cancellation (`X_0 · X_0⁻¹ = 1`,
non-Laurentness of `X_0⁻¹`, and nonnegativity of `X_0 · X_1 · X_0⁻¹ = X_1`). -/
theorem tr20_laurent_monom_cancel_witness :
    let u0 : LaurentMonom 3 := LaurentMonom.unitMonom 0
    let u1 : LaurentMonom 3 := LaurentMonom.unitMonom 1
    (u0 + (-u0) = 0) ∧ (¬ LaurentMonom.IsNonNegMonom (-u0)) ∧
      LaurentMonom.IsNonNegMonom (u0 + u1 + (-u0)) := by
  refine ⟨by decide, fun h => ?_, fun i => by fin_cases i <;> decide⟩
  have h0 := h 0
  revert h0; decide

/-- Concrete `decide` witness checking `Fig. 2` circuit sizes (`6` vs `7`), syntactic gate counts,
and concrete dual monotone Boolean evaluation matching `tropToMonoBool` at `n = 2`. -/
theorem tr20_circuits_and_prop2_sanity_witness :
    fig2RecipCirc.size = 6 ∧ fig2PlusCirc.size = 7 ∧
    fig2RecipCirc.output.valid 6 = true ∧ fig2PlusCirc.output.valid 7 = true ∧
    (let mCirc : MonotoneCircuit 2 :=
      ⟨[.or (.var 0) (.const false), .or (.var 1) (.const true), .and (.gate 0) (.gate 1)], .gate 2⟩
     (dualMonoCirc mCirc).size = 3 ∧
     (dualMonoCirc mCirc).eval (fun i => decide (i.val = 1)) = false ∧
     (dualMonoCirc mCirc).eval (fun _ => true) = true) := by
  decide

/-- Combined Section 1 sanity bundle coupling kernel `decide` witnesses with Property `(*)`
subtraction cancellation and `Fig. 2` rational non-homogeneous separation (`(0, 0, -3)`). -/
theorem tr20_sanity_witnesses_bundle :
    (let u0 : LaurentMonom 3 := LaurentMonom.unitMonom 0
     u0 + (-u0) = 0 ∧ ¬ LaurentMonom.IsNonNegMonom (-u0)) ∧
    (∃ c₁ c₂ cSum : LaurentMonom 2 → Int,
      let xM : LaurentMonom 2 := LaurentMonom.unitMonom 0
      let yM : LaurentMonom 2 := LaurentMonom.unitMonom 1
      (∀ m, cSum m = c₁ m + c₂ m) ∧ (∀ m, cSum m ≠ 0 → LaurentMonom.monomLe xM m) ∧
      (c₁ yM ≠ 0 ∧ ¬ LaurentMonom.monomLe xM yM) ∧ (c₂ yM ≠ 0 ∧ ¬ LaurentMonom.monomLe xM yM)) ∧
    (fig2RecipCirc.size = 6 ∧ fig2PlusCirc.size = 7 ∧
      evalRecipCirc fig2RecipCirc (tropMaxVec ![0, 0, -3]) (tropMaxNegVec ![0, 0, -3]) = .fin 3 ∧
      evalPlusMulCirc fig2PlusCirc (tropMaxVec ![0, 0, -3]) = .fin 0) :=
  ⟨⟨tr20_laurent_monom_cancel_witness.1, tr20_laurent_monom_cancel_witness.2.1⟩,
    LaurentPoly.property_star_fails_with_subtraction,
    ⟨fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.1, fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.2.1,
     fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.2.2.2.2.2.1,
     fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.2.2.2.2.2.2.1⟩⟩

/-! ## Section 2: Peano-Free Reciprocal Elimination & Circuit Lower-Bound Atlas -/

/-- Unified `Prop`-valued package bundling all zero-black-box `TR20-178` theorems across
generic Laurent elimination, monotone arithmetic circuits, and tropical circuits. -/
structure ReciprocalCircuitAtlasPackage : Prop where
  -- Generic Lemma 1 (`≤ 4 s` reciprocal-pair decomposition) across ordered positivity semirings.
  lemma1_pair : ∀ {S : Type} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S] [Nontrivial S]
      {N : Nat} (Φ : RecipCirc S N), Φ.WellFormed → ∀ (P : S → Prop), P 1 → Φ.ConstsSatisfy P →
      ∃ (Ψ : PlusMulPairCirc S N) (m : LaurentMonom N), Ψ.WellFormed ∧ Ψ.gates.length ≤ 4 * Φ.size ∧
        Ψ.ConstsSatisfy P ∧ LaurentMonom.IsNonNegMonom m ∧
        Ψ.outM.formalPoly (formalPolyPlusMulGates Ψ.gates []) = LaurentPoly.monom S m ∧
        Ψ.outP.formalPoly (formalPolyPlusMulGates Ψ.gates []) = Φ.formalPoly.mul (LaurentPoly.monom S m)
  -- Generic Lemma 2 contraction `[P]` (`≤ 4 * N * s^2 + 3 * s`, `0` at `s = 0`).
  lemma2_contract : ∀ {S : Type} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S] [Nontrivial S]
      {N : Nat} (Φ : PlusMulCirc S N), Φ.WellFormed → ∀ (P : S → Prop), P 0 → P 1 → Φ.ConstsSatisfy P →
      ∃ Ψ : PlusMulCirc S N, Ψ.WellFormed ∧ Ψ.size ≤ 4 * N * Φ.size ^ 2 + 3 * Φ.size ∧
        (Φ.size = 0 → Ψ.size = 0) ∧ Ψ.ConstsSatisfy P ∧
        Ψ.formalPoly = LaurentPoly.contract Φ.formalPoly
  -- Generic Lemma 3 reciprocal elimination for non-Laurent polynomials (`≤ 85 * N * s^2 + 12 * s`).
  lemma3_elim : ∀ {S : Type} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S] [Nontrivial S]
      {N : Nat} (Φ : RecipCirc S N), Φ.WellFormed → Φ.formalPoly.IsNonLaurent →
      ∀ (P : S → Prop), P 0 → P 1 → Φ.ConstsSatisfy P →
      ∃ Ψ : PlusMulCirc S N, Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size ∧
        (1 ≤ N → Ψ.size ≤ 85 * N * Φ.size ^ 2) ∧ (Φ.size = 0 → Ψ.size = 0) ∧
        Ψ.ConstsSatisfy P ∧ Ψ.formalPoly = Φ.formalPoly
  -- Unconditional Property `(*)` for `Nat`, `NNRat`, `TropMinRat`, `TropMaxRat` + `ℤ` counterexample.
  property_star : (∀ {N : Nat} (a : LaurentMonom N) (P₁ P₂ : LaurentPoly NNRat N),
      LaurentPoly.DividesMonom a (P₁.add P₂) ↔
        LaurentPoly.DividesMonom a P₁ ∧ LaurentPoly.DividesMonom a P₂) ∧
    (∀ {N : Nat} (a : LaurentMonom N) (P₁ P₂ : LaurentPoly TropMinRat N),
      LaurentPoly.DividesMonom a (P₁.add P₂) ↔
        LaurentPoly.DividesMonom a P₁ ∧ LaurentPoly.DividesMonom a P₂) ∧
    (∀ {N : Nat} (a : LaurentMonom N) (P₁ P₂ : LaurentPoly TropMaxRat N),
      LaurentPoly.DividesMonom a (P₁.add P₂) ↔
        LaurentPoly.DividesMonom a P₁ ∧ LaurentPoly.DividesMonom a P₂) ∧
    (∃ c₁ c₂ cSum : LaurentMonom 2 → Int,
      let xM : LaurentMonom 2 := LaurentMonom.unitMonom 0
      let yM : LaurentMonom 2 := LaurentMonom.unitMonom 1
      (∀ m, cSum m = c₁ m + c₂ m) ∧ (∀ m, cSum m ≠ 0 → LaurentMonom.monomLe xM m) ∧
      (c₁ yM ≠ 0 ∧ ¬ LaurentMonom.monomLe xM yM) ∧ (c₂ yM ≠ 0 ∧ ¬ LaurentMonom.monomLe xM yM))
  -- Arithmetic Theorem 1 + Corollary 1 (`co-P`) + Prop 1 (`⊕` vs `/`) + `x₀ = 0` boundary witness.
  arith_core : (∀ {N : Nat} (Φ : RecipMonoAlgCirc N), Φ.WellFormed →
      ∀ P : LaurentPoly NNRat N, P.IsNonLaurent →
      (∀ x : Fin N → NNRat, (∀ i, 0 < (x i : ℚ)) →
        ((evalRecipCirc Φ x (nnratInvVec x) : NNRat) : ℚ) = (P.evalNonNeg x : ℚ)) →
      ∃ Ψ : PlusMulCirc NNRat N, Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size ∧
        Ψ.formalPoly = P) ∧
    (∀ {N : Nat} (C : PlusMulCirc NNRat N), C.WellFormed → IsMultilinear C.formalPoly →
      ∃ Ψ : PlusMulCirc NNRat N, Ψ.WellFormed ∧
        Ψ.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3 + 12 * C.size + 12 * N ∧
        Ψ.formalPoly = complementPoly C.formalPoly) ∧
    (∀ {N : Nat} (Φ : HarmRecipCirc N), Φ.WellFormed →
      (harmToDivCirc Φ).WellFormed ∧ (harmToDivCirc Φ).size ≤ 5 * Φ.size + 1 ∧
        ∀ x : Fin N → ℚ, evalDivCirc (harmToDivCirc Φ) x = evalHarmCirc Φ x) ∧
    (∀ {N : Nat} (C : DivMonoAlgCirc N), C.WellFormed → C.PosConsts →
      (divToHarmCirc C).WellFormed ∧ (divToHarmCirc C).size ≤ 2 * C.size ∧
        ∀ x : Fin N → ℚ, (∀ i, 0 < x i) → evalHarmCirc (divToHarmCirc C) x = evalDivCirc C x) ∧
    ((∀ x : ℚ, 0 < x → x * x⁻¹ = 1) ∧ ((0 : ℚ) * (0 : ℚ)⁻¹ ≠ 1))
  -- Unconditional exponential `(+, ·, x_i⁻¹)` permanent and arborescence lower bounds (`InRecipMVP ⊊ InVP`).
  arith_exp_lbs : (∀ {n : Nat}, 2 ≤ n → ∀ Φ : RecipMonoAlgCirc (n * n), Φ.WellFormed →
      (∀ x : Fin (n * n) → NNRat, (∀ i, 0 < (x i : ℚ)) →
        ((evalRecipCirc Φ x (nnratInvVec x) : NNRat) : ℚ) = permFamily.eval n (nnratToRatVec x)) →
      2 ^ ((n + 2) / 3) ≤ 510 * n ^ 3 * Φ.size ^ 2) ∧
    (∀ {n : Nat}, 2 ≤ n → ∀ Φ : RecipMonoAlgCirc (n * (n + 1)), Φ.WellFormed →
      (∀ x : Fin (n * (n + 1)) → NNRat, (∀ i, 0 < (x i : ℚ)) →
        ((evalRecipCirc Φ x (nnratInvVec x) : NNRat) : ℚ) =
          arborescenceFamily.eval n (nnratToRatVec x)) →
      2 ^ (n / 3) ≤ 1020 * n ^ 4 * Φ.size ^ 2) ∧
    (¬ InRecipMVP permFamily ∧ InMVNP permFamily) ∧
    (¬ InRecipMVP arborescenceFamily ∧ InVP arborescenceFamily)
  -- Tropical `(min, +, -x_i)` Theorem 2, homogeneous `(max, +, -x_i)` Lemma 4 & Theorem 3,
  -- and Boolean-cube dual Corollaries `2–3`.
  trop_elim_and_duals : (∀ {N : Nat} (Φ : TropMinRecipCirc N), Φ.WellFormed →
      Φ.ConstsSatisfy TropMinRat.IsNonneg →
      ∀ P : LaurentPoly TropMinRat N, P.IsNonLaurent → (∀ a ∈ P.supp, (P.coeff a).IsNonneg) →
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalRecipCirc Φ (tropMinVec x) (tropMinNegVec x) = P.evalNonNeg (tropMinVec x)) →
      ∃ Ψ : TropMinCirc N, Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size ∧
        (1 ≤ N → Ψ.size ≤ 85 * N * Φ.size ^ 2)) ∧
    (∀ {N : Nat} (Φ : TropMaxRecipCirc N), Φ.WellFormed → Φ.ConstsSatisfy TropMaxRat.IsNonneg →
      ∀ (P : LaurentPoly TropMaxRat N) (m : Nat), P.IsNonLaurent →
      (∀ a ∈ P.supp, (P.coeff a).IsNonneg) → (∀ a ∈ P.supp, a.totalDeg = (m : Int)) →
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalRecipCirc Φ (tropMaxVec x) (tropMaxNegVec x) = P.evalNonNeg (tropMaxVec x)) →
      ∃ Ψ : TropMaxCirc N, Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size) ∧
    (∀ {N : Nat} (C : TropMaxCirc N), C.WellFormed → C.ConstsSatisfy TropMaxRat.IsNonneg →
      ∀ P : LaurentPoly TropMaxRat N, IsBoolCubeUnitPoly P →
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalPlusMulCirc C (tropMaxVec x) = P.evalNonNeg (tropMaxVec x)) →
      ∃ Ψ_star : TropMinCirc N, Ψ_star.WellFormed ∧
        Ψ_star.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3 + 12 * C.size + 12 * N) ∧
    (∀ {N : Nat} (C : TropMinCirc N), C.WellFormed → C.ConstsSatisfy TropMinRat.IsNonneg →
      ∀ P : LaurentPoly TropMinRat N, IsBoolCubeUnitPoly P →
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalPlusMulCirc C (tropMinVec x) = P.evalNonNeg (tropMinVec x)) →
      ∀ m : Nat, (∀ a ∈ P.supp, a.totalDeg = (m : Int)) →
      ∃ Ψ_star : TropMaxCirc N, Ψ_star.WellFormed ∧
        Ψ_star.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3 + 12 * C.size + 12 * N)
  -- Tropical Prop 1 (`(min, +, -) ≈ (min, +, max, -x_i)`), `Fig. 2` separation, Prop 2 Boolean
  -- duality, Clique `2^Ω(n^{1/8})`, Permanent `(min, +, -x_i)`, and cubic BMM contrast.
  trop_props_and_lbs : (∀ {N : Nat} (C : TropSubCirc N), C.WellFormed →
      ∃ Φ : MaxMinRecipCirc N, Φ.WellFormed ∧ Φ.size = 2 * C.size ∧
        ∀ x, evalMaxMinRecipCirc Φ x = evalTropSubCirc C x) ∧
    (∀ {N : Nat} (Φ : MaxMinRecipCirc N), Φ.WellFormed →
      ∃ C : TropSubCirc N, C.WellFormed ∧ C.size ≤ 5 * Φ.size + 1 ∧
        ∀ x, evalTropSubCirc C x = evalMaxMinRecipCirc Φ x) ∧
    (fig2RecipCirc.size = 6 ∧ fig2PlusCirc.size = 7 ∧ ¬ fig2RecipCirc.formalPoly.IsNonLaurent ∧
      fig2PlusCirc.formalPoly.IsNonLaurent ∧
      evalRecipCirc fig2RecipCirc (tropMaxVec ![0, 0, -3]) (tropMaxNegVec ![0, 0, -3]) = .fin 3 ∧
      evalPlusMulCirc fig2PlusCirc (tropMaxVec ![0, 0, -3]) = .fin 0) ∧
    (∀ {N : Nat} (C : MinMaxTropCirc N), C.NonnegConsts →
      (dualMonoCirc (tropToMonoBool C)).size = C.size ∧
      (C.WellFormed → ∀ z : Assignment N, (dualMonoCirc (tropToMonoBool C)).eval z =
        decide (C.eval (fun i => if z i then 0 else 1) = 0))) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ C : MinMaxTropCirc (n * n),
      IsTropMinCliqueCirc n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (∀ {n : Nat}, 2 ≤ n → ∀ Φ : TropMinRecipCirc (n * n), Φ.WellFormed →
      Φ.ConstsSatisfy TropMinRat.IsNonneg →
      (∀ x : Fin (n * n) → ℚ, (∀ e, 0 ≤ x e) →
        evalRecipCirc Φ (tropMinVec x) (tropMinNegVec x) =
          (tropPermPoly n).evalNonNeg (tropMinVec x)) →
      2 ^ ((n + 2) / 3) ≤ 170 * n ^ 3 * Φ.size ^ 2) ∧
    ((∀ (n : Nat) (T : TropCirc n n n), T.ComputesTropMatMul → n ^ 3 ≤ T.plusCount) ∧
     (∀ (r p q : Nat) (hp : 1 ≤ p) (C : FinTropCirc r p q),
        C.ComputesFinTropMatMul hp → r * p * q ≤ C.plusCount))

/-- **Peano-Free Master Theorem (`reciprocal_arithmetic_and_tropical_atlas`):**
Instantiates `ReciprocalCircuitAtlasPackage` directly from Modules `1–3` using only standard Lean
axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem reciprocal_arithmetic_and_tropical_atlas : ReciprocalCircuitAtlasPackage where
  lemma1_pair Φ hWF P hP1 hPΦ := lemma1_recip_to_pair Φ hWF P hP1 hPΦ
  lemma2_contract Φ hWF P hP0 hP1 hPΦ := lemma2_contract_circuit Φ hWF P hP0 hP1 hPΦ
  lemma3_elim Φ hWF hNL P hP0 hP1 hPΦ := lemma3_nonLaurent_elim Φ hWF hNL P hP0 hP1 hPΦ
  property_star :=
    ⟨LaurentPoly.property_star_unconditional_semirings.2.1,
     LaurentPoly.property_star_unconditional_semirings.2.2.1,
     LaurentPoly.property_star_unconditional_semirings.2.2.2,
     LaurentPoly.property_star_fails_with_subtraction⟩
  arith_core :=
    ⟨recip_arith_synthesis.1, recip_arith_synthesis.2.1,
     fun Φ hWF =>
       let ⟨h1, h2, _, h4⟩ := prop1_harmRecip_to_divCirc Φ hWF
       ⟨h1, h2, h4⟩,
     recip_arith_synthesis.2.2.1,
     ⟨boundary_x0_recip_failure_witness.1, boundary_x0_recip_failure_witness.2.1⟩⟩
  arith_exp_lbs :=
    ⟨fun hn Φ hWF he => perm_recip_mono_exp_lower_bound hn Φ hWF he,
     fun hn Φ hWF he => arborescence_recip_mono_exp_lower_bound hn Φ hWF he,
     recip_arith_synthesis.2.2.2.1, recip_arith_synthesis.2.2.2.2⟩
  trop_elim_and_duals :=
    ⟨trop_reciprocal_synthesis.1, trop_reciprocal_synthesis.2.1,
     fun C hW hC P h01 he =>
       let ⟨Ψ, h1, h2, _, _, _⟩ := (trop_corollary2_dual_max_to_min C hW hC P h01 he).2
       ⟨Ψ, h1, h2⟩,
     fun C hW hC P h01 he m hm =>
       let ⟨Ψ, h1, h2, _, _, _⟩ := (trop_corollary3_dual_min_to_max C hW hC P h01 he).2 m hm
       ⟨Ψ, h1, h2⟩⟩
  trop_props_and_lbs :=
    ⟨trop_reciprocal_synthesis.2.2.1, trop_reciprocal_synthesis.2.2.2.1,
     ⟨fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.1, fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.2.1,
      fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.2.2.1,
      fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.2.2.2.1,
      fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.2.2.2.2.2.1,
      fig2_maxRecip_vs_maxPlus_witness.2.2.2.2.2.2.2.2.2.2.1⟩,
     fun C hC =>
       let ⟨h1, _, _, h4⟩ := tropMinMax_to_monotoneBool_dual C hC
       ⟨h1, h4⟩,
     trop_reciprocal_synthesis.2.2.2.2.1,
     trop_reciprocal_synthesis.2.2.2.2.2,
     ⟨fun n T hT => (trop_bmm_cubic_and_contrast.1 n T hT).1,
      fun r p q hp C hC => (trop_bmm_cubic_and_contrast.2.1 r p q hp C hC).1⟩⟩

/-! ## Section 3: `monoCircuitToB2`, Clocked `Type 0` Checker, & Four-Barrier Fence -/

/-- Wire-index mapping from `MonoWire (n + 1)` into a `B2Circuit` with `varCount = n + 1`
(constants route to dummy wire `0 < n + 1`). -/
def monoWireToB2Idx (n : Nat) : MonoWire (n + 1) → Nat
  | .const _ => 0
  | .var v => v.val
  | .gate idx => (n + 1) + idx

/-- Combine a base `B2Op` with optional `.const` inputs from two `MonoWire (n + 1)` wires without
introducing extra gates. -/
def monoOpToB2 (baseOp : B2Op) {n : Nat} : MonoWire (n + 1) → MonoWire (n + 1) → B2Op
  | .const bl, .const br => B2Op.constOp (baseOp.eval bl br)
  | .const bl, _ => baseOp.fixLeft bl
  | _, .const br => baseOp.fixRight br
  | _, _ => baseOp

/-- Translate a single `MonoGate (n + 1)` into a single `B2Gate`. -/
def monoGateToB2 (n : Nat) : MonoGate (n + 1) → B2Gate
  | .and l r => ⟨monoOpToB2 B2Op.andOp l r, monoWireToB2Idx n l, monoWireToB2Idx n r⟩
  | .or l r => ⟨monoOpToB2 B2Op.orOp l r, monoWireToB2Idx n l, monoWireToB2Idx n r⟩

/-- Compile any `MonotoneCircuit n` into a full-basis `B2Circuit` with `varCount = n` and
`B.size ≤ C.size` (exact equality `B.size = C.size` when `1 ≤ n`). -/
def monoCircuitToB2 : {n : Nat} → MonotoneCircuit n → B2Circuit
  | 0, C => ⟨0, [], .const (C.eval fun i => Fin.elim0 i)⟩
  | n + 1, C =>
      { varCount := n + 1
        gates := C.gates.map (monoGateToB2 n)
        out :=
          match C.output with
          | .const b => .const b
          | .var v => .wire v.val false
          | .gate idx => .wire ((n + 1) + idx) false }

/-- Evaluating `monoOpToB2` on `padInput (n + 1) z ++ gvals` matches `baseOp.eval` on
`MonoWire.eval`. -/
theorem monoOpToB2_eval {n : Nat} (baseOp : B2Op) (z : Word) (gvals : List Bool)
    (l r : MonoWire (n + 1)) (hl : l.valid gvals.length = true)
    (hr : r.valid gvals.length = true) :
    let bvals := padInput (n + 1) z ++ gvals
    let z' : Fin (n + 1) → Bool := fun i => OracleCircuit.lookup z i.val
    (monoOpToB2 baseOp l r).eval (OracleCircuit.lookup bvals (monoWireToB2Idx n l))
      (OracleCircuit.lookup bvals (monoWireToB2Idx n r)) =
      baseOp.eval (l.eval z' gvals) (r.eval z' gvals) := by
  have hw_var : ∀ v : Fin (n + 1),
      OracleCircuit.lookup (padInput (n + 1) z ++ gvals) (monoWireToB2Idx n (.var v)) =
        OracleCircuit.lookup z v.val := fun v => by
    dsimp only [monoWireToB2Idx]
    rw [lookup_append_left_lt (by rw [padInput_length]; exact v.isLt), lookup_padInput z v.isLt]
  have hw_gate : ∀ idx : Nat, idx < gvals.length →
      OracleCircuit.lookup (padInput (n + 1) z ++ gvals) (monoWireToB2Idx n (.gate idx)) =
        gvals.getD idx false := fun idx _ => by
    dsimp only [monoWireToB2Idx, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [padInput_length]; omega), padInput_length,
      Nat.add_sub_cancel_left]; rfl
  cases l with
  | const bl =>
      cases r with
      | const br => simp only [monoOpToB2, B2Op.eval_constOp, MonoWire.eval]
      | var v => simp only [monoOpToB2, B2Op.eval_fixLeft, hw_var v, MonoWire.eval]
      | gate idx =>
          have hidx : idx < gvals.length := of_decide_eq_true hr
          simp only [monoOpToB2, B2Op.eval_fixLeft, hw_gate idx hidx, MonoWire.eval]
  | var v =>
      cases r with
      | const br => simp only [monoOpToB2, B2Op.eval_fixRight, hw_var v, MonoWire.eval]
      | var v2 => simp only [monoOpToB2, hw_var v, hw_var v2, MonoWire.eval]
      | gate idx =>
          have hidx : idx < gvals.length := of_decide_eq_true hr
          simp only [monoOpToB2, hw_var v, hw_gate idx hidx, MonoWire.eval]
  | gate idx =>
      have hl' : idx < gvals.length := of_decide_eq_true hl
      cases r with
      | const br => simp only [monoOpToB2, B2Op.eval_fixRight, hw_gate idx hl', MonoWire.eval]
      | var v2 => simp only [monoOpToB2, hw_gate idx hl', hw_var v2, MonoWire.eval]
      | gate idx2 =>
          have hr' : idx2 < gvals.length := of_decide_eq_true hr
          simp only [monoOpToB2, hw_gate idx hl', hw_gate idx2 hr', MonoWire.eval]

/-- Soundness of `monoCircuitToB2`: preserves well-formedness, `size ≤ C.size`, and computes `C.eval`
on all bitstrings `z` of length `n`. -/
theorem monoCircuitToB2_spec : ∀ {n : Nat} (C : MonotoneCircuit n), C.WellFormed →
    (monoCircuitToB2 C).WellFormed ∧ (monoCircuitToB2 C).size ≤ C.size ∧
    ComputesB2Slice (monoCircuitToB2 C)
      (fun z => C.eval fun i => OracleCircuit.lookup z i.val) n
  | 0, C, _ => by
      refine ⟨⟨rfl, fun i => Fin.elim0 i⟩, Nat.zero_le _, ⟨rfl, fun i => Fin.elim0 i⟩, rfl, ?_⟩
      intro z _
      have hz : (fun i : Fin 0 => Fin.elim0 i) = (fun i : Fin 0 => OracleCircuit.lookup z i.val) :=
        funext fun i => Fin.elim0 i
      change C.eval (fun i : Fin 0 => Fin.elim0 i) =
        C.eval (fun i : Fin 0 => OracleCircuit.lookup z i.val)
      rw [hz]
  | n + 1, C, hWF => by
      have hidx_lt : ∀ {b : Nat} (w : MonoWire (n + 1)), w.valid b = true →
          monoWireToB2Idx n w < (n + 1) + b := by
        intro b w hw; cases w with
        | const _ => dsimp only [monoWireToB2Idx]; omega
        | var v => exact Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)
        | gate idx =>
            have hlt : idx < b := of_decide_eq_true hw
            dsimp only [monoWireToB2Idx]; omega
      have hWF' : (monoCircuitToB2 C).WellFormed := by
        refine B2Circuit.wellFormed_of_forall ?_ fun i hi => ?_
        · simp only [monoCircuitToB2, List.length_map]
          have hout := hWF.1
          cases ho : C.output with
          | const _ => rfl
          | var v => simp only [B2Out.valid, decide_eq_true_eq]; exact Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)
          | gate idx =>
              rw [ho, MonoWire.valid, decide_eq_true_eq] at hout
              simp only [B2Out.valid, decide_eq_true_eq]; omega
        · simp only [monoCircuitToB2, List.length_map] at hi ⊢
          rw [List.getElem_map]
          have hgi := hWF.2 i hi
          cases hg : C.gates[i] with
          | and l r | or l r =>
              rw [hg, MonoGate.valid, Bool.and_eq_true] at hgi
              exact ⟨hidx_lt l hgi.1, hidx_lt r hgi.2⟩
      have hev : ∀ z : Word, (monoCircuitToB2 C).eval z =
          C.eval (fun i => OracleCircuit.lookup z i.val) := fun z => by
        let z' : Fin (n + 1) → Bool := fun i => OracleCircuit.lookup z i.val
        have hgs : ∀ (gs : List (MonoGate (n + 1))) (acc : List Bool),
            (∀ (k : Nat) (hk : k < gs.length), gs[k].valid (acc.length + k) = true) →
            evalB2Gates (gs.map (monoGateToB2 n)) (padInput (n + 1) z ++ acc) =
              padInput (n + 1) z ++ evalMonoGates z' gs acc := by
          intro gs; induction gs with
          | nil => intro acc _; rfl
          | cons g gs ih =>
              intro acc hgv
              have hg0 : g.valid acc.length = true := by
                have h0 := hgv 0 (Nat.zero_lt_succ _)
                simp only [List.getElem_cons_zero, Nat.add_zero] at h0; exact h0
              have hv_eq : (monoGateToB2 n g).op.eval
                  (OracleCircuit.lookup (padInput (n + 1) z ++ acc) (monoGateToB2 n g).lhs)
                  (OracleCircuit.lookup (padInput (n + 1) z ++ acc) (monoGateToB2 n g).rhs) =
                  g.eval z' acc := by
                cases g with
                | and l r =>
                    simp only [MonoGate.valid, Bool.and_eq_true] at hg0
                    have ha : ∀ a b, B2Op.andOp.eval a b = (a && b) := fun a b => by
                      cases a <;> cases b <;> rfl
                    simpa [monoGateToB2, ha, MonoGate.eval] using
                      monoOpToB2_eval B2Op.andOp z acc l r hg0.1 hg0.2
                | or l r =>
                    simp only [MonoGate.valid, Bool.and_eq_true] at hg0
                    have ho : ∀ a b, B2Op.orOp.eval a b = (a || b) := fun a b => by
                      cases a <;> cases b <;> rfl
                    simpa [monoGateToB2, ho, MonoGate.eval] using
                      monoOpToB2_eval B2Op.orOp z acc l r hg0.1 hg0.2
              simp only [List.map_cons, evalB2Gates, evalMonoGates, List.foldl_cons] at ih ⊢
              rw [hv_eq, List.append_assoc]
              refine ih (acc ++ [g.eval z' acc]) fun k hk => ?_
              have hk' := hgv (k + 1) (Nat.succ_lt_succ hk)
              simp only [List.getElem_cons_succ, List.length_append, List.length_cons,
                List.length_nil] at hk' ⊢
              rwa [Nat.add_assoc, Nat.add_comm 1 k]
        have hlen_m : (evalMonoGates z' C.gates []).length = C.gates.length := by
          rw [evalMonoGates_length, List.length_nil, Nat.zero_add]
        have hfull := hgs C.gates [] fun k hk => by simpa using hWF.2 k hk
        change B2Out.eval (evalB2Gates (C.gates.map (monoGateToB2 n)) (padInput (n + 1) z))
          (monoCircuitToB2 C).out = C.output.eval z' (evalMonoGates z' C.gates [])
        rw [show padInput (n + 1) z = padInput (n + 1) z ++ [] from (List.append_nil _).symm, hfull]
        have hout := hWF.1
        cases ho : C.output with
        | const _ => simp [monoCircuitToB2, ho, B2Out.eval, MonoWire.eval]
        | var v =>
            simp only [monoCircuitToB2, ho, B2Out.eval, MonoWire.eval, Bool.bne_false]
            rw [lookup_append_left_lt (by rw [padInput_length]; exact v.isLt),
              lookup_padInput z v.isLt]
        | gate idx =>
            simp only [monoCircuitToB2, ho, B2Out.eval, MonoWire.eval, Bool.bne_false,
              OracleCircuit.lookup, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [padInput_length]; omega), padInput_length,
              Nat.add_sub_cancel_left]
      exact ⟨hWF', by simp [monoCircuitToB2, B2Circuit.size, MonotoneCircuit.size],
        ⟨hWF', rfl, fun z _ => hev z⟩⟩

section Type0AndBarriers

open PNP.HeytingRefutationLattice (Word fstWord sndWord)
open PNP.HeytingFPBinaryBridge
open PNP.ACDM18UniformBMWordArithCore (bmDecidableInP_of_corePolyTimeFn)

/-- Clocked `Type 0` sign-bit checker deciding whether every coordinate of an encoded Laurent
exponent vector is non-negative (`b = false` for all bits `b ∈ w`, i.e., `IsNonNegMonom`
certificate verification). -/
def tr20NonNegExpWordCheckW (w : Word) : Bool :=
  w.foldl (fun acc b => acc && !b) true

/-- Exact `CorePolyTimeFn`, `BMPolyTimeFn`, and `BMDecidableInP` membership witness for
`tr20NonNegExpWordCheckW`. -/
theorem tr20NonNegExpWordCheckW_inBM :
    CorePolyTimeFn (fun w => [tr20NonNegExpWordCheckW w]) ∧
    BMPolyTimeFn (fun w => [tr20NonNegExpWordCheckW w]) ∧
    BMDecidableInP tr20NonNegExpWordCheckW := by
  let stepFn : Bool → Word → Word → Word := fun bit acc _ => if bit then [false] else acc
  have hbit : CorePolyTimeFn (fun p : Word => [((fstWord p).headD false)]) :=
    (core_eq (core_comp core_headBit core_fst) (core_const [true])).of_eq fun p => by
      cases fstWord p with | nil => rfl | cons b _ => cases b <;> rfl
  have hacc := core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hbit (core_const [false]) hacc).of_eq fun _ => rfl
  have hcore : CorePolyTimeFn (fun w => [tr20NonNegExpWordCheckW w]) := by
    refine (core_loopBits_bounded core_id (core_const [true]) hstep
      (fun _ acc => acc = [true] ∨ acc = [false]) 1 0 (fun _ => Or.inl rfl)
      (fun _ bit acc h => ⟨by rcases h with rfl | rfl <;> simp,
        by rcases h with rfl | rfl <;> cases bit <;> simp [stepFn]⟩)).of_eq fun w => ?_
    dsimp only [tr20NonNegExpWordCheckW]
    have hgen : ∀ b : Bool, w.foldl (fun a c => stepFn c a w) [b] =
        [w.foldl (fun acc bit => acc && !bit) b] := by
      intro b; induction w generalizing b with
      | nil => rfl
      | cons c cs ih =>
          cases b <;> cases c <;> (simp only [List.foldl_cons, stepFn]; exact ih _)
    exact hgen true
  exact ⟨hcore, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore, bmDecidableInP_of_corePolyTimeFn hcore⟩

/-- **Peano-Free Proposition 2 + `B_2` Bridge + `Type 0` + Four-Barrier Separation:**
Unites `monoCircuitToB2` (`MinMaxTropCirc` -> `MonotoneCircuit` -> `B2Circuit`), clocked `Type 0`
`tr20NonNegExpWordCheckW`, constructive diagonalization (`¬ InPPoly diagonalHardLang`),
non-extensional natural-proofs table separation, algebrization (`InNPA ∧ ¬ InPA`), Pich `V⁰ ⊊ VTC⁰`
witnessing separation, and Heyting `CorePolyTimeFn ↔ BMPolyTimeFn`. -/
theorem tr20_b2_type0_and_four_barriers_peano_free :
    (∀ {N : Nat} (C : MinMaxTropCirc N), C.WellFormed → C.NonnegConsts →
      let B := monoCircuitToB2 (dualMonoCirc (tropToMonoBool C))
      B.WellFormed ∧ B.size ≤ C.size ∧
      ComputesB2Slice B (fun z => decide (C.eval (fun i => if OracleCircuit.lookup z i.val then 0 else 1) = 0)) N) ∧
    BMDecidableInP tr20NonNegExpWordCheckW ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    (∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) := by
  have h1 := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hhey := PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis
  refine ⟨fun {N} C hWF hC => ?_, tr20NonNegExpWordCheckW_inBM.2.2, h1.2.1, h3.2.1.2.2,
    h3.2.2.2.2.2, ⟨hpich.1.2.2.2.1, hpich.1.2.2.2.2.2⟩, hhey.1⟩
  obtain ⟨hsz, hD_WF, _, hdual⟩ := tropMinMax_to_monotoneBool_dual C hC
  obtain ⟨hB_WF, hB_sz, hB_slice⟩ := monoCircuitToB2_spec _ (hD_WF hWF)
  refine ⟨hB_WF, hB_sz.trans hsz.le, hB_slice.1, hB_slice.2.1, fun z hz => ?_⟩
  rw [hB_slice.2.2 z hz]; dsimp only; exact hdual hWF _

/-! ## Section 4: Isolated `Peano`-Consistent Grand Capstone -/

/-- **Isolated `Peano`-Consistent Grand Capstone (`reciprocal_circuit_atlas_capstone`):**
Unites the Peano-free `ReciprocalCircuitAtlasPackage`, `monoCircuitToB2` tropical-to-`B_2` bridge,
clocked `Type 0` `BMDecidableInP` checker, and the repository-wide
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` four-barrier synthesis. -/
theorem reciprocal_circuit_atlas_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ReciprocalCircuitAtlasPackage ∧
    BMDecidableInP tr20NonNegExpWordCheckW ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (PNP.SATCertificate.compileTableauFormula p x m T)).card) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  obtain ⟨⟨⟨_, _, _, _, _, _, hpeano⟩, _⟩, ⟨hnat, _⟩, ⟨hquart, _, _⟩, ⟨hwill, _⟩⟩ :=
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨reciprocal_arithmetic_and_tropical_atlas, tr20NonNegExpWordCheckW_inBM.2.2,
    hpeano, hnat, fun p x m T => (hquart p x m T).1, hwill⟩

end Type0AndBarriers

end PNP.ReciprocalCircuitAtlas
