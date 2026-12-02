/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShiftedPartialDerivativesCore
import PNP.KayalShiftedPDDetPermLB
import PNP.GKKSDepth4ChasmFrontier
import PNP.PartialDerivativeDepth3BarrierAtlas
import PNP.AlgebraicChasmAndVPBarrierAtlas

/-!
# Shifted Partial Derivatives, Approaching the Depth-4 Chasm, & `Det`/`Perm` Blindness Atlas

This capstone atlas unifies the shifted-partial-derivative depth-4 theory of Neeraj Kayal
(*ECCC* TR12-081, 2012) and Ankit Gupta, Pritish Kamath, Neeraj Kayal, and Ramprasad Saptharishi
(*Approaching the Chasm at Depth Four*, *J. ACM* **61(6)**, Article 33, 2014,
`doi:10.1145/2629541`; conf. *CCC* 2013) with Nisan & Wigderson's depth-3 partial-derivative
barrier atlas (`PNP.PartialDerivativeDepth3BarrierAtlas`) and the Agrawal–Vinay / Koiran /
Tavenas & GKKS algebraic chasm atlas (`PNP.AlgebraicChasmAndVPBarrierAtlas`):

1. **Shifted Partial-Derivative Core & Unconditional Exponential Lower Bounds (`Section 1`):**
   - Collects the characteristic-free shifted-PD upper bounds for products of degree-`≤ t`
     polynomials (`spdDim_prod_degT_le`), depth-4 circuits (`spdDim_depth4_le`,
     `spdDim_degSum_depth4_le`), and sums of powers (`spdDim_sumPow_le`), together with the exact
     `ℓ = 0` recovery of plain partial derivatives (`spdDim_zero_shift`).
   - Pairs them with the characteristic-free lex/weight leading-monomial lower-bound engine and
     unconditional `2^{Ω(n / t)}` / `2^{Ω(√n)}` lower bounds for `x₁⋯xₙ`, `Det_n`, and `Perm_n`
     against both sums of powers (`kayal_prodX_sumPow_exp_lb`, `kayal_det_perm_sumPow_exp_lb`)
     and general / homogeneous `ΣΠΣΠ^{[t]}` circuits (`gkks_det_perm_depth4_exp_lb`,
     `gkks_det_perm_homog_depth4_exp_lb`, `gkks_det_perm_depth4SPSP_sqrt_lb`,
     `gkks_det_perm_homog_depth4SPSP_sqrt_lb`).
2. **Depth-3 Plain-PD → Depth-4 Shifted-PD Progression & Chasm Frontier (`Section 2`):**
   - Contrasts Nisan–Wigderson's plain partial-derivative method (`ℓ = 0`, `2^{Ω(n)}` homogeneous
     `ΣΠΣ` bounds, `pdDimEq(Det) = pdDimEq(Perm) = C(n, k)²`) with Kayal–GKKS shifted partial
     derivatives (`2^{Ω(√n)}` on Tavenas's exact `Depth4SPSP` model with fan-in bounds
     `(2√n + 6, √n + 1)` vs. Tavenas's `2^{O(√n · log n)}` upper bound for `Det_n`), leaving
     strictly a `Θ(log n)` exponent gap before `VP ≠ VNP`.
   - Exhibits both blindness barriers side by side: `plain_pdDim_cannot_separate_det_perm` at
     depth 3 and `shifted_pd_still_blind_to_det_vs_perm` (plus `detPoly_eq_permPoly_charTwo`) at
     depth 4.
3. **Grand Capstone Atlas (`Section 3`):**
   - Packages all five pillars into `shifted_partial_derivatives_grand_atlas`.
-/

namespace PNP.ShiftedPartialDerivativesAtlas

open scoped BigOperators
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.AlgebraicNaturalProofsCore
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.ShiftedPartialDerivativesCore
open PNP.KayalShiftedPDDetPermLB
open PNP.GKKSDepth4ChasmFrontier
open PNP.AgrawalVinayDepth4Chasm
open PNP.VSBRDepthReduction
open PNP.PartialDerivativeDepth3BarrierAtlas
open PNP.AlgebraicChasmAndVPBarrierAtlas

/-! ## Section 1: Shifted-PD Upper & Lower Bound Suite -/

/-- **Shifted Partial-Derivative Upper & Lower Bound Suite
(`shifted_pd_upper_and_lower_bound_suite`):**
Assembles the core characteristic-free shifted-PD inequalities and unconditional exponential
circuit lower bounds over **every** `[Field F]`:
1. **Zero-Shift Specialization & Subadditivity:** `spdDim F k 0 f = pdDimEq F k f` and
   `spdDim F k ℓ (f + g) ≤ spdDim F k ℓ f + spdDim F k ℓ g`.
2. **GKKS Product & Depth-4 Upper Bounds:** `spdDim_prod_degT_le`, `spdDim_depth4_le`, and
   `spdDim_sumPow_le`.
3. **Kayal's `2^{Ω(n / t)}` Sum-of-Powers Lower Bounds:** for `x₁⋯xₙ`, `Det_n`, and `Perm_n`.
4. **GKKS's Unconditional `2^{Ω(n / t)}` & `2^{Ω(√n)}` `ΣΠΣΠ^{[t]}` Lower Bounds:** for both
   `Det_n` and `Perm_n`, both with explicit top fan-in (`a * (t + 1) ≤ 3 * n`, including Tavenas's
   `(2√n + 6, √n + 1)` regime) and without any explicit top fan-in hypothesis (`HasDegSumBounds` /
   syntactic homogeneity `Depth4SPSP.IsHomogeneous n`). -/
theorem shifted_pd_upper_and_lower_bound_suite :
    (∀ (F : Type) [Field F] {N : Nat} (k ℓ : Nat) (f g : MvPolynomial (Fin N) F),
      spdDim F k 0 f = pdDimEq F k f ∧
      spdDim F k ℓ (f + g) ≤ spdDim F k ℓ f + spdDim F k ℓ g) ∧
    (∀ (F : Type) [Field F] {N a t k : Nat}, k ≤ a → ∀ (ℓ : Nat)
      (Q : Fin a → MvPolynomial (Fin N) F),
      (∀ j, (Q j).totalDegree ≤ t) →
      spdDim F k ℓ (∏ j, Q j) ≤ Nat.choose a k * Nat.choose (N + ℓ + k * (t - 1)) N) ∧
    (∀ (F : Type) [Field F] {N a t k : Nat}, k ≤ a → ∀ (ℓ : Nat)
      (C : SigmaPiSigmaPi F N), C.HasBounds a t →
      spdDim F k ℓ C.eval ≤ C.size * (Nat.choose a k * Nat.choose (N + ℓ + k * (t - 1)) N)) ∧
    (∀ (F : Type) [Field F] {N t : Nat} (k ℓ : Nat)
      (C : SigmaPowSigmaPi F N), C.HasBottomDegree t →
      spdDim F k ℓ C.eval ≤ C.size * Nat.choose (N + ℓ + k * (t - 1)) N) ∧
    (∀ (F : Type) [Field F] (n t : Nat),
      (∀ C : SigmaPowSigmaPi F n, C.HasBottomDegree t → C.eval = prodXPoly F n →
        2 ^ (n / (8 * (2 * t + 1))) ≤ C.size) ∧
      (∀ C : SigmaPowSigmaPi F (n * n), C.HasBottomDegree t →
        (C.eval = detPoly F n ∨ C.eval = permPoly F n) →
        2 ^ (n / (8 * (2 * t + 1))) ≤ C.size)) ∧
    (∀ (F : Type) [Field F] {n a t : Nat}, 1 ≤ t → a * (t + 1) ≤ 3 * n →
      ∀ C : SigmaPiSigmaPi F (n * n), C.HasBounds a t →
        (C.eval = detPoly F n ∨ C.eval = permPoly F n) →
        2 ^ (n / (gkksBlockConst * (t + 1))) ≤ C.size) ∧
    (∀ (F : Type) [Field F] {n t : Nat}, 1 ≤ t →
      ∀ C : SigmaPiSigmaPi F (n * n), C.HasDegSumBounds n t →
        (C.eval = detPoly F n ∨ C.eval = permPoly F n) →
        2 ^ (n / (gkksBlockConst * (t + 1))) ≤ C.size) ∧
    (∀ (F : Type) [Field F] (n : Nat) (D4 : Depth4SPSP F (n * n)),
      (D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
        (D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) →
        2 ^ (Nat.sqrt n / 4500000) ≤ D4.size) ∧
      (D4.IsHomogeneous n → D4.botProdFanin ≤ Nat.sqrt n + 1 →
        (D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) →
        2 ^ (Nat.sqrt n / 4500000) ≤ D4.size)) := by
  refine ⟨fun F _ _ k ℓ f g => ⟨spdDim_zero_shift F k f, spdDim_add_le F k ℓ f g⟩,
    fun _ _ _ _ _ _ hk ℓ _ hQ => spdDim_prod_degT_le hQ hk ℓ,
    fun _ _ _ _ _ _ hk ℓ C hC => spdDim_depth4_le C hC hk ℓ,
    fun _ _ _ _ k ℓ C hC => spdDim_sumPow_le C hC k ℓ,
    fun F _ n t => ⟨fun C hC he => kayal_prodX_sumPow_exp_lb F n t C hC he,
      fun C hC he => kayal_det_perm_sumPow_exp_lb F n t C hC he⟩,
    fun F _ _ _ _ ht hat C hC he => gkks_det_perm_depth4_exp_lb F ht hat C hC he,
    fun F _ _ _ ht C hC he => gkks_det_perm_homog_depth4_exp_lb F ht C hC he,
    fun F _ _ D4 => ⟨fun hfan he => gkks_det_perm_depth4SPSP_sqrt_lb F D4 hfan he,
      fun hhom hbot he => gkks_det_perm_homog_depth4SPSP_sqrt_lb F D4 hhom hbot he⟩⟩

/-! ## Section 2: Depth-3 Plain-PD vs. Depth-4 Shifted-PD Progression & Blindness -/

/-- **Progression from Plain Partial Derivatives (Depth 3) to Shifted Partial Derivatives (Depth 4)
(`plain_pd_to_shifted_pd_progression_atlas`):**
Places Nisan–Wigderson's plain partial-derivative theory (`ℓ = 0`) side by side with Kayal–GKKS's
shifted partial-derivative depth-4 chasm frontier:
1. **Depth 3 (Nisan–Wigderson, `ℓ = 0`):** Exact equality `pdDimEq = C(n, k)²` for both `Det_n`
   and `Perm_n`, `2^{Ω(n)}` homogeneous `ΣΠΣ` lower bounds, and exact `pdDimEq`/`pdDim` blindness
   between `Det ∈ VP` and `Perm ∈ VNP`.
2. **Depth 4 (Kayal–GKKS vs. Tavenas Chasm):** Unconditional `2 ^ (√n / 4500000)` lower bound for
   `Det_n` and `Perm_n` on Tavenas's exact `Depth4SPSP` model with fan-in bounds
   `(2√n + 6, √n + 1)` vs. Tavenas's `2 ^ (1080 * (√n + 1) * ceilLog2 (n + 2))` upper bound for
   `Det_n`, separated by strictly a `Θ(log n)` factor in the exponent before `VP ≠ VNP`.
3. **Depth-4 Blindness & Characteristic-`2` Collapse:** Every method satisfied by `detPoly F n`
   (including the shared GKKS leading-monomial / shifted-PD profiles) is hard-capped at
   `(n + 2) ^ (1080 * (√n + 1))` and cannot trigger the depth-4 `VP ≠ VNP` chasm; moreover, in
   characteristic `2`, `detPoly F n = permPoly F n` identically. -/
theorem plain_pd_to_shifted_pd_progression_atlas :
    (∀ (F : Type) [Field F],
      (∀ n k : Nat,
        pdDimEq F k (detPoly F n) = Nat.choose n k ^ 2 ∧
        pdDimEq F k (permPoly F n) = Nat.choose n k ^ 2) ∧
      (∀ (n : Nat) (C : HomogSigmaPiSigma F (n * n) n),
        (C.eval = detPoly F n ∨ C.eval = permPoly F n) →
        Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size)) ∧
    (∀ (F : Type) [Field F],
      (∀ (n : Nat) (D4 : Depth4SPSP F (n * n)),
        D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
        (D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) →
        2 ^ (Nat.sqrt n / 4500000) ≤ D4.size) ∧
      (∀ n : Nat, ∃ D4 : Depth4SPSP F (n * n),
        D4.IsHomogeneous n ∧
        D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) ∧
        D4.size ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) ∧
        D4.size ≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2)) ∧
        D4.toMvPoly = detPoly F n)) ∧
    (∀ (F : Type) [Field F],
      PNP.IdealProofSystem.InVP F (detFamily F) ∧
      PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F) ∧
      (∀ (Φ : (n : Nat) → MvPolynomial (Fin (n * n)) F → Prop),
        (∀ n : Nat, Φ n (detPoly F n)) →
        ¬ (∀ c : Nat, ∃ n : Nat, ∀ f : MvPolynomial (Fin (n * n)) F, Φ n f →
            ∀ D4 : Depth4SPSP F (n * n),
              D4.IsHomogeneous n →
              D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
              D4.toMvPoly = f → (n + n + 2) ^ (c * (Nat.sqrt n + 1)) < D4.size))) ∧
    (∀ (F : Type) [Field F] [CharP F 2] (n : Nat),
      detPoly F n = permPoly F n ∧
      ∀ k ℓ : Nat, spdDim F k ℓ (detPoly F n) = spdDim F k ℓ (permPoly F n)) := by
  refine ⟨fun F _ => ⟨fun n k => ⟨detPoly_pdDimEq_eq F n k, permPoly_pdDimEq_eq F n k⟩,
      fun n C he => he.elim (nisan_wigderson_det_homog_depth3_exp_lb F n C)
        (nisan_wigderson_perm_homog_depth3_exp_lb F n C)⟩,
    fun F _ => ⟨(gkks_approaching_chasm_frontier F).1, (gkks_approaching_chasm_frontier F).2.2.1⟩,
    fun F _ =>
      let h := shifted_pd_still_blind_to_det_vs_perm F
      ⟨h.1, h.2.1, h.2.2.2.2⟩,
    fun F _ _ n => detPoly_eq_permPoly_charTwo F n⟩

/-! ## Section 3: Grand Capstone Synthesis -/

/-- **Grand Shifted Partial Derivatives & Depth-4 Chasm Synthesis Atlas
(`shifted_partial_derivatives_grand_atlas`):**
Master theorem unifying all five pillars across `ShiftedPartialDerivativesCore`,
`KayalShiftedPDDetPermLB`, `GKKSDepth4ChasmFrontier`, `PartialDerivativeDepth3BarrierAtlas`, and
`AlgebraicChasmAndVPBarrierAtlas`:
1. **Core Shifted-PD Bounds (`ΣΠΣΠ^{[t]}` & `ΣΛΣΠ^{[t]}`):** `spdDim` generalizes `pdDimEq` at
   `ℓ = 0`, is subadditive, and satisfies GKKS's `C(a, k) · C(N + ℓ + k(t - 1), N)` depth-4 upper
   bound and Kayal's `C(N + ℓ + k(t - 1), N)` sum-of-powers upper bound over every `[Field F]`.
2. **Unconditional `2^{Ω(n / t)}` & `2^{Ω(√n)}` Depth-4 Lower Bounds (`Det_n`, `Perm_n`, `x₁⋯xₙ`):**
   characteristic-free lower bounds for sums of powers, fan-in-bounded `ΣΠ^{[a]}ΣΠ^{[t]}`, and
   unrestricted-top-fan-in homogeneous `ΣΠΣΠ^{[t]}` circuits, matching Tavenas's exact
   `Depth4SPSP` fan-in regime `(2√n + 6, √n + 1)`.
3. **Approaching the Chasm at Depth Four & Fischer Polarization:** side-by-side `2^{Ω(√n)}`
   lower bound vs. Tavenas's `2^{O(√n · log n)}` upper bound for `Det_n`, Fischer's
   `ΣΠ^{[a]}ΣΠ^{[t]} → ΣΛΣΠ^{[t]}` compilation over `[CharZero F]`, and the exact conditional
   `VP ≠ VNP` triggers (`chasm_at_depth4_implies_vp_ne_vnp` and `sumPow_chasm_implies_vp_ne_vnp`).
4. **Plain-PD & Shifted-PD `Det`/`Perm` Blindness Barriers:** both `plain_pdDim_cannot_separate_det_perm`
   and `shifted_pd_still_blind_to_det_vs_perm` (hard `(n + 2) ^ (1080 * (√n + 1))` ceiling on
   any `Det`-shared depth-4 method, plus `detPoly_eq_permPoly_charTwo`).
5. **Upstream Chasm & Depth-3 Integration:** embeds the full
   `nisan_wigderson_depth3_partial_derivative_grand_atlas` and the `VP ≠ VNP` chasm trigger
   hierarchy from `AlgebraicChasmAndVPBarrierAtlas`. -/
theorem shifted_partial_derivatives_grand_atlas :
    -- Pillar I: Core shifted-PD upper bounds & `ℓ = 0` recovery
    ((∀ (F : Type) [Field F] {N : Nat} (k ℓ : Nat) (f g : MvPolynomial (Fin N) F),
        spdDim F k 0 f = pdDimEq F k f ∧
        spdDim F k ℓ (f + g) ≤ spdDim F k ℓ f + spdDim F k ℓ g) ∧
      (∀ (F : Type) [Field F] {N a t k : Nat}, k ≤ a → ∀ (ℓ : Nat)
        (C : SigmaPiSigmaPi F N), C.HasBounds a t →
        spdDim F k ℓ C.eval ≤ C.size * (Nat.choose a k * Nat.choose (N + ℓ + k * (t - 1)) N)) ∧
      (∀ (F : Type) [Field F] {N t : Nat} (k ℓ : Nat)
        (C : SigmaPowSigmaPi F N), C.HasBottomDegree t →
        spdDim F k ℓ C.eval ≤ C.size * Nat.choose (N + ℓ + k * (t - 1)) N)) ∧
    -- Pillar II: Unconditional `2^{Ω(n/t)}` & `2^{Ω(√n)}` lower bounds (`ΣΛΣΠ`, `ΣΠΣΠ`, `Depth4SPSP`)
    ((∀ (F : Type) [Field F] (n t : Nat) (C : SigmaPowSigmaPi F n),
        C.HasBottomDegree t → C.eval = prodXPoly F n →
        2 ^ (n / (8 * (2 * t + 1))) ≤ C.size) ∧
      (∀ (F : Type) [Field F] {n t : Nat}, 1 ≤ t →
        ∀ C : SigmaPiSigmaPi F (n * n), C.HasDegSumBounds n t →
          (C.eval = detPoly F n ∨ C.eval = permPoly F n) →
          2 ^ (n / (gkksBlockConst * (t + 1))) ≤ C.size) ∧
      (∀ (F : Type) [Field F] (n : Nat) (D4 : Depth4SPSP F (n * n)),
        D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
        (D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) →
        2 ^ (Nat.sqrt n / 4500000) ≤ D4.size)) ∧
    -- Pillar III: Approaching the depth-4 chasm & characteristic-0 Fischer sum-of-powers bridge
    ((∀ (F : Type) [Field F] (n : Nat), ∃ D4 : Depth4SPSP F (n * n),
        D4.IsHomogeneous n ∧
        D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) ∧
        D4.size ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) ∧
        D4.size ≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2)) ∧
        D4.toMvPoly = detPoly F n) ∧
      (∀ (F : Type) [Field F] [CharZero F] {N a t : Nat} (C : SigmaPiSigmaPi F N),
        C.HasBounds a t →
        ∃ P : SigmaPowSigmaPi F N,
          P.eval = C.eval ∧ P.HasBottomDegree t ∧ P.size ≤ C.size * 2 ^ a) ∧
      (∀ (F : Type) [Field F],
        (∀ c : Nat, ∃ n : Nat, ∀ D4 : Depth4SPSP F (n * n),
          D4.IsHomogeneous n →
          D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
          D4.toMvPoly = permPoly F n →
          (n + n + 2) ^ (c * (Nat.sqrt n + 1)) < D4.size) →
        ¬ PNP.IdealProofSystem.InVP F (PNP.IdealProofSystem.permanentFamily F) ∧
        PNP.IdealProofSystem.VPNeVNP F)) ∧
    -- Pillar IV: Shifted-PD `Det`/`Perm` blindness barrier & characteristic-2 collapse
    ((∀ (F : Type) [Field F],
        PNP.IdealProofSystem.InVP F (detFamily F) ∧
        PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F) ∧
        (∀ (Φ : (n : Nat) → MvPolynomial (Fin (n * n)) F → Prop) (B : Nat → Nat),
          (∀ n : Nat, Φ n (detPoly F n)) →
          (∀ (n : Nat) (f : MvPolynomial (Fin (n * n)) F), Φ n f →
            ∀ D4 : Depth4SPSP F (n * n),
              D4.IsHomogeneous n →
              D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
              D4.toMvPoly = f → B n ≤ D4.size) →
          ∀ n : Nat,
            B n ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) ∧
            B n ≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2)))) ∧
      (∀ (F : Type) [Field F] [CharP F 2] (n : Nat),
        detPoly F n = permPoly F n ∧
        ∀ k ℓ : Nat, spdDim F k ℓ (detPoly F n) = spdDim F k ℓ (permPoly F n))) ∧
    -- Pillar V: Depth-3 plain-PD barrier & upstream depth-3 / depth-4 `VP ≠ VNP` chasm triggers
    ((∀ (F : Type) [Field F],
        ∀ n k : Nat,
          pdDimEq F k (detPoly F n) = pdDimEq F k (permPoly F n) ∧
          pdDim F k (detPoly F n) = pdDim F k (permPoly F n)) ∧
      (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
        PNP.IdealProofSystem.InVNP ℚ P →
        ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
        (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
          C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < C3.size) →
        ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ)) := by
  have hs := shifted_pd_upper_and_lower_bound_suite
  have hp := plain_pd_to_shifted_pd_progression_atlas
  have hd3 := nisan_wigderson_depth3_partial_derivative_grand_atlas
  have hch := vp_ne_vnp_conditional_chasm_suite
  refine ⟨⟨hs.1, hs.2.2.1, hs.2.2.2.1⟩,
    ⟨fun F _ n t C hC he => (hs.2.2.2.2.1 F n t).1 C hC he,
      hs.2.2.2.2.2.2.1,
      fun F _ n D4 hfan he => (hs.2.2.2.2.2.2.2 F n D4).1 hfan he⟩,
    ⟨fun F _ n => (gkks_approaching_chasm_frontier F).2.2.1 n,
      fun F _ _ _ _ _ C hC => exists_sumPow_of_depth4 C hC,
      fun F _ => (gkks_approaching_chasm_frontier F).2.2.2⟩,
    ⟨fun F _ =>
        let hb := shifted_pd_still_blind_to_det_vs_perm F
        ⟨hb.1, hb.2.1, hb.2.2.2.1⟩,
      hp.2.2.2⟩,
    ⟨fun F _ => (hd3.2.2.1 F).2.2, hch.2.2.2.1⟩⟩

end PNP.ShiftedPartialDerivativesAtlas
