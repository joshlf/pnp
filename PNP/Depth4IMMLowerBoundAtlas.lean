/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FLMSTavenasOptimalityAndChasm
import PNP.ShiftedPartialDerivativesAtlas
import PNP.HomogeneousFormulaComplexityAtlas

/-!
# Depth-4 Lower Bounds for Iterated Matrix Multiplication: Atlas

This capstone collects the results of `PNP.IteratedMatrixMultCore`,
`PNP.FLMSShiftedPDIMMLowerBound` and `PNP.FLMSTavenasOptimalityAndChasm` about the iterated matrix
multiplication polynomial `IMM_{n,d}`. That polynomial is the subject of Hervé Fournier, Nutan
Limaye, Guillaume Malod and Srikanth Srinivasan, *Lower Bounds for Depth-4 Formulas Computing
Iterated Matrix Multiplication* (*SIAM J. Comput.* **44**(5):1173–1201, 2015,
`doi:10.1137/140990280`). The atlas places these results next to the shifted-partial-derivative
lower bounds for `Det_n` and `Perm_n` (`PNP.ShiftedPartialDerivativesAtlas`) and the
homogeneous-depth-3 lower bounds for elementary symmetric polynomials
(`PNP.HomogeneousFormulaComplexityAtlas`).

1. **`IMM` structure (`imm_structure_suite`).** Over every nontrivial commutative semiring,
   `IMM_{n,d}` is homogeneous of degree exactly `d`, multilinear, with coefficient `1` on every
   path monomial, and computed by a layered ABP with `d · n²` edges.
2. **Shifted partials of the block restriction (`imm_shifted_pd_suite`).** Over every
   commutative semiring, the block-diagonal restriction `g_P` of `IMM` has monomial derivatives
   `∂_{derivSet P σ} g_P = x^{leadSet P σ}`. Over every field,
   `n^m · C(N + ℓ, N) ≤ spdDim F m ℓ g_P · (1 + n (ℓ/(N + ℓ))^h)^m`.
3. **Depth-4 lower bounds (`imm_depth4_lower_bound_suite`).** For `n ≥ 4`, `t ≥ 1`,
   `d ≥ 2t + 2` and `m = ⌊(d - 1)/(2t + 1)⌋`: degree-sum-bounded `ΣΠΣΠ^{[t]}` circuits have
   `n^m ≤ 12^m · max(1, C(2d/(t+1) + 1, m))² · s²`, `ΣΠ^{[a]}ΣΠ^{[t]}` circuits have
   `n^m ≤ 12^m · max(1, C(a, m))² · s²`, and for `n ≥ 3072²`, `n^m ≤ 2^16 · s^4`.
4. **Tavenas optimality and the `VP` gap (`imm_tavenas_optimality_suite`).** `IMM_{n, K t}` has
   a homogeneous `ΣΠ^{[K]}ΣΠ^{[t]}` circuit of top fan-in `≤ n^{K+1}`. Every degree-sum-bounded
   `ΣΠΣΠ^{[t]}` circuit for it has `n^{(K - 2)/3} ≤ 2^16 · s^4`. The `d · n²`-edge ABP for
   `IMM_{n,d}` stands against the `n^{(⌊√d⌋ - 2)/3} ≤ 2^16 · s^4` bound for bottom degree `⌊√d⌋`.
5. **Grand atlas (`depth4_imm_lower_bound_grand_atlas`).** Bundles the four suites with the
   published `Det_n`/`Perm_n` degree-sum depth-4 bound `2^{n/(gkksBlockConst · (t + 1))} ≤ s` and
   the homogeneous `ΣΠΣ` bound `2^{d/2} ≤ 2 · s` for `ESym_{2d,d}`.

Scope notes, kept honest:
- The `IMM` lower bound is proved by a block-diagonal restriction designed for this
  formalization, not the exact restriction of the paper. The exponent is
  `m = ⌊(d - 1)/(2t + 1)⌋` and the constants (`12`, `256`, `3072`, `2^16`) are explicit but not
  optimized.
- "Homogeneous depth 4" means `SigmaPiSigmaPi` with the syntactic degree-sum bound
  `HasDegSumBounds d t` (bottom degree `≤ t`). Lower bounds for unrestricted homogeneous depth-4
  circuits (no bottom-degree bound) and the paper's multilinear-formula results are not
  formalized.
- The `VP` upper bound is the layered-ABP model. Its translation into gate-level circuits of size
  `O(d n³)` or depth `O(log d)` is not formalized, and neither is Tavenas's general depth
  reduction (only its explicit `IMM` instance).
-/

namespace PNP.Depth4IMMLowerBoundAtlas

open scoped BigOperators
open PNP.IteratedMatrixMultCore
open PNP.FLMSShiftedPDIMMLowerBound
open PNP.FLMSTavenasOptimalityAndChasm
open PNP.ShiftedPartialDerivativesCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Suites -/

/-- **`IMM` structure suite:** homogeneity, exact degree, multilinearity, unit path coefficients,
and the `d · n²`-edge layered ABP, over every nontrivial commutative semiring. -/
theorem imm_structure_suite :
    ∀ (F : Type) [CommSemiring F] [Nontrivial F] (n d : Nat) [NeZero n],
      (immPoly F n d).IsHomogeneous d ∧
      (immPoly F n d).totalDegree = d ∧
      (∀ ν ∈ (immPoly F n d).support, ∀ v, ν v ≤ 1) ∧
      (∀ π : Fin (d + 1) → Fin n, IsIMMPath π → (immPoly F n d).coeff (pathExp π) = 1) ∧
      (∃ A : LayeredABP F (d * (n * n)) n d,
        A.eval 0 0 = immPoly F n d ∧ A.size = d * (n * n)) := by
  intro F _ _ n d _
  exact ⟨immPoly_isHomogeneous F n d, immPoly_totalDegree F n d,
    fun ν hν v => immPoly_multilinear F n d hν v,
    fun π hπ => coeff_immPoly_pathExp F n d hπ,
    ⟨immABP F n d, immABP_eval F n d, immABP_size F n d⟩⟩

/-- **Shifted-partial-derivative suite for the block restriction of `IMM`:** the monomial
derivative identity (over every commutative semiring) and the shifted-PD lower bound (over every
field). -/
theorem imm_shifted_pd_suite :
    (∀ (F : Type) [CommSemiring F] (n : Nat) [NeZero n] {d : Nat} (P : BlockParams d)
        (σ : Fin P.m → Fin n),
        subsetPDeriv (derivSet P σ) (gPoly F n P) =
          MvPolynomial.monomial (subsetMono (leadSet P σ)) (1 : F) ∧
        (derivSet P σ).card = P.m) ∧
      (∀ (F : Type) [Field F] (n : Nat) [NeZero n] {d : Nat} (P : BlockParams d) (ℓ : Nat),
        ((n : ℚ) ^ P.m) * (Nat.choose (d * (n * n) + ℓ) (d * (n * n)) : ℚ) ≤
          (spdDim F P.m ℓ (gPoly F n P) : ℚ) *
            (1 + (n : ℚ) * ((ℓ : ℚ) / (((d * (n * n) : ℕ) : ℚ) + ℓ)) ^ P.h) ^ P.m) :=
  ⟨fun F _ n _ _ P σ => ⟨subsetPDeriv_gPoly F n P σ, derivSet_card P σ⟩,
    fun F _ n _ _ P ℓ => spdDim_gPoly_lb F n P ℓ⟩

/-- **Depth-4 lower-bound suite for `IMM_{n,d}`:** the degree-sum-bounded and explicit-fan-in
`n^{Ω(d/t)}` bounds, and the clean `n^m ≤ 2^16 · s^4` form. -/
theorem imm_depth4_lower_bound_suite :
    (∀ (F : Type) [Field F] {n d t : Nat} [NeZero n], 4 ≤ n → 1 ≤ t → 2 * t + 2 ≤ d →
      ∀ C : SigmaPiSigmaPi F (d * (n * n)), C.HasDegSumBounds d t → C.eval = immPoly F n d →
        n ^ ((d - 1) / (2 * t + 1)) ≤
          12 ^ ((d - 1) / (2 * t + 1)) *
            (max 1 (Nat.choose (2 * d / (t + 1) + 1) ((d - 1) / (2 * t + 1)))) ^ 2 *
              C.size ^ 2) ∧
      (∀ (F : Type) [Field F] {n d a t : Nat} [NeZero n], 4 ≤ n → 1 ≤ t → 2 * t + 2 ≤ d →
        ∀ C : SigmaPiSigmaPi F (d * (n * n)), C.HasBounds a t → C.eval = immPoly F n d →
          n ^ ((d - 1) / (2 * t + 1)) ≤
            12 ^ ((d - 1) / (2 * t + 1)) * (max 1 (Nat.choose a ((d - 1) / (2 * t + 1)))) ^ 2 *
              C.size ^ 2) ∧
      (∀ (F : Type) [Field F] {n d t : Nat} [NeZero n], 4 ≤ n → 1 ≤ t → 2 * t + 2 ≤ d →
        ∀ C : SigmaPiSigmaPi F (d * (n * n)), C.HasDegSumBounds d t → C.eval = immPoly F n d →
          n ^ ((d - 1) / (2 * t + 1)) ≤ 256 * 3072 ^ ((d - 1) / (2 * t + 1)) * C.size ^ 2) ∧
      (∀ (F : Type) [Field F] {n d t : Nat} [NeZero n], 3072 ^ 2 ≤ n → 1 ≤ t → 2 * t + 2 ≤ d →
        ∀ C : SigmaPiSigmaPi F (d * (n * n)), C.HasDegSumBounds d t → C.eval = immPoly F n d →
          n ^ ((d - 1) / (2 * t + 1)) ≤ 2 ^ 16 * C.size ^ 4) :=
  ⟨fun F _ _ _ _ _ hn ht hd C hC he => flms_imm_degSum_depth4_lb F hn ht hd C hC he,
    fun F _ _ _ _ _ _ hn ht hd C hC he => flms_imm_fanin_depth4_lb F hn ht hd C hC he,
    fun F _ _ _ _ _ hn ht hd C hC he => flms_imm_degSum_depth4_lb_explicit F hn ht hd C hC he,
    fun F _ _ _ _ _ hn ht hd C hC he => flms_imm_degSum_depth4_lb_clean F hn ht hd C hC he⟩

/-- **Tavenas optimality and `VP`-gap suite:** Tavenas's explicit circuit for `IMM_{n, K t}`, the
matching `n^{(K - 2)/3} ≤ 2^16 · s^4` lower bound, and the ABP versus `√d`-bottom-degree depth-4
gap. -/
theorem imm_tavenas_optimality_suite :
    (∀ (F : Type) [CommSemiring F] (n K t : Nat) [NeZero n],
      ∃ C : SigmaPiSigmaPi F (K * t * (n * n)),
        C.eval = immPoly F n (K * t) ∧ C.size ≤ n ^ (K + 1) ∧ C.HasBounds K t ∧
          C.HasDegSumBounds (K * t) t ∧ C.IsHomogeneous (K * t)) ∧
      (∀ (F : Type) [Field F] {n K t : Nat} [NeZero n], 3072 ^ 2 ≤ n → 1 ≤ t →
        2 * t + 2 ≤ K * t →
        ∀ C : SigmaPiSigmaPi F (K * t * (n * n)), C.HasDegSumBounds (K * t) t →
          C.eval = immPoly F n (K * t) → n ^ ((K - 2) / 3) ≤ 2 ^ 16 * C.size ^ 4) ∧
      (∀ (F : Type) [Field F] {n d : Nat} [NeZero n], 3072 ^ 2 ≤ n →
        2 * Nat.sqrt d + 2 ≤ d →
        (∃ A : LayeredABP F (d * (n * n)) n d,
          A.eval 0 0 = immPoly F n d ∧ A.size = d * (n * n)) ∧
        ∀ C : SigmaPiSigmaPi F (d * (n * n)), C.HasDegSumBounds d (Nat.sqrt d) →
          C.eval = immPoly F n d → n ^ ((Nat.sqrt d - 2) / 3) ≤ 2 ^ 16 * C.size ^ 4) :=
  ⟨fun F _ n K t _ => tavenas_imm_depth4_ub F n K t,
    fun F _ _ _ _ _ hn ht hKt C hC he => flms_imm_blocks_lb F hn ht hKt C hC he,
    fun F _ _ _ _ hn hd => imm_abp_vs_sqrt_depth4_separation F hn hd⟩

/-! ## Section 2: Grand atlas -/

/-- **Grand atlas (`depth4_imm_lower_bound_grand_atlas`):** the four `IMM` suites, together with
two published reference points: the degree-sum depth-4 bound for `Det_n` and `Perm_n`
(`PNP.ShiftedPartialDerivativesAtlas`) and the homogeneous `ΣΠΣ` bound for `ESym_{2d,d}`
(`PNP.HomogeneousFormulaComplexityAtlas`). -/
theorem depth4_imm_lower_bound_grand_atlas :
    -- Pillar I: `IMM` structure and the layered ABP
    (∀ (F : Type) [CommSemiring F] [Nontrivial F] (n d : Nat) [NeZero n],
      (immPoly F n d).IsHomogeneous d ∧ (immPoly F n d).totalDegree = d ∧
      (∃ A : LayeredABP F (d * (n * n)) n d,
        A.eval 0 0 = immPoly F n d ∧ A.size = d * (n * n))) ∧
    -- Pillar II: shifted-PD lower bound for the block restriction
    (∀ (F : Type) [Field F] (n : Nat) [NeZero n] {d : Nat} (P : BlockParams d) (ℓ : Nat),
      ((n : ℚ) ^ P.m) * (Nat.choose (d * (n * n) + ℓ) (d * (n * n)) : ℚ) ≤
        (spdDim F P.m ℓ (gPoly F n P) : ℚ) *
          (1 + (n : ℚ) * ((ℓ : ℚ) / (((d * (n * n) : ℕ) : ℚ) + ℓ)) ^ P.h) ^ P.m) ∧
    -- Pillar III: `n^{Ω(d/t)}` depth-4 lower bound for `IMM`
    (∀ (F : Type) [Field F] {n d t : Nat} [NeZero n], 3072 ^ 2 ≤ n → 1 ≤ t → 2 * t + 2 ≤ d →
      ∀ C : SigmaPiSigmaPi F (d * (n * n)), C.HasDegSumBounds d t → C.eval = immPoly F n d →
        n ^ ((d - 1) / (2 * t + 1)) ≤ 2 ^ 16 * C.size ^ 4) ∧
    -- Pillar IV: Tavenas's construction for `IMM` and its optimality
    ((∀ (F : Type) [CommSemiring F] (n K t : Nat) [NeZero n],
        ∃ C : SigmaPiSigmaPi F (K * t * (n * n)),
          C.eval = immPoly F n (K * t) ∧ C.size ≤ n ^ (K + 1) ∧
            C.HasDegSumBounds (K * t) t) ∧
      (∀ (F : Type) [Field F] {n K t : Nat} [NeZero n], 3072 ^ 2 ≤ n → 1 ≤ t →
        2 * t + 2 ≤ K * t →
        ∀ C : SigmaPiSigmaPi F (K * t * (n * n)), C.HasDegSumBounds (K * t) t →
          C.eval = immPoly F n (K * t) → n ^ ((K - 2) / 3) ≤ 2 ^ 16 * C.size ^ 4)) ∧
    -- Pillar V: published reference points (`Det`/`Perm` depth 4, `ESym` homogeneous depth 3)
    ((∀ (F : Type) [Field F] {n t : Nat}, 1 ≤ t →
        ∀ C : SigmaPiSigmaPi F (n * n), C.HasDegSumBounds n t →
          (C.eval = PNP.MultilinearFormulaAndLogProdCore.detPoly F n ∨
            C.eval = PNP.MultilinearFormulaAndLogProdCore.permPoly F n) →
          2 ^ (n / (PNP.KayalShiftedPDDetPermLB.gkksBlockConst * (t + 1))) ≤ C.size) ∧
      (∀ (F : Type) [Field F] {d : Nat}, 2 ≤ d →
        ∀ H : HomogSigmaPiSigma F (2 * d) d, H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size)) := by
  have hs := imm_structure_suite
  have hp := imm_shifted_pd_suite
  have hl := imm_depth4_lower_bound_suite
  have ht := imm_tavenas_optimality_suite
  have hspd := PNP.ShiftedPartialDerivativesAtlas.shifted_partial_derivatives_grand_atlas
  have hhom := PNP.HomogeneousFormulaComplexityAtlas.homogeneous_formula_complexity_grand_atlas
  refine ⟨fun F _ _ n d _ => ?_, hp.2, hl.2.2.2, ⟨fun F _ n K t _ => ?_, ht.2.1⟩,
    ⟨hspd.2.1.2.1, hhom.2.2.1.1⟩⟩
  · obtain ⟨h1, h2, _, _, h5⟩ := hs F n d
    exact ⟨h1, h2, h5⟩
  · obtain ⟨C, h1, h2, _, h4, _⟩ := ht.1 F n K t
    exact ⟨C, h1, h2, h4⟩

end PNP.Depth4IMMLowerBoundAtlas
