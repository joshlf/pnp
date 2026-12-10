/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CJZ18TensorDegenerationAndDeborderingCore
import PNP.CJZ18TensorRankNonMultiplicativity
import PNP.CJZ18GeneralizedFlatteningMultiplicativity
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# CJZ '18 Tensor Rank Non-Multiplicativity & Generalized-Flattening Barrier Atlas

This zero-direct-Mathlib-import atlas module unifies the complete Sections 1–4 formalization of:

- Matthias Christandl, Asger Kjærulff Jensen, and Jeroen Zuiddam, *Tensor rank is not
  multiplicative under the tensor product*, *Linear Algebra and its Applications* 543 (2018),
  pp. 125–139, `https://doi.org/10.1016/j.laa.2017.12.020` (Gold-OA preprint `arXiv:1705.09379v4`,
  `https://doi.org/10.48550/arXiv.1705.09379`),

and bridges it to the algebraic natural-proofs and multi-barrier landscape in `PNP`.

## Scope & Architecture

- **Strictly Sections 1–4 (`0` black-box assumptions):** covers Proposition 1 (submultiplicativity
  under the outer tensor product `outerTensorD` and Kronecker product `kronTensorD`), Propositions
  4–7 (degeneration calculus and border-rank properties), Theorem 8 (repaired leg-1-only
  debordering interpolation over any field with `|F| ≥ e + 2`), Remark 9 (characteristic-free
  small-field debordering over every commutative ring), Corollaries 10–12 (iterated debordering
  and Fekete asymptotic rank equality `R~(t) = R~_border(t)`), Propositions 13, 14, and 17
  (strict non-multiplicativity for `W_k`, `W_3 ⊗ W_3` over `ℚ(√2)` and `ZMod 7`, and `Str_q^k` for
  `q ≥ 7`, `k ≥ 3`, `|F| ≥ 4` including `ZMod 5`), Lemma 19 and Proposition 20 (multiplicativity of
  generalized flattening border-rank lower bounds, live `KoszulFlatteningTensorCore` instantiation,
  and the sharp `ZMod 2` pointwise-vs-geometric counterexample `2 < 3`).
- **Exclusions:** Proposition 18 (real `W_3 ⊗ W_3` upper bound), Proposition 21 (Schur/Pieri Young
  flattenings), and Section 5 (complex matrix-pencil canonical forms) are intentionally excluded.
- **Consistency Hygiene:** All CJZ '18 theorems and the five-barriers synthesis are completely
  unconditional; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated solely
  in the final capstone `cjz18_peano_consistent_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.TensorRankNonMultiplicativityCJZ18Atlas

open scoped BigOperators
open PNP.AFTExplicitOrderThreeTensorRank
open PNP.HK71BilinearTensorRankCore
open PNP.PartialDerivMatrixRankBounds
open PNP.KoszulFlatteningTensorCore
open PNP.CJZ18TensorDegenerationAndDeborderingCore
open PNP.CJZ18TensorRankNonMultiplicativity
open PNP.CJZ18GeneralizedFlatteningMultiplicativity

/-! ## Section 1: Explicit Existential Strict Non-Multiplicativity Witnesses -/

/-- **Headline Theorem of CJZ '18 (Strict Non-Multiplicativity of Tensor Rank Under Outer Product
`⊗` and Kronecker Product `⊠`):**
1. Over `ℚ(√2)` (`RatSqrt2`), there exists a 3-tensor `t` (`W_3`) with `R(t) = 3` and
   `R(t ⊗ t) ≤ 8 < 9 = R(t) * R(t)` (and `R(t ⊠ t) ≤ 8 < 9`).
2. Over the finite field `ZMod 7`, the same 3-tensor `W_3` satisfies `R(W_3) = 3` and
   `R(W_3 ⊗ W_3) ≤ 8 < 9 = R(W_3) * R(W_3)` (and `R(W_3 ⊠ W_3) ≤ 8 < 9`).
3. Over the finite field `ZMod 5`, `Str_7^3` satisfies `R(Str_7^3) = 14` and
   `R(Str_7^3 ⊗ Str_7^3) ≤ 192 < 196 = R(Str_7^3) * R(Str_7^3)` (and `R(Str_7^3 ⊠ Str_7^3) ≤ 192 < 196`).
4. Over `ℚ` (and every field with `|F| ≥ 16`), `W_8` satisfies `R(W_8) = 8` and
   `R(W_8 ⊗ W_8) ≤ 60 < 64`, while `W_3^{\otimes 7}` satisfies `R(W_3^{\otimes 7}) ≤ 1920 < 2187`. -/
theorem cjz18_tensor_rank_not_multiplicative_witnesses :
    (orderDTensorRank (wTensorD RatSqrt2 3) = 3 ∧
      orderDTensorRank (outerTensorD (wTensorD RatSqrt2 3) (wTensorD RatSqrt2 3)) ≤ 8 ∧
      orderDTensorRank (outerTensorD (wTensorD RatSqrt2 3) (wTensorD RatSqrt2 3)) <
        orderDTensorRank (wTensorD RatSqrt2 3) * orderDTensorRank (wTensorD RatSqrt2 3) ∧
      orderDTensorRank (kronTensorD (wTensorD RatSqrt2 3) (wTensorD RatSqrt2 3)) <
        orderDTensorRank (wTensorD RatSqrt2 3) * orderDTensorRank (wTensorD RatSqrt2 3)) ∧
    (orderDTensorRank (wTensorD (ZMod 7) 3) = 3 ∧
      orderDTensorRank (outerTensorD (wTensorD (ZMod 7) 3) (wTensorD (ZMod 7) 3)) ≤ 8 ∧
      orderDTensorRank (outerTensorD (wTensorD (ZMod 7) 3) (wTensorD (ZMod 7) 3)) <
        orderDTensorRank (wTensorD (ZMod 7) 3) * orderDTensorRank (wTensorD (ZMod 7) 3) ∧
      orderDTensorRank (kronTensorD (wTensorD (ZMod 7) 3) (wTensorD (ZMod 7) 3)) <
        orderDTensorRank (wTensorD (ZMod 7) 3) * orderDTensorRank (wTensorD (ZMod 7) 3)) ∧
    (orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) = 14 ∧
      orderDTensorRank (outerTensorD (strassenTensorD (ZMod 5) 3 7 (by decide))
        (strassenTensorD (ZMod 5) 3 7 (by decide))) ≤ 192 ∧
      orderDTensorRank (outerTensorD (strassenTensorD (ZMod 5) 3 7 (by decide))
        (strassenTensorD (ZMod 5) 3 7 (by decide))) <
        orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) *
          orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) ∧
      orderDTensorRank (kronTensorD (strassenTensorD (ZMod 5) 3 7 (by decide))
        (strassenTensorD (ZMod 5) 3 7 (by decide))) <
        orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) *
          orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide))) ∧
    (∀ (F : Type) [Field F], HasDistinctNonzeroPoints F 15 →
      (orderDTensorRank (outerPowD (wTensorD F 3) 7) ≤ 1920 ∧
        orderDTensorRank (outerPowD (wTensorD F 3) 7) < (orderDTensorRank (wTensorD F 3)) ^ 7) ∧
      (orderDTensorRank (outerTensorD (wTensorD F 8) (wTensorD F 8)) ≤ 60 ∧
        orderDTensorRank (outerTensorD (wTensorD F 8) (wTensorD F 8)) <
          orderDTensorRank (wTensorD F 8) * orderDTensorRank (wTensorD F 8))) := by
  have hrat := cjz18_prop_14_ratSqrt2
  have hz7 := cjz18_prop_14_zmod7
  have hz5 := cjz18_prop_17_q7_zmod5
  have hz5_eq : orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) = 14 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact orderDTensorRank_strassenTensorD_eq (ZMod 5) (by decide) 7
  refine ⟨⟨hrat.2.2.1, hrat.1, hrat.2.2.2.1,
      (orderDTensorRank_kron_le_outer _ _).trans_lt hrat.2.2.2.1⟩,
    ⟨hz7.2.2.1, hz7.1, hz7.2.2.2.1,
      (orderDTensorRank_kron_le_outer _ _).trans_lt hz7.2.2.2.1⟩,
    ⟨hz5_eq, hz5.1, hz5.2.2.2.1,
      (orderDTensorRank_kron_le_outer _ _).trans_lt hz5.2.2.2.1⟩, ?_⟩
  intro F _ hF
  have h3 := cjz18_prop_13_w3_pow7 F hF
  have h8 := cjz18_prop_13_w8_sq F hF
  exact ⟨⟨h3.1, h3.2.2.2⟩, ⟨h8.1, h8.2.2.2.1⟩⟩

/-! ## Section 2: Unconditional CJZ '18 Sections 1–4 Master Atlas -/

/-- **Unconditional CJZ '18 Sections 1–4 Master Atlas (`cjz18_sections_1_to_4_master_atlas`):**
Packages the complete verified theorem graph of CJZ '18 Sections 1–4 with zero consistency
assumptions:
1. **Degeneration & Debordering Calculus (Section 2, Props 1, 4–7, Thm 8, Remark 9, Cors 10–12):**
   - `outerTensorD` submultiplicativity and `kronTensorD ≤ outerTensorD` bridge (`cjz18_prop_1`,
     `orderDTensorRank_kron_le_outer`);
   - Repaired leg-1-only debordering (`cjz18_theorem_8_rank`) over fields with `|F| ≥ e + 2`,
     plus characteristic-free small-field debordering (`cjz18_remark_9`) over every commutative
     ring;
   - Exact 3-tensor border-rank bridge (`borderRankD_toTensorD_eq_curveBorderRank`) and Fekete
     asymptotic rank equality `asymptoticOuterRank t = asymptoticOuterBorderRank t` over infinite
     fields (`cjz18_cor_12`).
2. **Non-Multiplicativity Families (Section 3, Props 13, 14, 17):**
   - Characteristic-free `R(W_k) = k`, `R(Str_q^k) = 2q`, infinite-field `W_k` non-multiplicativity
     (`cjz18_prop_13`), `W_3 ⊗ W_3` (`8 < 9`) over `ℚ(√2)` and `ZMod 7` (`cjz18_prop_14`),
     `Str_q^k` (`3(q+1)^2 < 4q^2`) for `q ≥ 7, k ≥ 3, |F| ≥ 4` including `ZMod 5` (`192 < 196`),
     and sharpness of the `q ≥ 7` threshold (`1 ≤ q ≤ 6`).
3. **Generalized-Flattening Multiplicativity & Barrier (Section 4, Lem 19, Prop 20):**
   - Exact Kronecker matrix rank multiplicativity (`kroneckerMat_rank_eq`);
   - Characteristic-free geometric Lemma 19 (`cjz18_lem_19_geom`), infinite-field pointwise
     Lemma 19 (`cjz18_lem_19_pointwise`), multiplicative Proposition 20 (`cjz18_prop_20_geom`,
     `cjz18_prop_20_pointwise`), tight-flattening border-rank barrier
     (`cjz18_generalized_flattening_barrier`), live `KoszulFlatteningTensorCore` instantiation
     (`cjz18_prop_20_koszul`), and the sharp `ZMod 2` counterexample (`2 < 3`,
     `cjz18_lem_19_gf2_pointwise_lt_geom`). -/
theorem cjz18_sections_1_to_4_master_atlas :
    -- (1) Section 1–2: outerTensorD & kronTensorD submultiplicativity, Thm 8, Remark 9, Cor 12
    ((∀ {F : Type} [Field F] {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)]
          (t s : TensorD F k ι),
        orderDTensorRank (kronTensorD t s) ≤ orderDTensorRank (outerTensorD t s) ∧
        orderDTensorRank (outerTensorD t s) ≤ orderDTensorRank t * orderDTensorRank s) ∧
      (∀ {F : Type} [Field F] {k d e : Nat}, 1 ≤ k →
          {ι κ : Fin k → Type} → [∀ j, Fintype (ι j)] → [∀ j, Fintype (κ j)] →
          {t : TensorD F k ι} → {s : TensorD F k κ} →
        TensorDegeneratesTo t s d e → HasDistinctNonzeroPoints F (e + 1) →
        orderDTensorRank s ≤ (e + 1) * orderDTensorRank t) ∧
      (∀ {F : Type} [CommRing F] {k d e : Nat}, 1 ≤ k →
          {ι κ : Fin k → Type} → [∀ j, Fintype (ι j)] → [∀ j, Fintype (κ j)] →
          {t : TensorD F k ι} → {s : TensorD F k κ} →
        TensorDegeneratesTo t s d e →
        orderDTensorRank s ≤ Nat.choose (k + d - 1) d * orderDTensorRank t) ∧
      (∀ {F : Type} [Field F] [Infinite F] {k : Nat}, 1 ≤ k →
          {ι : Fin k → Type} → [∀ j, Fintype (ι j)] → (t : TensorD F k ι) →
        asymptoticOuterRank t = asymptoticOuterBorderRank t) ∧
      (∀ {F : Type} [CommRing F] {a b c : Nat} (T : Tensor3 F a b c),
        borderRankD (toTensorD T) = curveBorderRank T)) ∧
    -- (2) Section 3: W_k (Props 13, 14) and Str_q^k (Prop 17) strict non-multiplicativity
    ((∀ (F : Type) [Field F] {k : Nat}, 1 ≤ k → orderDTensorRank (wTensorD F k) = k) ∧
      (∀ (F : Type) [Field F] [Infinite F] {k : Nat}, 3 ≤ k →
        ∃ n : Nat, 1 ≤ n ∧
          orderDTensorRank (outerPowD (wTensorD F k) n) < (orderDTensorRank (wTensorD F k)) ^ n) ∧
      (∀ {F : Type} [Field F], (2 : F) ≠ 0 → (∃ s : F, s ^ 2 = 2) →
        orderDTensorRank (outerTensorD (wTensorD F 3) (wTensorD F 3)) ≤ 8 ∧
        orderDTensorRank (outerTensorD (wTensorD F 3) (wTensorD F 3)) <
          orderDTensorRank (wTensorD F 3) * orderDTensorRank (wTensorD F 3)) ∧
      (∀ (F : Type) [Field F] {k q : Nat} (hk : 3 ≤ k), 7 ≤ q →
        HasDistinctNonzeroPoints F 3 →
        orderDTensorRank (strassenTensorD F k q hk) = 2 * q ∧
        orderDTensorRank (outerTensorD (strassenTensorD F k q hk) (strassenTensorD F k q hk)) ≤
          3 * (q + 1) ^ 2 ∧
        orderDTensorRank (outerTensorD (strassenTensorD F k q hk) (strassenTensorD F k q hk)) <
          orderDTensorRank (strassenTensorD F k q hk) *
            orderDTensorRank (strassenTensorD F k q hk)) ∧
      (∀ {q : Nat}, 1 ≤ q → q ≤ 6 → 4 * q ^ 2 ≤ 3 * (q + 1) ^ 2)) ∧
    -- (3) Section 4: Kronecker rank eq, Lem 19, Prop 20, Koszul live instance, F_2 2 < 3 gap
    ((∀ {α₁ α₂ β₁ β₂ F : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
          [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂] [Field F]
          (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F),
        (kroneckerMat A B).rank = A.rank * B.rank) ∧
      (∀ {F : Type} [Field F] {k ℓ : Nat}, 1 ≤ k → 1 ≤ ℓ →
          {ι : Fin k → Type} → {κ : Fin ℓ → Type} →
          [∀ i, Fintype (ι i)] → [∀ j, Fintype (κ j)] →
          {U₁ V₁ U₂ V₂ : Type} → [Fintype U₁] → [Fintype V₁] → [Fintype U₂] → [Fintype V₂] →
          [DecidableEq U₁] → [DecidableEq V₁] → [DecidableEq U₂] → [DecidableEq V₂] →
          (f₁ : GenFlattening F k ι U₁ V₁) → (f₂ : GenFlattening F ℓ κ U₂ V₂) →
          (t₁ : TensorD F k ι) → (t₂ : TensorD F ℓ κ) →
        (applyGenFlattening (RingHom.id F) f₁ t₁).rank *
            (applyGenFlattening (RingHom.id F) f₂ t₂).rank ≤
          borderRankD (outerTensorD t₁ t₂) * (geomSimpleMaxRank f₁ * geomSimpleMaxRank f₂)) ∧
      (∀ {F : Type} [Field F] {m₁ b₁ c₁ m₂ b₂ c₂ : Nat},
          1 ≤ m₁ → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ m₂ → 1 ≤ b₂ → 1 ≤ c₂ →
          ∀ (p₁ p₂ : Nat) (T₁ : Tensor3 F m₁ b₁ c₁) (T₂ : Tensor3 F m₂ b₂ c₂),
        (koszulFlattening p₁ T₁).rank * (koszulFlattening p₂ T₂).rank ≤
          borderRankD (outerTensorD (toTensorD T₁) (toTensorD T₂)) *
            (Nat.choose (m₁ - 1) p₁ * Nat.choose (m₂ - 1) p₂)) ∧
      (pointwiseSimpleMaxRank gf2CounterexampleFlattening = 2 ∧
        geomSimpleMaxRank gf2CounterexampleFlattening = 3 ∧
        pointwiseSimpleMaxRank gf2CounterexampleFlattening <
          geomSimpleMaxRank gf2CounterexampleFlattening)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro F _ k ι _ t s
    exact ⟨orderDTensorRank_kron_le_outer t s, cjz18_prop_1 t s⟩
  · intro F _ k d e hk ι κ _ _ t s hdeg hF
    exact cjz18_theorem_8_rank hk hdeg hF
  · intro F _ k d e hk ι κ _ _ t s hdeg
    exact (cjz18_remark_9 hk hdeg).2.2.1
  · intro F _ _ k hk ι _ t
    exact (cjz18_cor_12 hk t).2.1.2
  · intro F _ a b c T
    exact borderRankD_toTensorD_eq_curveBorderRank T
  · intro F _ k hk
    exact orderDTensorRank_wTensorD_eq F hk
  · intro F _ _ k hk
    exact cjz18_prop_13 F hk
  · intro F _ h2 hs
    have h14 := cjz18_prop_14 h2 hs
    exact ⟨h14.1, h14.2.2.2.1⟩
  · intro F _ k q hk hq hF
    have h17 := cjz18_prop_17 F hk hq hF
    exact ⟨orderDTensorRank_strassenTensorD_eq F hk q, h17.1, h17.2.2.2.1⟩
  · intro q hq1 hq6
    exact cjz18_prop_17_threshold_sharp hq1 hq6
  · intro α₁ α₂ β₁ β₂ F _ _ _ _ _ _ _ _ _ A B
    exact kroneckerMat_rank_eq A B
  · intro F _ k ℓ hk hℓ ι κ _ _ U₁ V₁ U₂ V₂ _ _ _ _ _ _ _ _ f₁ f₂ t₁ t₂
    exact (cjz18_prop_20_geom hk hℓ f₁ f₂ t₁ t₂).1
  · intro F _ m₁ b₁ c₁ m₂ b₂ c₂ hm₁ hb₁ hc₁ hm₂ hb₂ hc₂ p₁ p₂ T₁ T₂
    exact cjz18_prop_20_koszul hm₁ hb₁ hc₁ hm₂ hb₂ hc₂ p₁ p₂ T₁ T₂
  · exact cjz18_lem_19_gf2_pointwise_lt_geom

/-! ## Section 3: Five-Barriers Grand Synthesis & Isolated `Peano` Capstone -/

/-- **Unconditional CJZ '18 & Five-Barriers Grand Synthesis (Zero Consistency Assumptions):**
Unifies the CJZ '18 tensor-rank non-multiplicativity witnesses and generalized-flattening barrier
with the unconditional barrier syntheses across Relativization, Boolean Natural Proofs,
Algebrization, Bounded Arithmetic (`V⁰`, `VTC⁰`, `VNC¹`), and Algebraic Natural Proofs. -/
theorem cjz18_five_barriers_grand_synthesis :
    -- (1) Explicit CJZ '18 strict non-multiplicativity witnesses (ℚ(√2), ZMod 7, ZMod 5)
    ((orderDTensorRank (outerTensorD (wTensorD RatSqrt2 3) (wTensorD RatSqrt2 3)) <
        orderDTensorRank (wTensorD RatSqrt2 3) * orderDTensorRank (wTensorD RatSqrt2 3)) ∧
      (orderDTensorRank (outerTensorD (wTensorD (ZMod 7) 3) (wTensorD (ZMod 7) 3)) <
        orderDTensorRank (wTensorD (ZMod 7) 3) * orderDTensorRank (wTensorD (ZMod 7) 3)) ∧
      (orderDTensorRank (outerTensorD (strassenTensorD (ZMod 5) 3 7 (by decide))
        (strassenTensorD (ZMod 5) 3 7 (by decide))) <
        orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) *
          orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)))) ∧
    -- (2) Generalized-flattening multiplicativity barrier & ZMod 2 2 < 3 separation
    ((∀ {F : Type} [Field F] {k ℓ : Nat}, 1 ≤ k → 1 ≤ ℓ →
          {ι : Fin k → Type} → {κ : Fin ℓ → Type} →
          [∀ i, Fintype (ι i)] → [∀ j, Fintype (κ j)] →
          {U₁ V₁ U₂ V₂ : Type} → [Fintype U₁] → [Fintype V₁] → [Fintype U₂] → [Fintype V₂] →
          [DecidableEq U₁] → [DecidableEq V₁] → [DecidableEq U₂] → [DecidableEq V₂] →
          (f₁ : GenFlattening F k ι U₁ V₁) → (f₂ : GenFlattening F ℓ κ U₂ V₂) →
          (t₁ : TensorD F k ι) → (t₂ : TensorD F ℓ κ) →
        0 < geomSimpleMaxRank f₁ → 0 < geomSimpleMaxRank f₂ →
        geomFlatteningBound f₁ t₁ = (borderRankD t₁ : ℝ) →
        geomFlatteningBound f₂ t₂ = (borderRankD t₂ : ℝ) →
        borderRankD (outerTensorD t₁ t₂) = borderRankD t₁ * borderRankD t₂) ∧
      pointwiseSimpleMaxRank gf2CounterexampleFlattening <
        geomSimpleMaxRank gf2CounterexampleFlattening) ∧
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
  let hw := cjz18_tensor_rank_not_multiplicative_witnesses
  let h5 := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  let hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  ⟨⟨hw.1.2.2.1, hw.2.1.2.2.1, hw.2.2.1.2.2.1⟩,
   ⟨@cjz18_generalized_flattening_barrier,
    cjz18_lem_19_gf2_pointwise_lt_geom.2.2⟩,
   ⟨h5.1.2.2.2, h5.1.2.1, h5.1.2.2.1.2, h5.2.2.2.2.2.1, hv.1.2.2.2.2.2, hv.1.2.2.2.1⟩⟩

/-- **Isolated `Peano`-Consistent Grand-Barrier Capstone:**
Combines `cjz18_five_barriers_grand_synthesis` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under the single isolated
assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem cjz18_peano_consistent_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (orderDTensorRank (outerTensorD (wTensorD RatSqrt2 3) (wTensorD RatSqrt2 3)) <
        orderDTensorRank (wTensorD RatSqrt2 3) * orderDTensorRank (wTensorD RatSqrt2 3)) ∧
    (pointwiseSimpleMaxRank gf2CounterexampleFlattening <
        geomSimpleMaxRank gf2CounterexampleFlattening) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) :=
  let hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  let h5 := cjz18_five_barriers_grand_synthesis
  ⟨h5.1.1, h5.2.1.2, ⟨hg.1.1.1, hg.1.1.2.2.2.2.2.2⟩, hg.2.2.2.1, hg.2.2.2.2.2.1⟩

end PNP.TensorRankNonMultiplicativityCJZ18Atlas
