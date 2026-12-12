/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGMS16AbstractNeciporukMetaCore
import PNP.BGMS16ISAConstructionsAndBoundsCore
import PNP.BGMS16NondetBPAndFormulaLimitsTheorem
import PNP.GR20NechiporukLowerBoundsAndModelsCore
import PNP.KarchmerWigderson93NeciporukEDLowerBound
import PNP.KarchmerWigderson93ModPBPDetCore
import PNP.KarchmerWigderson93SpanModPLCore
import PNP.FMP82FullBasisFormulaCore
import PNP.Ajtai05BooleanBPCore
import PNP.NearMaxCircuitAndLinearBounds
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Abstract Nečiporuk Lower Bound Method & Nondeterministic/Formula Limits Atlas (BGMS '16)

Master synthesis of the complete, strictly additive, zero-black-box formalization of Paul Beame,
Nathan Grosshans, Pierre McKenzie, and Luc Segoufin, *"Nondeterminism and an abstract formulation
of Nečiporuk's lower bound method"*, *ACM Transactions on Computation Theory (TOCT)* **9**(1),
Article 5 (2017, `https://doi.org/10.1145/3013516`; preprint `arXiv:1608.01932v1`,
`https://arxiv.org/abs/1608.01932`, `https://doi.org/10.48550/arXiv.1608.01932`), built with
`0` Black-Boxes, `0` placeholders, and `0` Mathlib imports in the Atlas, uniting all three core
modules with the repository's Nečiporuk/span-program/branching-program/formula/circuit anchors,
constructive `Type 0` clocked `BMPolyTimeFn` deciders, and the four-barrier fence:

1. **Module 1 — Abstract Nečiporuk Meta-Theory, `ED_n`, `ISA_{k,ℓ}`/`ISA_n`, & Meta-Barrier
   (`PNP.BGMS16AbstractNeciporukMetaCore`):**
   - Bridges `GR20.subfuncCount` and `KW93.numSubfunctions`, proving `Lemma 2.1`, `Proposition 2.2`,
     `Lemma 2.3`, and repaired **`Lemma 2.7` (`[BGMS16-E5]`)** for `δ`-proof-checkers
     (`r_V(f) ≤ hammingBallVol (r_V(g)) (2^δ) - 1 ≤ r_V(g)^(2^δ)`, plus strict `<` when
     `2 ≤ r_V(g) ∧ 1 ≤ δ` and `decide` refutations at `δ = 0` and `m = 1`).
   - Proves repaired **`Lemma 2.4` (`[BGMS16-E4]`)** directly on `KW93.edBalancedFn k` (`k ≥ 2`,
     `r_{V_j}(ED_n) = C(N², N - 1) + 1 ≥ N^(N - 1)`, plus `decide` refutation at `k = 1`),
     **`Lemma 2.5`** (`r_{V_i}(ISA_{k,ℓ}) = 2^(2^ℓ)`), and **`Lemma 2.6`** (`ISA_n` partition).
   - Formalizes `ComplexityMeasure`, `IsNeciporukFn`, `neciporukLB`, **`Lemma 4.1`**
     (`ISA_{k,k}`-based Nečiporuk function cap), **`Lemma 4.2`** (universal measure-independent
     Nečiporuk meta-barrier), and zero-calculus real/log helpers including the **`[BGMS16-E2]`**
     `x₀ = 2^8` refutation (`√8 < log₂ 8`, `√15 < log₂ 15`) and repaired `log₂ x ≤ √x` (`x ≥ 16`).
2. **Module 2 — Six Complexity Models, Shannon `Lemma 3.5`, & `ISA_{k,ℓ}` Upper Bounds
   (`PNP.BGMS16ISAConstructionsAndBoundsCore`):**
   - Formalizes `VertexNBP` (`NBP` and DAG-acyclic `⊕BP`, bridged directly to
     `KarchmerWigderson93ModPBPDetCore.ModPBP (ZMod 2) n` via `vertexNBPToModPBP_spec`),
     `δ-LNBP` / `BP` on live `Ajtai05BooleanBPCore.BoolBP`, and `δ-LNBF` / `BF` on live
     `FMP82FullBasisFormulaCore.B2Form` (`bfMeasure` bridged to `IsMinB2FormulaSize`).
   - Proves **`Lemma 3.5`** (`NBP(f), ⊕BP(f) ≤ 3 · 2^{⌊(n+1)/2⌋}` for all `n` including odd `n`,
     `[BGMS16-E6]`), **`Lemma 5.2`** (read-tree, equality-check, inverted-tree, and `B2Form` mux),
     and **`Theorem 5.1`** across all six models (`NBP`, `⊕BP`, `BF`, `δ-LNBF`, `δ-LNBP`, `BP`),
     including the direct `1 ≤ ℓ - δ < 8` construction (`[BGMS16-E6]`).
3. **Module 3 — Exact Limits & Barriers for `NBP`, `⊕BP`, `δ-LNBP`, `BP`, `δ-LNBF`, & `BF`
   (`PNP.BGMS16NondetBPAndFormulaLimitsTheorem`):**
   - Proves three `decide` refutations (`bgms16_e1_pbp_refutation_A`, `_B`, `_C`) of BGMS '16's
     set-union start-collapse on `⊕BP`, and proves the repaired exact Boolean / mod-2
     transfer-matrix block-reduction bound (`[BGMS16-E1]`, `r_{V_i}(f) ≤ 2^{2 s_i² + 3 s_i + 1} <
     2^{2(s_i+1)²}`), yielding repaired **`Lemma 3.1`**, zero-Stirling **`Proposition 3.2`**,
     **`Proposition 3.3`**, **`Corollary 3.6`**, **`Theorem 3.7`**, **`Proposition 6.1`**,
     **`Proposition 6.2`** (`Ω(n^{3/2} / log₂ n)` for `ED_n` and `ISA_n`), **`[BGMS16-E3]`**-repaired
     **`Proposition 6.3`** (with `bStep3` `m = 4` refutation), and **`[BGMS16-E2]`**-repaired
     **`Theorem 6.4`** (`O(n^{3/2} / log₂ n)` universal barrier at `x₀ = 2^{16}`).
   - Proves the deterministic `BoolBP` block bound `(s_i + 2)(s_i + 1)^{2 s_i}`, **`Proposition 7.1`**,
     **`[BGMS16-E6]`**-repaired **`Proposition 7.2`** (zero-calculus rational `c = 1/32` patch),
     **`Proposition 7.3`**, and **`Theorem 7.4`** (`Θ(Γ_{LNBP}(n, Δ(n)))` and `Θ(n² / log₂² n)`).
   - Proves the sharp structural-induction `B2Form` block bound `4^{2 s_i - 1} ≤ 2^{4 s_i}`,
     **`[BGMS16-E6]`**-repaired **`Proposition 8.1`** (outer ceiling for `r < 2^{16}`),
     **`Proposition 8.2`**, **`Proposition 8.3`**, and **`Theorem 8.4`**
     (`Θ(max{n² / (2^{Δ(n)} log₂ n), n})` and `Θ(n² / log₂ n)`).

## References

- Paul Beame, Nathan Grosshans, Pierre McKenzie, and Luc Segoufin (2017), *Nondeterminism and an
  abstract formulation of Nečiporuk's lower bound method*, *ACM Transactions on Computation Theory
  (TOCT)* **9**(1), Article 5, `https://doi.org/10.1145/3013516` (`arXiv:1608.01932v1`,
  `https://arxiv.org/abs/1608.01932`, `https://doi.org/10.48550/arXiv.1608.01932`).
- Mauricio Karchmer and Avi Wigderson (1993), *On span programs*, *Proc. 8th Structure in
  Complexity Theory Conference*, pp. 102–111.
- Eduard I. Nečiporuk (1966), *On a Boolean function*, *Doklady Akademii Nauk SSSR* **169**(4),
  765–766.
-/

set_option autoImplicit false

namespace PNP.BGMS16AbstractNeciporukLimitsAtlas

open PNP.BGMS16AbstractNeciporukMetaCore
open PNP.BGMS16ISAConstructionsAndBoundsCore
open PNP.BGMS16NondetBPAndFormulaLimitsTheorem
open PNP.GR20NechiporukLowerBoundsAndModelsCore (subfuncCount)
open PNP.KarchmerWigderson93NeciporukEDLowerBound (edBalancedVars edBalancedFn edBlock)

/-! ## Section 1: Core Modules 1–3 Unified Packages -/

/-- **Module 1 Package (`bgms16_module1_abstract_meta_core`):**
Bundles subfunction/proof-checker bounds (`Lemmas 2.1–2.3, Prop. 2.2, [BGMS16-E5] Lemma 2.7`),
hard-function subfunction counts (`[BGMS16-E4] Lemma 2.4`, `Lemmas 2.5–2.6`), abstract Nečiporuk
meta-theory (`Lemmas 4.1–4.2`), and zero-calculus `[BGMS16-E2]` threshold inequalities. -/
theorem bgms16_module1_abstract_meta_core :
    (type_of% @subfuncCount_eq_kw93_numSubfunctions) ∧
    (type_of% @lemma2_1_subfuncCount_le) ∧
    (type_of% @prop2_2_subfuncCount_sdiff_indep) ∧
    (type_of% @lemma2_3_enlargement) ∧
    (type_of% @bgms16_e5_lemma2_7_strict_refutation) ∧
    (type_of% @lemma2_7_proof_checker_subfuncCount) ∧
    (type_of% @lemma2_4_ed_subfuncCount_exact) ∧
    (type_of% @bgms16_e4_lemma2_4_k1_refutation) ∧
    (type_of% @lemma2_5_isa_partition) ∧
    (type_of% @lemma2_6_isaFamily_partition) ∧
    (type_of% @sum_le_neciporukLB) ∧
    (type_of% @neciporukLB_le_cost) ∧
    (type_of% @lemma4_1_neciporuk_fn_ub) ∧
    (type_of% @lemma4_2_neciporuk_lb_meta_barrier) ∧
    (type_of% @two_pow_div_mono_of_ge_two) ∧
    (type_of% @two_pow_div_le_two_of_mem_Icc) ∧
    (type_of% @two_pow_two_mul_div_mono) ∧
    (type_of% @sq_le_five_two_rpow) ∧
    (type_of% @logb_le_sqrt_of_ge16) ∧
    (type_of% @bgms16_e2_thm6_4_x0_refutations) :=
  ⟨@subfuncCount_eq_kw93_numSubfunctions,
   @lemma2_1_subfuncCount_le,
   @prop2_2_subfuncCount_sdiff_indep,
   @lemma2_3_enlargement,
   @bgms16_e5_lemma2_7_strict_refutation,
   @lemma2_7_proof_checker_subfuncCount,
   @lemma2_4_ed_subfuncCount_exact,
   @bgms16_e4_lemma2_4_k1_refutation,
   @lemma2_5_isa_partition,
   @lemma2_6_isaFamily_partition,
   @sum_le_neciporukLB,
   @neciporukLB_le_cost,
   @lemma4_1_neciporuk_fn_ub,
   @lemma4_2_neciporuk_lb_meta_barrier,
   @two_pow_div_mono_of_ge_two,
   @two_pow_div_le_two_of_mem_Icc,
   @two_pow_two_mul_div_mono,
   @sq_le_five_two_rpow,
   @logb_le_sqrt_of_ge16,
   @bgms16_e2_thm6_4_x0_refutations⟩

/-- **Module 2 Package (`bgms16_module2_isa_constructions_core`):**
Bundles the six complexity measures (`NBP`, acyclic `⊕BP`, `δ-LNBP`, `BP`, `δ-LNBF`, `BF`), live
bridges (`vertexNBPToModPBP_spec`, `bfMeasure_eq_iff_isMinB2FormulaSize`), odd/even **`Lemma 3.5`**,
gadget **`Lemma 5.2`**, and all six **`Theorem 5.1`** `ISA_{k,ℓ}` upper bounds (`[BGMS16-E6]`). -/
theorem bgms16_module2_isa_constructions_core :
    (type_of% @vertexNBPToModPBP_spec) ∧
    (type_of% @lnbpMeasure_zero_eq_bpMeasure) ∧
    (type_of% @lnbfMeasure_zero_eq_bfMeasure) ∧
    (type_of% @bfMeasure_eq_iff_isMinB2FormulaSize) ∧
    (type_of% @lemma3_5_shannon_nbp_pbp_ub) ∧
    (type_of% @lemma5_2_readTree) ∧
    (type_of% @lemma5_2_eqCheck) ∧
    (type_of% @lemma5_2_invTree) ∧
    (type_of% @lemma5_2_eqCheckB2Form) ∧
    (type_of% @lemma5_2_muxB2Form) ∧
    (type_of% @thm5_1_isa_nbp_pbp) ∧
    (type_of% @thm5_1_isa_bf) ∧
    (type_of% @thm5_1_isa_lnbf) ∧
    (type_of% @isa_optimal_m_bounds) ∧
    (type_of% @thm5_1_isa_lnbp) ∧
    (type_of% @thm5_1_isa_bp) :=
  ⟨@vertexNBPToModPBP_spec,
   @lnbpMeasure_zero_eq_bpMeasure,
   @lnbfMeasure_zero_eq_bfMeasure,
   @bfMeasure_eq_iff_isMinB2FormulaSize,
   @lemma3_5_shannon_nbp_pbp_ub,
   @lemma5_2_readTree,
   @lemma5_2_eqCheck,
   @lemma5_2_invTree,
   @lemma5_2_eqCheckB2Form,
   @lemma5_2_muxB2Form,
   @thm5_1_isa_nbp_pbp,
   @thm5_1_isa_bf,
   @thm5_1_isa_lnbf,
   @isa_optimal_m_bounds,
   @thm5_1_isa_lnbp,
   @thm5_1_isa_bp⟩

/-- **Module 3 Package (`bgms16_module3_limits_and_barriers_core`):**
Bundles `[BGMS16-E1]` `⊕BP` refutations A/B/C, exact transfer-matrix block bounds, Sections 3 & 6
(`Lemma 3.1`, `Prop. 3.2`, `Prop. 3.3`, `Cor. 3.6`, `Thm. 3.7`, `Props. 6.1–6.3`, `Thm. 6.4`),
Section 7 (`BoolBP` block bound, `Props. 7.1–7.3`, `Thm. 7.4`), and Section 8 (`B2Form` block bound,
`Props. 8.1–8.3`, `Thm. 8.4`). -/
theorem bgms16_module3_limits_and_barriers_core :
    (type_of% @bgms16_e1_pbp_refutation_A) ∧
    (type_of% @bgms16_e1_pbp_refutation_B) ∧
    (type_of% @bgms16_e1_pbp_refutation_C) ∧
    (type_of% @nbp_block_subfuncCount_le) ∧
    (type_of% @pbp_block_subfuncCount_le) ∧
    (type_of% @lemma3_1_weak_neciporuk_nbp_pbp) ∧
    (type_of% @prop3_2_shannon_nbp_pbp_sem_ub) ∧
    (type_of% @bStep3_isNeciporukFn_nbp_pbp) ∧
    (type_of% @bgms16_e3_bNBPRaw_refutation_at_4) ∧
    (type_of% @prop3_3_simple_neciporuk_fn_nbp_pbp) ∧
    (type_of% @cor3_6_semCount_lb) ∧
    (type_of% @thm3_7_simple_neciporuk_nbp_pbp_ub) ∧
    (type_of% @prop6_1_bNBP_isNeciporukFn) ∧
    (type_of% @prop6_2_ed_isa_nbp_pbp_lb) ∧
    (type_of% @prop6_3_nbp_pbp_neciporuk_fn_optimal) ∧
    (type_of% @thm6_4_nbp_pbp_neciporuk_barrier) ∧
    (type_of% @boolBP_subfuncCount_le) ∧
    (type_of% @prop7_1_bLNBP_bBP_isNeciporukFn) ∧
    (type_of% @prop7_2_isa_lnbp_bp_lb) ∧
    (type_of% @prop7_3_lnbp_bp_neciporuk_fn_optimal) ∧
    (type_of% @thm7_4_lnbp_bp_neciporuk_barrier) ∧
    (type_of% @b2Form_subfuncCount_le) ∧
    (type_of% @prop8_1_bLNBF_bBF_isNeciporukFn) ∧
    (type_of% @prop8_2_isa_lnbf_bf_lb) ∧
    (type_of% @prop8_3_lnbf_bf_neciporuk_fn_optimal) ∧
    (type_of% @thm8_4_lnbf_bf_neciporuk_barrier) :=
  ⟨@bgms16_e1_pbp_refutation_A,
   @bgms16_e1_pbp_refutation_B,
   @bgms16_e1_pbp_refutation_C,
   @nbp_block_subfuncCount_le,
   @pbp_block_subfuncCount_le,
   @lemma3_1_weak_neciporuk_nbp_pbp,
   @prop3_2_shannon_nbp_pbp_sem_ub,
   @bStep3_isNeciporukFn_nbp_pbp,
   @bgms16_e3_bNBPRaw_refutation_at_4,
   @prop3_3_simple_neciporuk_fn_nbp_pbp,
   @cor3_6_semCount_lb,
   @thm3_7_simple_neciporuk_nbp_pbp_ub,
   @prop6_1_bNBP_isNeciporukFn,
   @prop6_2_ed_isa_nbp_pbp_lb,
   @prop6_3_nbp_pbp_neciporuk_fn_optimal,
   @thm6_4_nbp_pbp_neciporuk_barrier,
   @boolBP_subfuncCount_le,
   @prop7_1_bLNBP_bBP_isNeciporukFn,
   @prop7_2_isa_lnbp_bp_lb,
   @prop7_3_lnbp_bp_neciporuk_fn_optimal,
   @thm7_4_lnbp_bp_neciporuk_barrier,
   @b2Form_subfuncCount_le,
   @prop8_1_bLNBF_bBF_isNeciporukFn,
   @prop8_2_isa_lnbf_bf_lb,
   @prop8_3_lnbf_bf_neciporuk_fn_optimal,
   @thm8_4_lnbf_bf_neciporuk_barrier⟩

/-! ## Section 2: Flat Headline Limits & Published Cross-Module Anchors Bridge -/

/-- **Flat Headline Limits Summary (`bgms16_headline_limits_and_barriers`):**
Explicit flat projection of BGMS '16's tight matching Nečiporuk lower bounds and universal upper
barriers across all six computational models:
1. **`NBP` & Acyclic `⊕BP` (Props. 6.2 & Thm. 6.4):** `Ω(n^{3/2} / log₂ n)` achieved by both
   `ED_n` (`k ≥ 3`) and `ISA_n` (`n ≥ 64`), and universally capped by `64 √2 · (n √n / log₂ n)`
   for every `f : BoolFn n` (`n ≥ 16`);
2. **`δ-LNBP` & Deterministic `BP` (Props. 7.2 & Thm. 7.4):** `Ω(Γ_{LNBP}(n, Δ(n)))` and
   `Ω(n² / log₂² n)` achieved by `ISA_n` (`n ≥ 32`), and universally capped by
   `364 · Γ_{LNBP}(n, δ)` and `728 · (n² / log₂² n)` for every `f : BoolFn n` (`n ≥ 8`);
3. **`δ-LNBF` & Full-Basis `BF` (Props. 8.2 & Thm. 8.4):**
   `Ω(max{n² / (2^{Δ(n)} log₂ n), n})` and `Ω(n² / log₂ n)` achieved by `ISA_n` (`n ≥ 32`), and
   universally capped by `720 · max{n² / (2^δ log₂ n), n}` and `720 · (n² / log₂ n)` for every
   `f : BoolFn n` (`n ≥ 8`). -/
theorem bgms16_headline_limits_and_barriers :
    ((∀ k : Nat, 3 ≤ k →
        let n := 2 ^ k * (2 * k)
        (1 / 16 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
          (neciporukLB nbpMeasure (edBalancedFn k) : ℝ) ∧
        (1 / 16 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
          (neciporukLB pbpMeasure (edBalancedFn k) : ℝ)) ∧
     (∀ n : Nat, 64 ≤ n →
        (1 / 1024 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
          (neciporukLB nbpMeasure (isaFamily n) : ℝ) ∧
        (1 / 1024 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ≤
          (neciporukLB pbpMeasure (isaFamily n) : ℝ)) ∧
     (∀ {n : Nat}, 16 ≤ n → ∀ f : BoolFn n,
        (neciporukLB nbpMeasure f : ℝ) ≤
          64 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)) ∧
        (neciporukLB pbpMeasure f : ℝ) ≤
          64 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt (n : ℝ) / Real.logb 2 (n : ℝ)))) ∧
    ((∀ (Δ : Nat → Nat) {n : Nat}, 32 ≤ n →
        (1 / 98304 : ℝ) * gammaLNBP (n : ℝ) (Δ n) ≤
          (neciporukLB (lnbpMeasure (Δ n)) (isaFamily n) : ℝ) ∧
        (1 / 98304 : ℝ) * ((n : ℝ) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 2) ≤
          (neciporukLB bpMeasure (isaFamily n) : ℝ)) ∧
     (∀ (δ : Nat) {n : Nat}, 8 ≤ n → ∀ f : BoolFn n,
        (neciporukLB (lnbpMeasure δ) f : ℝ) ≤ 364 * gammaLNBP (n : ℝ) δ ∧
        (neciporukLB bpMeasure f : ℝ) ≤ 728 * ((n : ℝ) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 2))) ∧
    ((∀ (Δ : Nat → Nat) {n : Nat}, 32 ≤ n →
        (1 / 2048 : ℝ) * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ (Δ n) * Real.logb 2 (n : ℝ))) (n : ℝ) ≤
          (neciporukLB (lnbfMeasure (Δ n)) (isaFamily n) : ℝ) ∧
        (1 / 2048 : ℝ) * ((n : ℝ) ^ 2 / Real.logb 2 (n : ℝ)) ≤
          (neciporukLB bfMeasure (isaFamily n) : ℝ)) ∧
     (∀ (δ : Nat) {n : Nat}, 8 ≤ n → ∀ f : BoolFn n,
        (neciporukLB (lnbfMeasure δ) f : ℝ) ≤
          720 * max ((n : ℝ) ^ 2 / ((2 : ℝ) ^ δ * Real.logb 2 (n : ℝ))) (n : ℝ) ∧
        (neciporukLB bfMeasure f : ℝ) ≤ 720 * ((n : ℝ) ^ 2 / Real.logb 2 (n : ℝ)))) :=
  ⟨⟨prop6_2_ed_isa_nbp_pbp_lb.1, prop6_2_ed_isa_nbp_pbp_lb.2,
    fun hn f => thm6_4_nbp_pbp_neciporuk_barrier hn f⟩,
   ⟨fun Δ _ hn => prop7_2_isa_lnbp_bp_lb Δ hn,
    fun δ _ hn f => thm7_4_lnbp_bp_neciporuk_barrier δ hn f⟩,
   ⟨fun Δ _ hn => prop8_2_isa_lnbf_bf_lb Δ hn,
    fun δ _ hn f => thm8_4_lnbf_bf_neciporuk_barrier δ hn f⟩⟩

/-- **Published Cross-Module Anchors Bridge (`bgms16_cross_module_anchors_bridge`):**
Connects the BGMS '16 formalization directly to the live `GR20` comparator/Nečiporuk core,
`KW93` span-program / `ModPBP` / `SymmetricBP` / Element-Distinctness lower-bound stack,
`FMP82` full-basis binary formula `B2Form` core, `Ajtai05` deterministic `BoolBP` core, and
unconditional `B2Circuit` gate-elimination / potential-barrier theorems. -/
theorem bgms16_cross_module_anchors_bridge :
    (type_of% @PNP.GR20NechiporukLowerBoundsAndModelsCore.parity_formula_vs_comparator_separation) ∧
    (type_of% @PNP.GR20NechiporukLowerBoundsAndModelsCore.DetBP.toCompCircuit_eval) ∧
    (type_of% @PNP.GR20NechiporukLowerBoundsAndModelsCore.monotone_cannot_compute_elemDistinct) ∧
    (type_of% @PNP.GR20NechiporukLowerBoundsAndModelsCore.parity_restriction_wire_resistance) ∧
    (type_of% @PNP.KarchmerWigderson93NeciporukEDLowerBound.ed_choose_le_numSubfunctions) ∧
    (type_of% @PNP.KarchmerWigderson93NeciporukEDLowerBound.kw93_ed_neciporuk_lb) ∧
    (type_of% @PNP.KarchmerWigderson93NeciporukEDLowerBound.kw93_ed_modPBP_neciporuk_lb) ∧
    (type_of% @PNP.KarchmerWigderson93NeciporukEDLowerBound.ed_sp_quadratic_ub) ∧
    (type_of% @PNP.KarchmerWigderson93NeciporukEDLowerBound.kw93_ed_minSPSize_sandwich) ∧
    (type_of% @PNP.KarchmerWigderson93ModPBPDetCore.ModPBP.pathCount_eq_pow_sum) ∧
    (type_of% @PNP.KarchmerWigderson93ModPBPDetCore.detModPBP_spec) ∧
    (type_of% @PNP.KarchmerWigderson93SpanModPLCore.modPBPToSP_spec) ∧
    (type_of% @PNP.KarchmerWigderson93SpanModPLCore.spToModPBP_spec) ∧
    (type_of% @PNP.KarchmerWigderson93SpanModPLCore.sp_poly_iff_modPL_poly) ∧
    (type_of% @PNP.KarchmerWigderson93SpanModPLCore.symBPToSP_spec) ∧
    (type_of% @PNP.KarchmerWigderson93SpanModPLCore.sl_poly_subset_parityL_poly) ∧
    (type_of% @PNP.FMP82FullBasisFormulaCore.parity_exact_b2_size) ∧
    (type_of% @PNP.Ajtai05BooleanBPCore.simultaneous_substitution_eval_eq) ∧
    (type_of% @PNP.Ajtai05BooleanBPCore.traceClass_embedded_rectangle) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.u2_parity_three_n_bound) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier) :=
  ⟨@PNP.GR20NechiporukLowerBoundsAndModelsCore.parity_formula_vs_comparator_separation,
   @PNP.GR20NechiporukLowerBoundsAndModelsCore.DetBP.toCompCircuit_eval,
   @PNP.GR20NechiporukLowerBoundsAndModelsCore.monotone_cannot_compute_elemDistinct,
   @PNP.GR20NechiporukLowerBoundsAndModelsCore.parity_restriction_wire_resistance,
   @PNP.KarchmerWigderson93NeciporukEDLowerBound.ed_choose_le_numSubfunctions,
   @PNP.KarchmerWigderson93NeciporukEDLowerBound.kw93_ed_neciporuk_lb,
   @PNP.KarchmerWigderson93NeciporukEDLowerBound.kw93_ed_modPBP_neciporuk_lb,
   @PNP.KarchmerWigderson93NeciporukEDLowerBound.ed_sp_quadratic_ub,
   @PNP.KarchmerWigderson93NeciporukEDLowerBound.kw93_ed_minSPSize_sandwich,
   @PNP.KarchmerWigderson93ModPBPDetCore.ModPBP.pathCount_eq_pow_sum,
   @PNP.KarchmerWigderson93ModPBPDetCore.detModPBP_spec,
   @PNP.KarchmerWigderson93SpanModPLCore.modPBPToSP_spec,
   @PNP.KarchmerWigderson93SpanModPLCore.spToModPBP_spec,
   @PNP.KarchmerWigderson93SpanModPLCore.sp_poly_iff_modPL_poly,
   @PNP.KarchmerWigderson93SpanModPLCore.symBPToSP_spec,
   @PNP.KarchmerWigderson93SpanModPLCore.sl_poly_subset_parityL_poly,
   @PNP.FMP82FullBasisFormulaCore.parity_exact_b2_size,
   @PNP.Ajtai05BooleanBPCore.simultaneous_substitution_eval_eq,
   @PNP.Ajtai05BooleanBPCore.traceClass_embedded_rectangle,
   @PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound,
   @PNP.NearMaxCircuitAndLinearBounds.u2_parity_three_n_bound,
   @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier,
   @PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier⟩

/-! ## Section 3: Constructive `Type 0` Clocked Deciders & `decide` Errata Witnesses -/

section Type0AndBarriers

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]
          cases wordBitBool idx w <;> rfl

private def isa11LeafBool (acc : Nat) : Bool :=
  let p : Nat := (acc / 16) % 2
  let s₀ : Nat := (acc / 8) % 2
  let s₁ : Nat := (acc / 4) % 2
  let d₀ : Nat := (acc / 2) % 2
  let d₁ : Nat := acc % 2
  let sec : Nat := if p == 1 then s₁ else s₀
  decide ((if sec == 1 then d₁ else d₀) = 1)

private def ed22LeafBool (acc : Nat) : Bool :=
  let a : Nat := (acc / 4) % 4
  let b : Nat := acc % 4
  decide (a ≠ b)

/-- Constructive `Type 0` Boolean decider on `Word` evaluating `ISA_{1,1}` (`5` bits:
`[p, s₀, s₁, d₀, d₁]`). -/
def isa11BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval isa11LeafBool 0 5 0 w

/-- Constructive `Type 0` Boolean decider on `Word` evaluating `ED_{2,2}` (`edBalancedFn 1`,
`4` bits: `[a₀, a₁, b₀, b₁]`). -/
def ed22BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval ed22LeafBool 0 4 0 w

/-- Concrete embedding of five bits into `Fin (isaLen 1 1) → Bool`. -/
def wordBitsToISA11 (b₀ b₁ b₂ b₃ b₄ : Bool) : Fin (isaLen 1 1) → Bool :=
  fun i => match i.val with
    | 0 => b₀
    | 1 => b₁
    | 2 => b₂
    | 3 => b₃
    | _ => b₄

/-- Concrete embedding of four bits into `Fin (edBalancedVars 1) → Bool`. -/
def wordBitsToED22 (a₀ a₁ b₀ b₁ : Bool) : Fin (edBalancedVars 1) → Bool :=
  fun i => match i.val with
    | 0 => a₀
    | 1 => a₁
    | 2 => b₀
    | _ => b₁

private def bool4All : List (Bool × Bool × Bool × Bool) :=
  ([false, true] : List Bool).flatMap fun a₀ =>
    ([false, true] : List Bool).flatMap fun a₁ =>
      ([false, true] : List Bool).flatMap fun b₀ =>
        ([false, true] : List Bool).map fun b₁ => (a₀, a₁, b₀, b₁)

private def bool5All : List (Bool × Bool × Bool × Bool × Bool) :=
  ([false, true] : List Bool).flatMap fun b₀ =>
    bool4All.map fun p => (b₀, p.1, p.2.1, p.2.2.1, p.2.2.2)

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for both
`isa11BitWord` and `ed22BitWord` (zero `OracleRAM`). -/
theorem bgms16_type0_deciders_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isa11BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [isa11BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [isa11BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ed22BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ed22BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ed22BitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isa11BitWord w]) :=
    core_bitTreeEval isa11LeafBool 0 5 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ed22BitWord w]) :=
    core_bitTreeEval ed22LeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- Kernel-checked `decide` & exact witnesses spanning `Type 0` agreement and `[BGMS16-E1..E5]`:
1. Exact pointwise agreement of `isa11BitWord` with `isaFn 1 1` across all `32` 5-bit inputs
   (`16` accepting) and `ed22BitWord` with `edBalancedFn 1` across all `16` 4-bit inputs
   (`12` accepting);
2. **`[BGMS16-E1]`:** Three `decide` refutations (`bgms16E1ProgA/B/C`) of BGMS '16's broken
   set-union `⊕BP` start-collapse;
3. **`[BGMS16-E2]`:** Refutation of `x₀ = 2^8` in Theorem 6.4 (`√8 < log₂ 8`, `√15 < log₂ 15`);
4. **`[BGMS16-E3]`:** Refutation of raw `bNBPRaw 4 = 0` via `bStep3 4 = 1`;
5. **`[BGMS16-E4]` & `[BGMS16-E5]`:** `k = 1` `ED_4` exact subfunction count `4 ≠ C(4,1)+1 = 5`,
   and Lemma 2.7 strict-inequality counterexamples at `δ = 0` (`m = 2`) and `m = 1` (`δ = 1`). -/
theorem bgms16_type0_and_errata_witnesses :
    (∀ b₀ b₁ b₂ b₃ b₄ : Bool,
      isa11BitWord [b₀, b₁, b₂, b₃, b₄] = isaFn 1 1 (wordBitsToISA11 b₀ b₁ b₂ b₃ b₄)) ∧
    (∀ a₀ a₁ b₀ b₁ : Bool,
      ed22BitWord [a₀, a₁, b₀, b₁] = edBalancedFn 1 (wordBitsToED22 a₀ a₁ b₀ b₁)) ∧
    ((bool5All.filter fun p => isa11BitWord [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]).length = 16 ∧
     (bool4All.filter fun p => ed22BitWord [p.1, p.2.1, p.2.2.1, p.2.2.2]).length = 12) ∧
    (bgms16E1ProgA.evalPBP (fun _ => true) ≠ bgms16E1ProgA_brokenCollapse.evalPBP (fun _ => true) ∧
     bgms16E1ProgB.evalPBP (fun i => if i.val = 0 then false else true) ≠
       bgms16E1ProgB_brokenCollapse.evalPBP (fun _ => false) ∧
     bgms16E1ProgC.evalPBP (fun _ => true) ≠ bgms16E1ProgC_brokenCollapse.evalPBP (fun _ => true)) ∧
    (Real.sqrt 8 < Real.logb 2 8 ∧ Real.sqrt 15 < Real.logb 2 15) ∧
    (bNBPRaw 4 = 0 ∧ bStep3 4 = 1 ∧ ∀ C : ℝ, ¬ ((bStep3 4 : ℝ) ≤ C * (bNBPRaw 4 : ℝ))) ∧
    (subfuncCount (edBalancedFn 1) (edBlock 2 2 ⟨0, by decide⟩) = 4 ∧
     subfuncCount (edBalancedFn 1) (edBlock 2 2 ⟨0, by decide⟩) ≠ Nat.choose (2 ^ 2) 1 + 1) ∧
    (hammingBallVol 2 (2 ^ 0) - 1 = 2 ^ (2 ^ 0) ∧
     hammingBallVol 1 (2 ^ 1) - 1 = 1 ^ (2 ^ 1)) := by
  refine ⟨fun b₀ b₁ b₂ b₃ b₄ => ?_, fun a₀ a₁ b₀ b₁ => ?_,
    ⟨by decide, by decide⟩,
    ⟨bgms16_e1_pbp_refutation_A.2.2.2.2.2.2,
     by rw [bgms16_e1_pbp_refutation_B.2.1, bgms16_e1_pbp_refutation_B.2.2.2.1]; decide,
     by rw [bgms16_e1_pbp_refutation_C.2.2.1, bgms16_e1_pbp_refutation_C.2.2.2]; decide⟩,
    bgms16_e2_thm6_4_x0_refutations,
    ⟨bgms16_e3_bNBPRaw_refutation_at_4.1, bgms16_e3_bNBPRaw_refutation_at_4.2.1,
     bgms16_e3_bNBPRaw_refutation_at_4.2.2⟩,
    ⟨bgms16_e4_lemma2_4_k1_refutation.1, bgms16_e4_lemma2_4_k1_refutation.2.2⟩,
    ⟨bgms16_e5_lemma2_7_strict_refutation.1.1, bgms16_e5_lemma2_7_strict_refutation.2.1⟩⟩
  · cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
  · cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> decide

/-! ## Section 4: Peano-Free Four-Barrier Fence, Master Atlas, & Isolated Capstone -/

/-- **Peano-Free Four-Barrier Fence & `Type 0` Lattice Bridge
(`bgms16_four_barriers_and_type0_peano_free`):**
Couples the constructive `Type 0` clocked `ISA_{1,1}` / `ED_{2,2}` deciders, `[BGMS16-E1..E5]`
witnesses, and `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis` with relativization /
algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`),
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability (`PichVTC0AndVNC1Unprovability`), and
choice-free constructive separations
(`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`), with zero
`Peano` consistency assumptions. -/
theorem bgms16_four_barriers_and_type0_peano_free :
    (type_of% @bgms16_type0_deciders_clocked_polytime) ∧
    (type_of% @bgms16_type0_and_errata_witnesses) ∧
    (type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@bgms16_type0_deciders_clocked_polytime,
   @bgms16_type0_and_errata_witnesses,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-- Master **BGMS '16 Abstract Nečiporuk Lower Bound Method & Nondeterministic/Formula Limits
Package** uniting Modules 1–3, flat headline limits, published cross-module anchors, `Type 0`
clocked `BMPolyTimeFn` deciders + `[BGMS16-E1..E5]` errata witnesses, and the Peano-free
four-barrier fence. -/
structure BGMS16AbstractNeciporukLimitsPackage : Prop where
  -- Module 1 (Sections 2 & 4, `[BGMS16-E2, E4, E5]`, abstract Nečiporuk meta-barrier).
  module1AbstractMeta : type_of% @bgms16_module1_abstract_meta_core
  -- Module 2 (`VertexNBP`/`BoolBP`/`B2Form` models, odd/even `Lemma 3.5`, `Lemma 5.2`, `Thm. 5.1`).
  module2ISAConstructions : type_of% @bgms16_module2_isa_constructions_core
  -- Module 3 (Sections 3, 6, 7, 8, `[BGMS16-E1, E3, E6]` transfer-matrix & barrier theorems).
  module3LimitsAndBarriers : type_of% @bgms16_module3_limits_and_barriers_core
  -- Flat headline limits across `NBP`, `⊕BP`, `δ-LNBP`, `BP`, `δ-LNBF`, and `BF`.
  headline : type_of% @bgms16_headline_limits_and_barriers
  -- Published anchors (`GR20`, `KW93`, `FMP82`, `Ajtai05`, `NearMaxCircuitAndLinearBounds`).
  crossModuleAnchors : type_of% @bgms16_cross_module_anchors_bridge
  -- Constructive `Type 0` clocked deciders, errata witnesses, and Peano-free 4-barrier fence.
  type0AndBarriersPeanoFree : type_of% @bgms16_four_barriers_and_type0_peano_free

/-- **Peano-Free Master Atlas (`bgms16_abstract_neciporuk_limits_peano_free_atlas`):**
Constructive witness of `BGMS16AbstractNeciporukLimitsPackage` over standard Lean foundations
with zero Peano consistency assumption. -/
theorem bgms16_abstract_neciporuk_limits_peano_free_atlas :
    BGMS16AbstractNeciporukLimitsPackage where
  module1AbstractMeta := bgms16_module1_abstract_meta_core
  module2ISAConstructions := bgms16_module2_isa_constructions_core
  module3LimitsAndBarriers := bgms16_module3_limits_and_barriers_core
  headline := bgms16_headline_limits_and_barriers
  crossModuleAnchors := bgms16_cross_module_anchors_bridge
  type0AndBarriersPeanoFree := bgms16_four_barriers_and_type0_peano_free

/-- **Isolated Peano-Consistent Grand Capstone
(`bgms16_abstract_neciporuk_limits_grand_capstone`):**
The **sole** theorem in the BGMS '16 formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`BGMS16AbstractNeciporukLimitsPackage` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bgms16_abstract_neciporuk_limits_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BGMS16AbstractNeciporukLimitsPackage ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨bgms16_abstract_neciporuk_limits_peano_free_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BGMS16AbstractNeciporukLimitsAtlas
