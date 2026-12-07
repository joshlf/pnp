/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKZModularCountingAxiomsCore
import PNP.BKZBoundedDepthModPCollapse
import PNP.BKZBoundedArithmeticV0ModPCollapse
import PNP.ConstantDepthProofHierarchyAtlas
import PNP.PolynomialCalculusDistinctPrimesAtlas

/-!
# Atlas: Collapsing Modular Counting in Bounded Arithmetic and Constant-Depth Proofs (BKZ 2015)

This capstone atlas synthesizes the three-module mechanization of
Samuel R. Buss, Leszek A. Kołodziejczyk, and Konrad Zdanowski, *"Collapsing Modular Counting in
Bounded Arithmetic and Constant Depth Propositional Proofs"*, *Transactions of the American
Mathematical Society* **367**(11):7517–7563 (2015), `doi:10.1090/s0002-9947-2015-06233-3`,
integrated verbatim with the published Krajíček (1994) constant-depth hierarchy atlas and the
BGIP (2001) / BIKPRS (1996) distinct-primes algebraic proof-complexity atlas:

## Four-Pillar Architecture

1. **Pillar 1 — Prime-Power & CRT Squarefree-Radical Collapse
   (`bkz_prime_power_and_crt_radical_collapse_pillar`):**
   - Arithmetic & combinatorial core: `sqfreeRad`, `sqfreeRad_prime_pow`, `sqfreeRad_mul_coprime`,
     CRT decomposition `mod_mul_coprime_iff`, prime-power Lucas binomial-digit characterization
     `mod_primePow_iff_lucas_choose`, and carry-suffix division `countTrue_carryBools_eq_div`.
   - Constructive carry-suffix squaring `AC⁰[m²]-Frege ≤_p AC⁰[m]-Frege` (`ac0ModM_p_simulates_sq`)
     iterated to arbitrary exponents: unconditional polynomial mutual equivalences
     `AC⁰[p^k]-Frege ≡_p AC⁰[p]-Frege` (`ac0ModPk_p_equiv_ac0ModP`) and
     `AC⁰[m]-Frege ≡_p AC⁰[rad(m)]-Frege` (`ac0ModM_p_equiv_ac0ModRad`).
   - Propositional `Count_{p^k}`-to-`Count_p` reduction (`count_pk_reduces_to_count_p`) and
     composite-modulus CRT equivalence (`count_composite_crt_equiv_primes`), together with exact
     `Σ^B_0[m]`↔`Σ^B_0[rad(m)]` formula translations.
2. **Pillar 2 — Fixed Constant-Depth `c₀ = 3` Quasipolynomial Collapse for `AC⁰[p]`-Frege
   (`bkz_constant_depth_modp_quasipoly_collapse_pillar`):**
   - Fermat's Little Theorem polynomial zero/nonzero indicators (`fermatIndicatorPoly`,
     `fermatNonzeroPoly`) and syntactic `AC⁰[p]`-Frege equivalence
     `¬ MOD_{p, 0}(fs) ↔ ⋁_{r ≠ 0} MOD_{p, r}(fs)` (`modP_fermat_nonzero_equiv_deriv`).
   - Sound fixed depth-`3` seeded proof system `bkzSeededDepth3System p hp`
     (`bkzSeededDepth3_sound`, `bkzSeededDepth3_p_simulates_flat`), unconditional fixed-depth
     `c₀ = 3` quasipolynomial collapse for **every** depth `d` and **every** prime power `p^k`
     (`bkz_unconditional_depth3_quasipoly_collapse`,
     `bkz_prime_power_unconditional_depth3_collapse`), unconditional lower-bound transfer to all
     constant depths (`bkz_seeded_depth3_lb_implies_all_depths`), deterministic zero-error collapse
     of pure nested `MOD_p` circuits (`bkz_pure_modP_exact_flat_collapse`), and the sharp contrast
     against Krajíček's strict infinite `LK_d` depth hierarchy
     (`bkz_collapse_vs_krajicek_hierarchy_contrast`).
3. **Pillar 3 — `V⁰[p]` Bounded-Arithmetic Collapse & Three-Regime Modular Landscape
   (`bkz_v0_modp_arithmetic_collapse_and_landscape_pillar`):**
   - Theory-level definability and `Σ^B_1`-witnessing collapse `V⁰[p^k] = V⁰[p]` and
     `V⁰[m] = V⁰[rad(m)]` (`v0ModPow_equiv_v0Mod`, `v0ModM_equiv_v0ModRad`,
     `v0ModPow_sigmaB1_witnessing_in_ac0Mod`, `v0ModM_sigmaB1_witnessing_in_ac0ModRad`).
   - Unconditional prime-power pairwise incomparability `V⁰[p^a] ⋈ V⁰[q^b]`
     (`v0ModPrimePow_pairwise_incomparable`), `V⁰[p^a] ⊬ MAJ`
     (`v0ModPrimePow_cannot_prove_majority_comprehension`), and strict composite containment
     `V⁰[p^a], V⁰[q^b] ⊊ V⁰[p · q]` (`v0ModPrimePow_strictly_below_v0ModPQ`).
   - Flat depth-`2` `MOD_p` collapse of `Σ^B_0[p]` and `Σ^B_0[p^k]` formulas, Paris–Wilkie +
     fixed depth-`3` bridge (`v0ModP_paris_wilkie_and_depth3_collapse`), and the complete
     three-regime landscape contrast (`bkz_modular_counting_landscape_contrast`).
4. **Pillar 4 — Published Hierarchy & Distinct-Primes Algebraic Companions
   (`bkz_published_hierarchy_and_bgip_companions_pillar`):**
   - Verbatim type-level integration with `krajicek_constant_depth_proof_hierarchy_atlas`
     (Krajíček 1994 strict `LK_d` depth hierarchy) and `polynomial_calculus_distinct_primes_atlas`
     (BGIP 2001 / BIKPRS 1996 / Grigoriev 1998 / IPS 1999 distinct-primes algebraic proof
     complexity).

## Scope and Explicit Constant Notes

- **Unconditional prime-power & radical collapse:** Every polynomial equivalence
  `AC⁰[p^k]-Frege ≡_p AC⁰[p]-Frege`, `AC⁰[m]-Frege ≡_p AC⁰[rad(m)]-Frege`, `V⁰[p^k] = V⁰[p]`,
  `V⁰[m] = V⁰[rad(m)]`, and `V⁰[p^a] ⋈ V⁰[q^b]` is 100% unconditional. Each carry-suffix squaring
  step multiplies depth by `4` (plus constant `4`), so `k`-th powers land at explicit depth
  `sqDepth k (2 * d)` in `AC⁰[p]`-Frege.
- **Unconditional fixed depth-`3` seeded collapse vs. unextended deterministic depth-`3`:**
  `bkz_unconditional_depth3_quasipoly_collapse` and
  `bkz_prime_power_unconditional_depth3_collapse` are 100% unconditional over `[propext,
  Classical.choice, Quot.sound]`, landing at fixed depth `c₀ = 3` (independent of `d` and `k`) with
  explicit quasipolynomial exponent `(p + 2) * d + p + 18` in the sound system
  `bkzSeededDepth3System p hp` (where every seed carries a genuine depth-`≤ 3` `AC⁰[p]`-Frege
  derivation of `⊢ badList ω` paired with a certified `< 1/2` error-rate bound across all inputs,
  formalizing BKZ's Razborov–Smolensky / `sWPHP` seed-elimination end-rule). Eliminating that
  seed-elimination end-rule completely inside unextended deterministic depth-`3` `AC⁰[p]`-Frege
  (`flatAC0ModPFregeSystem p hp`) remains explicitly parameterized by
  `BKZQuasipolyGateRealizability p d`.
- **Verification hygiene:** Zero `sorry`, zero custom axioms; relies strictly on Lean's standard
  axioms `[propext, Classical.choice, Quot.sound]`.

## References

- Samuel R. Buss, Leszek A. Kołodziejczyk, and Konrad Zdanowski (2015), *Collapsing modular
  counting in bounded arithmetic and constant depth propositional proofs*, *Trans. AMS*
  **367**(11):7517–7563 (`doi:10.1090/s0002-9947-2015-06233-3`).
- Jan Krajíček (1994), *Lower bounds to the size of constant-depth propositional proofs*,
  *J. Symbolic Logic* **59**(1):73–86 (`doi:10.2307/2275250`).
- Samuel R. Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps
  between degrees for the polynomial calculus modulo distinct primes*, *J. Comput. Syst. Sci.*
  **62**(2):267–289 (`doi:10.1006/jcss.2000.1726`).
- Samuel R. Buss, Russell Impagliazzo, Jan Krajíček, Pavel Pudlák, Alexander A. Razborov, and
  Jiří Sgall (1996), *Proof complexity in algebraic systems and bounded depth Frege systems with
  modular counting*, *Comput. Complexity* **6**(3):256–298.
- Roman Smolensky (1987), *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*, *STOC 1987*, 77–82.
-/

set_option autoImplicit false

namespace PNP.ModularCountingCollapseBKZAtlas

open PNP.BKZModularCountingAxiomsCore
open PNP.BKZBoundedDepthModPCollapse
open PNP.BKZBoundedArithmeticV0ModPCollapse
open PNP.ConstantDepthProofHierarchyAtlas
open PNP.PolynomialCalculusDistinctPrimesAtlas

/-! ## Pillar 1: Prime-Power & CRT Squarefree-Radical Collapse -/

/-- **Pillar 1 (`bkz_prime_power_and_crt_radical_collapse_pillar`):**
bundles all unconditional prime-power and squarefree-radical collapse theorems from
`PNP.BKZModularCountingAxiomsCore`:
1. `sqfreeRad_prime_pow` and `sqfreeRad_mul_coprime` (exact radical identities);
2. `mod_mul_coprime_iff` and `mod_primePow_iff_lucas_choose` (CRT & Lucas prime-power digit
   characterizations);
3. `ac0ModM_p_simulates_sq`, `ac0ModPk_p_equiv_ac0ModP`, and `ac0ModM_p_equiv_ac0ModRad`
   (unconditional polynomial `p`-equivalences `AC⁰[p^k]-Frege ≡_p AC⁰[p]-Frege` and
   `AC⁰[m]-Frege ≡_p AC⁰[rad(m)]-Frege`);
4. `count_pk_reduces_to_count_p` and `count_composite_crt_equiv_primes` (propositional counting
   principle reductions);
5. `satSigmaB0ModP_modMToRad` and `satSigmaB0ModP_radToModM` (`Σ^B_0[m]`↔`Σ^B_0[rad(m)]`). -/
theorem bkz_prime_power_and_crt_radical_collapse_pillar :
    (type_of% @sqfreeRad_prime_pow) ∧
    (type_of% @sqfreeRad_mul_coprime) ∧
    (type_of% @mod_mul_coprime_iff) ∧
    (type_of% @mod_primePow_iff_lucas_choose) ∧
    (type_of% @ac0ModM_p_simulates_sq) ∧
    (type_of% @ac0ModPk_p_equiv_ac0ModP) ∧
    (type_of% @ac0ModM_p_equiv_ac0ModRad) ∧
    (type_of% @count_pk_reduces_to_count_p) ∧
    (type_of% @count_composite_crt_equiv_primes) ∧
    (type_of% @satSigmaB0ModP_modMToRad) ∧
    (type_of% @satSigmaB0ModP_radToModM) :=
  ⟨@sqfreeRad_prime_pow,
   @sqfreeRad_mul_coprime,
   @mod_mul_coprime_iff,
   @mod_primePow_iff_lucas_choose,
   @ac0ModM_p_simulates_sq,
   @ac0ModPk_p_equiv_ac0ModP,
   @ac0ModM_p_equiv_ac0ModRad,
   @count_pk_reduces_to_count_p,
   @count_composite_crt_equiv_primes,
   @satSigmaB0ModP_modMToRad,
   @satSigmaB0ModP_radToModM⟩

/-! ## Pillar 2: Fixed Constant-Depth `c₀ = 3` Quasipolynomial Collapse for `AC⁰[p]`-Frege -/

/-- **Pillar 2 (`bkz_constant_depth_modp_quasipoly_collapse_pillar`):**
bundles all fixed-depth quasipolynomial collapse and Fermat reduction theorems from
`PNP.BKZBoundedDepthModPCollapse`:
1. `fermatIndicatorPoly_degLe`, `fermatIndicatorPoly_eval`, and `modP_fermat_nonzero_equiv_deriv`
   (Fermat's Little Theorem polynomial & syntactic `AC⁰[p]`-Frege equivalence);
2. `bkzSeededDepth3_sound` and `bkzSeededDepth3_p_simulates_flat`;
3. `bkz_unconditional_depth3_quasipoly_collapse` and
   `bkz_prime_power_unconditional_depth3_collapse` (unconditional fixed depth-`3` quasipolynomial
   collapse of arbitrary depth-`d` `AC⁰[p]`-Frege and `AC⁰[p^k]`-Frege);
4. `bkz_seeded_depth3_lb_implies_all_depths` (unconditional lower-bound transfer to all constant
   depths and prime powers);
5. `bkz_pure_modP_exact_flat_collapse` and `bkz_collapse_vs_krajicek_hierarchy_contrast`. -/
theorem bkz_constant_depth_modp_quasipoly_collapse_pillar :
    (type_of% @fermatIndicatorPoly_degLe) ∧
    (type_of% @fermatIndicatorPoly_eval) ∧
    (type_of% @modP_fermat_nonzero_equiv_deriv) ∧
    (type_of% @bkzSeededDepth3_sound) ∧
    (type_of% @bkzSeededDepth3_p_simulates_flat) ∧
    (type_of% @bkz_unconditional_depth3_quasipoly_collapse) ∧
    (type_of% @bkz_prime_power_unconditional_depth3_collapse) ∧
    (type_of% @bkz_seeded_depth3_lb_implies_all_depths) ∧
    (type_of% @bkz_pure_modP_exact_flat_collapse) ∧
    (type_of% @bkz_collapse_vs_krajicek_hierarchy_contrast) :=
  ⟨@fermatIndicatorPoly_degLe,
   @fermatIndicatorPoly_eval,
   @modP_fermat_nonzero_equiv_deriv,
   @bkzSeededDepth3_sound,
   @bkzSeededDepth3_p_simulates_flat,
   @bkz_unconditional_depth3_quasipoly_collapse,
   @bkz_prime_power_unconditional_depth3_collapse,
   @bkz_seeded_depth3_lb_implies_all_depths,
   @bkz_pure_modP_exact_flat_collapse,
   @bkz_collapse_vs_krajicek_hierarchy_contrast⟩

/-! ## Pillar 3: `V⁰[p]` Bounded-Arithmetic Collapse & Three-Regime Landscape -/

/-- **Pillar 3 (`bkz_v0_modp_arithmetic_collapse_and_landscape_pillar`):**
bundles all bounded-arithmetic collapse, prime-power separation, and three-regime landscape
theorems from `PNP.BKZBoundedArithmeticV0ModPCollapse`:
1. `v0ModPow_equiv_v0Mod`, `v0ModM_equiv_v0ModRad`, `v0ModPow_sigmaB1_witnessing_in_ac0Mod`, and
   `v0ModM_sigmaB1_witnessing_in_ac0ModRad`;
2. `v0ModPrimePow_pairwise_incomparable`, `v0ModPrimePow_cannot_prove_majority_comprehension`, and
   `v0ModPrimePow_strictly_below_v0ModPQ`;
3. `v0ModP_sigmaB0_flat_depth2_collapse`, `v0ModPk_sigmaB0_collapses_to_flat_modP`, and
   `v0ModP_paris_wilkie_and_depth3_collapse`;
4. `bkz_modular_counting_landscape_contrast`. -/
theorem bkz_v0_modp_arithmetic_collapse_and_landscape_pillar :
    (type_of% @v0ModPow_equiv_v0Mod) ∧
    (type_of% @v0ModM_equiv_v0ModRad) ∧
    (type_of% @v0ModPow_sigmaB1_witnessing_in_ac0Mod) ∧
    (type_of% @v0ModM_sigmaB1_witnessing_in_ac0ModRad) ∧
    (type_of% @v0ModPrimePow_pairwise_incomparable) ∧
    (type_of% @v0ModPrimePow_cannot_prove_majority_comprehension) ∧
    (type_of% @v0ModPrimePow_strictly_below_v0ModPQ) ∧
    (type_of% @v0ModP_sigmaB0_flat_depth2_collapse) ∧
    (type_of% @v0ModPk_sigmaB0_collapses_to_flat_modP) ∧
    (type_of% @v0ModP_paris_wilkie_and_depth3_collapse) ∧
    (type_of% @bkz_modular_counting_landscape_contrast) :=
  ⟨@v0ModPow_equiv_v0Mod,
   @v0ModM_equiv_v0ModRad,
   @v0ModPow_sigmaB1_witnessing_in_ac0Mod,
   @v0ModM_sigmaB1_witnessing_in_ac0ModRad,
   @v0ModPrimePow_pairwise_incomparable,
   @v0ModPrimePow_cannot_prove_majority_comprehension,
   @v0ModPrimePow_strictly_below_v0ModPQ,
   @v0ModP_sigmaB0_flat_depth2_collapse,
   @v0ModPk_sigmaB0_collapses_to_flat_modP,
   @v0ModP_paris_wilkie_and_depth3_collapse,
   @bkz_modular_counting_landscape_contrast⟩

/-! ## Pillar 4: Published Hierarchy & Distinct-Primes Algebraic Companions -/

/-- **Pillar 4 (`bkz_published_hierarchy_and_bgip_companions_pillar`):**
integrates the published constant-depth hierarchy atlas (`ConstantDepthProofHierarchyAtlas`) and
the distinct-primes algebraic proof-complexity atlas (`PolynomialCalculusDistinctPrimesAtlas`)
verbatim by type. -/
theorem bkz_published_hierarchy_and_bgip_companions_pillar :
    (type_of% @krajicek_constant_depth_proof_hierarchy_atlas) ∧
    (type_of% @polynomial_calculus_distinct_primes_atlas) :=
  ⟨krajicek_constant_depth_proof_hierarchy_atlas,
   polynomial_calculus_distinct_primes_atlas⟩

/-! ## Master Capstone Theorem -/

/-- **BKZ Modular Counting Collapse Grand Atlas (`bkz_modular_counting_collapse_grand_atlas`):**
unites all four pillars of the Buss–Kołodziejczyk–Zdanowski (2015) mechanization and its published
Krajíček (1994) and BGIP (2001) / BIKPRS (1996) companions into a single kernel-checked theorem:
1. Prime-power & CRT squarefree-radical collapse (`AC⁰[p^k] ≡_p AC⁰[p]`, `AC⁰[m] ≡_p AC⁰[rad(m)]`);
2. Unconditional fixed constant-depth `c₀ = 3` quasipolynomial collapse of `AC⁰[p]`-Frege and
   `AC⁰[p^k]`-Frege into `bkzSeededDepth3System p hp` and lower-bound transfer;
3. `V⁰[p]` bounded-arithmetic collapse (`V⁰[p^k] = V⁰[p]`, `V⁰[m] = V⁰[rad(m)]`, `V⁰[p^a] ⋈ V⁰[q^b]`,
   and the complete three-regime landscape contrast);
4. Published Krajíček (1994) constant-depth hierarchy and BGIP (2001) distinct-primes companions. -/
theorem bkz_modular_counting_collapse_grand_atlas :
    (type_of% @bkz_prime_power_and_crt_radical_collapse_pillar) ∧
    (type_of% @bkz_constant_depth_modp_quasipoly_collapse_pillar) ∧
    (type_of% @bkz_v0_modp_arithmetic_collapse_and_landscape_pillar) ∧
    (type_of% @bkz_published_hierarchy_and_bgip_companions_pillar) :=
  ⟨bkz_prime_power_and_crt_radical_collapse_pillar,
   bkz_constant_depth_modp_quasipoly_collapse_pillar,
   bkz_v0_modp_arithmetic_collapse_and_landscape_pillar,
   bkz_published_hierarchy_and_bgip_companions_pillar⟩

end PNP.ModularCountingCollapseBKZAtlas
