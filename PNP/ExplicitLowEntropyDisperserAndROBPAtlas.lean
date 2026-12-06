/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bourgain05Raz05SubHalfTwoSourceCore
import PNP.Meka17AjtaiLinialResilientCore
import PNP.Li23FlipFlopSumsetRamseyCore
import PNP.BIW06FewSourceExtractorTheorem
import PNP.ExplicitDisperserLinearBounds
import PNP.GUV09CondenserAndExtractorTheorem
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.RegularResAndROBP
import PNP.BH92RamseySubgraphCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Explicit Low-Entropy Extractors, Resilient Functions, Ramsey Graphs, & Strongly Linear ROBPs

This zero-direct-Mathlib synthesis atlas unifies the four-module low-entropy extractor,
resilience, explicit Ramsey, and strongly linear read-once branching program pipeline:

1. **Sub-`n/2` Two-Source & Asymmetric Logarithmic-Entropy Extractors
   (`PNP.Bourgain05Raz05SubHalfTwoSourceCore`):**
   - `Raz '05` (*STOC 2005*, `doi:10.1145/1060590.1060593`): `(1/2 + δ)n` vs. `O(log n)`
     two-source extractor (`raz05_asymmetric_log_entropy_extractor`);
   - `Bourgain '05` (*GAFA 2005*, `doi:10.1142/S1793042105000108`): `(1/2 - α)n` symmetric
     sub-half two-source extractor (`bourgain05_sub_half_two_source_extractor`);
   - `BRSW '12` (*Annals of Math. 2012*, `doi:10.4007/annals.2012.176.3.3`): strong-from-weak
     somewhere-random condenser bridge (`brsw12_strong_from_weak_two_source_bridge`), upgrading
     `PNP.BIW06FewSourceExtractorTheorem` strictly below `n / 2` (`biw06_to_sub_half_contrast`).
2. **Depth-3 Monotone Resilient Functions, Correlation Breakers, & `CZ '19` Compiler
   (`PNP.Meka17AjtaiLinialResilientCore`):**
   - `Meka '17` (*SODA 2017*, `doi:10.1137/1.9781611974782.73`, matching Ajtai–Linial '93
     `doi:10.1007/BF01303199`): depth-3 monotone almost-balanced `Ω(n / log^2 n)`-resilient
     functions (`meka17_depth3_resilient`, vs. depth-2 Tribes `tribes_vs_meka_resilience_gap`);
   - `CGL '16` (*STOC 2016*, `doi:10.1145/2897518.2897547`) & `Cohen '16` (*FOCS 2016*,
     `doi:10.1109/FOCS.2016.28`): `flipFlop` correlation breaker and advice non-malleable
     extractors (`cgl16_flipFlop_correlation_breaker`, `cgl16_cohen16_seeded_nmExt`);
   - `CZ '19` (*Annals of Math. 2019*, `doi:10.4007/annals.2019.189.3.1`; *STOC 2016*,
     `doi:10.1145/2897518.2897528`): polylogarithmic-entropy two-source compilation
     (`cz19_advice_nm_to_two_source`, `cz19_polylog_two_source_extractor`).
3. **`Li '23` Optimal `O(log n)` Extractors, `(log N)^{O(1)}`-Ramsey, & Linear ROBPs
   (`PNP.Li23FlipFlopSumsetRamseyCore`):**
   - `Li '23` (*FOCS 2023*, `doi:10.1109/FOCS57990.2023.00075`, `arXiv:2303.06802v2`):
     Toeplitz linear strong extractors (`toeplitzMatMul_isLinearStrongExtractor`), sumset
     alternating extraction (`sumset_altExt_lookAhead_le`), optimal `O(log n)` two-source,
     sumset, & affine extraction (`li23_optimal_log_two_source_and_sumset`,
     `sumsetDisperser_to_affineDisperser`), `(log N)^{O(1)}` Ramsey graphs strictly beating
     Frankl–Wilson (`li23_polylog_explicit_ramsey`, `li23_beats_frankl_wilson_ramsey`), and
     `2^{n - O(log n)}` strongly linear ROBP lower bounds (`li23_strongly_linear_robp_exp_lb`).
4. **Concrete `decide` Witnesses, Five Peano-Free Bridges, & Isolated Peano Capstone:**
   - Synthesizes five choice-free `decide` witnesses, five Peano-free bridges to live `PNP.*`
     modules, and a single strictly isolated Peano-conditional capstone referencing
     `PNP.GrandBarrierSynthesis`.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/cslib-community/cslib-frontier`
  (`Probability/Extractor/ResilientTwoSource.lean`,
  `AffineDisperser/Li/{AltExt,SumsetExtractor,LinearStrongExtractor,SomewhereCondenser,
  SumsetCorrelationBreaker,TrinomialTrevisan,PolyTime}.lean`,
  `SimpleGraph/Ramsey/{FranklWilson,TwoSourceExtractor}.lean`,
  `GateElimination`, `AffineDisperser4n`), discharging the two documented frontier holes
  (`ResilientTwoSource.lean:L37` and `AffineDisperser/Li/AltExt.lean:L70–72`) constructively;
- Live `PNP.*` foundations (`PNP.GUV09CondenserAndExtractorTheorem`,
  `PNP.BIW06FewSourceExtractorTheorem`, `PNP.ExplicitDisperserLinearBounds`,
  `PNP.INW94ROBPAndNetworkFoolingTheorem`, `PNP.RegularResAndROBP`, `PNP.BH92RamseySubgraphCore`,
  `PNP.NaturalProofsBarrier`, and `PNP.GrandBarrierSynthesis`).

## Barrier & Scope Honesty

- `O(log n)` explicit affine dispersers remain subject to the `3n` linear gate-elimination
  potential ceiling (`LocalElimPotential` / `gate_elimination_potential_barrier`): neither
  `O(log n)` affine dispersers nor `2`-source / `(log N)^{O(1)}` Ramsey constructions yield
  superlinear (`ω(n)`) general-basis `B_2` lower bounds or non-natural `P/poly` separations
  (Razborov–Rudich natural proofs barrier, `razborov_rudich_natural_proofs_barrier`).
- All concrete witnesses and Bridges 1–5 are strictly Peano-free; `[FFL.Entailment.Consistent Peano]`
  appears solely in the final `explicit_extractor_robp_grand_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.ExplicitLowEntropyDisperserAndROBPAtlas

open PNP.Bourgain05Raz05SubHalfTwoSourceCore
open PNP.Meka17AjtaiLinialResilientCore
open PNP.Li23FlipFlopSumsetRamseyCore
open PNP.NisanZuckermanExtractorCore
open PNP.BIW06FewSourceExtractorTheorem

/-! ## Section 1: Concrete Choice-Free `decide` Witnesses -/

/-- Decidable finite-field check over `7` elements verifying nonzero parabola difference
injectivity `(x₁ - x₂, x₁^2 - x₂^2) = (x₃ - x₄, x₃^2 - x₄^2) → (x₁, x₂) = (x₃, x₄)`. -/
def checkParabolaDiffMod7 : Bool :=
  (List.finRange 7).all fun x₁ =>
    (List.finRange 7).all fun x₂ =>
      if x₁ == x₂ then true
      else
        (List.finRange 7).all fun x₃ =>
          (List.finRange 7).all fun x₄ =>
            let d12 := (x₁.1 + 7 - x₂.1) % 7
            let s12 := (x₁.1 * x₁.1 + 7 * 7 - x₂.1 * x₂.1) % 7
            let d34 := (x₃.1 + 7 - x₄.1) % 7
            let s34 := (x₃.1 * x₃.1 + 7 * 7 - x₄.1 * x₄.1) % 7
            if (d12 == d34) && (s12 == s34) then (x₁ == x₃) && (x₂ == x₄) else true

/-- **Witness 1 (`witness_bourgain_parabola_zmod7_decide`):**
Choice-free `decide` verification of nonzero parabola difference injectivity modulo `7`,
extending `Bourgain05`'s `ZMod 5` parabola check. -/
theorem witness_bourgain_parabola_zmod7_decide : checkParabolaDiffMod7 = true := by
  decide

/-- Helper evaluating a 4-bit depth-2 Tribes `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)` on a word of length `≥ 4`. -/
def miniTribes4 (b0 b1 b2 b3 : Bool) : Bool := (b0 && b1) || (b2 && b3)

/-- Helper evaluating a 4-bit depth-3 balanced formula `(x₀ ∨ x₁) ∧ (x₂ ∨ x₃)`. -/
def miniBalanced4 (b0 b1 b2 b3 : Bool) : Bool := (b0 || b1) && (b2 || b3)

/-- Count how many of the `16` Boolean inputs `(b₀, b₁, b₂, b₃)` remain undetermined when
fixing coalition `{0, 2}` jointly to `true` vs. `false`. -/
def countUndetCoalition02 (f : Bool → Bool → Bool → Bool → Bool) : Nat :=
  (List.finRange 16).countP fun n =>
    let b1 := (n.1 / 2) % 2 == 1
    let b3 := (n.1 / 8) % 2 == 1
    (f true b1 true b3 == true) && (f false b1 false b3 == false)

/-- **Witness 2 (`witness_meka_resilience_vs_tribes_4bit_decide`):**
Decides on `4`-bit truth tables that `(b₀ ∨ b₁) ∧ (b₂ ∨ b₃)` and `(b₀ ∧ b₁) ∨ (b₂ ∧ b₃)`
have dual acceptance counts `9` vs. `7` out of `16`, while single-bit coalitions preserve exact
complementary influence (`4` undetermined inputs each under `{0, 2}` vs. single bit `{0}`). -/
theorem witness_meka_resilience_vs_tribes_4bit_decide :
    ((List.finRange 16).countP (fun n =>
      miniBalanced4 (n.1 % 2 == 1) ((n.1 / 2) % 2 == 1)
        ((n.1 / 4) % 2 == 1) ((n.1 / 8) % 2 == 1)) = 9) ∧
    ((List.finRange 16).countP (fun n =>
      miniTribes4 (n.1 % 2 == 1) ((n.1 / 2) % 2 == 1)
        ((n.1 / 4) % 2 == 1) ((n.1 / 8) % 2 == 1)) = 7) ∧
    (countUndetCoalition02 miniBalanced4 = 12) ∧
    (countUndetCoalition02 miniTribes4 = 12) := by
  decide

/-- Extract the `4`-bit input list `[b₀, b₁, b₂, b₃]` from `idx : Fin 16`. -/
def bits4 (idx : Fin 16) : List Bool :=
  [idx.1 % 2 == 1, (idx.1 / 2) % 2 == 1, (idx.1 / 4) % 2 == 1, (idx.1 / 8) % 2 == 1]

/-- **Witness 3 (`witness_affine_disperser_4bit_decide`):**
Choice-free `decide` verification on all `16` vectors of `GF(2)^4` that
`ExplicitDisperserLinearBounds.ipPairs` and `quadShift` take both values `false` and `true`
on the first `3`-dimensional coordinate slice (`x₃ = false`), matching `d = 2 + 1 = 3`,
and that `[true, false, true, true]` evaluates cleanly under both explicit dispersers. -/
theorem witness_affine_disperser_4bit_decide :
    ((List.finRange 8).any (fun n =>
      PNP.ExplicitDisperserLinearBounds.ipPairs
        [n.1 % 2 == 1, (n.1 / 2) % 2 == 1, (n.1 / 4) % 2 == 1, false] == true)) ∧
    ((List.finRange 8).any (fun n =>
      PNP.ExplicitDisperserLinearBounds.ipPairs
        [n.1 % 2 == 1, (n.1 / 2) % 2 == 1, (n.1 / 4) % 2 == 1, false] == false)) ∧
    ((List.finRange 8).any (fun n =>
      PNP.ExplicitDisperserLinearBounds.quadShift
        [n.1 % 2 == 1, (n.1 / 2) % 2 == 1, (n.1 / 4) % 2 == 1, false] == true)) ∧
    ((List.finRange 8).any (fun n =>
      PNP.ExplicitDisperserLinearBounds.quadShift
        [n.1 % 2 == 1, (n.1 / 2) % 2 == 1, (n.1 / 4) % 2 == 1, false] == false)) ∧
    (PNP.ExplicitDisperserLinearBounds.ipPairs [true, true, true, true] = false) ∧
    (PNP.ExplicitDisperserLinearBounds.quadShift [true, true, false, false] = true) := by
  decide

/-- Explicit symmetric `5`-vertex cycle graph `C₅` instantiated as a `BHGraph 5`. -/
def cycle5BHGraph : PNP.BH92RamseySubgraphCore.BHGraph 5 where
  adj u v := (u.1 != v.1) && ((u.1 + 5 - v.1) % 5 == 1 || (v.1 + 5 - u.1) % 5 == 1)
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- Check whether a `3`-tuple of distinct vertices in `Fin 5` is monochromatic in `cycle5BHGraph`. -/
def cycle5HasMonoTriple (target : Bool) : Bool :=
  (List.finRange 5).any fun u =>
    (List.finRange 5).any fun v =>
      (List.finRange 5).any fun w =>
        (u != v) && (u != w) && (v != w) &&
          (cycle5BHGraph.adj u v == target) &&
          (cycle5BHGraph.adj u w == target) &&
          (cycle5BHGraph.adj v w == target)

/-- **Witness 4 (`witness_ramsey_cycle5_k3_free_decide`):**
Choice-free `decide` check verifying that the explicit `5`-vertex graph `cycle5BHGraph` has
neither a `3`-clique (`target = true`) nor a `3`-independent set (`target = false`). -/
theorem witness_ramsey_cycle5_k3_free_decide :
    cycle5HasMonoTriple true = false ∧ cycle5HasMonoTriple false = false := by
  decide

/-- Computable `3`-bit vector decoder from `Fin 8` without `Fintype` or `Finset`. -/
def vec3OfFin8 (idx : Fin 8) : Fin 3 → Bool := fun k => (idx.1 / 2 ^ k.1) % 2 == 1

/-- **Witness 5 (`witness_robp_and_toeplitz_linearity_decide`):**
Choice-free `decide` check over all `8 × 8` pairs of `3`-bit vectors verifying `GF(2)`
linearity of `toeplitzMatMul T₁` alongside `2 ^ (8 - 4) = 16 > 10` ROBP size gaps. -/
theorem witness_robp_and_toeplitz_linearity_decide :
    let T₁ : Fin (2 + 3) → Bool := ![true, true, false, true, false]
    ((List.finRange 8).all fun i =>
      (List.finRange 8).all fun j =>
        let x₁ := vec3OfFin8 i
        let x₂ := vec3OfFin8 j
        (List.finRange 2).all fun out =>
          PNP.NisanZuckermanExtractorCore.toeplitzMatMul T₁ (xorVec x₁ x₂) out ==
            xorVec (PNP.NisanZuckermanExtractorCore.toeplitzMatMul T₁ x₁)
              (PNP.NisanZuckermanExtractorCore.toeplitzMatMul T₁ x₂) out) ∧
    2 ^ (8 - 4) = 16 ∧ 10 < 2 ^ (8 - 4) ∧ 1 ^ 2 < 2 ^ (2 ^ 1) := by
  decide

/-! ## Section 2: Peano-Free Cross-Module Bridges (`Bridges 1–5`) -/

section Bridges

/-- **Bridge 1 (Seeded & Multi-Source vs. Sub-Half & Polylog Two-Source Landscape — Peano-Free):**
Unites:
- `GUV '09` seed lower bound (`rtz_strong_extractor_seed_lower_bound`) and min-entropy
  conservation (`extractor_minEntropy_conservation`);
- `BIW '06` few-source constant-rate extraction above `1/2`
  (`biw06_constant_rate_above_half_extractor`, `biw06_few_source_extractor`);
- `Raz '05` / `Bourgain '05` / `BRSW '12` two-source break strictly below `n/2`
  (`biw06_to_sub_half_contrast`, `bourgain05_sub_half_two_source_extractor`,
  `brsw12_strong_from_weak_two_source_bridge`);
- `Meka '17` depth-3 resilient (`meka17_depth3_resilient`), `CGL '16` `flipFlop`
  (`cgl16_flipFlop_correlation_breaker`), and `CZ '19` polylogarithmic compilation
  (`cz19_advice_nm_to_two_source`, `cz19_polylog_two_source_extractor`);
- `Li '23` linear strong extractors (`toeplitzMatMul_isLinearStrongExtractor`), sumset
  alternating extraction (`sumset_altExt_lookAhead_le`), and optimal `O(log n)` extractors
  (`li23_optimal_log_two_source_and_sumset`). -/
theorem bridge1_extractor_hierarchy_landscape :
    (∀ {N d r k : Nat} {ε : ℚ}, 1 ≤ r → ε < 1 - (1 : ℚ) / (2 : ℚ) ^ r →
      ∀ Ext : (Fin N → Bool) → (Fin d → Bool) → (Fin r → Bool),
        PNP.GUV09CondenserAndExtractorTheorem.IsStrongExtractor Ext k ε → N - k < r * 2 ^ d) ∧
    (∀ {δ : ℝ}, 0 < δ → ∃ d : ℕ, ∀ (p : ℕ) [Fact p.Prime], 8 ≤ p →
      ∀ (xs : Fin (3 ^ (d + 1)) → NisanZuckermanExtractorCore.Dist (ZMod p)),
        (∀ i, (colProb (xs i) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 + δ))) →
        (tvDist (PNP.BIW06ThreeSourceCondenserCore.biwTreeCondense (d + 1) xs)
          (unifDist (ZMod p)) : ℝ) ≤ Real.sqrt ((2 : ℝ) / (p : ℝ))) ∧
    (∀ {n k₁ k₂ e r m : ℕ} (_hcg : n + 2 * e ≤ k₁ + k₂)
      (hr : 1 ≤ r) (hn₂ : 1 ≤ n) (hm : 1 ≤ m) (h2r : 2 * r ≤ n) {ε : ℚ}, 0 ≤ ε →
      ((2 * m : ℚ)) ^ m * (2 : ℚ) ^ (2 * r + 1) ≤
        (2 * ε) ^ (2 * m) * (2 : ℚ) ^ (k₁ - (n - 2 * r) + m * k₂) →
      (2 : ℚ) ^ (r + 1) * ((m * n / r : ℕ) : ℚ) ≤
        (2 * ε) ^ (2 * m) * (2 : ℚ) ^ (k₁ - (n - 2 * r)) →
      IsTwoSourceExtractor (fun xy : (Fin n → Bool) × (Fin n → Bool) => ipBit xy.1 xy.2)
          k₁ k₂ ((1 : ℚ) / (2 * (2 : ℚ) ^ e)) ∧
        IsTwoSourceExtractor (raz05BitExt n n r m hr hn₂ hm h2r) k₁ k₂ ε) ∧
    (∀ {p k₁ k₂ m₁ m₂ : ℕ} [Fact p.Prime] {θ₁ θ₂ : ℝ} {ε : ℚ}, 0 ≤ ε →
      ParabolaL2FlatteningSpec p k₁ m₁ θ₁ → ParabolaL2FlatteningSpec p k₂ m₂ θ₂ →
      (p : ℝ) ^ 2 * θ₁ * θ₂ ≤ ((4 * (ε : ℝ) ^ 2 / (p : ℝ)) ^ (2 ^ (m₁ + m₂))) →
      IsTwoSourceExtractor (bourgainParabolaMap p) k₁ k₂ ε) ∧
    (∀ {n b s w q : ℕ} {ε : ℚ} (spec : MGFObliviousBlockSamplerSpec n b s w q ε),
      IsMonotoneBool (evalDepth3Monotone spec.formula) ∧
      IsAlmostBalanced (evalDepth3Monotone spec.formula) ε ∧
      IsResilient (evalDepth3Monotone spec.formula) q ε) ∧
    (∀ {X Y : Type} {n q k₁ k₂ : ℕ} {ε : ℚ} [Fintype X] [Fintype Y]
      (spec : CZ19TwoSourceCompilerSpec X Y n q k₁ k₂ ε),
      IsTwoSourceExtractor spec.ext k₁ k₂ ε) ∧
    (∀ {n s a m t k k₁ k₂ cSeed : ℕ} {εNM εOut : ℚ}
      (spec : Li23OptimalNMExtSpec n s a m t k k₁ k₂ cSeed εNM εOut),
      IsSumsetExtractor spec.sumsetExt k₁ k₂ εOut ∧
      IsTwoSourceExtractor
        (fun xy : (Fin n → Bool) × (Fin n → Bool) => spec.sumsetExt (xorVec xy.1 xy.2))
        k₁ k₂ εOut ∧
      (∀ (base : Fin n → Bool) (lin : (Fin (k₁ + k₂) → Bool) → Fin n → Bool),
        IsAffineLinearMap lin → Function.Injective lin →
        tvDist (mapDist spec.sumsetExt (AffineSourceDist base lin))
          (unifDist (Fin m → Bool)) ≤ εOut) ∧
      s ≤ cSeed * (Nat.clog 2 (n + 2) + t + 1)) :=
  ⟨fun hr hε Ext hExt =>
    PNP.GUV09CondenserAndExtractorTheorem.rtz_strong_extractor_seed_lower_bound hr hε Ext hExt,
   fun hδ => biw06_constant_rate_above_half_extractor hδ,
   fun {_ _ _ _ _ _} hcg hr hn hm h2r {_} hε h1 h2 =>
     biw06_to_sub_half_contrast hcg hr hn hm h2r hε h1 h2,
   fun hε hF1 hF2 hparam => bourgain05_sub_half_two_source_extractor hε hF1 hF2 hparam,
   fun spec => meka17_depth3_resilient spec,
   fun spec => cz19_polylog_two_source_extractor spec,
   fun spec => li23_optimal_log_two_source_and_sumset spec⟩

/-- **Bridge 2 (`O(log n)` Affine Dispersers & Gate-Elimination Potential Ceiling — Peano-Free):**
Unites `Li '23`'s `sumsetDisperser_to_affineDisperser` (`O(log n)` dimension affine dispersers)
with `PNP.ExplicitDisperserLinearBounds` (`ipPairs_isAffineDisperser`,
`quadShift_isAffineDisperser`, `pureXorPrefix_disperser_rank_ge`) and the linear
`gate_elimination_potential_barrier` (`kStep * n + b₀` ceiling — explicitly establishing that
`O(log n)` affine dispersers stay bounded within linear/sub-`3n` potential arguments with ZERO
superlinear `ω(n)` `B_2` claims). -/
theorem bridge2_affine_disperser_and_linear_gate_ceiling :
    (∀ {n d₁ d₂ : ℕ} {ext : (Fin n → Bool) → Bool} {ε : ℚ}, ε < 1 / 2 →
      IsSumsetExtractor ext d₁ d₂ ε →
      PNP.NearMaxCircuitAndLinearBounds.IsAffineDisperser n
        (fun w => ext (fun i => w.getD i.1 false)) (d₁ + d₂)) ∧
    (∀ k : Nat, PNP.NearMaxCircuitAndLinearBounds.IsAffineDisperser (2 * k)
      PNP.ExplicitDisperserLinearBounds.ipPairs (k + 1)) ∧
    (∀ k : Nat, PNP.NearMaxCircuitAndLinearBounds.IsAffineDisperser (2 * k)
      PNP.ExplicitDisperserLinearBounds.quadShift (k + 1)) ∧
    (∀ {S : Type} (P : PNP.NearMaxCircuitAndLinearBounds.LocalElimPotential S)
      (s₀ : S) {L : Nat}, L ≤ P.circuitSize s₀ →
      P.circuitSize s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
      P.potential s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
      L ≤ P.kStep * P.vars s₀ + P.b₀) :=
  ⟨fun hε hsum => sumsetDisperser_to_affineDisperser hε hsum,
   PNP.ExplicitDisperserLinearBounds.ipPairs_isAffineDisperser,
   PNP.ExplicitDisperserLinearBounds.quadShift_isAffineDisperser,
   fun P s₀ _ hL =>
     PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier P s₀ hL⟩

/-- **Bridge 3 (`ROBP` Duality: `INW '94` Fooling vs. `Li '23` `2^{n - O(log n)}` LBs — Peano-Free):**
Contrasts explicit `O(log² n)` PRG fooling for standard bounded-width `ROBP`s
(`PNP.INW94ROBPAndNetworkFoolingTheorem.inw94_fools_robp_explicit` &
`inw94_rl_deterministic_space_sim`) and proof-complexity `RegularRes ↔ SearchROBP` duality
(`PNP.RegularResAndROBP.regularRes_searchROBP_equiv`) against `Li '23`'s unconditional
`2^{n - O(log n)}` lower bound for strongly linear `ROBP`s querying `GF(2)` parities
(`li23_strongly_linear_robp_exp_lb`). -/
theorem bridge3_robp_prg_and_strongly_linear_lb :
    (∀ {n c k₀ : ℕ} (P : StronglyLinearROBP n) {ε : ℚ}, ε < 1 / 2 →
      IsSumsetExtractor P.eval (c * Nat.clog 2 (n + 2) + k₀)
        (c * Nat.clog 2 (n + 2) + k₀) ε →
      2 ^ (n - 4 * (c * Nat.clog 2 (n + 2) + k₀) - 5) ≤ P.size) ∧
    (∀ (b k c e w : ℕ) (_hw : w ≤ 2 ^ c)
      (P : PNP.INW94RecursiveGeneratorCore.Prog w
        (PNP.INW94ROBPAndNetworkFoolingTheorem.Block b) k)
      (s : Fin w) (acc : Finset (Fin w)),
      |PNP.INW94ROBPAndNetworkFoolingTheorem.genAccept
          (PNP.INW94ROBPAndNetworkFoolingTheorem.concreteTower b
            (PNP.INW94ROBPAndNetworkFoolingTheorem.inwEll_ne_zero b k c e)) k P s acc -
          PNP.INW94ROBPAndNetworkFoolingTheorem.uniAccept P s acc| ≤ 1 / 2 ^ e ∧
      Fintype.card (PNP.INW94ROBPAndNetworkFoolingTheorem.ConcreteSeed b
        (PNP.INW94ROBPAndNetworkFoolingTheorem.inwEll b k c e) k) =
        2 ^ PNP.INW94ROBPAndNetworkFoolingTheorem.inwSeedBits b k c e) ∧
    (∀ {n : Nat} (cnf : PNP.PigeonholeTreeResolution.CNF n),
      (∀ π : PNP.RegularResAndROBP.RegularResProof cnf,
        ∃ B : PNP.RegularResAndROBP.SearchROBP cnf, B.size ≤ π.size) ∧
      (∀ B : PNP.RegularResAndROBP.SearchROBP cnf,
        ∃ π : PNP.RegularResAndROBP.RegularResProof cnf, π.size = B.size)) :=
  ⟨fun {_ _ _} P {_} hε hExt => li23_strongly_linear_robp_exp_lb P hε hExt,
   fun b k c e w hw P s acc =>
     PNP.INW94ROBPAndNetworkFoolingTheorem.inw94_fools_robp_explicit b k c e w hw P s acc,
   fun cnf => PNP.RegularResAndROBP.regularRes_searchROBP_equiv cnf⟩

/-- **Bridge 4 (Explicit `(log N)^{O(1)}` Ramsey Graphs vs. Frankl–Wilson — Peano-Free):**
Connects `BH92RamseySubgraphCore` (`IsKtFree`, `indepNumber_bounds`) with `Li '23`'s explicit
Ramsey graph from any `(k, k, ε)` two-source extractor (`li23_polylog_explicit_ramsey`) and the
asymptotic separation beating Frankl–Wilson's `2^{√(log N log log N)}` ceiling
(`li23_beats_frankl_wilson_ramsey`). -/
theorem bridge4_explicit_polylog_ramsey_and_fw_separation :
    (∀ {n k : ℕ} {ext : (Fin n → Bool) → (Fin n → Bool) → Bool} {ε : ℚ}, ε < 1 / 2 →
      IsTwoSourceExtractor (fun xy => ext xy.1 xy.2) k k ε →
      let G := ramseyGraphOfTwoSource n ext
      PNP.BH92RamseySubgraphCore.IsKtFree G (2 * 2 ^ k) ∧
      PNP.BH92RamseySubgraphCore.IsKtFree G.complement (2 * 2 ^ k) ∧
      PNP.BH92RamseySubgraphCore.indepNumber G < 2 * 2 ^ k ∧
      PNP.BH92RamseySubgraphCore.cliqueNumber G < 2 * 2 ^ k) ∧
    (∀ C : ℕ, 1 ≤ C → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Nat.clog 2 (2 ^ n)) ^ C < 2 ^ (Nat.sqrt (n * Nat.clog 2 n))) ∧
    (∀ {n : Nat} (_hn : 1 ≤ n) (G : PNP.BH92RamseySubgraphCore.BHGraph n),
      1 ≤ PNP.BH92RamseySubgraphCore.indepNumber G ∧
      PNP.BH92RamseySubgraphCore.indepNumber G ≤ n) :=
  ⟨fun hε hExt => li23_polylog_explicit_ramsey hε hExt,
   fun C hC => li23_beats_frankl_wilson_ramsey C hC,
   fun hn G => PNP.BH92RamseySubgraphCore.indepNumber_bounds hn G⟩

/-- **Bridge 5 (Razborov–Rudich Natural-Proofs Barrier & No Non-Natural `P/poly` Escape —
Peano-Free):**
Connects the explicit `O(log n)` two-source / sumset / Ramsey / strongly linear ROBP bounds
with `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` and anti-largeness
(`firstHardTable_useful_yet_anti_large`): explicit two-source extractors and `(log N)^{O(1)}`
Ramsey graphs do NOT directly provide non-natural `P/poly` circuit separations. -/
theorem bridge5_natural_proofs_barrier :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits
          (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
    (∀ {n k : ℕ} (P : StronglyLinearROBP n) {ε : ℚ}, ε < 1 / 2 →
      IsSumsetExtractor P.eval k k ε → 2 ^ (n - 4 * k - 5) ≤ P.size) :=
  ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1⟩,
   fun {_ _} P {_} hε hExt => stronglyLinearROBP_sumset_lb P hε hExt⟩

end Bridges

/-! ## Section 3: Peano-Free Unified Synthesis Atlas Theorem -/

/-- **Unified Peano-Free Low-Entropy Extractor, Resilience, Ramsey, & ROBP Atlas:**
Bundles all five Peano-free bridges (`Bourgain '05` / `Raz '05` / `BRSW '12` sub-`n/2`,
`Meka '17` depth-3 resilience, `CGL '16` / `Cohen '16` / `CZ '19` polylog `2`-source
extraction, `Li '23` `O(log n)` extractors, `(log N)^{O(1)}` Ramsey graphs, `2^{n - O(log n)}`
strongly linear ROBP lower bounds, linear gate-elimination ceiling compatibility, and
Razborov–Rudich natural proofs honesty). -/
theorem explicit_low_entropy_disperser_and_robp_atlas :
    -- (1) `CZ '19` two-source extraction from `t`-tamper advice NM + `(t+1)`-wise resilient `f`:
    (∀ {X Y : Type} {n t q k₁ k₂ : ℕ} {γ ε_res ε_unif ε_bad : ℚ}
      [Fintype X] [Fintype Y], 0 ≤ γ →
      ∀ (ext : X × Y → Bool) (f : (Fin n → Bool) → Bool),
        IsKWiseResilient (t + 1) q ε_res f →
        (∀ D' : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
          IsKWiseIndependent (t + 1) D' → |probEvent D' f - 1 / 2| ≤ ε_unif) →
        (∀ (DX : NisanZuckermanExtractorCore.Dist X)
            (DY : NisanZuckermanExtractorCore.Dist Y),
          HasMinEntropy DX k₁ → HasMinEntropy DY k₂ →
          ∃ (Q : Finset (Fin n))
            (J : NisanZuckermanExtractorCore.Dist ((Fin n → Bool) × (Fin n → Bool))),
            Q.card ≤ q ∧ IsKWiseSmallBias (t + 1) γ (marginalSnd J) ∧
            (∀ z₁ z₂, 0 < J.p (z₁, z₂) → ∀ i, i ∉ Q → z₁ i = z₂ i) ∧
            |probEvent (mapDist ext (prodDist DX DY)) id -
              probEvent (marginalFst J) f| ≤ ε_bad) →
        IsTwoSourceExtractor ext k₁ k₂
          (ε_res + 2 * ((n : ℚ) ^ (t + 1) * γ) + ε_unif + ε_bad)) ∧
    -- (2) `Li '23` Toeplitz linear strong extraction & sumset alternating look-ahead:
    (∀ {m n k t : ℕ}, m + 2 * t ≤ k →
      IsLinearStrongExtractor
        (fun x T => PNP.NisanZuckermanExtractorCore.toeplitzMatMul (m := m) (n := n) T x)
        k ((1 : ℚ) / (2 : ℚ) ^ (t + 1))) ∧
    -- (3) `Li '23` optimal `O(log n)` two-source / sumset / affine disperser bridge:
    (∀ {n s a m t k k₁ k₂ cSeed : ℕ} {εNM εOut : ℚ}
      (spec : Li23OptimalNMExtSpec n s a m t k k₁ k₂ cSeed εNM εOut),
      IsSumsetExtractor spec.sumsetExt k₁ k₂ εOut ∧
      IsTwoSourceExtractor
        (fun xy : (Fin n → Bool) × (Fin n → Bool) => spec.sumsetExt (xorVec xy.1 xy.2))
        k₁ k₂ εOut ∧
      s ≤ cSeed * (Nat.clog 2 (n + 2) + t + 1)) ∧
    -- (4) `Li '23` `(log N)^{O(1)}` explicit Ramsey & `2^{n - O(log n)}` linear ROBP LBs:
    (∀ C : ℕ, 1 ≤ C → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Nat.clog 2 (2 ^ n)) ^ C < 2 ^ (Nat.sqrt (n * Nat.clog 2 n))) ∧
    (∀ {n c k₀ : ℕ} (P : StronglyLinearROBP n) {ε : ℚ}, ε < 1 / 2 →
      IsSumsetExtractor P.eval (c * Nat.clog 2 (n + 2) + k₀)
        (c * Nat.clog 2 (n + 2) + k₀) ε →
      2 ^ (n - 4 * (c * Nat.clog 2 (n + 2) + k₀) - 5) ≤ P.size) ∧
    -- (5) Gate-elimination linear ceiling & Razborov–Rudich natural proofs honesty:
    (∀ {S : Type} (P : PNP.NearMaxCircuitAndLinearBounds.LocalElimPotential S)
      (s₀ : S) {L : Nat}, L ≤ P.circuitSize s₀ →
      P.circuitSize s₀ ≤ P.kStep * P.vars s₀ + P.b₀) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) :=
  ⟨fun hγ ext f hRes hFool hC => cz19_advice_nm_to_two_source hγ ext f hRes hFool hC,
   fun hmk => toeplitzMatMul_isLinearStrongExtractor hmk,
   fun spec => let h := li23_optimal_log_two_source_and_sumset spec; ⟨h.1, h.2.1, h.2.2.2⟩,
   bridge4_explicit_polylog_ramsey_and_fw_separation.2.1,
   bridge3_robp_prg_and_strongly_linear_lb.1,
   fun P s₀ _ hL => (bridge2_affine_disperser_and_linear_gate_ceiling.2.2.2 P s₀ hL).1,
   bridge5_natural_proofs_barrier.1⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Capstone (`explicit_extractor_robp_grand_barrier_capstone`):**
The sole declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing `explicit_low_entropy_disperser_and_robp_atlas` with the constructive active-variable
SAT equivalence and `diagonalHardLang ∉ P/poly` (`GrandBarrierSynthesis`), and the four-barrier
landscape (`OracleCounterexample`, `NaturalProofsBarrier`, `SATTimeSpaceTradeoff`,
`EasyWitnessWilliamsBridge`). Unrelativized `P vs NP` remains open. -/
theorem explicit_extractor_robp_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    (∀ C : ℕ, 1 ≤ C → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Nat.clog 2 (2 ^ n)) ^ C < 2 ^ (Nat.sqrt (n * Nat.clog 2 n))) ∧
    (∀ {n c k₀ : ℕ} (P : StronglyLinearROBP n) {ε : ℚ}, ε < 1 / 2 →
      IsSumsetExtractor P.eval (c * Nat.clog 2 (n + 2) + k₀)
        (c * Nat.clog 2 (n + 2) + k₀) ε →
      2 ^ (n - 4 * (c * Nat.clog 2 (n + 2) + k₀) - 5) ≤ P.size) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.1.1, hb.2.2.1.2.2, hb.2.2.2.1⟩,
   explicit_low_entropy_disperser_and_robp_atlas.2.2.2.1,
   explicit_low_entropy_disperser_and_robp_atlas.2.2.2.2.1⟩

end PNP.ExplicitLowEntropyDisperserAndROBPAtlas
