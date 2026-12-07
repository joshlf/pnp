/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SignedSubsetSumCRTCore
import PNP.AdlemanManders78QuadCongruenceTheorem
import PNP.AdlemanManders78QuadDiophantineTheorem
import PNP.GJ78NumberProblemAndPseudoPolyCore
import PNP.GJ78StrongNPAndFPTASBarrierTheorem
import PNP.GJ78ThreePartitionReductionCore
import PNP.QuadraticResiduesAndCipollaCore
import PNP.JerabekModSqrtToFactoringReduction
import PNP.FactoringAndModularRootsAtlas
import PNP.BogdanovTrevisanBlackBoxBarrier
import PNP.Lipton91AvgToWorstPermCore
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Manders–Adleman (1978) Diophantine `NP`-Hardness, Complexity Locus, and RSR Death

This atlas synthesizes the Manders–Adleman (1978) small-multiplier Chinese Remainder Theorem (CRT)
Karp reductions formalized in `PNP.SignedSubsetSumCRTCore`,
`PNP.AdlemanManders78QuadCongruenceTheorem`, and `PNP.AdlemanManders78QuadDiophantineTheorem`,
and connects them to the weak-versus-strong `NP`, modular-root / factoring `ZPP`, and
worst-to-average-case black-box barrier infrastructure already in the repository.

## Bridges

1. **Manders–Adleman `NP`-Hardness & Sharpness (`manders_adleman_np_hardness_bridge`):**
   - Full `3-SAT → SUBSET-SUM → Signed Subset Sum → AN1 / AN1-Factored / AN8` chain with
     quadratic output bit-length, positive strict bound `0 < x < c` (`c = H + 1`), free
     `OddFactorization` + two explicit local roots per prime power, and exact positive/nonnegative
     QDE lift `x² + b y = A'`.
   - Sharpness of `c = H + 1` versus `c = H` (`strict_bound_H_plus_one_sharp`) and load-bearing
     smallness ablation witnesses (`ablation_large_multiplier_spurious_root`,
     `ablation_small_modulus_spurious_root`).
2. **Exact Complexity Locus of Quadratic Congruences (`qc_complexity_locus_bridge`):**
   - **Unbounded + Factorization:** Constructive Hensel lifting + CRT assembly
     (`hensel_lift_mod_prime_pow`, `crtAssemble`, `factoredQC_has_unbounded_sqrt`) and `ZPP`
     root extraction (`modSqrt_zpp_of_factoring`).
   - **Unbounded without Factorization:** Two-way `ZPP`-equivalent to integer factoring
     (`rabin_jerabek_zpp_equivalence_pillar`).
   - **Bounded `0 < x < c` (even with Factorization & Local Roots):** `NP`-hard
     (`qc_isNPHard`, `factoredQC_isNPHard`, `qde_isNPHard`), yet pseudo-polynomial-time decidable
     (`qcDecide`, `qdeDecide`, `qc_isPseudoPoly`, `qde_isPseudoPoly`), hence NOT strongly `NP`-hard
     unless `P = NP` (`qc_not_stronglyNPHard_unless_PEqNP`, `qde_not_stronglyNPHard_unless_PEqNP`),
     contrasting strongly `NP`-hard `3-PARTITION` (`threePart_isStronglyNPHard`,
     `gj78_strong_np_no_pseudopoly`).
3. **Random Self-Reducibility Death & Bogdanov–Trevisan Alignment
   (`rsr_death_and_bt_barrier_bridge`):**
   - Unbounded `x² ≡ a [MOD b]` enjoys exact multiplicative random self-reducibility
     `a ↦ a · r² (mod b)` (`unbounded_qc_mul_sq_rsr_iff`, `unbounded_qc_unit_rsr_transitive`,
     `40 / 40` units on `b = 75`), analogous to low-degree polynomial line RSR
     (`lipton91_line_rsr_poly`).
   - Imposing the interval bound `0 < x < c` — the exact source of `NP`-hardness — kills this
     multiplicative RSR (`4 / 40` units survive on `amReduceSigned [] 0 = (1, 75, 2)`; `r = 2`
     destroys every bounded root on `amReduceSigned [1] 1 = (1060774, 1929375, 2219)`), aligning
     with the Bogdanov–Trevisan black-box worst-to-average-case barrier
     (`satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`).
4. **Synthesis:** `diophantine_np_hardness_core_synthesis` is completely Peano-free;
   `diophantine_grand_barrier_bridge` and `diophantine_np_hardness_atlas` are the only declarations
   assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Honest Scope & Prior Formalization Credits

- **Scope boundary:** `NP`-hardness via a Karp reduction is NOT a circuit or proof-complexity lower
  bound, and does not resolve `P` versus `NP`. Moreover, algebraic proof-complexity degree lower
  bounds for knapsack (`PC`, `IPS`, `SoS`) do NOT transfer through the Manders–Adleman CRT
  reduction, which encodes sign choices into `2 ^ (n' + 1)` integer modular roots rather than a
  low-degree polynomial system.
- **Prior Lean 4 work credited:**
  - `facebookresearch/atlas-lean` states `theorem_wanted` specifications for
    `satDec_polyManyOneRed_quadraticCongruences`, `quadraticCongruences_mem_NP`, and QDE/Factored
    variants (merged via https://github.com/facebookresearch/atlas-lean/pull/2260 and
    https://github.com/facebookresearch/atlas-lean/pull/3253 , without proofs).
  - Mathlib's `Dioph` library formalizes Diophantine predicates and Pell/Matiyasevich machinery.

## References

- Kenneth L. Manders and Leonard Adleman, *NP-Complete decision problems for binary quadratics*,
  J. Comput. Syst. Sci. 16(2):168–184, 1978, `doi:10.1016/0022-0000(78)90044-2`.
- Kenneth Manders and Leonard Adleman, *NP-complete decision problems for quadratic polynomials*,
  STOC 1976, pp. 23–29, `doi:10.1145/800113.803627`.
- M. R. Garey and D. S. Johnson, *``Strong'' NP-Completeness Results: Motivation, Examples, and
  Implications*, J. ACM 25(3):499–508, 1978, `doi:10.1145/322077.322090`.
- Andrej Bogdanov and Luca Trevisan, *On Worst-Case to Average-Case Reductions for NP Problems*,
  SIAM J. Comput. 36(4):1119–1159, 2006, `doi:10.1137/S0097539705446974`.
- Emil Jeřábek, *Integer factoring and modular square roots*, J. Comput. Syst. Sci.
  82(2):380–394, 2016, `doi:10.1016/j.jcss.2015.08.001`.
- Richard J. Lipton, *New directions in testing*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci.
  2:191–202, 1991, `doi:10.1090/dimacs/002/13`.
-/

namespace PNP.DiophantineNPHardnessAtlas

open PNP.SignedSubsetSumCRTCore
open PNP.AdlemanManders78QuadCongruenceTheorem
open PNP.AdlemanManders78QuadDiophantineTheorem
open PNP.GJ78StrongNP
open PNP.QuadraticResiduesAndCipollaCore
open PNP.JerabekModSqrtToFactoringReduction
open PNP.FactoringAndModularRootsAtlas
open PNP.ImpagliazzoFiveWorldsCore (PTimeSampler InNP)
open PNP.BogdanovTrevisanAMDerandCore
open PNP.BogdanovTrevisanBlackBoxBarrier
open PNP.Lipton91AvgToWorstPermCore
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Manders–Adleman `NP`-Hardness & Sharpness Bridge -/

/-- **Bridge 1 (`manders_adleman_np_hardness_bridge`):**
Unites the exact `3-SAT → SUBSET-SUM → AN1 / AN1-Factored / AN8` correctness equivalences,
quadratic binary output bit-length bounds, `IsNPHard` witnesses in any `CompModel M`, strict-bound
`c = H + 1` sharpness, and both load-bearing smallness ablation witnesses. -/
theorem manders_adleman_np_hardness_bridge :
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ QCYes (reduce3SATToQC φ)) ∧
      (Satisfiable3SAT φ ↔ factoredQCProblem.Yes (reduce3SATToFactoredQC φ)) ∧
      (Satisfiable3SAT φ ↔ QDEYes (reduce3SATToQDE φ)) ∧
      qcProblem.bitLen (reduce3SATToQC φ) ≤ (⟨100, 2⟩ : Poly).eval (threeSATProblem.bitLen φ) ∧
      qdeProblem.bitLen (reduce3SATToQDE φ) ≤ (⟨304, 2⟩ : Poly).eval (threeSATProblem.bitLen φ)) ∧
    (∀ (M : CompModel) (p₁ p₂ p₃ : Poly),
      M.Computes reduce3SATToQC (fun φ => p₁.eval (threeSATProblem.bitLen φ)) →
      M.Computes reduce3SATToFactoredQC (fun φ => p₂.eval (threeSATProblem.bitLen φ)) →
      M.Computes reduce3SATToQDE (fun φ => p₃.eval (threeSATProblem.bitLen φ)) →
      IsNPHard M threeSATProblem qcProblem ∧
      IsNPHard M threeSATProblem factoredQCProblem ∧
      IsNPHard M threeSATProblem qdeProblem) ∧
    ((QCYes ⟨1, 75, 2⟩ ∧ ¬ QCYes ⟨1, 75, 1⟩) ∧
      (QCYes ⟨1060774, 1929375, 2219⟩ ∧ ¬ QCYes ⟨1060774, 1929375, 2218⟩)) ∧
    (¬ SignedSumYes [1] 0 ∧ QCYes ⟨1889014, 1929375, 2240958⟩) ∧
    (¬ SignedSumYes [1, 2] 0 ∧ QCYes ⟨4876, 10395, 4220⟩) :=
  ⟨fun φ =>
      ⟨threeSAT_iff_QC φ,
       (reduce3SATToSubsetSum_iff φ).trans (amReduce_factored (reduce3SATToSubsetSum φ)).2,
       threeSAT_iff_QDE φ,
       reduce3SATToQC_bitLen_le φ,
       reduce3SATToQDE_bitLen_le φ⟩,
   fun _ _ _ _ h1 h2 h3 =>
      ⟨qc_isNPHard h1, factoredQC_isNPHard h2, qde_isNPHard h3⟩,
   strict_bound_H_plus_one_sharp,
   ⟨ablation_large_multiplier_spurious_root.1, ablation_large_multiplier_spurious_root.2.2.1⟩,
   ⟨ablation_small_modulus_spurious_root.1, ablation_small_modulus_spurious_root.2.2⟩⟩

/-! ## Section 2: Complexity Locus of Quadratic Congruences & Weak-vs-Strong `NP` Dichotomy -/

/-- **Bridge 2 (`qc_complexity_locus_bridge`):**
Pinpoints where Quadratic Congruence hardness lives across three regimes:
1. Unbounded `x² ≡ a [MOD b]` with odd prime-power factorization: constructive Hensel lifting +
   CRT assembly (`hensel_lift_mod_prime_pow`, `crt_sqrt_from_factorization`,
   `factoredQC_has_unbounded_sqrt`) and `ZPP` root finding (`modSqrt_zpp_of_factoring`).
2. Unbounded `x² ≡ a [MOD b]` without factorization: two-way `ZPP`-equivalent to integer factoring
   (`rabin_jerabek_zpp_equivalence_pillar`).
3. Bounded `0 < x < c` (even with factorization and local roots given): `NP`-hard yet
   pseudo-polynomial (`qcDecide_iff`, `qdeDecide_iff`), hence not strongly `NP`-hard unless
   `P = NP`, contrasting strongly `NP`-hard `3-PARTITION` (`threePart_isStronglyNPHard`). -/
theorem qc_complexity_locus_bridge :
    (∀ {p k c r₀ : Nat}, p.Prime → p ≠ 2 → ¬ p ∣ c → r₀ ^ 2 ≡ c [MOD p] →
      (henselLiftOdd p k c r₀) ^ 2 ≡ c [MOD p ^ k] ∧ henselLiftOdd p k c r₀ < p ^ k) ∧
    (∀ f : FactoredQCInst, QCUnboundedYes f.inst.a f.inst.b) ∧
    (∀ {n c : Nat} (F : OddFactorization n),
      Nat.Coprime c n → (∃ s : Nat, s ^ 2 ≡ c [MOD n]) →
      ZeroErrorAlg (modSqrtFromFactorizationAlg F c) (fun r => r ^ 2 ≡ c [MOD n] ∧ r < n) ∧
      Fintype.card (FactorSeedSpace F) ≤
        2 * (successSeeds (modSqrtFromFactorizationAlg F c)).card) ∧
    ((∀ inst : QCInst, qcDecide inst = true ↔ QCYes inst) ∧
      (∀ inst : QDEInst, qdeDecide inst = true ↔ QDEYes inst)) ∧
    (∀ (M : CompModel),
      (IsPseudoPoly M qcProblem → IsStronglyNPHard M threeSATProblem qcProblem → PEqNP M) ∧
      (IsPseudoPoly M qdeProblem → IsStronglyNPHard M threeSATProblem qdeProblem → PEqNP M) ∧
      (∀ {p3P : Poly},
        M.Computes reduce3SATTo3Part (fun φ => p3P.eval (threeSATProblem.bitLen φ)) →
        IsStronglyNPHard M threeSATProblem threePartProblem ∧
        (¬ PEqNP M → ¬ IsPseudoPoly M threePartProblem))) :=
  ⟨fun hp hp2 hnd hmod => hensel_lift_mod_prime_pow hp hp2 hnd hmod,
   fun f => (factoredQC_has_unbounded_sqrt f).2,
   fun F hcop hsq =>
     let h := (rabin_jerabek_zpp_equivalence_pillar.1 F hcop hsq)
     ⟨h.1, h.2.1⟩,
   ⟨qcDecide_iff, qdeDecide_iff⟩,
   fun _ =>
     ⟨fun hp hs => qc_not_stronglyNPHard_unless_PEqNP hp hs,
      fun hp hs => qde_not_stronglyNPHard_unless_PEqNP hp hs,
      fun hComp =>
        let hS := threePart_isStronglyNPHard hComp
        ⟨hS, fun hSep hP => hSep (gj78_strong_np_no_pseudopoly hS hP)⟩⟩⟩

/-! ## Section 3: Interval-Bound RSR Death and Bogdanov–Trevisan Barrier Bridge -/

/-- **Bridge 3 (`rsr_death_and_bt_barrier_bridge`):**
Contrasts the intact random self-reducibility of unbounded Quadratic Congruences
(`unbounded_qc_mul_sq_rsr_iff`, `unbounded_qc_unit_rsr_transitive`) and low-degree multivariate
polynomials (`lipton91_line_rsr_poly`) against the collapse of `a ↦ a · r² (mod b)` under the
interval bound `0 < x < c` (`4 / 40` vs `40 / 40` on `amReduceSigned [] 0`; complete failure at
`r = 2` on `amReduceSigned [1] 1`), aligned with the Bogdanov–Trevisan black-box worst-to-average-
case barrier (`satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`). -/
theorem rsr_death_and_bt_barrier_bridge :
    (∀ {a b r : Nat}, 0 < b → Nat.Coprime r b →
      (QCUnboundedYes a b ↔ QCUnboundedYes (a * r ^ 2 % b) b)) ∧
    (∀ {b : Nat} (u₁ u₂ : (ZMod b)ˣ),
      ∃ r : (ZMod b)ˣ, (u₁ : ZMod b) ^ 2 * (r : ZMod b) ^ 2 = (u₂ : ZMod b) ^ 2) ∧
    ((unitsModList 75).length = 40 ∧
      (∀ r ∈ unitsModList 75, QCUnboundedYes (1 * r ^ 2 % 75) 75) ∧
      ((unitsModList 75).filter fun r => qcDecide ⟨1 * r ^ 2 % 75, 75, 2⟩).length = 4) ∧
    (Nat.Coprime 2 1929375 ∧ QCYes ⟨1060774, 1929375, 2219⟩ ∧
      QCUnboundedYes (1060774 * 2 ^ 2 % 1929375) 1929375 ∧
      ¬ QCYes ⟨1060774 * 2 ^ 2 % 1929375, 1929375, 2219⟩) ∧
    (∀ {m d : Nat} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
      (P : MvPolynomial (Fin m) F), P.totalDegree ≤ d → d + 1 < Fintype.card F →
      ∀ (O : (Fin m → F) → F) {ε : ℚ},
      ((Finset.univ.filter fun y : Fin m → F =>
          O y ≠ MvPolynomial.eval y P).card : ℚ) /
          (Fintype.card (Fin m → F) : ℚ) ≤ ε →
      ∃ α : Fin (d + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        ∀ x : Fin m → F,
          1 - ((d + 1 : Nat) : ℚ) * ε ≤
            ((Finset.univ.filter fun r : Fin m → F =>
                lineSelfCorrect O α x r = MvPolynomial.eval x P).card : ℚ) /
              (Fintype.card (Fin m → F) : ℚ)) ∧
    ((∃ (L' : Word → Bool) (D : PTimeSampler),
        InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
      InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord) :=
  ⟨fun hb hcop => unbounded_qc_mul_sq_rsr_iff hb hcop,
   fun u₁ u₂ => unbounded_qc_unit_rsr_transitive u₁ u₂,
   ⟨rsr_death_am75_witness.1, rsr_death_am75_witness.2.1, rsr_death_am75_witness.2.2.1⟩,
   rsr_death_am_nontrivial_witness,
   fun {_ _ _ _ _ _} P hdeg hq O {_} herr => lipton91_line_rsr_poly P hdeg hq O herr,
   satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly⟩

/-! ## Section 4: Peano-Free Core Synthesis and Peano-Isolated Capstone -/

/-- **Peano-free core synthesis (`diophantine_np_hardness_core_synthesis`):**
Unites the Manders–Adleman `AN1` / `AN1`-Factored / `AN8` `NP`-hardness chain, the 3-way complexity
locus and weak-vs-strong `NP` dichotomy, the multiplicative RSR death and Bogdanov–Trevisan
barrier, and the constructive Karp–Lipton separation of `PNP.GrandBarrierSynthesis`, with zero
consistency assumptions. -/
theorem diophantine_np_hardness_core_synthesis :
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ QCYes (reduce3SATToQC φ)) ∧
      (Satisfiable3SAT φ ↔ QDEYes (reduce3SATToQDE φ))) ∧
    (∀ f : FactoredQCInst, QCUnboundedYes f.inst.a f.inst.b) ∧
    (∀ inst : QCInst, qcDecide inst = true ↔ QCYes inst) ∧
    (∀ inst : QDEInst, qdeDecide inst = true ↔ QDEYes inst) ∧
    (¬ SignedSumYes [1] 0 ∧ QCYes ⟨1889014, 1929375, 2240958⟩) ∧
    ((unitsModList 75).length = 40 ∧
      ((unitsModList 75).filter fun r => qcDecide ⟨1 * r ^ 2 % 75, 75, 2⟩).length = 4) ∧
    ((∃ (L' : Word → Bool) (D : PTimeSampler),
        InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
      InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun φ => ⟨threeSAT_iff_QC φ, threeSAT_iff_QDE φ⟩,
   fun f => (factoredQC_has_unbounded_sqrt f).2,
   qcDecide_iff,
   qdeDecide_iff,
   ⟨ablation_large_multiplier_spurious_root.1, ablation_large_multiplier_spurious_root.2.2.1⟩,
   ⟨rsr_death_am75_witness.1, rsr_death_am75_witness.2.2.1⟩,
   satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Bridge 4 (`diophantine_grand_barrier_bridge`, Peano-isolated):**
Connects the Manders–Adleman Diophantine `NP`-hardness package to `PNP.GrandBarrierSynthesis`:
the `satWord` equivalence and the Peano unprovability conjunct of
`four_barrier_and_escape_route_synthesis`. -/
theorem diophantine_grand_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ φ : Formula3SAT, Satisfiable3SAT φ ↔ QCYes (reduce3SATToQC φ)) ∧
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨threeSAT_iff_QC, seven_way_not_inP_satWord_equivalence.1,
   four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

/-- **Unified Capstone (`diophantine_np_hardness_atlas`):**
Packages the Peano-free Diophantine `NP`-hardness core alongside the Peano-isolated grand-barrier
bridge; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` appears strictly here and in
`diophantine_grand_barrier_bridge`.

**Scope boundary:** `NP`-hardness is not a circuit lower bound, and knapsack `PC`/`IPS`/`SoS`
degree lower bounds do not transfer through the Manders–Adleman CRT reduction. -/
theorem diophantine_np_hardness_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ φ : Formula3SAT,
        (Satisfiable3SAT φ ↔ QCYes (reduce3SATToQC φ)) ∧
        (Satisfiable3SAT φ ↔ QDEYes (reduce3SATToQDE φ))) ∧
      (∀ f : FactoredQCInst, QCUnboundedYes f.inst.a f.inst.b) ∧
      (∀ inst : QCInst, qcDecide inst = true ↔ QCYes inst) ∧
      (∀ inst : QDEInst, qdeDecide inst = true ↔ QDEYes inst) ∧
      (¬ SignedSumYes [1] 0 ∧ QCYes ⟨1889014, 1929375, 2240958⟩) ∧
      ((unitsModList 75).length = 40 ∧
        ((unitsModList 75).filter fun r => qcDecide ⟨1 * r ^ 2 % 75, 75, 2⟩).length = 4) ∧
      ((∃ (L' : Word → Bool) (D : PTimeSampler),
          InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
        InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) ∧
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨diophantine_np_hardness_core_synthesis, diophantine_grand_barrier_bridge.2⟩

end PNP.DiophantineNPHardnessAtlas
