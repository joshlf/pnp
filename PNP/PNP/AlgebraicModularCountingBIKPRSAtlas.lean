/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BIKPRSModularCountingNSBasisCore
import PNP.BIKPRSCrossModulusDesignLowerBound
import PNP.BIKPRSAC0ModPFregeTranslationBridge
import PNP.CountingAxiomsVsGatesAtlas
import PNP.ModularCountingCollapseAtlas
import PNP.ModularCountingProofComplexityAtlas
import PNP.AC0ModPFregeCountingSeparations

/-!
# Algebraic & Modular Counting Proof Complexity Atlas (BIKPRS 1996)

Unified capstone atlas bundling the four-module BIKPRS (1996) / BIKPP (1994/1996) formalization of
algebraic modular counting proof complexity and connecting it with the repository's published
counting-axioms-vs.-gates, modular-counting collapse, and modular proof-complexity atlases:

1. **Pillar 1 (`pillar1_bikprs_countQ_duality_and_charP_deg1`):**
   general modulus-`q` (`q ≥ 2`) polynomial system `countQPolySystem F q N` generalizing `PM`
   (`countQ_two_equiv_pm`), exact unsatisfiability characterization `countQ_unsat_iff_not_dvd`,
   bidirectional Nullstellensatz / `ModQDesign` duality (`bikprs_ns_design_duality`,
   `bikprs_complete_design_duality`), and exact characteristic-`p` degree `= 1` collapse
   (`ns_countP_deg1_over_charP`, `ns_countP_exact_deg_one_over_charP`,
   `ns_countM_deg1_over_char_div_m`).
2. **Pillar 2 (`pillar2_bikprs_cross_modulus_designs_and_incomparability`):**
   explicit cross-modulus `ModQDesign` constructions via Lucas congruence (`SymmetricModQDesign`,
   `lucas_symmetric_modQDesign`), sharp characteristic-`0` degree `N / q` (`charZero_modQDesign`),
   composite-modulus cluster pullback (`clusterPullbackModQDesign`), unconditional linear
   `Ω(N / q²)` `NS_F` and `PC_F` lower bounds across distinct primes, char `0`, and composite
   moduli (`bikprs_ns_countQ_degree_lb`), pairwise prime-field incomparability
   (`NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}`), and
   `NS_ℚ ≰_p NS_{𝔽_p}` (`bikprs_prime_field_ns_incomparable`).
3. **Pillar 3 (`pillar3_bikprs_translation_bridge_and_composite_contrast`):**
   `ModQDesign` transfer from `countQPolySystem` to CNF clause encodings
   (`modQDesign_countCompleteCNF_ns_deg_lb`), `BIKPRSSwitchingTranslation` / `IS01TreeRefutation`
   compilation and `2^{Ω(N / q²)}` tree-cost lower bounds (`bikprs_is01_tree_countQ_lb`), direct
   `Count_q`-witnessed non-simulations (`¬ PSimulates (is01TreeRefutationSystem p)
   (ac0ModPFregeSystem q d _)` and `¬ PSimulates (is01TreeRefutationSystem p)
   (ac0CountFregeSystem q d)`), combinatorial & algebraic block refinement
   (`countMul_refines_to_factor_sat`, `blockRefineHom_deg1_ns_refutation`), and the explicit
   `Count_6(6m + 3)` / `Count_6(6m + 2)` contrast between `𝔽_2`, `𝔽_3`, and `AC⁰[6]`-Frege
   (`bikprs_count6_mod2_vs_mod3_contrast`).
4. **Pillar 4 (`pillar4_bikprs_unified_modular_counting_landscape`):**
   integration with published `CountingAxiomsVsGatesAtlas`, `ModularCountingCollapseAtlas`, and
   `ModularCountingProofComplexityAtlas`, connecting BIKPRS algebraic `Count_q` bounds to
   `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p) ⊊ VTC⁰`, `AC⁰ ⊊_p AC⁰ + Count_p ≤_p AC⁰[p]`, `CP*`/`TC⁰`-Frege/Frege
   polynomial collapse, and the prime-power (`p^k` `Ω(n)`) vs. composite (`m = 6` `O(√n)`) weak
   polynomial representation dichotomy.

## Scope & Open-Problem Honesty
All Nullstellensatz (`NS_F`), Polynomial Calculus (`PC_F`, `PCR_F`), `ModQDesign`,
`IS01TreeRefutation`, `QMatchTreeDeriv`, and `Count_6` separation theorems bundled here are
unconditional. Compiling arbitrary constant-depth `AC⁰_d`-Frege + `Count_p` proofs into
`IS01TreeRefutation p` is cleanly isolated inside the explicit switching-lemma hypothesis
`BIKPRSSwitchingTranslation p` (`AC0CountKEval`); proving superpolynomial lower bounds for
unrestricted (non-tree-evaluated) `AC⁰[p]`-Frege on `Count_q` remains a major open problem in
proof complexity.

## References
- S. R. Buss, R. Impagliazzo, J. Krajíček, P. Pudlák, A. A. Razborov, and J. Sgall,
  *Proof Complexity in Algebraic Systems and Bounded Depth Frege Systems with Modular Counting*,
  *Computational Complexity* **6**(3):256–298, 1996. `doi:10.1007/BF01294258`.
- P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, and P. Pudlák,
  *Lower Bounds on Hilbert's Nullstellensatz and Propositional Proofs*,
  *Proc. London Math. Soc.* **73**(1):1–26, 1996.
- R. Impagliazzo and N. Segerlind, *Counting Axioms Do Not Polynomially Simulate Counting Gates*,
  *FOCS 2001* / *SIAM J. Comput.* **36**(3), 2006.
- S. Buss, L. Kołodziejczyk, and K. Zdanowski, *Collapsing Modular Counting in Bounded Arithmetic
  and Constant Depth Propositional Proofs*, *Trans. AMS* **367**(11):7517–7563, 2015.
-/

namespace PNP.AlgebraicModularCountingBIKPRSAtlas

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates FregeRefutation)
open PNP.TC0Frege
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeHierarchy
open PNP.AlgebraicProofCore
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable)
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignCore
open PNP.BIKPPNullstellensatzDesignLB
open PNP.BIKPPAllPrimeAlgebraicIncomparability
open PNP.AC0FregeWithCountingAxiomsCore
open PNP.IS01NullstellensatzOverAC0Trees
open PNP.IS01CountingAxiomsVsGatesSep
open PNP.AC0ModPFregeCountingCore
open PNP.AC0ModPFregeCountingSeparations
open PNP.CompositeModulusPolynomialCore
open PNP.BBR94Mod6DegreeUpperBound (bbr94Mod6Poly)
open PNP.BKZFlatAC0ModPFregeCollapse
  (BKZQuasipolyGateRealizability QuasiPSimulates flatAC0ModPFregeSystem)
open PNP.CountingAxiomsVsGatesAtlas
open PNP.ModularCountingCollapseAtlas
open PNP.ModularCountingProofComplexityAtlas
open PNP.BIKPRSModularCountingNSBasisCore
open PNP.BIKPRSCrossModulusDesignLowerBound
open PNP.BIKPRSAC0ModPFregeTranslationBridge

/-! ## Pillar 1: `Count_q(N)` Polynomial Basis, `ModQDesign` Duality & Char-`p` Degree-`1` Collapse -/

/-- **Pillar 1 (`pillar1_bikprs_countQ_duality_and_charP_deg1`):**
bundles the foundational BIKPRS algebraic modular counting layer:
1. Exact unsatisfiability characterization (`countQ_unsat_iff_not_dvd`) and `Count_2` / `PM`
   equivalence (`countQ_two_equiv_pm`);
2. Bidirectional design duality (`bikprs_complete_design_duality`: a `ModQDesign N q d F` exists
   iff every `AlgNSRefutation F (countQPolySystem F q N)` has degree `> d`);
3. Exact degree `= 1` collapse for `Count_p(N)` over any field of characteristic `p` (`1 ≤ p ≤ N`,
   `¬ (p ∣ N)`), plus degree-`≤ 1` `NS_F` and `PC_F` collapse for any `p ∣ m` (`¬ (p ∣ S.numV)`). -/
theorem pillar1_bikprs_countQ_duality_and_charP_deg1 :
    (∀ (F : Type) [Field F] (q N : Nat), 1 ≤ q →
      ((countCompleteCNF q N).Unsatisfiable ↔ ¬ (q ∣ N)) ∧
      ((∃ x : Fin (combLists q N).length → F,
          (∀ f ∈ countQPolySystem F q N, MvPolynomial.eval x f = 0) ∧
          (∀ e : Fin (combLists q N).length, x e ^ 2 - x e = 0)) ↔ q ∣ N)) ∧
    (∀ k : Nat,
      (combLists 2 (2 * k + 1)).length = Nat.choose (2 * k + 1) 2 ∧
      (∀ e : Fin (combLists 2 (2 * k + 1)).length,
        ∃! p : { q : Fin (2 * k + 1) × Fin (2 * k + 1) // q.1.val < q.2.val },
          combEdgeSet 2 (2 * k + 1) e = {p.val.1, p.val.2}) ∧
      (∀ v : Fin (2 * k + 1),
        vertexCountPoly (ZMod 2) (completeCountSpec 2 (2 * k + 1)) v =
          (∑ e ∈ (completeInc 2 (2 * k + 1) v).toFinset, MvPolynomial.X e) + 1) ∧
      (∀ (F : Type) [Field F] (x : Fin (combLists 2 (2 * k + 1)).length → F),
        (∀ f ∈ countQPolySystem F 2 (2 * k + 1), MvPolynomial.eval x f = 0) →
        (∀ e : Fin (combLists 2 (2 * k + 1)).length, x e ^ 2 - x e = 0) → False)) ∧
    (∀ (F : Type) [Field F] (N q d : Nat),
      Nonempty (ModQDesign N q d F) ↔
        ∀ π : AlgNSRefutation F (countQPolySystem F q N), d < π.deg) ∧
    (∀ (F : Type) [Field F] (p N : Nat) [CharP F p],
      1 ≤ p → p ≤ N → ¬ (p ∣ N) →
      (∃ π : AlgNSRefutation F (countQPolySystem F p N), π.deg = 1) ∧
      (∀ π : AlgNSRefutation F (countQPolySystem F p N), 1 ≤ π.deg)) ∧
    (∀ (F : Type) [Field F] (p m : Nat) [CharP F p],
      p ∣ m → ∀ S : UniformCountSpec m, ¬ (p ∣ S.numV) →
      (∃ π : AlgNSRefutation F (countPolySystem F S),
        π.deg ≤ 1 ∧ (∀ e : Fin S.numE, π.boolPolys e = 0) ∧
        π.size ≤ (∑ v : Fin S.numV, ((S.inc v).length + 1)) + 1) ∧
      (∃ π : PCProof F (countPolySystem F S),
        π.deg ≤ 1 ∧ π.steps.length = 2 * S.numV + 2)) :=
  ⟨fun F _ _ _ hq => countQ_unsat_iff_not_dvd F hq,
   fun k => countQ_two_equiv_pm k,
   fun F _ N q d => bikprs_complete_design_duality F N q d,
   fun F _ _ _ _ hp hpN hndiv => ns_countP_exact_deg_one_over_charP F hp hpN hndiv,
   fun F _ _ _ _ hdiv S hndiv => ns_countM_deg1_over_char_div_m F hdiv S hndiv⟩

/-! ## Pillar 2: Cross-Modulus `ModQDesign` Constructions, Linear LBs & Prime-Field Incomparability -/

/-- **Pillar 2 (`pillar2_bikprs_cross_modulus_designs_and_incomparability`):**
bundles the cross-modulus design constructions and algebraic lower bounds:
1. Lucas-congruence `SymmetricModQDesign` characterization (`symmetricModQDesign_iff_choose_ne_zero`,
   `lucas_symmetric_modQDesign`);
2. Unconditional linear degree lower bounds in `NS_F` and `PC_F` for distinct primes (`Ω(N / q²)`),
   sharp characteristic-`0` `N / q`, and composite `a * r` (`Ω(M / r²)`) via cluster pullback
   (`bikprs_ns_countQ_degree_lb`);
3. Pairwise prime-field incomparability (`NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`,
   `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}`), `NS_ℚ ≰_p NS_{𝔽_p}`, and unbounded degree-`1`-vs.-`> D` separation on
   `Count_p` vs. `Count_q` (`bikprs_prime_field_ns_incomparable`). -/
theorem pillar2_bikprs_cross_modulus_designs_and_incomparability :
    (∀ (F : Type) [Field F] (q N d : Nat),
      (Nonempty (SymmetricModQDesign F q N d) ↔
        ∀ k < d, ((Nat.choose (N - q * k - 1) (q - 1) : Nat) : F) ≠ 0)) ∧
    (∀ (F : Type) [Field F] {p q N : Nat} [Fact p.Prime] [Fact q.Prime] [CharP F p],
      p ≠ q → ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
      let d := ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2
      Nonempty (ModQDesign N q d F) ∧
      (∀ π : AlgNSRefutation F (countQPolySystem F q N), d < π.deg) ∧
      (∀ π : PCProof F (countQPolySystem F q N), d < π.deg)) ∧
    (∀ (F : Type) [Field F] [CharZero F] {q N : Nat},
      2 ≤ q → q ≤ N →
      Nonempty (ModQDesign N q (N / q) F) ∧
      (∀ π : AlgNSRefutation F (countQPolySystem F q N), N / q < π.deg)) ∧
    (∀ (F : Type) [Field F] {a r M : Nat} [Fact r.Prime],
      1 ≤ a → (r : F) ≠ 0 → ¬ (r ∣ M) → 35 * 30804 * r ^ 2 ≤ M →
      let d := ((M / (35 * r ^ 2)) / 604 / 3) / 8 - 2
      Nonempty (ModQDesign (a * M) (a * r) d F) ∧
      (∀ π : AlgNSRefutation F (countQPolySystem F (a * r) (a * M)), d < π.deg) ∧
      (∀ π : PCProof F (countQPolySystem F (a * r) (a * M)), d < π.deg)) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
      PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q)) ∧
      PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q)) ∧
      ¬ PSimulates (algNSCNFSystem ℚ) (algNSCNFSystem (ZMod p)) ∧
      ¬ PSimulates (algNSCNFSystem ℚ) (algNSCNFSystem (ZMod q))) :=
  ⟨fun F _ q N d => symmetricModQDesign_iff_choose_ne_zero F q N d,
   bikprs_ns_countQ_degree_lb.1,
   bikprs_ns_countQ_degree_lb.2.1,
   bikprs_ns_countQ_degree_lb.2.2,
   fun p q _ _ hne =>
     let h := bikprs_prime_field_ns_incomparable p q hne
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩

/-! ## Pillar 3: `AC⁰[p]`/`Count_p` Translation Bridge, Cross-Modulus Non-Simulation & `Count_6` -/

/-- **Pillar 3 (`pillar3_bikprs_translation_bridge_and_composite_contrast`):**
bundles the translation bridge between constant-depth modular-counting proof systems and
algebraic Nullstellensatz lower bounds, together with the composite-modulus contrast:
1. Direct `ModQDesign` transfer to `countCompleteCNF` (`modQDesign_countCompleteCNF_ns_deg_lb`) and
   `BIKPRSSwitchingTranslation` / `IS01TreeRefutation` linear-height & exponential tree-cost lower
   bounds (`bikprs_is01_tree_countQ_lb`);
2. Full cross-modulus non-simulation atlas (`bikprs_unconditional_cross_modulus_non_simulation_atlas`)
   including direct `Count_q`-witnessed non-simulations of `ac0ModPFregeSystem q d` and
   `ac0CountFregeSystem q d` by `is01TreeRefutationSystem p`;
3. Combinatorial block refinement (`countMul_refines_to_factor_sat`), algebraic degree-`1`
   refutation via `blockRefineHom` (`blockRefineHom_deg1_ns_refutation`), and the explicit
   `Count_6(6m + 3)` / `Count_6(6m + 2)` contrast separating `𝔽_2` from `𝔽_3` while `AC⁰[6]`-Frege
   refutes both in polynomial size (`bikprs_count6_mod2_vs_mod3_contrast`). -/
theorem pillar3_bikprs_translation_bridge_and_composite_contrast :
    (∀ (p q N d : Nat) [Fact p.Prime], 1 ≤ q → q ≤ N → ModQDesign N q d (ZMod p) →
      (∀ h : Nat, IS01TreeRefutation p (countCompleteCNF q N) h → d < 5 * h) ∧
      (∀ (d' h : Nat), BIKPRSSwitchingTranslation p (countCompleteCNF q N) d' h → d < 5 * h) ∧
      (∀ π : (is01TreeRefutationSystem p).Proof (countCompleteCNF q N),
        2 ^ (d / 5) ≤ (is01TreeRefutationSystem p).size π)) ∧
    (∀ (p q d : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q → 2 ≤ d →
      ¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem q d (Fact.out : q.Prime).pos) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (ac0CountFregeSystem q d) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q))) ∧
    (∀ {p q N : Nat} {α : Fin (combLists (p * q) N).length → Bool},
      (countCompleteCNF (p * q) N).eval α = true →
      ∃ β : Fin (combLists p N).length → Bool, (countCompleteCNF p N).eval β = true) ∧
    (∀ m : Nat, 35 * 30804 * 2 ^ 2 ≤ 2 * m + 1 →
      let d3 := (((2 * m + 1) / (35 * 2 ^ 2)) / 604 / 3) / 8 - 2
      (∃ π : AlgNSRefutation (ZMod 2) (countQPolySystem (ZMod 2) 6 (6 * m + 3)), π.deg = 1) ∧
      (∀ π : AlgNSRefutation (ZMod 3) (countQPolySystem (ZMod 3) 6 (6 * m + 3)), d3 < π.deg) ∧
      (∀ π : PCProof (ZMod 3) (countQPolySystem (ZMod 3) 6 (6 * m + 3)), d3 < π.deg) ∧
      (∀ π : (is01TreeRefutationSystem 3).Proof (countCompleteCNF 6 (6 * m + 3)),
        2 ^ (d3 / 5) ≤ (is01TreeRefutationSystem 3).size π) ∧
      Nonempty (AC0ModPFregeRefutation 6 (by decide) (countCompleteCNF 6 (6 * m + 3)) 1)) ∧
    (∀ m : Nat, 35 * 30804 * 3 ^ 2 ≤ 3 * m + 1 →
      let d2 := (((3 * m + 1) / (35 * 3 ^ 2)) / 604 / 3) / 8 - 2
      (∃ π : AlgNSRefutation (ZMod 3) (countQPolySystem (ZMod 3) 6 (6 * m + 2)), π.deg = 1) ∧
      (∀ π : AlgNSRefutation (ZMod 2) (countQPolySystem (ZMod 2) 6 (6 * m + 2)), d2 < π.deg) ∧
      (∀ π : PCProof (ZMod 2) (countQPolySystem (ZMod 2) 6 (6 * m + 2)), d2 < π.deg) ∧
      (∀ π : (is01TreeRefutationSystem 2).Proof (countCompleteCNF 6 (6 * m + 2)),
        2 ^ (d2 / 5) ≤ (is01TreeRefutationSystem 2).size π) ∧
      Nonempty (AC0ModPFregeRefutation 6 (by decide) (countCompleteCNF 6 (6 * m + 2)) 1)) :=
  ⟨fun _ _ _ _ _ hq hqN D => bikprs_is01_tree_countQ_lb hq hqN D,
   fun p q d _ _ hne hd => (bikprs_unconditional_cross_modulus_non_simulation_atlas p q d hne hd).2.2,
   fun hα => countMul_refines_to_factor_sat hα,
   bikprs_count6_mod2_vs_mod3_contrast.1,
   bikprs_count6_mod2_vs_mod3_contrast.2⟩

/-! ## Pillar 4: Unification with Published Modular-Counting & Collapse Atlases -/

/-- **Pillar 4 (`pillar4_bikprs_unified_modular_counting_landscape`):**
unifies the BIKPRS algebraic modular counting framework with the repository's published modular
counting atlases (`CountingAxiomsVsGatesAtlas`, `ModularCountingCollapseAtlas`, and
`ModularCountingProofComplexityAtlas`):
1. Constant-depth syntactic hierarchy `AC⁰_d ⊊_p AC⁰_d + Count_p ≤_p AC⁰_{d+2}[p]`;
2. Prime-power vs. composite weak polynomial representation dichotomy (`p^k` linear `Ω(n)` wall vs.
   BBR94 `m = 6` `O(√n)` collapse);
3. Universal `CP*` / `TC⁰`-Frege / unrestricted `Frege` polynomial collapse for every `Count_m^N`
   (`1 ≤ m`, `m ∤ N`);
4. Bounded-arithmetic & Smolensky separation of `V⁰(p)` from `MOD_q` (`p ≠ q`) and
   `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p) ⊊ VTC⁰`, together with BKZ flat depth-`3` `AC⁰[p]`-Frege collapse. -/
theorem pillar4_bikprs_unified_modular_counting_landscape :
    (∀ (p d : Nat) (_hp : 2 ≤ p), 2 ≤ d →
      StrictPSimulates (ac0CountFregeSystem p d) (ac0PKFregeSystem d) ∧
      PSimulates (ac0ModPFregeSystem p (d + 2) (by omega)) (ac0CountFregeSystem p d) ∧
      (∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (ac0CountFregeSystem p d))) ∧
    ((∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
        WeakRepMod (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree) ∧
      (∀ n : Nat,
        WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧ (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n)) ∧
    (∀ (m : Nat) (S : UniformCountSpec m), 1 ≤ m → ¬ (m ∣ S.numV) →
      (∃ π : CPProof (countCNF S),
        π.size ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2 ∧
        cpUnarySize π ≤ 48 * (S.numV + S.numE + 2) ^ 5) ∧
      (∀ d : Nat, 1 ≤ d → ∃ π : PKTRefutation (countCNF S) d,
        π.symbolSize ≤ 2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7) ∧
      (∃ π : FregeRefutation (countCNF S),
        π.symbolSize ≤
          2 ^ 51 * 8192 * (2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7 + 2) ^ 26)) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
      (∀ (N h : Nat), ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
        QMatchTreeDeriv p q N h (.leaf false) → ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2) ∧
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))])) ∧
    (∀ (p : Nat) [Fact p.Prime],
      ∀ d : Nat, BKZQuasipolyGateRealizability p d →
        QuasiPSimulates (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos)
          (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) :=
  ⟨counting_axioms_vs_gates_grand_atlas.1,
   ⟨modular_counting_collapse_grand_atlas.2.2.2.1, counting_axioms_vs_gates_grand_atlas.2.2.2.2⟩,
   modular_counting_proof_complexity_atlas.2.2.2.2.1,
   fun p q _ _ hne =>
     let h := modular_counting_proof_complexity_atlas.2.2.2.1.1 p q hne
     ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
   fun p _ => (modular_counting_collapse_grand_atlas.2.2.1 p).2.1⟩

/-! ## Master Capstone Theorem -/

/-- **Master Capstone Atlas — Algebraic & Modular Counting Proof Complexity
(`algebraic_modular_counting_bikprs_atlas`):**
unites all four pillars of the BIKPRS (1996) / BIKPP (1994/1996) formalization and its published
proof-complexity surroundings into a single kernel-checked theorem:
1. `Count_q(N)` polynomial basis, exact unsatisfiability, bidirectional `ModQDesign` duality, and
   exact characteristic-`p` degree-`1` collapse (`pillar1_bikprs_countQ_duality_and_charP_deg1`);
2. Cross-modulus `ModQDesign` constructions (Lucas symmetry, char-`0` sharp `N / q`, composite
   cluster pullback), linear `Ω(N / q²)` `NS_F`/`PC_F` degree lower bounds, pairwise prime-field
   incomparability, and `NS_ℚ ≰_p NS_{𝔽_p}` (`pillar2_bikprs_cross_modulus_designs_and_incomparability`);
3. CNF/tree translation bridge (`BIKPRSSwitchingTranslation`, `IS01TreeRefutation`), direct
   `Count_q`-witnessed non-simulations, block refinement, and the `Count_6(6m+3)` / `Count_6(6m+2)`
   `𝔽_2`-vs.-`𝔽_3`-vs.-`AC⁰[6]` contrast
   (`pillar3_bikprs_translation_bridge_and_composite_contrast`);
4. Unification with `CountingAxiomsVsGatesAtlas`, `ModularCountingCollapseAtlas`, and
   `ModularCountingProofComplexityAtlas` (`pillar4_bikprs_unified_modular_counting_landscape`). -/
theorem algebraic_modular_counting_bikprs_atlas :
    -- Pillar 1: `Count_q` basis, bidirectional design duality & char-`p` exact deg `= 1`
    ((∀ (F : Type) [Field F] (N q d : Nat),
        Nonempty (ModQDesign N q d F) ↔
          ∀ π : AlgNSRefutation F (countQPolySystem F q N), d < π.deg) ∧
     (∀ (F : Type) [Field F] (p N : Nat) [CharP F p],
        1 ≤ p → p ≤ N → ¬ (p ∣ N) →
        (∃ π : AlgNSRefutation F (countQPolySystem F p N), π.deg = 1) ∧
        (∀ π : AlgNSRefutation F (countQPolySystem F p N), 1 ≤ π.deg))) ∧
    -- Pillar 2: Cross-modulus linear `NS`/`PC` LBs, char-`0` `N/q` & prime-field incomparability
    ((∀ (F : Type) [Field F] {p q N : Nat} [Fact p.Prime] [Fact q.Prime] [CharP F p],
        p ≠ q → ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
        let d := ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2
        Nonempty (ModQDesign N q d F) ∧
        (∀ π : AlgNSRefutation F (countQPolySystem F q N), d < π.deg) ∧
        (∀ π : PCProof F (countQPolySystem F q N), d < π.deg)) ∧
     (∀ (F : Type) [Field F] [CharZero F] {q N : Nat},
        2 ≤ q → q ≤ N →
        Nonempty (ModQDesign N q (N / q) F) ∧
        (∀ π : AlgNSRefutation F (countQPolySystem F q N), N / q < π.deg)) ∧
     (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
        PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
        PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q)) ∧
        PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q)) ∧
        ¬ PSimulates (algNSCNFSystem ℚ) (algNSCNFSystem (ZMod p)))) ∧
    -- Pillar 3: `IS01TreeRefutation`/`BIKPRSSwitchingTranslation`, non-simulations & `Count_6`
    ((∀ (p q d : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q → 2 ≤ d →
        ¬ PSimulates (is01TreeRefutationSystem p)
          (ac0ModPFregeSystem q d (Fact.out : q.Prime).pos) ∧
        ¬ PSimulates (is01TreeRefutationSystem p) (ac0CountFregeSystem q d) ∧
        ¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q))) ∧
     (∀ m : Nat, 35 * 30804 * 2 ^ 2 ≤ 2 * m + 1 →
        let d3 := (((2 * m + 1) / (35 * 2 ^ 2)) / 604 / 3) / 8 - 2
        (∃ π : AlgNSRefutation (ZMod 2) (countQPolySystem (ZMod 2) 6 (6 * m + 3)), π.deg = 1) ∧
        (∀ π : AlgNSRefutation (ZMod 3) (countQPolySystem (ZMod 3) 6 (6 * m + 3)), d3 < π.deg) ∧
        (∀ π : PCProof (ZMod 3) (countQPolySystem (ZMod 3) 6 (6 * m + 3)), d3 < π.deg) ∧
        (∀ π : (is01TreeRefutationSystem 3).Proof (countCompleteCNF 6 (6 * m + 3)),
          2 ^ (d3 / 5) ≤ (is01TreeRefutationSystem 3).size π) ∧
        Nonempty (AC0ModPFregeRefutation 6 (by decide) (countCompleteCNF 6 (6 * m + 3)) 1)) ∧
     (∀ m : Nat, 35 * 30804 * 3 ^ 2 ≤ 3 * m + 1 →
        let d2 := (((3 * m + 1) / (35 * 3 ^ 2)) / 604 / 3) / 8 - 2
        (∃ π : AlgNSRefutation (ZMod 3) (countQPolySystem (ZMod 3) 6 (6 * m + 2)), π.deg = 1) ∧
        (∀ π : AlgNSRefutation (ZMod 2) (countQPolySystem (ZMod 2) 6 (6 * m + 2)), d2 < π.deg) ∧
        (∀ π : PCProof (ZMod 2) (countQPolySystem (ZMod 2) 6 (6 * m + 2)), d2 < π.deg) ∧
        (∀ π : (is01TreeRefutationSystem 2).Proof (countCompleteCNF 6 (6 * m + 2)),
          2 ^ (d2 / 5) ≤ (is01TreeRefutationSystem 2).size π) ∧
        Nonempty (AC0ModPFregeRefutation 6 (by decide) (countCompleteCNF 6 (6 * m + 2)) 1))) ∧
    -- Pillar 4: Published modular-counting hierarchy, prime-vs-composite dichotomy & `CP*` collapse
    ((∀ (p d : Nat) (_hp : 2 ≤ p), 2 ≤ d →
        StrictPSimulates (ac0CountFregeSystem p d) (ac0PKFregeSystem d) ∧
        PSimulates (ac0ModPFregeSystem p (d + 2) (by omega)) (ac0CountFregeSystem p d)) ∧
     (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
        WeakRepMod (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree) ∧
     (∀ n : Nat,
        WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧ (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
     (∀ (m : Nat) (S : UniformCountSpec m), 1 ≤ m → ¬ (m ∣ S.numV) →
        ∃ π : CPProof (countCNF S),
          π.size ≤ 4 * (S.numV + 1) * (S.numE + 2) ^ 2 ∧
          cpUnarySize π ≤ 48 * (S.numV + S.numE + 2) ^ 5)) :=
  ⟨⟨pillar1_bikprs_countQ_duality_and_charP_deg1.2.2.1,
    pillar1_bikprs_countQ_duality_and_charP_deg1.2.2.2.1⟩,
   ⟨pillar2_bikprs_cross_modulus_designs_and_incomparability.2.1,
    pillar2_bikprs_cross_modulus_designs_and_incomparability.2.2.1,
    fun p q _ _ hne =>
      let h := pillar2_bikprs_cross_modulus_designs_and_incomparability.2.2.2.2 p q hne
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩,
   ⟨pillar3_bikprs_translation_bridge_and_composite_contrast.2.1,
    pillar3_bikprs_translation_bridge_and_composite_contrast.2.2.2.1,
    pillar3_bikprs_translation_bridge_and_composite_contrast.2.2.2.2⟩,
   ⟨fun p d hp hd =>
      let h := pillar4_bikprs_unified_modular_counting_landscape.1 p d hp hd
      ⟨h.1, h.2.1⟩,
    pillar4_bikprs_unified_modular_counting_landscape.2.1.1,
    pillar4_bikprs_unified_modular_counting_landscape.2.1.2,
    fun m S hm hndiv =>
      (pillar4_bikprs_unified_modular_counting_landscape.2.2.1 m S hm hndiv).1⟩⟩

end PNP.AlgebraicModularCountingBIKPRSAtlas
