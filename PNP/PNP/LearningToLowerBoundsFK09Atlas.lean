/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FK09LearningModelsCore
import PNP.FK09ExactLearningToExpNPTheorem
import PNP.FK09PACLearningAndNaturalProofsCore
import PNP.ConstructiveKarpLipton
import PNP.KannanTheorem
import PNP.EasyWitnessWilliamsBridge
import PNP.NaturalProofsBarrier
import PNP.HardnessVsRandomnessNW
import PNP.SanthanamMA1LowerBound

/-!
# Fortnow–Klivans Learning-to-Lower-Bounds Atlas (`PNP.LearningToLowerBoundsFK09Atlas`)

This capstone module integrates the four-module Fortnow–Klivans (2009 *JCSS*, *COLT* 2006)
formalization (`FK09LearningModelsCore`, `FK09ExactLearningToExpNPTheorem`,
`FK09PACLearningAndNaturalProofsCore`) with six published complexity-theoretic foundations in
the repository (`ConstructiveKarpLipton`, `KannanTheorem`, `EasyWitnessWilliamsBridge`,
`NaturalProofsBarrier`, `HardnessVsRandomnessNW`, and `SanthanamMA1LowerBound`):

1. **Karp–Lipton & Win-Win Collapse Bridge (`fk09_karp_lipton_win_win_bridge`):**
   Connects the constructive Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$ collapse and
   unconditional Shannon diagonalization (`diagonalHardLang_not_inPPoly`) to the FK09
   Win-Win separations `EXP^{NP} ⊄ 𝒞` and `BPEXP ⊄ 𝒞` and the `PSPACE` dichotomy.
2. **Kannan & Santhanam Hierarchy Bridge (`fk09_kannan_and_santhanam_bridge`):**
   Pairs Kannan's unconditional fixed-polynomial $\Sigma_2^p$ lower bound and Santhanam's
   `MA / 1` lower bound with FK09's learning-driven superpolynomial `¬InPPoly` diagonalizer
   (`fk09_det_superpoly_not_inPPoly`).
3. **Impagliazzo–Kabanets–Wigderson Easy-Witness Bridge (`fk09_ikw_easy_witness_bridge`):**
   Unites the IKW easy-witness dichotomy (`ikw_easy_witness_dichotomy`) with FK09's
   deterministic `MQ + EQ` and probabilistic `PAC + MQ` diagonalizations.
4. **Nisan–Wigderson PRG + Natural Proofs Bridge (`pac_learning_plus_prg_yields_hard_truth_table`,
   `weak_pac_learning_plus_prg_yields_hard_truth_table`, `fk09_natural_proofs_nw_bridge`):**
   Feeds the strong and weak `PAC + MQ` natural properties (`pacDistinguisher`,
   `weakPacDistinguisher`) directly into `HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table`,
   showing that any PRG fooling the learner's distinguisher directly outputs a hard truth table
   outside `SIZE(S n)`, alongside the Razborov–Rudich PRF barrier (`no_pac_learning_with_prf`).
5. **Capstone Synthesis (`learning_to_lower_bounds_fk09_atlas`):**
   Unites all four Fortnow–Klivans pillars—exact/PAC learning models and concrete learners,
   unconditional deterministic and probabilistic diagonalizations, Win-Win collapse theorems,
   and Natural-Proofs / NW-PRG / Kannan / Santhanam / IKW bridges—in one top-level theorem.
-/

namespace PNP.LearningToLowerBoundsFK09Atlas

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.KannanTheorem
open PNP.EasyWitnessWilliamsBridge
open PNP.NaturalProofsBarrier
open PNP.HardnessVsRandomnessNW
open PNP.SanthanamMA1LowerBound
open PNP.FK09LearningModelsCore
open PNP.FK09ExactLearningToExpNPTheorem
open PNP.FK09PACLearningAndNaturalProofsCore

/-- Binary words `{0,1}^*`, matching `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Cross-Theorem Bridges to Published `PNP` Foundations -/

/-- **Strong `PAC + MQ` Learning + PRG `⇒` Hard Truth Table (`pac_learning_plus_prg_yields_hard_truth_table`):**
Directly composes `pacDistinguisher_useful` and `pacDistinguisher_large` (Module 3) with
`HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table`: if `L` `PAC + MQ`-learns
`bitSizeClass S` at `(invEps = 8, invDelta = 3)` with `2 * L.maxQueries n ≤ 2^n`, then from
slice `n₀ = 7` onward, ANY pseudorandom generator `G : {0,1}^d → {0,1}^{2^n}` fooling
`pacDistinguisher L n` to within error `< 1/2` directly emits a seed `z` whose output truth
table lies outside `HasCircuitOfBitSize _ n (S n)`. -/
theorem pac_learning_plus_prg_yields_hard_truth_table {H : Type}
    (L : PACMQLearner H) (S : Nat → Nat)
    (hlearn : PACLearnsUniform L (bitSizeClass S) (fun _ => 8) (fun _ => 3))
    (hq : ∀ n ≥ 7, 2 * L.maxQueries n ≤ 2 ^ n) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ (d : Nat) (G : (Fin d → Bool) → (Fin (2 ^ n) → Bool)),
      ¬ DistinguishesWithInvAdv d (2 ^ n) G
          (fun v => pacDistinguisher L n (finVecToWord v)) 2 →
      ∃ z : Fin d → Bool,
        ¬ HasCircuitOfBitSize (evalTable n (finVecToWord (G z))) n (S n) :=
  hitting_natural_property_yields_hard_table
    (pacDistinguisher_useful L S hlearn)
    (pacDistinguisher_large L hq)

/-- **Weak `PAC + MQ` Learning + PRG `⇒` Hard Truth Table (`weak_pac_learning_plus_prg_yields_hard_truth_table`):**
Even a weak uniform-distribution `PAC + MQ` learner achieving advantage `1 / invGamma n`
produces a truth-table distinguisher `weakPacDistinguisher L invGamma n₀` that plugs directly
into `HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table`. -/
theorem weak_pac_learning_plus_prg_yields_hard_truth_table {H : Type}
    (L : PACMQLearner H) (S invGamma : Nat → Nat) (n₀ : Nat)
    (hlearn : WeakPACLearnsUniform L (bitSizeClass S) invGamma (fun _ => 3))
    (hg : ∀ n ≥ n₀, 4 ≤ invGamma n)
    (hgap : ∀ n ≥ n₀, 32 * invGamma n * invGamma n ≤ 2 ^ n)
    (hq : ∀ n ≥ n₀, invGamma n * L.maxQueries n ≤ 2 ^ n) :
    ∃ m₀ : Nat, ∀ n ≥ m₀, ∀ (d : Nat) (G : (Fin d → Bool) → (Fin (2 ^ n) → Bool)),
      ¬ DistinguishesWithInvAdv d (2 ^ n) G
          (fun v => weakPacDistinguisher L invGamma n₀ n (finVecToWord v)) 2 →
      ∃ z : Fin d → Bool,
        ¬ HasCircuitOfBitSize (evalTable n (finVecToWord (G z))) n (S n) := by
  obtain ⟨hUse, hLarge⟩ :=
    weak_pac_learning_yields_natural_property L S invGamma n₀ hlearn hg hgap hq
  exact hitting_natural_property_yields_hard_table hUse hLarge

/-- **Karp–Lipton & Win-Win Collapse Bridge (`fk09_karp_lipton_win_win_bridge`):**
Combines constructive Karp–Lipton (`inPPoly_satWord_imp_pi2_iff_sigma2`), unconditional Shannon
diagonalization (`diagonalHardLang_not_inPPoly`), and the FK09 `EXP^{NP}` and `BPEXP` Win-Win
theorems into a single bridge statement. -/
theorem fk09_karp_lipton_win_win_bridge :
    (InPPoly SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
        evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (restrictMany φ u hu).eval
                (fun i => lookup (circuitSelfReduce Cs (restrictMany φ u hu)) i) = true) ∧
    (¬ InPPoly diagonalHardLang) ∧
    (∀ (W : FK09ComplexityWorld) (𝒞 : CircuitClass),
      CircuitClassInPPoly 𝒞 →
      ((∀ L, W.InEXP L → InPPoly L) → ∀ L, W.InEXP L → W.InPSPACE L) →
      (ClassInCircuitClass W.InPSPACE 𝒞 → ∀ L, W.InPSPACE L → W.InPNP L) →
      ((∀ L, W.InEXP L → W.InPNP L) → ∀ L, W.InEEXP L → W.InEXPNP L) →
      ¬ ClassInCircuitClass W.InEXPNP 𝒞) ∧
    (∀ (W : FK09ComplexityWorld) (𝒞 : CircuitClass),
      CircuitClassInPPoly 𝒞 →
      ((∀ L, W.InEXP L → InPPoly L) → ∀ L, W.InEXP L → W.InPSPACE L) →
      (ClassInCircuitClass W.InPSPACE 𝒞 → ∀ L, W.InPSPACE L → W.InBPP L) →
      ((∀ L, W.InEXP L → W.InBPP L) → ∀ L, W.InEEXP L → W.InBPEXP L) →
      ¬ ClassInCircuitClass W.InBPEXP 𝒞) :=
  ⟨inPPoly_satWord_imp_pi2_iff_sigma2,
   diagonalHardLang_not_inPPoly,
   fun W 𝒞 hsub hBFNW hLearn hPad =>
     fk09_win_win_exp_np_lower_bound W 𝒞 hsub hBFNW hLearn hPad,
   fun W 𝒞 hsub hBFNW hLearn hPad =>
     fk09_win_win_bpexp_lower_bound W 𝒞 hsub hBFNW hLearn hPad⟩

/-- **Kannan, Santhanam, and IKW Easy-Witness Bridge (`fk09_hierarchy_and_ikw_bridge`):**
Pairs Kannan's unconditional $\Sigma_2^p \not\subseteq \mathrm{SIZE}(n^k)$ lower bound,
Santhanam's unconditional $\mathrm{MA}/1 \not\subseteq \mathrm{SIZE}(n^k)$ lower bound, and
the IKW easy-witness dichotomy (`ikw_easy_witness_dichotomy`) with FK09's superpolynomial
learning-to-`¬InPPoly` diagonalizer. -/
theorem fk09_hierarchy_and_ikw_bridge :
    (∀ c k : Nat, ∃ L : Word → Bool,
      InPolySigma2 L ∧ ∀ N₀ : Nat, ∃ n ≥ N₀, ¬ HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
    (∀ k : Nat, ∃ L : Word → Bool,
      ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧ ¬ InFixedPolySize L k) ∧
    (∀ (V : SuccinctTableVerifier) (S : Nat → Nat),
      (∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
        ∀ C : OracleCircuit.Circuit,
          C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
            AcceptsTable V x (circuitTable x.length C) = false) ∨
      (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
        ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
          OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
          ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true)) ∧
    (∀ {H : Type} (L_sched : DetMQEQLearner H) (S_sched : Nat → Nat) (n₀ : Nat),
      ExactLearnsDet L_sched (bitSizeClass S_sched) →
      (∀ n ≥ n₀, L_sched.maxQueries n < 2 ^ n) →
      (∀ c k : Nat, ∃ N : Nat, ∀ n ≥ N, c * (n + 1) ^ k ≤ S_sched n) →
      ¬ InPPoly (fkDiagLang L_sched)) :=
  ⟨kannan_sigma2_circuit_lower_bound,
   santhanam_ma_advice1_circuit_lower_bound,
   ikw_easy_witness_dichotomy,
   fun L_sched S_sched n₀ hlearn hbudget hsuper =>
     fk09_det_superpoly_not_inPPoly L_sched S_sched n₀ hlearn hbudget hsuper⟩

/-- **Concrete Learning-to-Lower-Bounds Witnesses Summary (`fk09_concrete_witnesses_summary`):**
Packages all four concrete end-to-end instantiations: `𝔽₂`-linear (`PARITY`) exact learning
and separation, monotone conjunction exact learning and separation, signed dictator (`1`-junta)
Halving separation, and the concrete `PARITY` `PAC + MQ` natural property. -/
theorem fk09_concrete_witnesses_summary :
    ((∀ n ≥ 1, ¬ InCircuitClassAt parityCircuitClass parityDiagLang n) ∧
      ¬ InCircuitClass parityCircuitClass parityDiagLang) ∧
    ((∀ n ≥ 2, ¬ InCircuitClassAt monoConjCircuitClass monoConjDiagLang n) ∧
      ¬ InCircuitClass monoConjCircuitClass monoConjDiagLang) ∧
    ((∀ n ≥ 3, ¬ InCircuitClassAt dictatorCircuitClass dictatorDiagLang n) ∧
      ¬ InCircuitClass dictatorCircuitClass dictatorDiagLang) ∧
    (PACLearnsUniform parityPACMQLearner parityCircuitClass (fun _ => 8) (fun _ => 3) ∧
      LargeDensity (pacDistinguisher parityPACMQLearner) (fun _ => 2) ∧
      ∀ n ≥ 7, ∀ mask : Word, mask.length = n →
        pacDistinguisher parityPACMQLearner n (circuitTable n (parityCircuit mask)) = false) :=
  ⟨parity_exact_learning_yields_lower_bound,
   monoConj_exact_learning_yields_lower_bound,
   dictator_halving_yields_lower_bound,
   parity_pac_natural_property⟩

/-! ## Section 2: Capstone Atlas Theorem -/

/-- **Fortnow–Klivans (2009) Learning-to-Lower-Bounds Capstone Atlas
(`learning_to_lower_bounds_fk09_atlas`):**
Unites all four pillars of the Fortnow–Klivans formalization and its bridges to published
complexity-theoretic theorems in `PNP`:
1. **Pillar 1 (Deterministic `MQ + EQ` Diagonalization & Concrete Learners):**
   Unconditional almost-everywhere separation `fkDiagLang L ∉ 𝒞` from any deterministic
   `MQ + EQ` learner with `L.maxQueries n < 2^n`, instantiated concretely on `PARITY`,
   monotone conjunctions, and signed dictators (`1`-juntas), plus bottom-up exact learning
   of downward self-reducible languages (`bottomUpLearn_exact`).
2. **Pillar 2 (Probabilistic `PAC + MQ` Diagonalization & Natural Proofs):**
   Unconditional majority hard-table separation (`fk09_pac_learning_implies_hard_table`),
   strong and weak `PAC + MQ` natural-property extraction (`pac_learning_yields_natural_property`,
   `weak_pac_learning_yields_natural_property`), single-seed PRF breaking
   (`pac_single_seed_breaks_prf`), and the Razborov–Rudich PRF anti-learning trade-off
   (`no_pac_learning_with_prf`).
3. **Pillar 3 (Win-Win Collapses & Karp–Lipton):**
   `EXP^{NP} ⊄ 𝒞` and `BPEXP ⊄ 𝒞` from explicit BFNW + self-reducible learning + padding
   bridges grounded on `ConstructiveKarpLipton.diagonalHardLang_not_inPPoly` and
   `ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2`.
4. **Pillar 4 (Nisan–Wigderson PRG, Kannan, Santhanam, & IKW Synthesis):**
   Direct composition of `PAC + MQ` natural properties with
   `HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table`, paired with Kannan's
   $\Sigma_2^p$, Santhanam's `MA / 1`, and IKW easy-witness benchmarks. -/
theorem learning_to_lower_bounds_fk09_atlas :
    -- Pillar 1: Unconditional deterministic `MQ + EQ` diagonalization + concrete witnesses
    ((∀ {H : Type} (L : DetMQEQLearner H) (𝒞 : CircuitClass) (n₀ : Nat),
        ExactLearnsDet L 𝒞 → (∀ n ≥ n₀, L.maxQueries n < 2 ^ n) →
        (∀ n ≥ n₀, ¬ InCircuitClassAt 𝒞 (fkDiagLang L) n) ∧ ¬ InCircuitClass 𝒞 (fkDiagLang L)) ∧
      (∀ {H : Type} (alg : DetMQEQLearner H) (𝒞 : CircuitClass) (L : Word → Bool)
        (D : DownwardSelfReducible L),
        ExactLearnsDet alg 𝒞 → InCircuitClass 𝒞 L →
        ∀ (n m : Nat) (h : H), bottomUpHypAt alg L D n m = some h →
          ∀ x : Word, x.length = m → alg.evalHyp h x = L x) ∧
      ((∀ n ≥ 1, ¬ InCircuitClassAt parityCircuitClass parityDiagLang n) ∧
        ¬ InCircuitClass parityCircuitClass parityDiagLang) ∧
      ((∀ n ≥ 2, ¬ InCircuitClassAt monoConjCircuitClass monoConjDiagLang n) ∧
        ¬ InCircuitClass monoConjCircuitClass monoConjDiagLang) ∧
      ((∀ n ≥ 3, ¬ InCircuitClassAt dictatorCircuitClass dictatorDiagLang n) ∧
        ¬ InCircuitClass dictatorCircuitClass dictatorDiagLang)) ∧
    -- Pillar 2: Unconditional `PAC + MQ` hard slices, natural properties, and PRF barrier
    ((∀ {H : Type} (L : PACMQLearner H) (𝒞 : CircuitClass) (n : Nat),
        PACLearnsUniform L 𝒞 (fun _ => 8) (fun _ => 3) → 7 ≤ n → 2 * L.maxQueries n ≤ 2 ^ n →
        ¬ InCircuitClassAt 𝒞 (fkPacLexDiagLang L) n) ∧
      (∀ {H : Type} (L : PACMQLearner H) (S : Nat → Nat),
        PACLearnsUniform L (bitSizeClass S) (fun _ => 8) (fun _ => 3) →
        (∀ n ≥ 7, 2 * L.maxQueries n ≤ 2 ^ n) →
        UsefulAgainstBitSize (pacDistinguisher L) S ∧
          LargeDensity (pacDistinguisher L) (fun _ => 2) ∧
          ∀ F : PRFEnsemble S, ∃ n₀ : Nat, ∀ n ≥ n₀,
            prfHits F (pacDistinguisher L) n = 0 ∧
            DistinguishesPRFWithInvAdvantage F (pacDistinguisher L) (fun _ => 2) n) ∧
      (∀ {H : Type} (L : PACMQLearner H) (S : Nat → Nat) (F : PRFEnsemble S)
        (IsEasy : TruthTableProperty → Prop),
        (∀ D : TruthTableProperty, IsEasy D →
          ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D (fun _ => 2) n) →
        IsEasy (pacDistinguisher L) →
        (∀ n ≥ 7, 2 * L.maxQueries n ≤ 2 ^ n) →
        ¬ PACLearnsUniform L (bitSizeClass S) (fun _ => 8) (fun _ => 3))) ∧
    -- Pillar 3: Karp–Lipton + FK09 Win-Win (`EXP^{NP} ⊄ 𝒞` and `BPEXP ⊄ 𝒞`)
    ((InPPoly SATCertificate.satWord →
        ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
          evalPi2 n₁ n₂ φ = true ↔
            ∃ Cs : List OracleCircuit.Circuit,
              Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
              (∀ (m : Nat) (hm : m < Cs.length),
                (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
              ∀ (u : Word) (hu : u.length = n₁),
                (restrictMany φ u hu).eval
                  (fun i => lookup (circuitSelfReduce Cs (restrictMany φ u hu)) i) = true) ∧
      (¬ InPPoly diagonalHardLang) ∧
      (∀ (W : FK09ComplexityWorld) (𝒞 : CircuitClass),
        CircuitClassInPPoly 𝒞 →
        ((∀ L, W.InEXP L → InPPoly L) → ∀ L, W.InEXP L → W.InPSPACE L) →
        (ClassInCircuitClass W.InPSPACE 𝒞 → ∀ L, W.InPSPACE L → W.InPNP L) →
        ((∀ L, W.InEXP L → W.InPNP L) → ∀ L, W.InEEXP L → W.InEXPNP L) →
        ¬ ClassInCircuitClass W.InEXPNP 𝒞) ∧
      (∀ (W : FK09ComplexityWorld) (𝒞 : CircuitClass),
        CircuitClassInPPoly 𝒞 →
        ((∀ L, W.InEXP L → InPPoly L) → ∀ L, W.InEXP L → W.InPSPACE L) →
        (ClassInCircuitClass W.InPSPACE 𝒞 → ∀ L, W.InPSPACE L → W.InBPP L) →
        ((∀ L, W.InEXP L → W.InBPP L) → ∀ L, W.InEEXP L → W.InBPEXP L) →
        ¬ ClassInCircuitClass W.InBPEXP 𝒞)) ∧
    -- Pillar 4: NW-PRG hard-table extraction + Kannan + Santhanam + IKW synthesis
    ((∀ {H : Type} (L : PACMQLearner H) (S : Nat → Nat),
        PACLearnsUniform L (bitSizeClass S) (fun _ => 8) (fun _ => 3) →
        (∀ n ≥ 7, 2 * L.maxQueries n ≤ 2 ^ n) →
        ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ (d : Nat) (G : (Fin d → Bool) → (Fin (2 ^ n) → Bool)),
          ¬ DistinguishesWithInvAdv d (2 ^ n) G
              (fun v => pacDistinguisher L n (finVecToWord v)) 2 →
          ∃ z : Fin d → Bool,
            ¬ HasCircuitOfBitSize (evalTable n (finVecToWord (G z))) n (S n)) ∧
      (∀ c k : Nat, ∃ L : Word → Bool,
        InPolySigma2 L ∧ ∀ N₀ : Nat, ∃ n ≥ N₀, ¬ HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
      (∀ k : Nat, ∃ L : Word → Bool,
        ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧ ¬ InFixedPolySize L k) ∧
      (∀ (V : SuccinctTableVerifier) (S : Nat → Nat),
        (∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
          ∀ C : OracleCircuit.Circuit,
            C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
              AcceptsTable V x (circuitTable x.length C) = false) ∨
        (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
          ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
            OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
            ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true))) :=
  ⟨⟨fun L 𝒞 n₀ hlearn hbudget => fk09_det_exact_learning_implies_lower_bound L 𝒞 n₀ hlearn hbudget,
    fun alg 𝒞 L D hlearn hin => bottomUpLearn_exact alg 𝒞 L D hlearn hin,
    parity_exact_learning_yields_lower_bound,
    monoConj_exact_learning_yields_lower_bound,
    dictator_halving_yields_lower_bound⟩,
   ⟨fun L 𝒞 _ hlearn hn hq => fk09_pac_learning_implies_hard_table L 𝒞 hlearn hn hq,
    fun L S hlearn hq => pac_learning_yields_natural_property L S hlearn hq,
    fun L S F IsEasy hSec hEasy hq => no_pac_learning_with_prf L S F IsEasy hSec hEasy hq⟩,
   fk09_karp_lipton_win_win_bridge,
   ⟨fun L S hlearn hq => pac_learning_plus_prg_yields_hard_truth_table L S hlearn hq,
    kannan_sigma2_circuit_lower_bound,
    santhanam_ma_advice1_circuit_lower_bound,
    ikw_easy_witness_dichotomy⟩⟩

end PNP.LearningToLowerBoundsFK09Atlas
