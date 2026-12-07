/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import PNP.EasyWitnessWilliamsBridge
import PNP.GrandBarrierSynthesis
import PNP.MW18EasyWitnessForNPAndNQPCore
import PNP.MW18NQPNotInACC0AndCircuitSATCore
import PNP.MW18SharpnessHierarchyAndWitnessTheorem
import PNP.Nisan91AC0DesignCore
import PNP.WilliamsACC0Bridge
import PNP.WilliamsPolynomialMethod

/-!
# Murray–Williams (`2018`/`2020`) Quasi-Polynomial `ACC⁰` Lower Bounds & Easy Witness Atlas

This module is the fourth and capstone module formalizing Cody D. Murray and R. Ryan Williams,
*Circuit Lower Bounds for Nondeterministic Quasi-polytime from an Easy Witness Lemma for NP*,
*SIAM Journal on Computing* **49**(5):STOC18-300–STOC18-322, 2020
(`doi:10.1137/18m1195887`; conference version in *Proceedings of the 50th Annual ACM SIGACT
Symposium on Theory of Computing (STOC '18)*, pp. 890–901, 2018,
`doi:10.1145/3188745.3188910`).

It connects the three core Murray–Williams modules (`MW18EasyWitnessForNPAndNQPCore`,
`MW18NQPNotInACC0AndCircuitSATCore`, and `MW18SharpnessHierarchyAndWitnessTheorem`) to five live
public modules in `PNP`, isolating the arithmetic consistency premise
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and the
unified capstone atlas theorem:

1. **Bridge 1 — `PNP.EasyWitnessWilliamsBridge` (`mw18_bridge_easy_witness_ikw_vs_mw18`):**
   Connects the Impagliazzo–Kabanets–Wigderson (`2002`) / Williams (`2011`) `NEXP`-scale easy
   witness dichotomy (`ikw_easy_witness_dichotomy`, `hard_table_verifier_forces_no_easy_witness`,
   `williams_nexp_ntime_hierarchy_bridge`) with Murray–Williams's bootstrapped Easy Witness Lemmas
   for `NP` and `NQP` (`mw18_easy_witness_lemma_np`, `mw18_easy_witness_lemma_nqp`) and the
   quantitative `NEXP → NQP` scale jump (`np_subset_nqp_subset_nexp`,
   `quasipoly_pow_lt_exp_eventually`).
2. **Bridge 2 — `PNP.WilliamsACC0Bridge` (`mw18_bridge_williams_acc0_nexp_to_nqp`):**
   Connects Williams's `SYM⁺` / `ACC⁰` polynomial-method engine (`andAll_in_symPlus_deg1`,
   `orAll_in_symPlus_deg1`, `modM_in_symPlus_deg1`, `williams_symPlus_implies_nexp_lower_bound`,
   `symPlus_degree_monomial_barrier`) with Murray–Williams's strengthened quasi-polynomial lower
   bounds `NQP ⊄ ACC⁰[m]` (`mw18_nqp_not_in_acc0_from_poly_method`) and `NQP ⊄ ACC⁰[m] ∘ THR`
   (`mw18_nqp_not_in_acc0_thr_from_poly_method`), plus exact `acc0ToACC0Thr_spec` and
   `symPlus_fastZeta_counts_exact`.
3. **Bridge 3 — `PNP.WilliamsPolynomialMethod` (`mw18_bridge_williams_poly_method_and_capp`):**
   Connects the multilinear $\mathbb{F}_2$ polynomial-method engine (`fastZetaF2_involutive`,
   `f2Poly_exists`, `f2Poly_unique`, `andAll_unique_degree_n`, `orAll_unique_degree_n`,
   `williams_polynomial_batch_implies_nexp_lower_bound`) with Murray–Williams's `NonTrivialCAPP` /
   `GapSAT` soundness (`nontrivialCAPP_decides_gapSAT`), `PolyMethodSymPlusCAPP → NonTrivialCAPP`,
   super-quasipolynomial speedup (`symPlusSatTime_beats_quasipoly`), and CAPP sharpness bounds.
4. **Bridge 4 — `PNP.Nisan91AC0DesignCore` (`mw18_bridge_nisan91_design_and_nw_witness`):**
   Connects Nisan's explicit algebraic polynomial-graph combinatorial designs (`polyDesign`,
   `polyDesignFull`) and Yao next-bit hybrid averaging (`yao_hybrid_next_bit_predictor`) with
   Murray–Williams's hard-witness NW PRG (`mw18_nw_polyDesign_witness_prg`), circuit
   reconstruction (`mw18_nw_distinguisher_reconstructs_witness_circuit`), and worst-case-hard
   witness promise-`BPP` derandomization (`mw18_worst_case_hard_witness_derandomizes_bpp`).
5. **Bridge 5 — `PNP.GrandBarrierSynthesis` (`mw18_bridge_grand_barrier_synthesis`):**
   Unites Murray–Williams's `NP`/`NQP` Easy Witness Lemmas and `NQP ⊄ ACC⁰` / `ACC⁰ ∘ THR`
   lower bounds with the choice-free constructive separations (`satActiveVars_eq_sat`,
   `¬ InPPoly diagonalHardLang`) and barrier contrasts (white-box non-extensionality,
   Razborov–Rudich natural proofs vs. `firstHardTable` anti-largeness, indirect-diagonalization
   quartic tableau ceiling, and Williams's `n + G` Tseitin frontier) from `GrandBarrierSynthesis`.
6. **Unified Capstone Theorem (`murray_williams_2018_quasipoly_acc0_lower_bounds_atlas`):**
   Packages the `NP`/`NQP` Easy Witness Lemmas, Theorem 1 (`NQP ⊄ 𝒞`), `NQP ⊄ ACC⁰` and
   `NQP ⊄ ACC⁰ ∘ THR` polynomial-method specializations, hierarchy scale-jump and CAPP sharpness
   theorems, all four executable `decide` witnesses, and all five live public `PNP` bridges.
-/

set_option autoImplicit false

namespace PNP.QuasipolyACC0LowerBoundsMW18Atlas

open PNP.MW18EasyWitnessForNPAndNQPCore
open PNP.MW18NQPNotInACC0AndCircuitSATCore
open PNP.MW18SharpnessHierarchyAndWitnessTheorem
open PNP.NearMaxCircuitAndLinearBounds
open PNP.HardnessVsRandomnessNW
open PNP.Nisan91AC0DesignCore
open PNP.EasyWitnessWilliamsBridge
open PNP.WilliamsPolynomialMethod
open PNP.WilliamsACC0Bridge
open PNP.GrandBarrierSynthesis

/-- Binary input/witness word (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Bridge 1: `PNP.EasyWitnessWilliamsBridge` — IKW02/Williams `NEXP` vs. MW18 `NP`/`NQP` EWL -/

/-- **Bridge 1 (`mw18_bridge_easy_witness_ikw_vs_mw18`):**
Unites the IKW02/Williams `NEXP`-scale easy witness framework in `PNP.EasyWitnessWilliamsBridge`
(`ikw_easy_witness_dichotomy`, `hard_table_verifier_forces_no_easy_witness`, and
`williams_nexp_ntime_hierarchy_bridge`) with Murray–Williams's bootstrapped Easy Witness Lemmas
for `NP` and `NQP` (`mw18_easy_witness_lemma_np`, `mw18_easy_witness_lemma_nqp`), the
unconditional easy-vs-hard witness dichotomy, and the exact `NP ⊆ NQP ⊆ NEXP` scale jump. -/
theorem mw18_bridge_easy_witness_ikw_vs_mw18 :
    -- (1) IKW02 `NEXP`-scale dichotomy and hard-table refutation (`EasyWitnessWilliamsBridge`):
    ((∀ (V : SuccinctTableVerifier) (S : Nat → Nat),
        (∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
          ∀ C : PNP.OracleCircuit.Circuit,
            C.WellFormed → C.varCount = x.length → (PNP.OracleCircuit.encode C).length ≤ S x.length →
              AcceptsTable V x (PNP.ConstructiveKarpLipton.circuitTable x.length C) = false) ∨
        (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
          ∃ xs ∈ PNP.ConstructiveKarpLipton.wordsUpTo (S x.length),
            ∃ C : PNP.OracleCircuit.Circuit,
              PNP.OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
              ∀ q ∈ PNP.ConstructiveKarpLipton.wordsOfLen x.length,
                V.check x q (PNP.ConstructiveKarpLipton.evalPure C) = true)) ∧
      (∀ S : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n) →
        ¬ EasyWitnessWilliamsBridge.HasEasyWitnesses (hardTableVerifier S) S) ∧
      (∀ {S D_bound T_fast : Nat → Nat}, WilliamsComplexitySystem →
        (∀ V : SuccinctTableVerifier, EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
        (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
        FasterThanBruteForceSAT D_bound T_fast →
        (∃ n₀ : Nat, ∀ n ≥ n₀,
          (S n + T_fast n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) → False)) ∧
    -- (2) MW18 bootstrapped Easy Witness Lemmas for `NP` and `NQP`:
    ((∀ {c₁ k₁ c₂ k₂ c_s k_s c_w k_w : Nat} {V : NDVerifier},
        (∀ L : Word → Bool, InNP L → InCircuitSize (polyBound c_s k_s) L) →
        MW18BootstrapSpec (polyBound c₁ k₁) (polyBound c₂ k₂)
          (polyBound c_s k_s) (polyBound c_w k_w) V →
        NTimeHierarchyGap (polyBound c₁ k₁) (polyBound c₂ k₂) →
        MW18EasyWitnessForNPAndNQPCore.HasEasyWitnesses V (polyBound c_w k_w)) ∧
      (∀ {k₁ k₂ k_s k_w : Nat} {V : NDVerifier},
        (∀ L : Word → Bool, InNQP L → InCircuitSize (quasipolyBound k_s) L) →
        MW18BootstrapSpec (quasipolyBound k₁) (quasipolyBound k₂)
          (quasipolyBound k_s) (quasipolyBound k_w) V →
        NTimeHierarchyGap (quasipolyBound k₁) (quasipolyBound k₂) →
        MW18EasyWitnessForNPAndNQPCore.HasEasyWitnesses V (quasipolyBound k_w))) ∧
    -- (3) Scale jump `NP ⊆ NQP ⊆ NEXP` and super-polynomial `quasipoly^r < 2^(n+1)` gap:
    ((∀ L : Word → Bool, (InNP L → InNQP L) ∧ (InNQP L → InNEXP L)) ∧
      (∀ c r : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (quasipolyBound c n) ^ r < expBound 1 n)) :=
  ⟨⟨ikw_easy_witness_dichotomy, hard_table_verifier_forces_no_easy_witness,
      fun sys hE hD hS hF => williams_nexp_ntime_hierarchy_bridge sys hE hD hS hF⟩,
    ⟨fun hNP hBoot hHier => mw18_easy_witness_lemma_np hNP hBoot hHier,
      fun hNQP hBoot hHier => mw18_easy_witness_lemma_nqp hNQP hBoot hHier⟩,
    ⟨np_subset_nqp_subset_nexp, quasipoly_pow_lt_exp_eventually⟩⟩

/-! ## Bridge 2: `PNP.WilliamsACC0Bridge` — Williams `NEXP ⊄ ACC⁰` to MW18 `NQP ⊄ ACC⁰` / `ACC⁰ ∘ THR` -/

/-- **Bridge 2 (`mw18_bridge_williams_acc0_nexp_to_nqp`):**
Connects Williams's `SYM⁺` / `ACC⁰` machinery in `PNP.WilliamsACC0Bridge` (degree-`1` `SYM⁺`
representations of `AND_n`/`OR_n`/`MOD_m`, `williams_symPlus_implies_nexp_lower_bound`, and the
`TC⁰`/`P/poly` monomial-count barrier `symPlus_degree_monomial_barrier`) directly with
Murray–Williams's strengthened `NQP ⊄ ACC⁰[m]` and `NQP ⊄ ACC⁰[m] ∘ THR` theorems, exact
`fastZetaNat` `#SAT` counting, and the concrete `acc0ToACC0Thr` embedding. -/
theorem mw18_bridge_williams_acc0_nexp_to_nqp :
    -- (1) Williams `SYM⁺` degree-1 gates, `NEXP` bridge, and monomial-count barrier:
    ((∀ n : Nat, (andAllSymPlus n).deg = 1 ∧ (orAllSymPlus n).deg = 1) ∧
      (∀ {S D_bound splitK M_bound T_compile : Nat → Nat}, WilliamsComplexitySystem →
        (∀ V : SuccinctTableVerifier, EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
        (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
        AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile →
        (∃ n₀ : Nat, ∀ n ≥ n₀,
          (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
            (n + 1) * (n + 1) < 2 ^ n) → False) ∧
      (∀ (n : Nat) (P : IntPTF n),
        (∀ x : Word, x.length = n → P.evalMask (wordToMask x) = (majMajParity n).eval x) →
        n ≤ P.deg)) ∧
    -- (2) MW18 strengthened `NQP ⊄ ACC⁰[m]` and `NQP ⊄ ACC⁰[m] ∘ THR` from `SYM⁺` polynomial method:
    ((∀ {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat},
        MW18AlgorithmicLBSystem (acc0CircuitClass m d) (quasipolyBound k)
          sCAPP (symPlusSatTime (fun r => r / 4) M_bound T_compile) wSize tSmall tBig w →
        PolyMethodSymPlusCAPP (acc0CircuitClass m d) sCAPP (fun r => r / 4) M_bound T_compile →
        (∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4)) →
        (∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) →
        ∃ L : Word → Bool, InNQP L ∧ ¬ InACC0Quasipoly m d k L) ∧
      (∀ {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat},
        MW18AlgorithmicLBSystem (acc0ThrCircuitClass m d) (quasipolyBound k)
          sCAPP (symPlusSatTime (fun r => r / 4) M_bound T_compile) wSize tSmall tBig w →
        PolyMethodSymPlusCAPP (acc0ThrCircuitClass m d) sCAPP (fun r => r / 4) M_bound T_compile →
        (∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4)) →
        (∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) →
        ∃ L : Word → Bool, InNQP L ∧ ¬ InACC0ThrQuasipoly m d k L)) ∧
    -- (3) Exact `fastZetaNat` `#SAT` counting and exact `ACC⁰ ⊆ ACC⁰ ∘ THR` embedding:
    ((∀ {m : Nat} (S : SymPlusCircuit m),
        symPlusExactCount S = ((List.range (2 ^ m)).filter fun mask => S.evalMask mask).length) ∧
      (∀ {m d : Nat} {s : Nat → Nat} {L : Word → Bool},
        InACC0Size m d s L → InACC0ThrSize m (d + 1) (fun n => n + s n) L)) :=
  ⟨⟨fun n => ⟨(andAll_in_symPlus_deg1 n).1, (orAll_in_symPlus_deg1 n).1⟩,
      fun sys hE hD hB hF => williams_symPlus_implies_nexp_lower_bound sys hE hD hB hF,
      fun n P hrep => (symPlus_degree_monomial_barrier n).2.2.1.2.2 P hrep⟩,
    ⟨fun sys poly hM hT => mw18_nqp_not_in_acc0_from_poly_method sys poly hM hT,
      fun sys poly hM hT => mw18_nqp_not_in_acc0_thr_from_poly_method sys poly hM hT⟩,
    ⟨fun S => symPlus_fastZeta_counts_exact S, fun h => inACC0Size_subset_inACC0ThrSize h⟩⟩

/-! ## Bridge 3: `PNP.WilliamsPolynomialMethod` — Polynomial-Method Engine & MW18 `CAPP` Sharpness -/

/-- **Bridge 3 (`mw18_bridge_williams_poly_method_and_capp`):**
Connects the $\mathbb{F}_2$ polynomial-method engine in `PNP.WilliamsPolynomialMethod`
(`fastZetaF2_involutive`, `andAll_unique_degree_n`, `orAll_unique_degree_n`, and
`williams_polynomial_batch_implies_nexp_lower_bound`) with Murray–Williams's `NonTrivialCAPP`
interface (`nontrivialCAPP_decides_gapSAT`, `symPlusSatTime_beats_quasipoly`) and CAPP sharpness
(`brute_force_capp_fails_quasipoly_savings`, `poly_savings_insufficient_for_quasipoly_gap`). -/
theorem mw18_bridge_williams_poly_method_and_capp :
    -- (1) Multilinear `F_2` Möbius involutivity & exact degree-`n` wall (`WilliamsPolynomialMethod`):
    ((∀ (n : Nat) (v : List Bool), v.length = 2 ^ n → fastZetaF2 n (fastZetaF2 n v) = v) ∧
      (∀ (n : Nat) (p : F2Poly n), (∀ mask < 2 ^ n, p.eval mask = andAll n mask) →
        1 ≤ n → ¬ HasDegreeAtMost n (n - 1) p.coeffs) ∧
      (∀ (n : Nat) (p : F2Poly n), (∀ mask < 2 ^ n, p.eval mask = orAll n mask) →
        1 ≤ n → ¬ HasDegreeAtMost n (n - 1) p.coeffs) ∧
      (∀ {S D_bound splitK T_poly : Nat → Nat}, WilliamsComplexitySystem →
        (∀ V : SuccinctTableVerifier, EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
        (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
        AdmitsPolynomialBatchSAT D_bound splitK T_poly →
        (∃ n₀ : Nat, ∀ n ≥ n₀,
          (S n + (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) + D_bound n + n + 1) *
            (n + 1) * (n + 1) < 2 ^ n) → False)) ∧
    -- (2) MW18 `NonTrivialCAPP` `GapSAT` soundness & `SYM⁺` super-quasipolynomial speedup:
    ((∀ {𝒞 : CircuitClass} {sB tB : Nat → Nat} (A : NonTrivialCAPP 𝒞 sB tB) (C : 𝒞.Circ),
        𝒞.size C ≤ sB (𝒞.varCount C) →
        (classAcceptCount 𝒞 C = 2 ^ 𝒞.varCount C → A.decidesTautVsHalf C = true) ∧
        (2 * classAcceptCount 𝒞 C ≤ 2 ^ 𝒞.varCount C → A.decidesTautVsHalf C = false)) ∧
      (∀ {M_bound T_compile : Nat → Nat} {w : Nat},
        (∃ m₁ : Nat, ∀ m ≥ m₁, M_bound m ≤ 2 ^ (m / 4)) →
        (∃ m₂ : Nat, ∀ m ≥ m₂, T_compile m ≤ 2 ^ (m / 2)) →
        BeatsBruteForceQuasipoly (symPlusSatTime (fun m => m / 4) M_bound T_compile) w)) ∧
    -- (3) Exact sharpness: brute force and polynomial savings fail `BeatsBruteForceQuasipoly`:
    ((∀ w : Nat, ¬ BeatsBruteForceQuasipoly (fun m => 2 ^ m) w) ∧
      (∀ k : Nat, ¬ BeatsBruteForceQuasipoly (fun m => 2 ^ m / (m + 1) ^ k) 2)) :=
  ⟨⟨fastZetaF2_involutive,
      fun n p hrep hn => (andAll_unique_degree_n n p hrep).2.2.2 hn,
      fun n p hrep hn => ((orAll_unique_degree_n n p hrep).2 hn).2,
      fun sys hE hD hB hF => williams_polynomial_batch_implies_nexp_lower_bound sys hE hD hB hF⟩,
    ⟨fun A C hsz => nontrivialCAPP_decides_gapSAT A C hsz,
      fun hM hT => symPlusSatTime_beats_quasipoly hM hT⟩,
    ⟨brute_force_capp_fails_quasipoly_savings, poly_savings_insufficient_for_quasipoly_gap⟩⟩

/-! ## Bridge 4: `PNP.Nisan91AC0DesignCore` — Algebraic Designs, Yao Hybrids & MW18 NW Reconstruction -/

/-- **Bridge 4 (`mw18_bridge_nisan91_design_and_nw_witness`):**
Connects Nisan's explicit algebraic polynomial-graph combinatorial designs (`polyDesign`,
`polyDesignFull`) and Yao next-bit hybrid averaging (`yao_hybrid_next_bit_predictor`) in
`PNP.Nisan91AC0DesignCore` directly with Murray–Williams's hard-witness NW PRG
(`mw18_nw_polyDesign_witness_prg`), NW distinguisher circuit reconstruction
(`mw18_nw_distinguisher_reconstructs_witness_circuit`), and worst-case-hard witness promise-`BPP`
derandomization (`mw18_worst_case_hard_witness_derandomizes_bpp`). -/
theorem mw18_bridge_nisan91_design_and_nw_witness :
    -- (1) Explicit algebraic polynomial-graph design parameters (`Nisan91AC0DesignCore`):
    ((∀ (q ℓ a : Nat) (hq : Nat.Prime q) (hℓ : ℓ ≤ q),
        (∀ i : Fin (q ^ (a + 1)), ((polyDesign q ℓ a hq hℓ).sets i).card = ℓ) ∧
        (∀ i j : Fin (q ^ (a + 1)), i ≠ j →
          ((polyDesign q ℓ a hq hℓ).sets i ∩ (polyDesign q ℓ a hq hℓ).sets j).card ≤ a)) ∧
      -- (2) Yao next-bit hybrid averaging on any generator `G` (`m ≥ 1`):
      (∀ {t m : Nat}, 1 ≤ m → ∀ (G : (Fin t → Bool) → (Fin m → Bool)) (E : (Fin m → Bool) → Bool),
        ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
          distAdv G E / (m : ℚ) ≤
            genProb G (fun y => Nisan91AC0DesignCore.nextBitPred E flip i r₀ y == y i) -
              (1 : ℚ) / 2)) ∧
    -- (3) MW18 witness-table algebraic NW PRG, circuit reconstruction & promise-`BPP` derandomization:
    ((∀ {q ℓ a s invEps : Nat} (hq : Nat.Prime q) (hℓ : ℓ ≤ q) {y : Word},
        IsAvgCaseHardB2 ℓ (s + 3 * q ^ (a + 1) * 2 ^ a) (invEps * q ^ (a + 1))
          (witnessToFinFn ℓ y) →
        FoolsB2Circuits (q * q) (q ^ (a + 1))
          (mw18WitnessNWGen (polyDesign q ℓ a hq hℓ) y) s invEps) ∧
      (∀ {m d ℓ a invEps : Nat}, 1 ≤ m → ∀ (D : NisanDesign m d ℓ a) (y : Word) {D_c : B2Circuit},
        D_c.WellFormed → D_c.varCount = m →
        DistinguishesWithInvAdv d m (mw18WitnessNWGen D y) (evalB2Fin D_c) invEps →
        ∃ C : B2Circuit,
          C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D_c.size + 3 * m * 2 ^ a ∧
          (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
            2 * (invEps * m) * agreeCount ℓ (evalB2Fin C) (witnessToFinFn ℓ y)) ∧
      (∀ {n m d ℓ_enc a wSize s : Nat}, 1 ≤ m → ∀ (D : NisanDesign m d ℓ_enc a)
        (enc : WorstToAvgWitnessEncoding ℓ_enc wSize (s + 3 * m * 2 ^ a) (6 * m))
        {y : Word}, ¬ HasWitnessCircuitOfSize wSize y →
        ∀ {C : B2Circuit} {prom : (Fin n → Bool) → Prop} {target : (Fin n → Bool) → Bool},
          IsPromiseBPPCircuit n m C prom target → C.size ≤ s →
          ∀ x : Fin n → Bool, prom x →
            derandBPP n d m (mw18WitnessNWGen D (enc.encode y)) C x = target x)) :=
  ⟨⟨fun q ℓ a hq hℓ => ⟨(polyDesign q ℓ a hq hℓ).card_eq, (polyDesign q ℓ a hq hℓ).inter_le⟩,
      fun hm G E => yao_hybrid_next_bit_predictor hm G E⟩,
    ⟨mw18_nw_polyDesign_witness_prg,
      mw18_nw_distinguisher_reconstructs_witness_circuit,
      mw18_worst_case_hard_witness_derandomizes_bpp⟩⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Barriers, Constructive Core & MW18 Escape Route -/

/-- **Bridge 5 (`mw18_bridge_grand_barrier_synthesis`):**
Unites Murray–Williams's `NP`/`NQP` Easy Witness Lemmas and `NQP ⊄ ACC⁰` / `ACC⁰ ∘ THR` theorems
with the choice-free constructive separations (`satActiveVars_eq_sat`,
`¬ InPPoly diagonalHardLang`) and barrier contrasts (white-box non-extensionality, Razborov–Rudich
natural proofs vs. `firstHardTable` anti-largeness with `uniformHits = 1`, indirect-diagonalization
quartic tableau ceiling, and Williams's `AlgorithmicLowerBoundHypothesis` + `n + G` Tseitin
frontier) from `PNP.GrandBarrierSynthesis`. The arithmetic consistency premise
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified capstone atlas theorem below. -/
theorem mw18_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) MW18 core theorems (NP/NQP Easy Witness Lemma & NQP ⊄ ACC⁰ / ACC⁰ ∘ THR):
    ((∀ {c₁ k₁ c₂ k₂ c_s k_s c_w k_w : Nat} {V : NDVerifier},
        (∀ L : Word → Bool, InNP L → InCircuitSize (polyBound c_s k_s) L) →
        MW18BootstrapSpec (polyBound c₁ k₁) (polyBound c₂ k₂)
          (polyBound c_s k_s) (polyBound c_w k_w) V →
        NTimeHierarchyGap (polyBound c₁ k₁) (polyBound c₂ k₂) →
        MW18EasyWitnessForNPAndNQPCore.HasEasyWitnesses V (polyBound c_w k_w)) ∧
      (∀ {𝒞 : CircuitClass} {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat},
        MW18AlgorithmicLBSystem 𝒞 sCirc sCAPP tCAPP wSize tSmall tBig w →
        NonTrivialCAPP 𝒞 sCAPP tCAPP →
        BeatsBruteForceQuasipoly tCAPP w →
        ∃ L : Word → Bool, InNQP L ∧ ¬ 𝒞.InClass sCirc L)) ∧
    -- (2) Constructive choice-free separations from `GrandBarrierSynthesis` (first two conjuncts):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier contrasts from `GrandBarrierSynthesis`:
    ((∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ {S invDenom : Nat → Nat} (E : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure E invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hcore := unconditional_constructive_separations_choice_free
  have hbar := four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun hNP hB hH => mw18_easy_witness_lemma_np hNP hB hH,
      fun sys capp hF => (mw18_nontrivial_capp_plus_ewl_implies_nqp_lb sys capp hF).2⟩,
    ⟨hcore.1, hcore.2.1⟩,
    ⟨hbar.1.2, hbar.2.1.1, hbar.2.1.2, hbar.2.2.2.1⟩⟩

/-! ## Unified Capstone Atlas Theorem -/

/-- **Murray–Williams (`2018`/`2020`) Quasi-Polynomial `ACC⁰` Lower Bounds Unified Atlas
(`murray_williams_2018_quasipoly_acc0_lower_bounds_atlas`):**
Master capstone theorem uniting:
1. Murray–Williams Easy Witness Lemmas for `NP` and `NQP` (`mw18_easy_witness_lemma_np`,
   `mw18_easy_witness_lemma_nqp`) and NW witness-table derandomization;
2. Theorem 1 (`mw18_nontrivial_capp_plus_ewl_implies_nqp_lb`) together with the polynomial-method
   `SYM⁺` specializations `NQP ⊄ ACC⁰[m]` (`mw18_nqp_not_in_acc0_from_poly_method`) and
   `NQP ⊄ ACC⁰[m] ∘ THR` (`mw18_nqp_not_in_acc0_thr_from_poly_method`);
3. Scale-jump and CAPP sharpness theorems (`np_subset_nqp_subset_nexp`, `quasipoly_gap_strict`,
   `quasipoly_pow_lt_exp_eventually`, `brute_force_capp_fails_quasipoly_savings`,
   `poly_savings_insufficient_for_quasipoly_gap`, `capp_errDenom_four_not_strict`);
4. All four executable `decide`-verified witnesses (circuit compression, `MOD_6`/`THR` on
   `{0, 1}³`, Žák interval telescoping, and quasi-polynomial vs. exponential growth at
   `n = 16, 32, 64`);
5. Live cross-module coherence with all five public `PNP` modules (`EasyWitnessWilliamsBridge`,
   `WilliamsACC0Bridge`, `WilliamsPolynomialMethod`, `Nisan91AC0DesignCore`, and
   `GrandBarrierSynthesis`). -/
theorem murray_williams_2018_quasipoly_acc0_lower_bounds_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Easy Witness Lemmas for `NP` and `NQP` + Žák delayed-diagonalization contradiction:
    ((∀ {c₁ k₁ c₂ k₂ c_s k_s c_w k_w : Nat} {V : NDVerifier},
        (∀ L : Word → Bool, InNP L → InCircuitSize (polyBound c_s k_s) L) →
        MW18BootstrapSpec (polyBound c₁ k₁) (polyBound c₂ k₂)
          (polyBound c_s k_s) (polyBound c_w k_w) V →
        NTimeHierarchyGap (polyBound c₁ k₁) (polyBound c₂ k₂) →
        MW18EasyWitnessForNPAndNQPCore.HasEasyWitnesses V (polyBound c_w k_w)) ∧
      (∀ {k₁ k₂ k_s k_w : Nat} {V : NDVerifier},
        (∀ L : Word → Bool, InNQP L → InCircuitSize (quasipolyBound k_s) L) →
        MW18BootstrapSpec (quasipolyBound k₁) (quasipolyBound k₂)
          (quasipolyBound k_s) (quasipolyBound k_w) V →
        NTimeHierarchyGap (quasipolyBound k₁) (quasipolyBound k₂) →
        MW18EasyWitnessForNPAndNQPCore.HasEasyWitnesses V (quasipolyBound k_w)) ∧
      (∀ {a b : Nat}, a < b → ∀ (L sim : Nat → Bool),
        (∀ m : Nat, a ≤ m → m < b → L m = sim (m + 1)) →
        L b = !(sim a) → ¬ (∀ m : Nat, a ≤ m → m ≤ b → sim m = L m))) ∧
    -- (2) Theorem 1 (`NQP ⊄ 𝒞`) & `ACC⁰` / `ACC⁰ ∘ THR` polynomial-method specializations:
    ((∀ {𝒞 : CircuitClass} {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat},
        MW18AlgorithmicLBSystem 𝒞 sCirc sCAPP tCAPP wSize tSmall tBig w →
        NonTrivialCAPP 𝒞 sCAPP tCAPP →
        BeatsBruteForceQuasipoly tCAPP w →
        ∃ L : Word → Bool, InNQP L ∧ ¬ 𝒞.InClass sCirc L) ∧
      (∀ {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat},
        MW18AlgorithmicLBSystem (acc0CircuitClass m d) (quasipolyBound k)
          sCAPP (symPlusSatTime (fun r => r / 4) M_bound T_compile) wSize tSmall tBig w →
        PolyMethodSymPlusCAPP (acc0CircuitClass m d) sCAPP (fun r => r / 4) M_bound T_compile →
        (∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4)) →
        (∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) →
        ∃ L : Word → Bool, InNQP L ∧ ¬ InACC0Quasipoly m d k L) ∧
      (∀ {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat},
        MW18AlgorithmicLBSystem (acc0ThrCircuitClass m d) (quasipolyBound k)
          sCAPP (symPlusSatTime (fun r => r / 4) M_bound T_compile) wSize tSmall tBig w →
        PolyMethodSymPlusCAPP (acc0ThrCircuitClass m d) sCAPP (fun r => r / 4) M_bound T_compile →
        (∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4)) →
        (∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) →
        ∃ L : Word → Bool, InNQP L ∧ ¬ InACC0ThrQuasipoly m d k L)) ∧
    -- (3) Scale jumps & CAPP savings sharpness:
    ((∀ L : Word → Bool, (InNP L → InNQP L) ∧ (InNQP L → InNEXP L)) ∧
      (∀ k c : Nat, 1 ≤ k → ∃ n₀ : Nat, ∀ n ≥ n₀,
        c * quasipolyBound k (n + 1) + c < quasipolyBound (k + 1) n) ∧
      (∀ w : Nat, ¬ BeatsBruteForceQuasipoly (fun m => 2 ^ m) w) ∧
      (∀ k : Nat, ¬ BeatsBruteForceQuasipoly (fun m => 2 ^ m / (m + 1) ^ k) 2)) ∧
    -- (4) Four executable `decide` witnesses:
    ((witness1Circuit.size < witness1Target.length ∧
        ttOfB2Circuit 2 witness1Circuit = witness1Target ∧
        HasWitnessCircuitOfSize 2 witness1Target) ∧
      ((all3BitWords.filter witness2Mod6Circuit.eval).length = 6 ∧
        (all3BitWords.filter witness2ThrGate.eval).length = 3 ∧
        (all3BitWords.filter witness2ACC0ThrCircuit.eval).length = 5) ∧
      (witness3ZakEndpoint 0 < witness3ZakEndpoint 1 ∧
        witness3ZakEndpoint 1 < witness3ZakEndpoint 2 ∧
        witness3Sim 1 ≠ witness3DiagLang 1) ∧
      ((Nat.log2 32) ^ 2 < 32 ∧ (Nat.log2 64) ^ 2 < 64 ∧
        quasipolyBound 2 62 < expBound 1 62)) ∧
    -- (5) Cross-module coherence across all 5 public `PNP` bridges:
    ((∀ S : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n) →
        ¬ EasyWitnessWilliamsBridge.HasEasyWitnesses (hardTableVerifier S) S) ∧
      (∀ {m : Nat} (S : SymPlusCircuit m),
        symPlusExactCount S = ((List.range (2 ^ m)).filter fun mask => S.evalMask mask).length) ∧
      (∀ (n : Nat) (v : List Bool), v.length = 2 ^ n → fastZetaF2 n (fastZetaF2 n v) = v) ∧
      (∀ (q ℓ a : Nat) (hq : Nat.Prime q) (hℓ : ℓ ≤ q) (i j : Fin (q ^ (a + 1))), i ≠ j →
        ((polyDesign q ℓ a hq hℓ).sets i ∩ (polyDesign q ℓ a hq hℓ).sets j).card ≤ a) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have h1 := mw18_bridge_easy_witness_ikw_vs_mw18
  have h2 := mw18_bridge_williams_acc0_nexp_to_nqp
  have h3 := mw18_bridge_williams_poly_method_and_capp
  have h4 := mw18_bridge_nisan91_design_and_nw_witness
  have h5 := mw18_bridge_grand_barrier_synthesis
  refine ⟨⟨h1.2.1.1, h1.2.1.2, fun hab L sim hs hb => zak_delayed_diag_contradiction hab L sim hs hb⟩,
    ⟨h5.1.2, h2.2.1.1, h2.2.1.2⟩,
    ⟨h1.2.2.1, fun k c hk => quasipoly_gap_strict k c hk, h3.2.2.1, h3.2.2.2⟩,
    ⟨⟨witness1_circuit_compression_decide.2.2.2.1,
        witness1_circuit_compression_decide.2.2.2.2.1,
        witness1_hasWitnessCircuitOfSize⟩,
      ⟨witness2_acc0_mod6_and_thr_decide.2.2.2.2.2.1,
        witness2_acc0_mod6_and_thr_decide.2.2.2.2.2.2.2.2.2.2.1,
        witness2_acc0_mod6_and_thr_decide.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
      ⟨witness3_zak_interval_telescoping_decide.2.2.2.2.1,
        witness3_zak_interval_telescoping_decide.2.2.2.2.2.1,
        witness3_zak_interval_telescoping_decide.2.2.2.2.2.2.2.2.2⟩,
      ⟨witness4_quasipoly_vs_exp_separation_decide.2.2.2.2.1,
        witness4_quasipoly_vs_exp_separation_decide.2.2.2.2.2.2.2.1,
        witness4_quasipoly_vs_exp_separation_decide.2.2.2.2.2.2.2.2.2.1⟩⟩,
    ⟨h1.1.2.1, h2.2.2.1, h3.1.1, fun q ℓ a hq hℓ i j hij => (h4.1.1 q ℓ a hq hℓ).2 i j hij,
      h5.2.1.2⟩⟩

end PNP.QuasipolyACC0LowerBoundsMW18Atlas
