/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PZ24NullstellensatzCoeffLPAndDualCore
import PNP.PZ24PHPUnaryNullstellensatzUBCore
import PNP.PZ24CoeffSizeSeparationAndORDUB
import PNP.PigeonholeTreeResolution
import PNP.IdealProofSystemCore
import PNP.PolynomialCalculusPHPCore
import PNP.ODonnellSoSBitComplexity
import PNP.OrderingPrincipleSeparation
import PNP.BIKPPNullstellensatzDesignLB
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Nullstellensatz Total Coefficient Size Bounds (`PZ '24` Atlas)

This synthesis atlas imports **zero** Mathlib modules directly; it unites the three-module
formalization of Aaron Potechin and Aaron Zhang (*Nullstellensatz Total Coefficient Size Bounds
for the Pigeonhole Principle*, *ICALP '24*, `https://doi.org/10.4230/LIPIcs.ICALP.2024.117`) with
the repository's proof-complexity, algebraic-proof-system, and complexity-barrier framework.

Prior-art acknowledgement: builds on `PNP.PigeonholeTreeResolution`, `PNP.IdealProofSystemCore`,
`PNP.PolynomialCalculusPHPCore`, `PNP.ODonnellSoSBitComplexity`, `PNP.OrderingPrincipleSeparation`,
and `PNP.BIKPPNullstellensatzDesignLB`; complements `cslib-frontier`
(`Logics/Propositional/Algebraic/Nullstellensatz/Proof.lean`), which models algebraic
Nullstellensatz proofs over arbitrary commutative rings without total coefficient size LPs or
explicit `PHP_n` / `ORD_n` coefficient bounds.

## Architectural Map

1. **Core `PZ '24` Formalization Across Modules 1–3 (`Section 1`):**
   - **LP Weak Duality, Symmetric Dual & `Theorem 1` (`PNP.PZ24NullstellensatzCoeffLPAndDualCore`):**
     twin-variable monomials/weakenings with `[PZ24-E3]` complementary-literal guard
     (`pz24_erratum_e3_complementary_guard`), LP weak duality (`prop12_weak_duality` /
     `prop12_weak_duality_general`), symmetric dual `D` (`lemma16_expect_dual_mul_of_indep`,
     `cor17_expect_dual`, `lemma19_expect_dual_weakening_zero`, `cor21_expect_dual_flip`,
     `lemma24_expect_dual_wSign`, `lemma25_expect_dual_weakening_sq_le`, `lemma26_expect_dual_sq`,
     `cor27_expect_dual_sq_le`), and the `Ω(n^{3/4} (2 / √e)^n)` Nullstellensatz total
     coefficient size lower bound for both `PHP_n` and `FPHP_n` (`theorem1_php_fphp_stirling_lb`,
     plus rational & elementary `(16/11)^n` forms).
   - **Unary Divide-and-Conquer Upper Bound for `PHP_n` (`PNP.PZ24PHPUnaryNullstellensatzUBCore`):**
     repaired terminating divide-and-conquer recurrence `[PZ24-E1]`
     (`pz24_erratum_e1_published_recurrence_loops`, `repairedPHPSizeRec_plus_telescope_le`) and
     explicit `±1`-integer `NSWeakeningProof Int (phpTwinAxioms n)` of `totalCoeffSize ≤ 2^{5(n+1)}`
     (`theorem2_php_unary_ns_upper_bound`, `4 / 23 / 219` terms for `n = 1, 2, 3`).
   - **Coefficient-Size Separation & `ORD_n` Upper Bound (`PNP.PZ24CoeffSizeSeparationAndORDUB`):**
     `14 < 17` and generalized `4 / 3` fractional-vs-monomial separation
     (`remark3_appendix_a_separation`), explicit `2^n - n` nice-transitivity unary Nullstellensatz
     proof for `ORD_n` (`theorem4_theorem32_ord_unary_ub`), and `[PZ24-E2]` swapped-case refutation
     (`pz24_erratum_e2_published_case_swap`).

2. **Cross-System Proof-Complexity Bridges (`Section 2`):**
   - `phpCNF` unsatisfiability (`PigeonholeTreeResolution.phpCNF_unsat`) and `PolynomialCalculusPHP`
     degree/monomial-count lower bounds (`pc_phpCNF_degree_ge_n`, `pc_phpCNF_monomialCount_ge_exp`)
     vs. `PZ '24` tight `2^{Θ(n)}` `PHP_n` / `FPHP_n` Nullstellensatz total coefficient bounds;
   - Exact semantic tournament bridge `ordToGtFlipAssign` linking `OrderingPrincipleSeparation.gtCNF`
     (`O(n^3)` `RegularResProof` upper bound vs. `2^{n-1}` `TreeResProof` lower bound) with
     `ordAxioms` (`2^n - n` unary Nullstellensatz upper bound);
   - Coefficient-size vs. bit-complexity vs. degree panorama connecting `PZ '24` (`Remark 3`),
     `O'Donnell '17` doubly exponential `SoS` coefficients (`odonnell_sos_doubly_exp_coeff_lb`,
     `odonnell_sos_exponential_bit_complexity`), and `BIKPP`/`BGIP` linear `Ω(N / q^2)` degree walls
     (`bikpp_count_q_ns_degree_lb`, `bgip_count_q_pc_degree_lb`).

3. **Complexity Barriers & Peano Capstone (`Sections 3–4`):**
   - Four Peano-free barrier bridges (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis`) and the unconditional atlas;
   - Sole Peano-consistency capstone carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

namespace PNP.NullstellensatzTotalCoeffSizeAtlas

open PNP.PigeonholeTreeResolution
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.ODonnellSoSBitComplexity
open PNP.OrderingPrincipleSeparation
open PNP.RegularResAndROBP (RegularResProof)
open PNP.BIKPPNullstellensatzDesignLB
open PNP.AlgebraicProofCore (AlgNSRefutation)
open PNP.ModularCountingPrinciplesCore (countCompletePolySystem)
open PNP.AlgebrizationBarrier
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool)
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof VNC1Proof V1Proof phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open PNP.GrandBarrierSynthesis
open PNP.PZ24NullstellensatzCoeffLPAndDualCore
open PNP.PZ24PHPUnaryNullstellensatzUBCore
open PNP.PZ24CoeffSizeSeparationAndORDUB

/-! ## Section 1: Unified `PZ '24` Proof-Complexity Suite (Errata-Repaired Core) -/

/-- **Unified `PZ '24` Results Suite (`pz24_unified_theorem_suite`):**
aggregates the four core `PZ '24` theorems (`Theorem 1`, `Theorem 2 / 29`, `Remark 3 / Appendix A`,
and `Theorem 4 / 32`) together with the three formal errata witnesses `[PZ24-E1..E3]`. -/
theorem pz24_unified_theorem_suite :
    -- (1) Theorem 1: Ω(n^{3/4} (2 / √e)^n) total coeff size LB for PHP_n and FPHP_n over ℝ
    (∃ c : ℝ, 0 < c ∧
      ∀ {n : Nat}, 1 ≤ n →
        (∀ π : NSWeakeningProof ℝ (phpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize) ∧
        (∀ π : NSWeakeningProof ℝ (fphpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize)) ∧
    -- (2) Theorem 2 / 29: 2^{5(n+1)} unary (±1) Nullstellensatz UB for PHP_n
    (∀ {n : Nat} (hn : 1 ≤ n),
      let π := (phpUnaryNSProofInt n hn).castIntRing (R := ℝ)
      (∀ t ∈ π.terms, t.coeff = 1 ∨ t.coeff = -1) ∧
      π.totalCoeffSize ≤ ((2 ^ (5 * (n + 1)) : Nat) : ℝ)) ∧
    -- (3) Remark 3 / Appendix A: 14 < 17 separation and general m ≥ 2 fractional < monomial gap
    ((sepMFracProof 3).totalCoeffSize = 14 ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] (π : NSWeakeningProof R (sepMAxioms 3)),
        17 ≤ π.monomialTermCount) ∧
      (∀ m : Nat, 2 ≤ m → (sepMFracProof m).totalCoeffSize < (2 * (2 : ℚ) ^ m + 1))) ∧
    -- (4) Theorem 4 / 32: 2^n - n nice-transitivity unary Nullstellensatz UB for ORD_n
    (∀ {n : Nat} (hn : 3 ≤ n),
      let π := (ordNSProof n hn).castIntRing (R := ℝ)
      π.totalCoeffSize = ((2 ^ n - n : Nat) : ℝ) ∧
      (∀ t ∈ π.terms, t.coeff = 1) ∧
      (∀ t ∈ (ordTransSpecs n).map OrdTransSpec.toTerm, IsNiceTransWeakening t.weakening)) ∧
    -- (5) Errata Witnesses [PZ24-E1..E3]
    ((publishedAppBRecStep 2 = 2 ∧ publishedAppBRecStep 3 = 3) ∧
      (ordRel pz24E2CounterexampleA 3 0 = true ∧
        HasMinOn pz24E2CounterexampleA {1, 2, 3} ∧
        (∀ s ∈ ordTransSpecs 4, 0 < s.i.val →
          s.toTerm.weakening.evalBool pz24E2CounterexampleA = false) ∧
        ordRel pz24E2CounterexampleB 3 0 = true ∧
        ¬ HasMinOn pz24E2CounterexampleB {1, 2, 3} ∧
        (∀ s ∈ ordTransSpecs 4, s.i.val = 0 → s.k.val = 3 →
          s.toTerm.weakening.evalBool pz24E2CounterexampleB = false)) ∧
      (∀ {n : Nat} {W : TwinMonomial (Fin ((n + 1) * n))} {i : Fin (n + 1)} {j : Fin n},
        phpVar n i j ∈ W.pos → phpVar n i j ∈ W.neg →
        hwSet n W i = ∅ ∧ ∀ f : SingleHoleAssign n, W.evalBool (singleHoleToBool n f) = false)) := by
  refine ⟨theorem1_php_fphp_stirling_lb, fun hn => theorem2_php_unary_ns_upper_bound hn,
    ⟨remark3_appendix_a_separation.1, remark3_appendix_a_separation.2.1,
      remark3_appendix_a_separation.2.2.2⟩,
    fun hn => ⟨(theorem4_theorem32_ord_unary_ub hn).1, (theorem4_theorem32_ord_unary_ub hn).2.1,
      (theorem4_theorem32_ord_unary_ub hn).2.2.2⟩,
    ⟨⟨pz24_erratum_e1_published_recurrence_loops.1,
        pz24_erratum_e1_published_recurrence_loops.2.1⟩,
      ⟨pz24_erratum_e2_published_case_swap.1, pz24_erratum_e2_published_case_swap.2.1,
        by decide, pz24_erratum_e2_published_case_swap.2.2.2.2.1,
        pz24_erratum_e2_published_case_swap.2.2.2.2.2.1, by decide⟩,
      fun hp hn' => pz24_erratum_e3_complementary_guard hp hn'⟩⟩

/-! ## Section 2: Cross-System Proof-Complexity Bridges -/

private theorem phpTotalityClause_eval_iff_pigeonAxiom (n : Nat) (i : Fin (n + 1))
    (a : Fin ((n + 1) * n) → Bool) :
    (phpTotalityClause n i).eval a = true ↔ (phpPigeonAxiom n i).evalBool a = false := by
  rw [Clause.eval_eq_true_iff]
  unfold phpTotalityClause
  simp only [List.mem_map, List.mem_finRange, true_and, Lit.eval]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj⟩
    dsimp only at hj
    rw [beq_true] at hj
    cases hev : (phpPigeonAxiom n i).evalBool a
    · rfl
    · rw [TwinMonomial.evalBool_eq_true_iff] at hev
      have hneg := hev.2 (phpVar n i j) (by
        simp [phpPigeonAxiom, Finset.mem_image])
      simp [hj] at hneg
  · intro hfls
    by_contra hnone
    have hall : ∀ j : Fin n, a (phpVar n i j) = false := by
      intro j
      cases hv : a (phpVar n i j)
      · rfl
      · exfalso; apply hnone; exact ⟨⟨phpVar n i j, true⟩, ⟨j, rfl⟩, by simp [hv]⟩
    have htru : (phpPigeonAxiom n i).evalBool a = true := by
      rw [TwinMonomial.evalBool_eq_true_iff]
      refine ⟨fun _ hp => by simp [phpPigeonAxiom] at hp, fun v hn => ?_⟩
      simp only [phpPigeonAxiom, Finset.mem_image, Finset.mem_univ, true_and] at hn
      obtain ⟨j, rfl⟩ := hn
      simp [hall j]
    rw [htru] at hfls
    cases hfls

private theorem phpInjectivityClause_eval_iff_holeAxiom (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (a : Fin ((n + 1) * n) → Bool) :
    (phpInjectivityClause n i₁ i₂ j).eval a = true ↔
      (phpHoleAxiom n i₁ i₂ j).evalBool a = false := by
  unfold phpInjectivityClause Clause.eval Lit.eval
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases h1 : a (phpVar n i₁ j) <;> cases h2 : a (phpVar n i₂ j)
  · have hf : (phpHoleAxiom n i₁ i₂ j).evalBool a = false := by
      cases hev : (phpHoleAxiom n i₁ i₂ j).evalBool a
      · rfl
      · rw [TwinMonomial.evalBool_eq_true_iff] at hev
        have := hev.1 (phpVar n i₁ j) (by simp [phpHoleAxiom])
        rw [h1] at this; cases this
    simp [hf]
  · have hf : (phpHoleAxiom n i₁ i₂ j).evalBool a = false := by
      cases hev : (phpHoleAxiom n i₁ i₂ j).evalBool a
      · rfl
      · rw [TwinMonomial.evalBool_eq_true_iff] at hev
        have := hev.1 (phpVar n i₁ j) (by simp [phpHoleAxiom])
        rw [h1] at this; cases this
    simp [hf]
  · have hf : (phpHoleAxiom n i₁ i₂ j).evalBool a = false := by
      cases hev : (phpHoleAxiom n i₁ i₂ j).evalBool a
      · rfl
      · rw [TwinMonomial.evalBool_eq_true_iff] at hev
        have := hev.1 (phpVar n i₂ j) (by simp [phpHoleAxiom])
        rw [h2] at this; cases this
    simp [hf]
  · have ht : (phpHoleAxiom n i₁ i₂ j).evalBool a = true := by
      rw [TwinMonomial.evalBool_eq_true_iff]
      refine ⟨fun v hv => ?_, fun _ hn => by simp [phpHoleAxiom] at hn⟩
      simp only [phpHoleAxiom, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    simp [ht]

/-- **Exact `PHP_n` Semantic CNF-vs-Twin-Axiom Equivalence:**
on every assignment `a : Fin ((n + 1) * n) → Bool`, `(phpCNF n).eval a = true` if and only if
every axiom in `phpTwinAxioms n` evaluates to `false` under `a`. Since `phpCNF_unsat n` proves
`(phpCNF n).eval a = false`, some `ax ∈ phpTwinAxioms n` must evaluate to `true` on every `a`. -/
theorem phpCNF_eval_true_iff_phpTwinAxioms_false (n : Nat) (a : Fin ((n + 1) * n) → Bool) :
    (phpCNF n).eval a = true ↔ ∀ ax ∈ phpTwinAxioms n, ax.evalBool a = false := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro hcnf ax hax
    unfold phpTwinAxioms at hax
    rcases List.mem_append.mp hax with htot | hinj
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      exact (phpTotalityClause_eval_iff_pigeonAxiom n i a).mp
        (hcnf _ (phpTotalityClause_mem_phpCNF n i))
    · obtain ⟨i₁, _, hi1⟩ := List.mem_flatMap.mp hinj
      obtain ⟨i₂, hi2_m, hi2⟩ := List.mem_flatMap.mp hi1
      obtain ⟨_, hi12⟩ := List.mem_filter.mp hi2_m
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi2
      have hlt : i₁.val < i₂.val := decide_eq_true_eq.mp hi12
      exact (phpInjectivityClause_eval_iff_holeAxiom n i₁ i₂ j a).mp
        (hcnf _ (phpInjectivityClause_mem_phpCNF hlt j))
  · intro htwin c hc
    unfold phpCNF at hc
    rcases List.mem_append.mp hc with htot | hinj
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      refine (phpTotalityClause_eval_iff_pigeonAxiom n i a).mpr (htwin _ ?_)
      unfold phpTwinAxioms
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · obtain ⟨i₁, _, hi1⟩ := List.mem_flatMap.mp hinj
      obtain ⟨i₂, hi2_m, hi2⟩ := List.mem_flatMap.mp hi1
      obtain ⟨_, hi12⟩ := List.mem_filter.mp hi2_m
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi2
      refine (phpInjectivityClause_eval_iff_holeAxiom n i₁ i₂ j a).mpr (htwin _ ?_)
      unfold phpTwinAxioms
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, ?_⟩)
      refine List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, hi12⟩, ?_⟩
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

/-- **Bridge 1 (`PHP_n` / `FPHP_n` Cross-System Algebraic & Proof-Size Bridge):**
unites `PigeonholeTreeResolution.phpCNF_unsat`, `phpCNF_eval_true_iff_phpTwinAxioms_false`,
`PolynomialCalculusPHP` degree/monomial bounds (`pc_phpCNF_degree_ge_n`,
`pc_phpCNF_monomialCount_ge_exp`), and `PZ '24` tight `2^{Θ(n)}` Nullstellensatz total
coefficient size bounds (`Theorem 1` for both `PHP_n` and `FPHP_n`, and `Theorem 2` for `PHP_n`). -/
theorem pz24_php_cross_system_bridge :
    (∀ n : Nat, (phpCNF n).Unsatisfiable ∧
      ∀ a : Fin ((n + 1) * n) → Bool, ∃ ax ∈ phpTwinAxioms n, ax.evalBool a = true) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] {m n : Nat}
      (π : PCProof R (cnfToPolySystem R (phpCNFM m n))),
      n ≤ π.degree ∧ 2 ^ n ≤ π.monomialCount) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ {n : Nat} (hn : 1 ≤ n),
        (∀ π : NSWeakeningProof ℝ (phpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize) ∧
        (∀ π : NSWeakeningProof ℝ (fphpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize) ∧
        (let π_ub := (phpUnaryNSProofInt n hn).castIntRing (R := ℝ)
         (∀ t ∈ π_ub.terms, t.coeff = 1 ∨ t.coeff = -1) ∧
         π_ub.totalCoeffSize ≤ ((2 ^ (5 * (n + 1)) : Nat) : ℝ))) := by
  refine ⟨fun n => ⟨phpCNF_unsat n, fun a => ?_⟩,
    fun _ _ _ _ _ π => ⟨pc_phpCNF_degree_ge_n π, pc_phpCNF_monomialCount_ge_exp π⟩, ?_⟩
  · have hfa : (phpCNF n).eval a = false := phpCNF_unsat n a
    by_contra hnone
    have hall : ∀ ax ∈ phpTwinAxioms n, ax.evalBool a = false := by
      intro ax hax
      cases hev : ax.evalBool a
      · rfl
      · exfalso; apply hnone; exact ⟨ax, hax, hev⟩
    have htr := (phpCNF_eval_true_iff_phpTwinAxioms_false n a).mpr hall
    rw [htr] at hfa
    cases hfa
  · obtain ⟨c, hc, hthm1⟩ := theorem1_php_fphp_stirling_lb
    refine ⟨c, hc, fun {n} hn => ?_⟩
    exact ⟨(hthm1 hn).1, (hthm1 hn).2, theorem2_php_unary_ns_upper_bound hn⟩

/-- Canonical tournament map lifting upper-triangular `OrdVar n → Bool` assignments to
`OrderingPrincipleSeparation.gtCNF n` (`Fin (n * n) → Bool`) by `gtVar n i j ↦ ordRel a j i`. -/
def ordToGtFlipAssign {n : Nat} (a : OrdVar n → Bool) (v : Fin (n * n)) : Bool :=
  let p := decodeGtVar n v
  ordRel a p.2 p.1

/-- **Exact Semantic Bridge (`ordToGtFlipAssign_bridge`):**
every tournament `a : OrdVar n → Bool` mapped via `ordToGtFlipAssign` satisfies every asymmetry
clause of `gtCNF n`, pairs `gtNoMaxClause n i` with `ordNonMinAxiom n i`, and pairs 3-vertex
transitivity clauses with `ordTransCycleA` / `ordTransCycleB` verbatim. -/
theorem ordToGtFlipAssign_bridge {n : Nat} (a : OrdVar n → Bool) :
    (∀ i j : Fin n, i ≠ j → (gtAsymClause n i j).eval (ordToGtFlipAssign a) = true) ∧
    (∀ i : Fin n,
      (gtNoMaxClause n i).eval (ordToGtFlipAssign a) = false ↔
        (ordNonMinAxiom n i).evalBool a = true) ∧
    (∀ {i j k : Fin n} (hij : i.val < j.val) (hjk : j.val < k.val),
      ((gtTransClause n i j k).eval (ordToGtFlipAssign a) = false ↔
        (ordTransCycleB hij hjk).evalBool a = true) ∧
      ((gtTransClause n k j i).eval (ordToGtFlipAssign a) = false ↔
        (ordTransCycleA hij hjk).evalBool a = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hne
    unfold gtAsymClause Clause.eval Lit.eval ordToGtFlipAssign
    simp only [List.any_cons, List.any_nil, Bool.or_false, decodeGtVar_gtVar,
      ordRel_antisymm a hne]
    cases ordRel a i j <;> rfl
  · intro i
    rw [ordNonMinAxiom_evalBool_iff]
    constructor
    · intro hfl j hne
      have hne_any : ¬ ∃ l ∈ gtNoMaxClause n i, l.eval (ordToGtFlipAssign a) = true := by
        intro ⟨l, hl, hle⟩
        have htr : (gtNoMaxClause n i).eval (ordToGtFlipAssign a) = true :=
          (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, hle⟩
        rw [htr] at hfl
        cases hfl
      cases hji : ordRel a i j
      · exfalso; apply hne_any
        refine ⟨⟨gtVar n i j, true⟩, ?_, ?_⟩
        · unfold gtNoMaxClause
          exact List.mem_map.mpr
            ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne⟩, rfl⟩
        · simp only [Lit.eval, ordToGtFlipAssign, decodeGtVar_gtVar]
          rw [ordRel_antisymm a hne.symm, hji]; rfl
      · rfl
    · intro hall
      cases hev : (gtNoMaxClause n i).eval (ordToGtFlipAssign a)
      · rfl
      · exfalso
        obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ _).mp hev
        unfold gtNoMaxClause at hl
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
        have hjne : j ≠ i := decide_eq_true_eq.mp (List.mem_filter.mp hj).2
        simp only [Lit.eval, ordToGtFlipAssign, decodeGtVar_gtVar, beq_true] at hle
        have hij := hall j hjne
        rw [ordRel_antisymm a hjne.symm, hij] at hle
        cases hle
  · intro i j k hij hjk
    have hij_ne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    have hjk_ne : j ≠ k := fun h => by have := congrArg Fin.val h; omega
    have hik_ne : i ≠ k := fun h => by have := congrArg Fin.val h; omega
    constructor
    · unfold gtTransClause Clause.eval Lit.eval ordToGtFlipAssign
      simp only [List.any_cons, List.any_nil, Bool.or_false, decodeGtVar_gtVar,
        ordTransCycleB_evalBool, beq_true]
      rw [ordRel_antisymm a hik_ne]
      cases ordRel a j i <;> cases ordRel a k j <;> cases ordRel a i k <;> decide
    · unfold gtTransClause Clause.eval Lit.eval ordToGtFlipAssign
      simp only [List.any_cons, List.any_nil, Bool.or_false, decodeGtVar_gtVar,
        ordTransCycleA_evalBool, beq_true]
      rw [ordRel_antisymm a hik_ne.symm]
      cases ordRel a j k <;> cases ordRel a i j <;> cases ordRel a k i <;> decide

/-- **Bridge 2 (`ORD_n` / `GT_n` Resolution vs. Nullstellensatz Synthesis):**
pairs `ordToGtFlipAssign_bridge` and `OrderingPrincipleSeparation` (`O(n^3)` `RegularResProof` vs.
`2^{n-1}` `TreeResProof` separation) with `Theorem 4 / 32` (`2^n - n` unary Nullstellensatz upper
bound on `ordAxioms n`). -/
theorem pz24_ord_cross_system_bridge :
    (∀ {n : Nat} (a : OrdVar n → Bool),
      (∀ i j : Fin n, i ≠ j → (gtAsymClause n i j).eval (ordToGtFlipAssign a) = true) ∧
      (∀ i : Fin n,
        (gtNoMaxClause n i).eval (ordToGtFlipAssign a) = false ↔
          (ordNonMinAxiom n i).evalBool a = true)) ∧
    (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
      (gtCNF n).Unsatisfiable ∧
      (∃ π : RegularResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
      (∀ t : TreeResProof (gtCNF n), c * (3 * n ^ 3 + n + 1) ^ k < t.tree.size)) ∧
    (∀ {n : Nat} (hn : 3 ≤ n),
      let π := (ordNSProof n hn).castIntRing (R := ℝ)
      π.totalCoeffSize = ((2 ^ n - n : Nat) : ℝ) ∧
      (∀ t ∈ π.terms, t.coeff = 1) ∧
      (∀ t ∈ (ordTransSpecs n).map OrdTransSpec.toTerm, IsNiceTransWeakening t.weakening)) := by
  refine ⟨fun a => ⟨(ordToGtFlipAssign_bridge a).1, (ordToGtFlipAssign_bridge a).2.1⟩, ?_, ?_⟩
  · intro c k
    obtain ⟨n, hn, huns, _, hreg, htree⟩ := treeRes_strictly_p_dominated_by_regularRes.2 c k
    exact ⟨n, hn, huns, hreg, htree⟩
  · intro n hn
    exact ⟨(theorem4_theorem32_ord_unary_ub hn).1, (theorem4_theorem32_ord_unary_ub hn).2.1,
      (theorem4_theorem32_ord_unary_ub hn).2.2.2⟩

/-- **Bridge 3 (Coefficient Size vs. Bit Complexity vs. Algebraic Degree Panorama):**
contrasts `PZ '24` (`Remark 3` `14 < 17` and `4/3` fractional-vs-monomial gap; tight `2^{Θ(n)}`
`PHP_n` total coefficient bounds) with `O'Donnell '17` doubly exponential `2^{2^n - 1}` `SoS`
coefficient / exponential bit-complexity bounds and `BIKPP`/`BGIP` linear `Ω(N / q^2)` algebraic
degree walls across arbitrary fields. -/
theorem pz24_coeff_bit_complexity_degree_bridge :
    ((sepMFracProof 3).totalCoeffSize = 14 ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] (π : NSWeakeningProof R (sepMAxioms 3)),
        17 ≤ π.monomialTermCount)) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ (P : RealSoSRefutation n) {ε : ℚ},
      ε ≤ 1 / 2 → P.certConst ≤ -(1 - ε) →
      ∀ (enc : List (List (BinaryRatTerm n))),
        enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth →
        ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤ polyL1Norm (sumSq P.sqTarget + sumSq P.sqBoth) ∧
        2 ^ (n - 1) ≤ 2 * binaryPolyListBitLen enc + 1) ∧
    (∀ (F : Type) [Field F] {q N : Nat} [Fact q.Prime],
      (q : F) ≠ 0 → ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
      (∀ π : AlgNSRefutation F (countCompletePolySystem F q N),
        ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2 < π.deg) ∧
      (∀ π : PNP.AlgebraicProofCore.PCProof F (countCompletePolySystem F q N),
        ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2 < π.deg)) := by
  refine ⟨⟨remark3_appendix_a_separation.1, remark3_appendix_a_separation.2.1⟩, ?_, ?_⟩
  · intro n hn P ε hε hcert enc henc
    exact ⟨(odonnell_sos_doubly_exp_coeff_lb n P hε hcert).1,
      odonnell_sos_exponential_bit_complexity hn P hε hcert enc henc⟩
  · intro F _ q N _ hqF hndiv hN
    exact ⟨fun π => bikpp_count_q_ns_degree_lb F hqF hndiv hN π,
      fun π => bgip_count_q_pc_degree_lb F hqF hndiv hN π⟩

/-! ## Section 3: Four Peano-Free Complexity-Barrier Bridges -/

/-- **Peano-Free Barrier Bridge 1 — Relativization & Algebrization (`AlgebrizationBarrier`):**
pairs `PZ '24` unconditional concrete LP weak-duality bounds (`Theorem 1`) and `Remark 3`
with Aaronson–Wigderson bidirectional algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`). -/
theorem pz24_relativization_algebrization_bridge :
    (∀ {n : Nat}, 1 ≤ n → ∀ (π : NSWeakeningProof ℝ (phpTwinAxioms n)),
      (phpDualLowerBoundSq n : ℝ) ≤ π.totalCoeffSize ^ 2) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
          PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) :=
  ⟨fun hn π => (theorem1_php_fphp_rational_sq_lb hn).1 π,
   algebrization_prevents_p_eq_np_and_p_neq_np.1,
   algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
pairs `PZ '24` symmetric single-hole dual certificates (`Corollary 17`, `Theorem 1`) with the
Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`). -/
theorem pz24_natural_proofs_bridge :
    (∀ {n : Nat}, 1 ≤ n →
      expQ n (dualD n) = (Nat.factorial n : ℚ) / (n : ℚ) ^ n ∧
      expQ n (fun f => dualD n f ^ 2) ≤ (Nat.factorial (n + 1) : ℚ) / (n : ℚ) ^ n) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨fun hn => ⟨cor17_expect_dual hn, cor27_expect_dual_sq_le hn⟩,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Witnessing (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):**
pairs `PZ '24` (`PHP_n`/`FPHP_n` exponential Nullstellensatz total coefficient size lower bound and
`Theorem 2` unary `2^{5(n+1)}` upper bound) with Pich's unconditional witnessing contrast
(`v0_vtc0_vnc1_unconditional_witnessing_contrast`, where `VTC⁰` proves `PHP` via counting). -/
theorem pz24_pich_bounded_arithmetic_bridge :
    (∀ {n : Nat} (hn : 1 ≤ n),
      (∀ π : NSWeakeningProof ℝ (fphpTwinAxioms n),
        (((n : ℝ) ^ 2 / (4 * ((n + 1 : Nat) : ℝ))) * (16 / 11 : ℝ) ^ n) ≤ π.totalCoeffSize ^ 2) ∧
      ((phpUnaryNSProofInt n hn).castIntRing (R := ℝ)).totalCoeffSize ≤
        ((2 ^ (5 * (n + 1)) : Nat) : ℝ)) ∧
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨fun hn => ⟨(theorem1_php_fphp_elementary_exp_floor hn).2,
      (theorem2_php_unary_ns_upper_bound hn).2⟩,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.1⟩

/-- **Peano-Free Barrier Bridge 4 — Choice-Free Constructive Separations (`GrandBarrierSynthesis`):**
pairs `PZ '24`'s `Classical.choice`-free constructive components (`Remark 3 / Appendix A`, `ORD_n`
unary `2^n - n` upper bound, `Theorem 2` `PHP_n` unary upper bound, and `phpCNF` unsatisfiability)
with `unconditional_constructive_separations_choice_free`. -/
theorem pz24_choice_free_constructive_bridge :
    (∀ (R : Type) [CommRing R] [Nontrivial R] (m : Nat) (π : NSWeakeningProof R (sepMAxioms m)),
      2 * 2 ^ m + 1 ≤ π.monomialTermCount) ∧
    (∀ {n : Nat} (hn : 3 ≤ n),
      ((ordNSProof n hn).terms.length = 2 ^ n - n ∧
        ∀ a : OrdVar n → Bool, evalIntTerms (ordNSProof n hn).terms a = 1)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨fun R _ _ m π => sepM_monomialTermCount_lb m π,
   fun {n} hn => by
     refine ⟨?_, fun a => ?_⟩
     · unfold ordNSProof
       dsimp only
       rw [List.length_append, List.length_map, List.length_finRange, List.length_map,
         ordTransSpecs_length hn]
       have h2n : 2 * n ≤ 2 ^ n := by
         clear hn
         induction n with
         | zero => omega
         | succ k ihk =>
             by_cases hk : k < 3
             · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide
             · have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
               omega
       omega
     · exact (ordNSProof n hn).eval_eq_one a,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Peano-Free Unconditional `PZ '24` Nullstellensatz Total Coefficient Size Atlas
(`pz24_nullstellensatz_total_coeff_unconditional_atlas`):**
unites without any Peano consistency hypothesis:
1. Full `PZ '24` theorem suite (`Theorem 1`, `Theorem 2`, `Remark 3`, `Theorem 4`, `[PZ24-E1..E3]`);
2. Cross-system `PHP_n`, `ORD_n`/`GT_n`, `O'Donnell '17` `SoS`, and `BIKPP`/`BGIP` degree bridges;
3. All four Peano-free complexity-barrier bridges. -/
theorem pz24_nullstellensatz_total_coeff_unconditional_atlas :
    (∃ c : ℝ, 0 < c ∧
      ∀ {n : Nat}, 1 ≤ n →
        (∀ π : NSWeakeningProof ℝ (phpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize) ∧
        (∀ π : NSWeakeningProof ℝ (fphpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize)) ∧
    (∀ {n : Nat} (hn : 1 ≤ n),
      ((phpUnaryNSProofInt n hn).castIntRing (R := ℝ)).totalCoeffSize ≤
        ((2 ^ (5 * (n + 1)) : Nat) : ℝ)) ∧
    ((sepMFracProof 3).totalCoeffSize = 14 ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] (π : NSWeakeningProof R (sepMAxioms 3)),
        17 ≤ π.monomialTermCount)) ∧
    (∀ {n : Nat} (hn : 3 ≤ n),
      ((ordNSProof n hn).castIntRing (R := ℝ)).totalCoeffSize = ((2 ^ n - n : Nat) : ℝ)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] {m n : Nat}
      (π : PCProof R (cnfToPolySystem R (phpCNFM m n))),
      n ≤ π.degree ∧ 2 ^ n ≤ π.monomialCount) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨theorem1_php_fphp_stirling_lb,
   fun hn => (theorem2_php_unary_ns_upper_bound hn).2,
   ⟨remark3_appendix_a_separation.1, remark3_appendix_a_separation.2.1⟩,
   fun hn => (theorem4_theorem32_ord_unary_ub hn).1,
   fun _ _ _ _ _ π => ⟨pc_phpCNF_degree_ge_n π, pc_phpCNF_monomialCount_ge_exp π⟩,
   pz24_relativization_algebrization_bridge.2.2,
   pz24_natural_proofs_bridge.2,
   pz24_pich_bounded_arithmetic_bridge.2.2.2.2.2.2,
   pz24_choice_free_constructive_bridge.2.2⟩

/-! ## Section 4: Isolated Peano Grand-Barrier Capstone & Concrete `decide` Witnesses -/

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`pz24_nullstellensatz_coeff_peano_grand_barrier_capstone`):**
the *sole* theorem across all four `PZ '24` modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
Nullstellensatz total coefficient size frontier with the repository's four-barrier synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem pz24_nullstellensatz_coeff_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∃ c : ℝ, 0 < c ∧
      ∀ {n : Nat}, 1 ≤ n →
        (∀ π : NSWeakeningProof ℝ (phpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize) ∧
        (∀ π : NSWeakeningProof ℝ (fphpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize)) ∧
    (∀ {n : Nat} (hn : 1 ≤ n),
      ((phpUnaryNSProofInt n hn).castIntRing (R := ℝ)).totalCoeffSize ≤
        ((2 ^ (5 * (n + 1)) : Nat) : ℝ)) ∧
    ((sepMFracProof 3).totalCoeffSize = 14 ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] (π : NSWeakeningProof R (sepMAxioms 3)),
        17 ≤ π.monomialTermCount)) ∧
    (∀ {n : Nat} (hn : 3 ≤ n),
      ((ordNSProof n hn).castIntRing (R := ℝ)).totalCoeffSize = ((2 ^ n - n : Nat) : ℝ)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := pz24_nullstellensatz_total_coeff_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

/-- Concrete `decide` witnesses verifying the cross-system `PHP_1`, `PHP_2`, `ORD_3`/`GT_3`, and
errata bounds directly at finite sizes. -/
theorem pz24_atlas_decide_witness :
    (∀ a : Fin ((1 + 1) * 1) → Bool,
      ((phpCNF 1).eval a = true ↔ ∀ ax ∈ phpTwinAxioms 1, ax.evalBool a = false) ∧
      (∃ ax ∈ phpTwinAxioms 1, ax.evalBool a = true)) ∧
    (∀ a : OrdVar 3 → Bool,
      (∀ i j : Fin 3, i ≠ j → (gtAsymClause 3 i j).eval (ordToGtFlipAssign a) = true) ∧
      (∀ i : Fin 3,
        (gtNoMaxClause 3 i).eval (ordToGtFlipAssign a) = false ↔
          (ordNonMinAxiom 3 i).evalBool a = true)) ∧
    (phpUnaryTerms 1 (by decide)).length = 4 ∧
    (phpUnaryTerms 2 (by decide)).length = 23 ∧
    (ordNSProof 3 (by decide)).terms.length = 5 ∧
    (ordNSProof 4 (by decide)).terms.length = 12 := by
  decide

end PNP.NullstellensatzTotalCoeffSizeAtlas
