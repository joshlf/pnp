/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FiniteFieldEffectiveNullstellensatzCore
import PNP.ClarkFiniteImageNullstellensatzCore
import PNP.KollarJelonekEffectiveNullstellensatzCore
import PNP.GrigorievTseitinAlgebraicAtlas
import PNP.PolynomialCalculusDistinctPrimesAtlas
import PNP.OptimalProofSystems
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Sharp Effective Finite-Field Nullstellensatz, Clark Finite-Image Bounds, & Proof Complexity

This capstone atlas unifies Moshkovitz & Yu (*Amer. Math. Monthly* **130**(8):719–727, 2023,
`doi:10.1080/00029890.2023.2230810`; full version `arXiv:2111.09305v3`,
`doi:10.48550/arXiv.2111.09305`), Pete L. Clark's Sharp "Finite" Nullstellensatz (including the
`[MY21-E1]` counterexample and repaired degree bound), and the repository's algebraic,
Cook–Reckhow, and complexity-barrier infrastructure:

1. **Pillar 1 — Sharp Effective Finite-Field Nullstellensatz (`my21_finite_field_nullstellensatz_pillar`):**
   - Exact finite-field ideal equivalence `P ≡ Q ↔ P - Q ∈ ⟨x_i^{|F|} - x_i⟩`
     (`funcEq_iff_ideal_fieldPolys`);
   - Sharp `n`-independent `D = m * d * (|F| - 1)` Theorem 1 and `Q = 1` Corollary
     (`D = m * d * (|F| - 1) - d`);
   - Prime and non-prime extension (`GaloisField p k`) `|F| - 1` tightness via `x^2 + 1` and
     inline Lucas's theorem over `ZMod p`, plus `d`-tightness via `P = H^2 + 1` and elementary
     symmetric polynomials `e_k^2 + 1`.
2. **Pillar 2 — Clark Finite-Image Nullstellensatz, `[MY21-E1]`, Waring–Lagrange Gap, & `Ω(m)`
   (`my21_clark_finite_image_pillar`):**
   - Formal `[MY21-E1]` counterexample (`m = 2, B = 1, P₁ = P₂ = 1, Q = x₀, X = ℚ^1`) refuting
     the paper's `F ≤ 1` Case-1 remark, paired with Clark's repaired sharp Theorem 2 bound
     `if m = 1 then d * B else max d (m * d * (B - 1))` and `m ≥ 2, B ≥ 2` specialization;
   - Qualitative infinite-domain radical-free Finitesatz (`clark_infinite_domain_finitesatz`);
   - Exact Waring–Lagrange `m = 1` gap `(-1)^{B+1}/(B!)^2 ≠ 0` (`2B - 1 ≤ deg R`);
   - Unconditional `0`-black-box `Ω(m)` lower bound across ALL finite fields (`char ≠ 2` and
     `char = 2`) and arbitrary `N ≥ n` (`my21_all_finite_fields_omega_m_lb`).
3. **Pillar 3 — Algebraic Proof Complexity, Kollár–Jelonek Comparison, & Unconditional Bridges
   (`my21_algebraic_and_proof_systems_bridge_pillar`):**
   - Direct finite-field Nullstellensatz & `AlgNSRefutation` bridge to
     `OptimalProofSystems.unSatWord`;
   - Integration of `KollarJelonekEffectiveNullstellensatzCore` (including the non-Boolean
     `PureNS`/`PureIMP` vs. Boolean `AlgNS`/`IPS` separation guardrail),
     `GrigorievTseitinAlgebraicAtlas`, `PolynomialCalculusDistinctPrimesAtlas`,
     `OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4`, and
     `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`.
4. **Isolated Peano Capstone (`my21_finite_field_nullstellensatz_peano_capstone`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly on the final
     capstone theorem, uniting Pillars 1–3 with
     `OptimalProofSystems.consistency_switched_verifier_unprovable_soundness` and
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## References

- Guy Moshkovitz and Jeffery Yu (2023), *Sharp Effective Finite-Field Nullstellensatz*,
  *Amer. Math. Monthly* **130**(8):719–727 (`doi:10.1080/00029890.2023.2230810`; full text
  `arXiv:2111.09305v3`, `doi:10.48550/arXiv.2111.09305`).
- János Kollár (1988), *Sharp Effective Nullstellensatz*, *J. Amer. Math. Soc.* **1**(4):963–975
  (`doi:10.2307/1990996`).
- Samuel R. Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps
  between degrees for the polynomial calculus modulo distinct primes*, *J. Comput. Syst. Sci.*
  **62**(2):267–289 (`doi:10.1006/jcss.2000.1726`).
-/

set_option autoImplicit false

namespace PNP.FiniteFieldNullstellensatzTightnessAtlas

open PNP.AlgebraicProofCore (polyDeg clausePoly AlgNSRefutation algNS_cnf_sound boolAssign
  eval_clausePoly polyDeg_X_le)
open PNP.FiniteFieldEffectiveNullstellensatzCore
open PNP.ClarkFiniteImageNullstellensatzCore

/-! ## Pillar 1: MY '21 Sharp Finite-Field Nullstellensatz & Tightness -/

/-- **Pillar 1 (`my21_finite_field_nullstellensatz_pillar`):**
Bundles the core MY '21 finite-field Nullstellensatz results verbatim by type:
1. Exact finite-field ideal characterization (`funcEq_iff_ideal_fieldPolys`);
2. Theorem 1 sharp `n`-independent `D = m * d * (|F| - 1)` bound;
3. Weak `Q = 1` Corollary `D = m * d * (|F| - 1) - d`;
4. Prime-power `|F| - 1` tightness over `GaloisField p k` (`p ≡ 3 mod 4`, odd `k`);
5. Elementary-symmetric-polynomial `d` tightness (`P = e_k^2 + 1`);
6. Choice-free concrete Lucas nonvanishing witnesses (`q = 3, 27, 7, 11, 343`). -/
theorem my21_finite_field_nullstellensatz_pillar :
    (type_of% @funcEq_iff_ideal_fieldPolys) ∧
    (type_of% @my21_theorem1_sharp_finite_field_nullstellensatz) ∧
    (type_of% @my21_corollary_weak_finite_field_nullstellensatz) ∧
    (type_of% @my21_tight_card_prime_power_lb) ∧
    (type_of% @my21_tight_degree_elemSym_lb) ∧
    (type_of% @my21_concrete_lucas_decide_witnesses) ∧
    (type_of% @my21_concrete_q343_witness) :=
  ⟨@funcEq_iff_ideal_fieldPolys,
   @my21_theorem1_sharp_finite_field_nullstellensatz,
   @my21_corollary_weak_finite_field_nullstellensatz,
   @my21_tight_card_prime_power_lb,
   @my21_tight_degree_elemSym_lb,
   my21_concrete_lucas_decide_witnesses,
   my21_concrete_q343_witness⟩

/-! ## Pillar 2: Clark Finite-Image Nullstellensatz, `[MY21-E1]`, Waring–Lagrange, & `Ω(m)` -/

/-- **Pillar 2 (`my21_clark_finite_image_pillar`):**
Bundles the finite-image Nullstellensatz and lower-bound tightness theorems verbatim by type:
1. Formal `[MY21-E1]` counterexample refuting the uncalibrated `F ≤ 1` remark for `m ≥ 2`;
2. Repaired Clark Theorem 2 (`if m = 1 then d * B else max d (m * d * (B - 1))`);
3. Exact `m * d * (B - 1)` regime for `m ≥ 2` and `B ≥ 2`;
4. Qualitative radical-free infinite-domain Finitesatz (`clark_infinite_domain_finitesatz`);
5. Exact Waring–Lagrange `m = 1` gap (`(-1)^{B+1}/(B!)^2 ≠ 0`, `2 * B - 1 ≤ polyDeg R`);
6. Unconditional `0`-black-box `Ω(m)` lower bound across ALL finite fields and arbitrary `N ≥ n`. -/
theorem my21_clark_finite_image_pillar :
    (type_of% @my21_e1_erratum_counterexample) ∧
    (type_of% @my21_theorem2_clark_finite_image_nullstellensatz) ∧
    (type_of% @my21_theorem2_clark_m_ge_two_B_ge_two) ∧
    (type_of% @clark_infinite_domain_finitesatz) ∧
    (type_of% @my21_waring_lagrange_m1_gap) ∧
    (type_of% @my21_all_finite_fields_omega_m_lb) :=
  ⟨my21_e1_erratum_counterexample,
   @my21_theorem2_clark_finite_image_nullstellensatz,
   @my21_theorem2_clark_m_ge_two_B_ge_two,
   @clark_infinite_domain_finitesatz,
   @my21_waring_lagrange_m1_gap,
   @my21_all_finite_fields_omega_m_lb⟩

/-! ## Pillar 3: Algebraic Proof Complexity, Kollár–Jelonek Comparison, & `OptimalProofSystems` -/

/-- Direct finite-field Nullstellensatz soundness and MY '21 effective degree bridge to
`OptimalProofSystems.unSatWord`:
1. Any `AlgNSRefutation F (cnf.map (clausePoly F))` constructively certifies
   `OptimalProofSystems.unSatWord (encodeFormula cnf.toFormula) = true`;
2. Conversely, any `unSatWord (encodeFormula cnf.toFormula) = true` over Boolean assignments induces
   via MY '21 Theorem 1 a functional certificate `1 ≡ ∑ R_i (clausePoly F c_i) + ∑ B_j (x_j^2 - x_j)`
   with explicit `n`-independent degree bound `≤ (cnf.length + n) * max d 2 * (|F| - 1) - max d 2`
   (matching the `≤ k * |F|` vs. `d^n` Kollár–Jelonek finite-field speedup when Boolean axioms are
   included). -/
theorem cnf_unSatWord_algNS_and_finite_field_eff_bridge
    (F : Type) [Field F] [Fintype F] {n d : Nat}
    (cnf : PNP.PigeonholeTreeResolution.CNF n)
    (hwidth : ∀ c ∈ cnf, c.length ≤ d) :
    let sys := cnf.map (clausePoly F) ++ boolAxiomsList F n
    (AlgNSRefutation F (cnf.map (clausePoly F)) →
      PNP.OptimalProofSystems.unSatWord (PNP.SATCertificate.encodeFormula cnf.toFormula) = true) ∧
    (PNP.OptimalProofSystems.unSatWord (PNP.SATCertificate.encodeFormula cnf.toFormula) = true →
      sys.length = cnf.length + n ∧
      ZeroSetList F sys = ∅ ∧
      1 ≤ cnf.length + n ∧
      ∃ R : Fin sys.length → MvPolynomial (Fin n) F,
        FuncEq F 1 (∑ j : Fin sys.length, R j * sys[j.val]) ∧
        ∀ j : Fin sys.length,
          polyDeg (R j) ≤ (cnf.length + n) * max d 2 * (Fintype.card F - 1) - max d 2) := by
  intro sys
  have hunsat_iff :
      PNP.OptimalProofSystems.unSatWord (PNP.SATCertificate.encodeFormula cnf.toFormula) = true ↔
        cnf.Unsatisfiable := by
    rw [PNP.OptimalProofSystems.unSatWord_encodeFormula]
    constructor
    · intro h
      have hsat : PNP.FiniteSearch.sat cnf.toFormula = false := by
        cases h' : PNP.FiniteSearch.sat cnf.toFormula <;> simp_all
      exact (PNP.PigeonholeTreeResolution.CNF.unsat_iff_sat_false cnf).mpr hsat
    · intro h
      have hsat := (PNP.PigeonholeTreeResolution.CNF.unsat_iff_sat_false cnf).mp h
      simp [hsat]
  refine ⟨fun π => hunsat_iff.mpr (algNS_cnf_sound π), fun hun => ?_⟩
  have hunsat : cnf.Unsatisfiable := hunsat_iff.mp hun
  have hlen : sys.length = cnf.length + n := by simp [sys, boolAxiomsList]
  have hzero : ZeroSetList F sys = ∅ := by
    classical
    ext x
    simp only [ZeroSetList, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxb : ∀ i : Fin n, x i ^ 2 - x i = 0 := fun i => by
      have h := hx _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      simpa using h
    let α : Fin n → Bool := fun i => decide (x i = 1)
    have hxeq : x = boolAssign F α := by
      funext i
      have h01 : x i = 0 ∨ x i = 1 := by
        have hfac : x i * (x i - 1) = 0 := by
          calc x i * (x i - 1) = x i ^ 2 - x i := by ring
            _ = 0 := hxb i
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases h01 with h0 | h1
      · simp [α, boolAssign, h0, zero_ne_one]
      · simp [α, boolAssign, h1]
    have hsat : cnf.eval α = true := by
      rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
      intro c hc
      have hc0 := hx (clausePoly F c) (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      rw [hxeq, eval_clausePoly] at hc0
      by_contra hfalse
      have hcf : c.eval α = false := Bool.eq_false_iff.mpr hfalse
      rw [hcf] at hc0
      simp at hc0
    have hf := hunsat α
    rw [hf] at hsat
    exact Bool.false_ne_true hsat
  have hdeg : ∀ f ∈ sys, polyDeg f ≤ max d 2 := fun f hf => by
    rw [List.mem_append] at hf
    rcases hf with hf | hf
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
      exact le_trans (PNP.AlgebraicProofCore.polyDeg_clausePoly_le F c)
        (le_trans (hwidth c hc) (le_max_left _ _))
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      refine le_trans (polyDeg_sub_le _ _)
        (max_le (le_trans (polyDeg_pow_le _ 2) ?_) (le_trans (polyDeg_X_le i) ?_))
      · have hX := polyDeg_X_le (R := F) i; omega
      · exact le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
  obtain ⟨hpos, Rlist, hRlen, hfunc, hdegR⟩ :=
    my21_weak_ffns_list F sys hdeg hzero
  refine ⟨hlen, hzero, by omega,
    fun j => Rlist[j.val]'(by rw [hRlen]; exact j.isLt), hfunc, fun j => ?_⟩
  rw [hlen] at hdegR
  exact hdegR _ (List.getElem_mem _)

/-- **Kollár–Jelonek Pure-`NS` vs. MY '21 Finite-Field Boolean-Ideal Contrast:**
In `3` variables over any finite field `F` (`|F| ≥ 2`), `kj3Axioms F` separates pure non-Boolean
Nullstellensatz (`deg ≥ 8 = 2^3`, Kollár '88) from Boolean `AlgNS` (`deg ≤ 3`,
`kj3_kollar_jelonek_sharp_separation`) while MY '21 Theorem 1 bounds finite-field `1 ≡ ∑ R_i P_i`
purely in `m, d, |F|` independently of the ambient variable count `n` (matching Section 4.5
exponential separation over arbitrary finite fields). -/
theorem my21_kollar_jelonek_contrast_summary :
    (∀ (F : Type) [Field F],
      (∀ f ∈ PNP.KollarJelonekEffectiveNullstellensatzCore.kj3Axioms F, polyDeg f ≤ 2) ∧
      (∀ π : PNP.AlgebraicGraphColoringEncodingCore.PureNSRefutation F
        (PNP.KollarJelonekEffectiveNullstellensatzCore.kj3Axioms F), 8 ≤ π.deg) ∧
      (PNP.KollarJelonekEffectiveNullstellensatzCore.kj3BoolCert F).deg ≤ 3) ∧
    (type_of% @PNP.KollarJelonekEffectiveNullstellensatzCore.nonbool_imp_does_not_imply_bool_ips) :=
  ⟨fun _ _ =>
    ⟨PNP.KollarJelonekEffectiveNullstellensatzCore.kj3Axioms_deg_le_two,
     PNP.KollarJelonekEffectiveNullstellensatzCore.kj3_pureNS_deg_ge_eight,
     PNP.KollarJelonekEffectiveNullstellensatzCore.kj3_boolNS_deg_le_three⟩,
   @PNP.KollarJelonekEffectiveNullstellensatzCore.nonbool_imp_does_not_imply_bool_ips⟩

/-- **Pillar 3 (`my21_algebraic_and_proof_systems_bridge_pillar`):**
Connects MY '21 + Clark directly with the repository's algebraic Nullstellensatz, PC/PCR,
Kollár–Jelonek, Cook–Reckhow, and unconditional separation pillars (`Classical.choice`/Peano-free
aside from standard axioms; zero `[Entailment.Consistent Peano]` dependency):
1. `cnf_unSatWord_algNS_and_finite_field_eff_bridge`;
2. `my21_kollar_jelonek_contrast_summary` (Kollár–Jelonek `2^3 = 8` vs. Boolean `3` and
   non-Boolean vs. Boolean non-implication guardrail);
3. `GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas`;
4. `PolynomialCalculusDistinctPrimesAtlas.polynomial_calculus_distinct_primes_atlas`;
5. `OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4` (Krajíček–Pudlák `CoNP_Q4_Model`);
6. `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
   `seven_way_not_inP_satWord_equivalence`. -/
theorem my21_algebraic_and_proof_systems_bridge_pillar :
    (type_of% @cnf_unSatWord_algNS_and_finite_field_eff_bridge) ∧
    (type_of% @my21_kollar_jelonek_contrast_summary) ∧
    (type_of% @PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas) ∧
    (type_of% @PNP.PolynomialCalculusDistinctPrimesAtlas.polynomial_calculus_distinct_primes_atlas) ∧
    (type_of% @PNP.OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) :=
  ⟨@cnf_unSatWord_algNS_and_finite_field_eff_bridge,
   my21_kollar_jelonek_contrast_summary,
   PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas,
   PNP.PolynomialCalculusDistinctPrimesAtlas.polynomial_calculus_distinct_primes_atlas,
   @PNP.OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-! ## Master Peano-Isolated Capstone Theorem -/

/-- **MY '21 Finite-Field & Clark Finite-Image Nullstellensatz Grand Atlas
(`my21_finite_field_nullstellensatz_peano_capstone`):**
Isolates the proof-theoretic hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
strictly on this single capstone theorem, uniting all three unconditional pillars with the
unprovability of switched proof-system soundness and the four-barrier synthesis:
1. `my21_finite_field_nullstellensatz_pillar` (M1: ideal equiv., Theorem 1, `|F| - 1` & `d`
   tightness);
2. `my21_clark_finite_image_pillar` (M2: `[MY21-E1]`, Clark Theorem 2, Finitesatz,
   Waring–Lagrange `m = 1` gap, and all-finite-field `Ω(m)` LB);
3. `my21_algebraic_and_proof_systems_bridge_pillar` (M3: `unSatWord`–`AlgNS` bridge,
   Kollár–Jelonek, Grigoriev, BGIP, `OptimalProofSystems`, and `seven_way_not_inP_satWord_equivalence`);
4. `OptimalProofSystems.consistency_switched_verifier_unprovable_soundness` and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem my21_finite_field_nullstellensatz_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @my21_finite_field_nullstellensatz_pillar) ∧
    (type_of% @my21_clark_finite_image_pillar) ∧
    (type_of% @my21_algebraic_and_proof_systems_bridge_pillar) ∧
    (type_of% @PNP.OptimalProofSystems.consistency_switched_verifier_unprovable_soundness) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨my21_finite_field_nullstellensatz_pillar,
   my21_clark_finite_image_pillar,
   my21_algebraic_and_proof_systems_bridge_pillar,
   PNP.OptimalProofSystems.consistency_switched_verifier_unprovable_soundness,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.FiniteFieldNullstellensatzTightnessAtlas
