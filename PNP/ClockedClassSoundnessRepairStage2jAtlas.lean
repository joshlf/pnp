/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedSymVNPRepairCore
import PNP.DawarPagoSeppeltSymVPCore
import PNP.DawarPagoSeppeltSymVPOrbitCore
import PNP.SymmetricCircuitAndEPCAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Clocked Complexity-Class Soundness Repair — Stage 2j Unified `Sym-VNP` Atlas

This zero-Mathlib atlas consolidates the clean-room additive soundness repair for the unclocked
symmetric algebraic class `PNP.DawarPagoSeppeltSymVPCore.InSymVNP` (without modifying any existing
repository file), re-anchors all sound symmetric-circuit, `CFI`, `EPC`, and `S_5`-orbit bridges,
and fences the repaired `ClockedInSymVNP` class against all four live complexity-theoretic barriers
with `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly isolated to the final
capstone theorem:

1. **Refutation of Legacy `InSymVNP` Collapse (`Section 1a`):**
   - `symvnp_legacy_collapses_all_invariant` shows that `DawarPagoSeppeltSymVPCore.InSymVNP` accepts
     every `S_n`-invariant matrix family `f` (via `K n S X := if S = ∅ then f n X else 0`),
     witnessed concretely by `symvnp_legacy_accepts_step_fn` (`f_step`) and
     `symvnp_legacy_accepts_exp_degree` (`f_exp`), alongside `symvnp_legacy_implies_invariant`.

2. **Bounded Equivariant `SymKernelCircuit`, `ClockedInSymVNP`, & Ryser Witness (`Section 1b`):**
   - `SymKernelCircuit R n` enforces acyclic algebraic gates (`const`, `inp`, `inSet`, `smul`,
     `add`, binary `mulPair`, and unbounded `mulSet`), explicit `S_n`-equivariance
     (`evalGate_equivariant`, `eval_equivariant`, `sum_eval_invariant`), polynomial `size` and
     `formalDeg` bounds, and sublinear support width `HasSupportWidth (n / 3)` for `n ≥ 9`.
   - Binary `.mulPair u v` prevents squaring collapse (`mulPair_self_ne_mulSet_singleton`), and
     `SymAlgCircuit.toSymKernelCircuit` proves `inSymVP_subset_clockedInSymVNP`.
   - `ryserKernelCircuit` constructs an explicit division-free Ryser witness over any
     `[CommRing R]` (`size ≤ 2 * n^2 + 6 * n + 5`, `formalDeg ≤ 3 * n`, `HasSupportWidth 2`),
     proving `clocked_perm_in_symVNP` (`matrix_permanent_eq_ryser`) and
     `clocked_det_in_symVP_and_perm_in_symVNP_not_symVP`.
   - Diagonal polynomial specialization `SymKernelCircuit.eval_diag_poly` for arbitrary `n : Nat`
     separates both `¬ ClockedInSymVNP f_step` and `¬ ClockedInSymVNP f_exp` via
     `Polynomial.card_roots'`.

3. **Preserved Sound `Sym-VP`, `CFI`, `EPC`, & `S_5`-Orbit Anti-Largeness Bridges (`Section 1c`):**
   - Retains the sound `Sym-VP` `2^{Ω(n)}` permanent lower bound (`perm_symAlgCircuit_exp_lb`,
     `symAlgCircuit_eval_eq_of_bijStrategy`), ordered vs. unordered `CFI` / `CPT` separation,
     `PC` vs. bounded-degree `EPC` & `IPS` bridges, `SymmetryRule` / `SymmetryAtlas`, `S_5`
     Burnside orbit anti-largeness (`uniformHits s5GraphInvTruthProp 10 = 2 ^ 34`), and the
     choice-free `decide` non-vacuity suite (excluding legacy unclocked `InSymVNP`).

4. **Four Peano-Free Complexity Barrier Anchors & Isolated Peano Capstone (`Sections 2–3`):**
   - Connects Section 1 without Peano consistency to `AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`,
     leaving `P` vs. `NP` and `VP` vs. `VNP` completely open.
   - `clocked_class_soundness_repair_stage2j_peano_capstone` is the **sole** declaration carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References

- Leslie G. Valiant, *Completeness Classes in Algebra*, *Theor. Comput. Sci.* **8**(2):189–201
  (1979), `https://doi.org/10.1016/0304-3975(79)90044-6`.
- Anuj Dawar, Benedikt Pago, and Tim Seppelt, *Symmetric Algebraic Circuits* (2025),
  `https://doi.org/10.48550/arXiv.2502.06740`.
-/

set_option autoImplicit false

namespace PNP.ClockedClassSoundnessRepairStage2jAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.DawarPagoSeppeltSymVPCore
open PNP.DawarPagoSeppeltSymVPOrbitCore
open PNP.SymmetricCircuitAndEPCAtlas
open PNP.ClockedSymVNPRepairCore

/-! ## Section 1: Stage 2j Soundness-Repair Ledgers & Preserved Symmetric-Circuit Bridges -/

/-- **Stage 2j Legacy `InSymVNP` Collapse Ledger (`stage2j_legacy_insymvnp_collapse_ledger`):**
Certifies the complete collapse of legacy `DawarPagoSeppeltSymVPCore.InSymVNP`: every
`S_n`-invariant matrix family `f` satisfies `InSymVNP f` (and conversely), witnessed concretely
by the discontinuous zero-indicator `f_step` and exponential-degree monomial family `f_exp`. -/
theorem stage2j_legacy_insymvnp_collapse_ledger :
    (∀ {R : Type} [CommRing R] (f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R),
      (∀ n : Nat, MatPolySymInvariant (f n)) → InSymVNP f) ∧
    (∀ {R : Type} [CommRing R] (f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R),
      InSymVNP f → ∀ n : Nat, MatPolySymInvariant (f n)) ∧
    InSymVNP f_step ∧
    InSymVNP f_exp :=
  ⟨fun f hf => symvnp_legacy_collapses_all_invariant f hf,
   fun f hf => symvnp_legacy_implies_invariant f hf,
   symvnp_legacy_accepts_step_fn,
   symvnp_legacy_accepts_exp_degree⟩

/-- **Stage 2j Clocked `Sym-VNP` Repair & Non-Collapse Ledger
(`stage2j_clocked_symvnp_repair_ledger`):**
Bundles `SymKernelCircuit` equivariance, squaring preservation via `.mulPair` vs. `.mulSet {u}`,
the inclusion `InSymVP ⊆ ClockedInSymVNP`, the constructive division-free Ryser witness
(`clocked_perm_in_symVNP` over any `[CommRing R]`, `size ≤ 2 * n^2 + 6 * n + 5`,
`formalDeg ≤ 3 * n`, `HasSupportWidth 2`), the repaired `Det ∈ Sym-VP ⊆ ClockedInSymVNP` vs.
`Perm ∈ ClockedInSymVNP \ Sym-VP` separation, and unconditional non-collapse refutations
`¬ ClockedInSymVNP f_step` and `¬ ClockedInSymVNP f_exp`. -/
theorem stage2j_clocked_symvnp_repair_ledger :
    (∀ {R : Type} [CommRing R] {n : Nat} (C : SymKernelCircuit R n)
      (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) R),
      C.eval S (matPermAction π X) = C.eval (S.image π) X) ∧
    (type_of% @mulPair_self_ne_mulSet_singleton) ∧
    (∀ {R : Type} [CommRing R] {f : ∀ n : Nat, Matrix (Fin n) (Fin n) R → R},
      InSymVP f → ClockedInSymVNP f) ∧
    (∀ (R : Type) [CommRing R],
      ClockedInSymVNP (fun n (X : Matrix (Fin n) (Fin n) R) => Matrix.permanent X)) ∧
    (∀ (R : Type) [CommRing R] (n : Nat),
      (ryserKernelCircuit R n).size ≤ 2 * n ^ 2 + 6 * n + 5 ∧
      (ryserKernelCircuit R n).formalDeg ≤ 3 * n ∧
      (ryserKernelCircuit R n).HasSupportWidth 2) ∧
    (InSymVP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.det X) ∧
      ClockedInSymVNP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.det X) ∧
      ¬ InSymVP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.permanent X) ∧
      ClockedInSymVNP (fun n (X : Matrix (Fin n) (Fin n) ℚ) => Matrix.permanent X)) ∧
    (type_of% @SymKernelCircuit.eval_diag_poly_eval) ∧
    (type_of% @SymKernelCircuit.eval_diag_poly_natDegree_le) ∧
    (¬ ClockedInSymVNP f_step ∧ ¬ ClockedInSymVNP f_exp) :=
  ⟨fun C π S X => C.eval_equivariant π S X,
   mulPair_self_ne_mulSet_singleton,
   fun hf => inSymVP_subset_clockedInSymVNP hf,
   fun R [CommRing R] => clocked_perm_in_symVNP R,
   fun R [CommRing R] n => ⟨ryserKernelCircuit_size_le R n, ryserKernelCircuit_formalDeg_le R n,
     ryserKernelCircuit_supportWidth_le_two R n⟩,
   clocked_det_in_symVP_and_perm_in_symVNP_not_symVP,
   @SymKernelCircuit.eval_diag_poly_eval,
   @SymKernelCircuit.eval_diag_poly_natDegree_le,
   ⟨clocked_symVNP_not_collapse_step, clocked_symVNP_not_collapse_exp⟩⟩

/-- **Preserved `Sym-VP`, `CFI`, `EPC`, & `S_5`-Orbit Anti-Largeness Bridges
(`stage2j_preserved_symvp_orbit_and_epc_bridges`):**
Collects every sound theorem from `DawarPagoSeppeltSymVPOrbitCore` and
`SymmetricCircuitAndEPCAtlas`—the `2^{Ω(n)}` permanent `SymAlgCircuit` lower bound and bijective
pebble indistinguishability, ordered vs. unordered `CFI` / `CPT`, `PC` vs. bounded-degree `EPC` &
`IPS`, `SymmetryRule` / `SymmetryAtlas`, `S_5` Burnside orbit anti-largeness (`uniformHits = 2^34`,
`¬ LargeDensity`), and the choice-free `decide` non-vacuity suite—while omitting legacy
unclocked `InSymVNP`. -/
theorem stage2j_preserved_symvp_orbit_and_epc_bridges :
    (∀ m : Nat, 1000000 ≤ m →
      let N := 256 * m
      ∀ C : SymAlgCircuit ℚ N, (∀ X : Matrix (Fin N) (Fin N) ℚ, C.eval X = X.permanent) →
        C.HasSupportWidth (N / 3) → 2 ^ (N / 256000000) ≤ C.size) ∧
    (∀ {N t : Nat} (C : SymAlgCircuit ℚ N) {X₀ X₁ : Matrix (Fin N) (Fin N) ℚ},
      IsBijGameStrategy X₀ X₁ (2 * t) → 9 ≤ N → 3 * t ≤ N → C.HasSupportWidth t →
      C.eval X₀ = C.eval X₁) ∧
    (type_of% bridge_ordered_vs_unordered_cfi_and_rank_logic) ∧
    (type_of% bridge_pc_vs_epc_and_ips) ∧
    (type_of% bridge_symvp_and_symmetry_proof_complexity.2.2.2.1) ∧
    (type_of% bridge_symvp_and_symmetry_proof_complexity.2.2.2.2) ∧
    (type_of% @bridge_natural_proofs_vs_s5_orbit_antilargeness) ∧
    (PNP.NaturalProofsBarrier.uniformHits s5GraphInvTruthProp 10 = 2 ^ 34 ∧
      ¬ PNP.NaturalProofsBarrier.LargeDensity s5GraphInvTruthProp (fun n => 2 ^ (n ^ 2))) ∧
    (type_of% @decide_witness_symmetric_circuit_epc_atlas) :=
  ⟨fun m hm => perm_symAlgCircuit_exp_lb m hm,
   symAlgCircuit_eval_eq_of_bijStrategy,
   bridge_ordered_vs_unordered_cfi_and_rank_logic,
   bridge_pc_vs_epc_and_ips,
   bridge_symvp_and_symmetry_proof_complexity.2.2.2.1,
   bridge_symvp_and_symmetry_proof_complexity.2.2.2.2,
   bridge_natural_proofs_vs_s5_orbit_antilargeness,
   ⟨s5GraphInvTruthProp_uniformHits_10, s5GraphInvTruthProp_not_large⟩,
   decide_witness_symmetric_circuit_epc_atlas⟩

/-! ## Section 2: Four Peano-Free Complexity Barrier Anchors & Master Atlas -/

/-- **Four Peano-Free Classical Barrier Anchors (`stage2j_four_peano_free_barriers`):**
Fences Stage 2j against all four live complexity-theoretic barrier modules strictly without
assuming Peano consistency (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
`PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`). -/
theorem stage2j_four_peano_free_barriers :
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) :=
  ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-- **Peano-Free Stage 2j Unified Atlas (`stage2j_peano_free_master_atlas`):**
Master Peano-free theorem uniting:
- Section 1a: constructive total-collapse refutation of legacy `InSymVNP` (`f_step`, `f_exp`);
- Section 1b: bounded equivariant `SymKernelCircuit` / `ClockedInSymVNP`, `.mulPair` squaring
  preservation, `Sym-VP ⊆ ClockedInSymVNP`, constructive Ryser witness `Perm ∈ ClockedInSymVNP`,
  repaired `Det ∈ Sym-VP ⊆ ClockedInSymVNP` vs. `Perm ∉ Sym-VP`, and univariate-root non-collapse;
- Section 1c: preserved sound `SymAlgCircuit` `2^{Ω(n)}`, `CFI`, `EPC`, and `S_5`-orbit
  anti-largeness bridges;
- Section 2: all four Peano-free classical complexity barrier anchors. -/
theorem stage2j_peano_free_master_atlas :
    (type_of% @stage2j_legacy_insymvnp_collapse_ledger) ∧
    (type_of% @stage2j_clocked_symvnp_repair_ledger) ∧
    (type_of% @stage2j_preserved_symvp_orbit_and_epc_bridges) ∧
    (type_of% @stage2j_four_peano_free_barriers) :=
  ⟨stage2j_legacy_insymvnp_collapse_ledger,
   stage2j_clocked_symvnp_repair_ledger,
   stage2j_preserved_symvp_orbit_and_epc_bridges,
   stage2j_four_peano_free_barriers⟩

/-! ## Section 3: Strictly Isolated Peano-Conditional Stage 2j Capstone -/

/-- **Strictly Isolated Stage 2j Peano Capstone
(`clocked_class_soundness_repair_stage2j_peano_capstone`):**
The **sole** declaration across Stage 2j carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs the Peano-free master
atlas `stage2j_peano_free_master_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization oracle
wordwise unprovability, Razborov–Rudich anti-largeness, indirect-diagonalization quartic tableau
ceiling, Williams `n + G` Tseitin frontier, and `NP`/`coNP` `Kt` polarity), leaving unrelativized
`P` vs. `NP` and `VP` vs. `VNP` completely open. -/
theorem clocked_class_soundness_repair_stage2j_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @stage2j_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨stage2j_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ClockedClassSoundnessRepairStage2jAtlas
