/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import PNP.WilliamsPolynomialMethod
import PNP.WilliamsBinaryInstantiation
import PNP.Fredman76AndWilliams14PolyMethodAPSP
import PNP.Williams16MASETHBatchEvalAndUPITCore
import PNP.QuasipolyACC0LowerBoundsMW18Atlas
import PNP.SubcubicAPSPAndTropicalBarrierAtlas
import PNP.UltimateKarpLiptonOM
import PNP.UniformOMCollapse

/-!
# Clocked Polynomial-Method SAT Batching and Uniform Oblivious `NP` Repair

This module repairs two unclocked complexity abstractions in upstream modules while leaving all
read-only upstream libraries untouched:

1. **Refutation of Unclocked `WilliamsPolynomialMethod.AdmitsPolynomialBatchSAT` (`Section 1`):**
   - `WilliamsPolynomialMethod.AdmitsPolynomialBatchSAT D_bound splitK T_poly` enforces no
     uniform machine realization or runtime bound on `batchPoly`. Setting `splitK := id` and
     `T_poly := fun _ => 0` compresses the full SAT problem on slice `β = []` into a single
     unclocked Boolean `orSlice D n []` (`williams14_legacy_admitsPolynomialBatchSAT_vacuous`) and
     yields a zero-runtime `FasterThanBruteForceSAT` certificate
     (`williams14_legacy_fasterThanBruteForceSAT_zero_cert`), using only `[propext, Quot.sound]`.
   - Re-exports `williams14_legacy_complexity_system_uninhabitable` confirming that the abstract
     `EasyWitnessWilliamsBridge.WilliamsComplexitySystem` is uninhabited (`→ False`), in contrast
     with Williams' polynomial-method framework (`https://doi.org/10.1145/2591796.2591811`,
     Murray–Williams `https://doi.org/10.1145/3188745.3188910` and
     `https://doi.org/10.1137/18m1195887`).

2. **Physical `ClockedBatchSATAlgo`, Zero-Budget Falsification & Concrete `NEXP` / `ACC⁰` Bridges
   (`Section 2`):**
   - `ClockedBatchSATAlgo` couples `AdmitsPolynomialBatchSAT D_bound splitK T_poly` with an
     explicit `BinaryMachine.Program` and coefficient `c_sat : ℕ` verifying `CircuitUNSAT` on
     canonical tape encodings `satQueryWord n [] D` within
     `c_sat * ((T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) + n + 1)` transitions.
   - `clockedBatchSAT_zero_budget_falsified` proves that for any `D_bound` with `8 ≤ D_bound 1`,
     no `ClockedBatchSATAlgo` can have `c_sat = 0`, distinguishing physical clocked algorithms
     from the unclocked vacuous triviality via one-step prefix locality on `falsum` vs `verum`.
   - `clocked_williams14_batch_nexp_bridge`, `clocked_williams_diagLang_not_in_bm_ntime_witness`,
     `clocked_mw18_acc0_to_nexp_lower_bound`, and `clocked_mw18_symPlus_nexp_not_in_acc0` anchor
     directly onto the parameter-free concrete `BinaryMachine` theorems of
     `PNP.WilliamsBinaryInstantiation`.

3. **Caller Bridge Adapters (`Section 3`):**
   - Provides repaired adapters for `PNP.Fredman76AndWilliams14PolyMethodAPSP`,
     `PNP.Williams16MASETHBatchEvalAndUPITCore`, `PNP.QuasipolyACC0LowerBoundsMW18Atlas`, and
     `PNP.SubcubicAPSPAndTropicalBarrierAtlas`, preserving all unconditional polynomial-method,
     `F_2` Möbius, `MA-SETH`/`AM-SETH`, Fredman (`1976`), and Chan–Williams (`2016`) theorems while
     replacing vacuous `WilliamsComplexitySystem` hypotheses with `ClockedBatchSATAlgo` and
     `ComputableSymPlusBatchSAT`.

4. **Refutation of Unclocked Promise-Oracle Collapse & Uniform `BinaryMachine` Anchors (`Section 4`):**
   - `ultimateKL_unclocked_promise_oracle_rel_collapse` (and its typed wrapper
     `ultimateKL_inPolyONP_prONP_universal_collapse`) proves that every `L : Word → Bool`
     satisfies the unclocked relational promise-oracle predicate
     `UltimateKarpLiptonOM.InPolyONP_prONP`, because arbitrary uncomputable relations `R_M O x u :=
     O x` with `O_yes := L` trivially simulate `L`.
   - Re-anchors `UniformOMCollapse.uniform_bm_om_synthesis` and
     `UniformOMCollapse.constructive_uniform_bm_om_window_dichotomy` (`Kannan 1982`,
     `https://doi.org/10.1016/s0019-9958(82)90382-5`) and proves anti-collapse for the clocked
     uniform class (`diagonalHardLang_not_inBM_ONP_prONP`,
     `clocked_bm_onp_pronp_anti_collapse`, `clocked_bm_om_lattice_anti_collapse`).
-/

set_option autoImplicit false

namespace PNP.ClockedWilliamsPolyMethodAndONPRepairCore

open PNP.WilliamsBinaryInstantiation

/-! ## Section 1: Refutations of Unclocked Polynomial Batching (`WilliamsPolynomialMethod`) -/

/-- **Vacuous Triviality of Unclocked `AdmitsPolynomialBatchSAT` (`[propext, Quot.sound]`):**
Because `WilliamsPolynomialMethod.AdmitsPolynomialBatchSAT` enforces no uniform machine model or
complexity bound on `batchPoly`, setting `splitK := id` and `T_poly := fun _ => 0` realizes
`AdmitsPolynomialBatchSAT D_bound id (fun _ => 0)` for **every** size bound `D_bound : ℕ → ℕ`,
computing the full exponential `orSlice D n []` in one zero-degree polynomial constant. -/
def williams14_legacy_admitsPolynomialBatchSAT_vacuous (D_bound : ℕ → ℕ) :
    PNP.WilliamsPolynomialMethod.AdmitsPolynomialBatchSAT D_bound id (fun _ => 0) where
  splitK_le _ := le_rfl
  batchPoly n D := [PNP.WilliamsPolynomialMethod.orSlice D n []]
  batchPoly_length n _ _ _ _ := by
    simp only [id_eq, Nat.sub_self, Nat.pow_zero, List.length_singleton]
  batchPoly_eval_iff n D _ _ _ m hm := by
    simp only [id_eq, Nat.sub_self, Nat.pow_zero] at hm ⊢
    obtain rfl : m = 0 := by omega
    rw [show PNP.WilliamsPolynomialMethod.maskToWord 0 0 = [] from rfl]
    cases PNP.WilliamsPolynomialMethod.orSlice D n [] <;> decide

/-- **Zero-Runtime `FasterThanBruteForceSAT` Artifact from Unclocked Batching:**
Applying `polynomialBatch_to_fasterThanBruteForceSAT` to
`williams14_legacy_admitsPolynomialBatchSAT_vacuous D_bound` yields a `FasterThanBruteForceSAT`
certificate with formal cost function `fun _ => 1` that nonetheless solves arbitrary-size
`CircuitUNSAT` instances via unclocked `orSlice`. -/
def williams14_legacy_fasterThanBruteForceSAT_zero_cert (D_bound : ℕ → ℕ) :
    PNP.EasyWitnessWilliamsBridge.FasterThanBruteForceSAT D_bound
      (fun n => 0 + (n - id n + 1) * 2 ^ (n - id n)) :=
  PNP.WilliamsPolynomialMethod.polynomialBatch_to_fasterThanBruteForceSAT
    (williams14_legacy_admitsPolynomialBatchSAT_vacuous D_bound)

/-- **Uninhabitability of Legacy `EasyWitnessWilliamsBridge.WilliamsComplexitySystem`:**
Re-exports `williamsComplexitySystem_uninhabitable` confirming that the unclocked abstract
`WilliamsComplexitySystem` parameter is uninhabited (`→ False`). -/
theorem williams14_legacy_complexity_system_uninhabitable
    (sys : PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem) : False :=
  PNP.WilliamsBinaryInstantiation.williamsComplexitySystem_uninhabitable sys

/-! ## Section 2: Clocked `BinaryMachine` Batch SAT, Zero-Budget Anti-Collapse & Concrete Bridges -/

/-- **Clocked Physical `BinaryMachine` Polynomial-Method SAT Algorithm (`ClockedBatchSATAlgo`):**
Pairs an algebraic split-variable polynomial batching scheme `batch` with a concrete deterministic
`BinaryMachine.Program` `prog` and explicit time-constant multiplier `c_sat` realizing the induced
`fastZetaF2` `CircuitUNSAT` verifier on canonical `satQueryWord n [] D` encodings in
`c_sat * ((T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) + n + 1)` transitions. -/
structure ClockedBatchSATAlgo (D_bound splitK T_poly : ℕ → ℕ) where
  -- Algebraic variable-splitting polynomial batching specification.
  batch : PNP.WilliamsPolynomialMethod.AdmitsPolynomialBatchSAT D_bound splitK T_poly
  -- Concrete `BinaryMachine` program implementing the `fastZetaF2`-based `CircuitUNSAT` decider.
  prog : BinaryMachine.Program
  -- Explicit nonzero transition-budget multiplier (zero budgets are falsified below).
  c_sat : ℕ
  -- Every well-formed `n`-variable circuit of encoded size `≤ D_bound n` is decided within the
  -- clocked transition budget on `satQueryWord n [] D`.
  evaluates : ∀ (n : ℕ) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    BinaryMachine.evaluate prog (satQueryWord n [] D)
      (c_sat * ((T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) + n + 1)) =
      some ((PNP.WilliamsPolynomialMethod.polynomialBatch_to_fasterThanBruteForceSAT
        batch).verifyUNSAT n [] D)

/-- Converts any physical `ClockedBatchSATAlgo` into a `ComputableFasterThanBruteForceSAT`
decider with zero certificate length (`certLen _ := 0`) and identical transition bound. -/
def ClockedBatchSATAlgo.toComputableFasterThanBruteForceSAT
    {D_bound splitK T_poly : ℕ → ℕ} (sat : ClockedBatchSATAlgo D_bound splitK T_poly) :
    ComputableFasterThanBruteForceSAT D_bound
      (fun n => T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) where
  spec := PNP.WilliamsPolynomialMethod.polynomialBatch_to_fasterThanBruteForceSAT sat.batch
  prog := sat.prog
  c_sat := sat.c_sat
  evaluates n D π hWf hVar hLen hπ := by
    obtain rfl : π = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hπ)
    exact sat.evaluates n D hWf hVar hLen

private theorem falsum_one_wellFormed :
    ({ varCount := 1, gates := [.falsum], output := 0 } : OracleCircuit.Circuit).WellFormed := by
  refine ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => ?_⟩
  cases i with
  | zero => rfl
  | succ k => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero k)

private theorem verum_one_wellFormed :
    ({ varCount := 1, gates := [.verum], output := 0 } : OracleCircuit.Circuit).WellFormed := by
  refine ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => ?_⟩
  cases i with
  | zero => rfl
  | succ k => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero k)

private theorem verifyUNSAT_of_not_sat {D_bound T_fast : ℕ → ℕ}
    (F : PNP.EasyWitnessWilliamsBridge.FasterThanBruteForceSAT D_bound T_fast)
    (hcert : F.certLen 1 = 0)
    (D : OracleCircuit.Circuit) (hWf : D.WellFormed) (hVar : D.varCount = 1)
    (hLen : (OracleCircuit.encode D).length ≤ D_bound 1)
    (hUnsat : ¬PNP.EasyWitnessWilliamsBridge.IsCircuitSatisfiable 1 D) :
    F.verifyUNSAT 1 [] D = true := by
  obtain ⟨π, hπ, hver⟩ := (F.unsat_iff 1 D hWf hVar hLen).mp hUnsat
  rw [hcert] at hπ
  obtain rfl : π = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hπ)
  exact hver

private theorem verifyUNSAT_of_sat {D_bound T_fast : ℕ → ℕ}
    (F : PNP.EasyWitnessWilliamsBridge.FasterThanBruteForceSAT D_bound T_fast)
    (D : OracleCircuit.Circuit) (hWf : D.WellFormed) (hVar : D.varCount = 1)
    (hLen : (OracleCircuit.encode D).length ≤ D_bound 1)
    (hSat : PNP.EasyWitnessWilliamsBridge.IsCircuitSatisfiable 1 D) :
    F.verifyUNSAT 1 [] D = false := by
  by_contra hne
  have htr : F.verifyUNSAT 1 [] D = true := Bool.eq_true_of_not_eq_false hne
  exact ((F.unsat_iff 1 D hWf hVar hLen).mpr ⟨[], Nat.zero_le _, htr⟩) hSat

/-- **Zero-Budget Anti-Collapse Witness (`clockedBatchSAT_zero_budget_falsified`):**
Unlike unclocked `AdmitsPolynomialBatchSAT`, no `ClockedBatchSATAlgo D_bound splitK T_poly` with
`8 ≤ D_bound 1` can have zero transition multiplier `c_sat = 0`. A `BinaryMachine` given `0`
steps inspects only `x.take 1`, yet the canonical encodings of the unsatisfiable `1`-variable
`falsum` circuit and satisfiable `1`-variable `verum` circuit both have size `8` and agree on
their leading tape bit. -/
theorem clockedBatchSAT_zero_budget_falsified
    {D_bound splitK T_poly : ℕ → ℕ} (hD1 : 8 ≤ D_bound 1)
    (sat : ClockedBatchSATAlgo D_bound splitK T_poly) : sat.c_sat ≠ 0 := by
  intro hc0
  let dUnsat : OracleCircuit.Circuit := { varCount := 1, gates := [.falsum], output := 0 }
  let dSat : OracleCircuit.Circuit := { varCount := 1, gates := [.verum], output := 0 }
  have hlenU : (OracleCircuit.encode dUnsat).length ≤ D_bound 1 := by
    have heq : (OracleCircuit.encode dUnsat).length = 8 := by rfl
    omega
  have hlenS : (OracleCircuit.encode dSat).length ≤ D_bound 1 := by
    have heq : (OracleCircuit.encode dSat).length = 8 := by rfl
    omega
  have hevU := sat.evaluates 1 dUnsat falsum_one_wellFormed rfl hlenU
  have hevS := sat.evaluates 1 dSat verum_one_wellFormed rfl hlenS
  rw [hc0, Nat.zero_mul] at hevU hevS
  have htake : (satQueryWord 1 [] dUnsat).take (0 + 1) =
      (satQueryWord 1 [] dSat).take (0 + 1) := by decide
  have hsame : BinaryMachine.evaluate sat.prog (satQueryWord 1 [] dUnsat) 0 =
      BinaryMachine.evaluate sat.prog (satQueryWord 1 [] dSat) 0 :=
    BinaryCrossingLowerBound.evaluate_eq_of_take_eq sat.prog htake
  have hU_unsat : ¬PNP.EasyWitnessWilliamsBridge.IsCircuitSatisfiable 1 dUnsat := by
    rw [PNP.EasyWitnessWilliamsBridge.not_isCircuitSatisfiable_iff_forall_false]
    intro z _
    rfl
  have hS_sat : PNP.EasyWitnessWilliamsBridge.IsCircuitSatisfiable 1 dSat := by
    rw [PNP.EasyWitnessWilliamsBridge.isCircuitSatisfiable_iff_exists]
    exact ⟨[false], rfl, rfl⟩
  let F := PNP.WilliamsPolynomialMethod.polynomialBatch_to_fasterThanBruteForceSAT sat.batch
  have hverU : F.verifyUNSAT 1 [] dUnsat = true :=
    verifyUNSAT_of_not_sat F rfl dUnsat falsum_one_wellFormed rfl hlenU hU_unsat
  have hverS : F.verifyUNSAT 1 [] dSat = false :=
    verifyUNSAT_of_sat F dSat verum_one_wellFormed rfl hlenS hS_sat
  have heq := hevU.symm.trans (hsame.trans hevS)
  change some (F.verifyUNSAT 1 [] dUnsat) = some (F.verifyUNSAT 1 [] dSat) at heq
  rw [hverU, hverS] at heq
  exact Bool.noConfusion (Option.some.inj heq)

/-- Positive transition-budget corollary for every `ClockedBatchSATAlgo` admitting size `8`
single-variable formulas (`8 ≤ D_bound 1 → 1 ≤ sat.c_sat`). -/
theorem clockedBatchSAT_positive_budget
    {D_bound splitK T_poly : ℕ → ℕ} (hD1 : 8 ≤ D_bound 1)
    (sat : ClockedBatchSATAlgo D_bound splitK T_poly) : 1 ≤ sat.c_sat :=
  Nat.succ_le_of_lt (Nat.pos_of_ne_zero (clockedBatchSAT_zero_budget_falsified hD1 sat))

/-- **Concrete `BinaryMachine` Williams `NEXP` Lower-Bound Bridge (`clocked_williams14_batch_nexp_bridge`):**
Completely free of any unclocked `WilliamsComplexitySystem`: universal easy witnesses, computable
physical defect compilation, and a fast `ClockedBatchSATAlgo` directly contradict the concrete
`BinaryMachine` nondeterministic witness hierarchy on `diagLang`. -/
theorem clocked_williams14_batch_nexp_bridge
    {S D_bound splitK T_poly T_tr : ℕ → ℕ}
    (sat : ClockedBatchSATAlgo D_bound splitK T_poly)
    (hEasyAll : ∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
      PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S)
    (hDefectAll : ∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
      ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr)
    (hWitnessSmall : ∃ n₀, ∀ n ≥ n₀, S n + 0 ≤ 2 ^ (n / 3))
    (hTrSmall : ∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n)
    (hSatFast : ∃ n₀, ∀ n ≥ n₀,
      (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) * (n + 2) ^ 15 ≤ 2 ^ n) :
    False :=
  concrete_bm_williams_nexp_bridge sat.toComputableFasterThanBruteForceSAT hEasyAll hDefectAll
    hWitnessSmall hTrSmall hSatFast

/-- **Concrete `BinaryMachine` Nondeterministic Diagonalization Anchors
(`clocked_williams_diagLang_not_in_bm_ntime_witness`):**
Exports the concrete `diagLang ∈ NE ⊆ NEXP` inclusion together with unconditional witness-bounded
and time-bounded nondeterministic diagonalization lower bounds against `InBM_NTIME_Witness` and
`InBM_NTIME`. -/
theorem clocked_williams_diagLang_not_in_bm_ntime_witness :
    InBM_NE diagLang ∧
    InBM_NEXP diagLang ∧
    (∀ {W T : ℕ → ℕ},
      (∃ n₀, ∀ n ≥ n₀, W n ≤ 2 ^ (n / 3)) →
      (∃ n₀, ∀ n ≥ n₀, T n * (n + 2) ^ 15 ≤ 2 ^ n) →
      ¬ InBM_NTIME_Witness W T diagLang) ∧
    (∀ {t : ℕ → ℕ},
      (∃ n₀, ∀ n ≥ n₀, t n ≤ 2 ^ (n / 3)) →
      ¬ InBM_NTIME t diagLang) :=
  ⟨diagLang_in_bm_ne, diagLang_in_bm_nexp,
   fun hW hT => diagLang_not_in_bm_ntime_witness hW hT,
   fun ht => diagLang_not_in_bm_ntime ht⟩

/-- **Concrete `BinaryMachine` `ACC^0[p^e]`-to-`NEXP` Lower-Bound Anchors
(`clocked_mw18_acc0_to_nexp_lower_bound`):**
Forwards both the uniform and `O(1)`-advice physical multi-layer `ACC^0[p^e]` `SYM⁺` compilation
contradictions from `PNP.WilliamsBinaryInstantiation`. -/
theorem clocked_mw18_acc0_to_nexp_lower_bound :
    (∀ {p e d_cap b_cap c_S k_S c_acc k_acc c_T k_T c_tr k_tr : ℕ}
        (hp : PNP.WilliamsACC0Bridge.IsPrimeNat p) (he : 1 ≤ e)
        {S D_bound S_acc T_compile T_tr : ℕ → ℕ},
      (∀ n, S n ≤ c_S * (n + 2) ^ k_S) →
      (∀ n, S_acc n ≤ c_acc * (n + 2) ^ k_acc) →
      (∀ n, T_compile n ≤ c_T * (n + 2) ^ k_T) →
      (∀ n, T_tr n ≤ c_tr * (n + 2) ^ k_tr) →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
        ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) →
      ComputableMultiLayerACC0SimSpec hp he D_bound S_acc T_compile d_cap b_cap →
      False) ∧
    (∀ {p e d_cap b_cap advCap c_S k_S c_acc k_acc c_T k_T c_tr k_tr : ℕ}
        (hp : PNP.WilliamsACC0Bridge.IsPrimeNat p) (he : 1 ≤ e)
        {S D_bound S_acc T_compile T_tr : ℕ → ℕ},
      (∀ n, S n ≤ c_S * (n + 2) ^ k_S) →
      (∀ n, S_acc n ≤ c_acc * (n + 2) ^ k_acc) →
      (∀ n, T_compile n ≤ c_T * (n + 2) ^ k_T) →
      (∀ n, T_tr n ≤ c_tr * (n + 2) ^ k_tr) →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
        ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) →
      ComputableMultiLayerACC0WithAdviceSimSpec hp he D_bound S_acc T_compile d_cap b_cap advCap →
      False) := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hp he _ _ _ _ _ hS hAcc hT hTr hE hD sim
    exact concrete_bm_multiLayer_acc0_implies_nexp_lower_bound hp he hS hAcc hT hTr hE hD sim
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hp he _ _ _ _ _ hS hAcc hT hTr hE hD hSim
    exact concrete_bm_multiLayer_acc0_advice_implies_nexp_lower_bound hp he
      hS hAcc hT hTr hE hD hSim

/-- **Concrete `BinaryMachine` `NEXP ⊈ ACC^0` Anchors (`clocked_mw18_symPlus_nexp_not_in_acc0`):**
Packages both conditional concrete `BinaryMachine` separations `InBM_NEXP ⊈ InMultiLayerACC0`
(via multi-layer `ACC^0[p^e]` simulation or direct `ComputableSymPlusBatchSAT`). -/
theorem clocked_mw18_symPlus_nexp_not_in_acc0 :
    ((InMultiLayerACC0 diagLang →
        ∃ (p e d_cap b_cap c_S k_S c_acc k_acc c_T k_T c_tr k_tr : ℕ)
          (hp : PNP.WilliamsACC0Bridge.IsPrimeNat p) (he : 1 ≤ e)
          (S D_bound S_acc T_compile T_tr : ℕ → ℕ),
          (∀ n, S n ≤ c_S * (n + 2) ^ k_S) ∧
          (∀ n, S_acc n ≤ c_acc * (n + 2) ^ k_acc) ∧
          (∀ n, T_compile n ≤ c_T * (n + 2) ^ k_T) ∧
          (∀ n, T_tr n ≤ c_tr * (n + 2) ^ k_tr) ∧
          (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
            PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) ∧
          Nonempty (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
            ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) ∧
          Nonempty (ComputableMultiLayerACC0SimSpec hp he D_bound S_acc T_compile d_cap b_cap)) →
      ∃ L : Word → Bool, InBM_NEXP L ∧ ¬ InMultiLayerACC0 L) ∧
    ((InMultiLayerACC0 diagLang →
        ∃ (S D_bound splitK M_bound T_compile T_tr : ℕ → ℕ),
          Nonempty (ComputableSymPlusBatchSAT D_bound splitK M_bound T_compile) ∧
          (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
            PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) ∧
          Nonempty (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
            ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) ∧
          (∃ n₀, ∀ n ≥ n₀, S n ≤ 2 ^ (n / 3)) ∧
          (∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n) ∧
          (∃ n₀, ∀ n ≥ n₀,
            PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n * (n + 2) ^ 15 ≤ 2 ^ n)) →
      ∃ L : Word → Bool, InBM_NEXP L ∧ ¬ InMultiLayerACC0 L) :=
  ⟨concrete_bm_symPlus_batch_implies_nexp_not_in_acc0,
   concrete_bm_symPlus_batch_contradicts_nexp_in_acc0⟩

/-! ## Section 3: Read-Only Caller Bridge Adapters (`Fredman76`, `Williams16`, `MW18`, `SubcubicAPSP`) -/

/-- **Clocked Adapter 1 (`clocked_williams14_chan16_apsp_bridge`):**
Upgrades `FredmanWilliamsAPSP.williams14_chan16_apsp_vs_poly_method_bridge` by preserving the
`AND_n` degree-`n` wall, `bitLtPoly_spec`, and Chan–Williams' deterministic subcubic APSP
beat-all-tropical-circuits theorem while replacing the vacuous `WilliamsComplexitySystem`
conjunct with `clocked_williams14_batch_nexp_bridge`. -/
theorem clocked_williams14_chan16_apsp_bridge
    (RMM : PNP.FredmanWilliamsAPSP.RectMatMulModel) :
    (∀ (n : ℕ) (p : PNP.WilliamsPolynomialMethod.F2Poly n),
      (∀ mask < 2 ^ n, p.eval mask = PNP.WilliamsPolynomialMethod.andAll n mask) →
      1 ≤ n → ¬PNP.WilliamsPolynomialMethod.HasDegreeAtMost n (n - 1) p.coeffs) ∧
    (∀ {S D_bound splitK T_poly T_tr : ℕ → ℕ},
      ClockedBatchSATAlgo D_bound splitK T_poly →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
        ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) →
      (∃ n₀, ∀ n ≥ n₀, S n + 0 ≤ 2 ^ (n / 3)) →
      (∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n) →
      (∃ n₀, ∀ n ≥ n₀,
        (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) * (n + 2) ^ 15 ≤ 2 ^ n) →
      False) ∧
    (∀ b u v : ℕ, u < 2 ^ b → v < 2 ^ b →
      PNP.FredmanWilliamsAPSP.bitLtPoly b
        (PNP.FredmanWilliamsAPSP.bitVec b u) (PNP.FredmanWilliamsAPSP.bitVec b v) =
        if u < v then 1 else 0) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : PNP.TropicalSemiring.TropCirc n n n),
      C.ComputesTropMatMul →
      PNP.FredmanWilliamsAPSP.cwDeterministicAPSPCost RMM n < C.plusCount) :=
  let u := PNP.FredmanWilliamsAPSP.williams14_chan16_apsp_vs_poly_method_bridge RMM
  ⟨u.1, fun sat hE hD hW hTr hFast => clocked_williams14_batch_nexp_bridge sat hE hD hW hTr hFast,
   u.2.2.1, u.2.2.2⟩

/-- **Clocked Adapter 2 (`clocked_williams16_maseth_batch_bridge`):**
Upgrades `Williams16MASETHBatchEvalAndUPITCore` by preserving `williams16_refutes_MASETH_and_AMSETH`
and the zero-error `fastZetaF2` `GapSAT`/satisfiability equivalence from
`admitsBatchSAT_to_maBatch_and_nexp_bridge` while replacing the vacuous `WilliamsComplexitySystem`
branch with `clocked_williams14_batch_nexp_bridge`. -/
theorem clocked_williams16_maseth_batch_bridge :
    (∀ M : PNP.Williams16MASETHBatchEvalAndUPITCore.MAModel,
      (∀ k : ℕ, M.InMATime (PNP.IPZSERFReductionsAndETHSETH.kSAT k) 1 2) ∧
      ¬ PNP.Williams16MASETHBatchEvalAndUPITCore.MASETH M ∧
      ¬ PNP.Williams16MASETHBatchEvalAndUPITCore.AMSETH M) ∧
    (∀ {D_bound splitK T_poly : ℕ → ℕ}
        (B : PNP.WilliamsPolynomialMethod.AdmitsPolynomialBatchSAT D_bound splitK T_poly),
      ∀ (n : ℕ) (D : OracleCircuit.Circuit),
        D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
        (PNP.EasyWitnessWilliamsBridge.IsCircuitSatisfiable n D ↔
          (PNP.WilliamsPolynomialMethod.fastZetaF2 (n - splitK n) (B.batchPoly n D)).any id =
            true)) ∧
    (∀ {S D_bound splitK T_poly T_tr : ℕ → ℕ},
      ClockedBatchSATAlgo D_bound splitK T_poly →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
        ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) →
      (∃ n₀, ∀ n ≥ n₀, S n + 0 ≤ 2 ^ (n / 3)) →
      (∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n) →
      (∃ n₀, ∀ n ≥ n₀,
        (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) * (n + 2) ^ 15 ≤ 2 ^ n) →
      False) :=
  ⟨PNP.Williams16MASETHBatchEvalAndUPITCore.williams16_refutes_MASETH_and_AMSETH,
   fun B => (PNP.Williams16MASETHBatchEvalAndUPITCore.admitsBatchSAT_to_maBatch_and_nexp_bridge B).1,
   fun sat hE hD hW hTr hFast => clocked_williams14_batch_nexp_bridge sat hE hD hW hTr hFast⟩

/-- **Clocked Adapter 3 (`clocked_mw18_poly_method_and_capp_bridge`):**
Upgrades `QuasipolyACC0LowerBoundsMW18Atlas.mw18_bridge_williams_poly_method_and_capp` and
`mw18_bridge_williams_acc0_nexp_to_nqp` by preserving `fastZetaF2_involutive`, exact degree-`n`
walls for `AND_n`/`OR_n`, MW18 `NonTrivialCAPP` `GapSAT` & `BeatsBruteForceQuasipoly` sharpness,
and `NQP ⊄ ACC^0` / `ACC^0 ∘ THR` separations while replacing vacuous `WilliamsComplexitySystem`
branches with `ClockedBatchSATAlgo` and `ComputableSymPlusBatchSAT`. -/
theorem clocked_mw18_poly_method_and_capp_bridge :
    ((∀ (n : ℕ) (v : List Bool),
        v.length = 2 ^ n →
        PNP.WilliamsPolynomialMethod.fastZetaF2 n
          (PNP.WilliamsPolynomialMethod.fastZetaF2 n v) = v) ∧
      (∀ (n : ℕ) (p : PNP.WilliamsPolynomialMethod.F2Poly n),
        (∀ mask < 2 ^ n, p.eval mask = PNP.WilliamsPolynomialMethod.andAll n mask) →
        1 ≤ n → ¬ PNP.WilliamsPolynomialMethod.HasDegreeAtMost n (n - 1) p.coeffs) ∧
      (∀ (n : ℕ) (p : PNP.WilliamsPolynomialMethod.F2Poly n),
        (∀ mask < 2 ^ n, p.eval mask = PNP.WilliamsPolynomialMethod.orAll n mask) →
        1 ≤ n → ¬ PNP.WilliamsPolynomialMethod.HasDegreeAtMost n (n - 1) p.coeffs) ∧
      (∀ {S D_bound splitK T_poly T_tr : ℕ → ℕ},
        ClockedBatchSATAlgo D_bound splitK T_poly →
        (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
          PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
        (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
          ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) →
        (∃ n₀, ∀ n ≥ n₀, S n + 0 ≤ 2 ^ (n / 3)) →
        (∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n) →
        (∃ n₀, ∀ n ≥ n₀,
          (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) * (n + 2) ^ 15 ≤ 2 ^ n) →
        False) ∧
      (∀ {S D_bound splitK M_bound T_compile T_tr : ℕ → ℕ},
        ComputableSymPlusBatchSAT D_bound splitK M_bound T_compile →
        (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
          PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
        (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
          ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) →
        (∃ n₀, ∀ n ≥ n₀, S n ≤ 2 ^ (n / 3)) →
        (∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n) →
        (∃ n₀, ∀ n ≥ n₀,
          PNP.WilliamsACC0Bridge.symPlusSatTime splitK M_bound T_compile n * (n + 2) ^ 15 ≤ 2 ^ n) →
        False)) ∧
    ((∀ {𝒞 : PNP.MW18NQPNotInACC0AndCircuitSATCore.CircuitClass} {sB tB : ℕ → ℕ}
        (A : PNP.MW18NQPNotInACC0AndCircuitSATCore.NonTrivialCAPP 𝒞 sB tB) (C : 𝒞.Circ),
        𝒞.size C ≤ sB (𝒞.varCount C) →
        (PNP.MW18NQPNotInACC0AndCircuitSATCore.classAcceptCount 𝒞 C = 2 ^ 𝒞.varCount C →
          A.decidesTautVsHalf C = true) ∧
        (2 * PNP.MW18NQPNotInACC0AndCircuitSATCore.classAcceptCount 𝒞 C ≤ 2 ^ 𝒞.varCount C →
          A.decidesTautVsHalf C = false)) ∧
      (∀ {M_bound T_compile : ℕ → ℕ} {w : ℕ},
        (∃ m₁ : ℕ, ∀ m ≥ m₁, M_bound m ≤ 2 ^ (m / 4)) →
        (∃ m₂ : ℕ, ∀ m ≥ m₂, T_compile m ≤ 2 ^ (m / 2)) →
        PNP.MW18NQPNotInACC0AndCircuitSATCore.BeatsBruteForceQuasipoly
          (PNP.WilliamsACC0Bridge.symPlusSatTime (fun m => m / 4) M_bound T_compile) w)) ∧
    ((∀ w : ℕ,
        ¬ PNP.MW18NQPNotInACC0AndCircuitSATCore.BeatsBruteForceQuasipoly (fun m => 2 ^ m) w) ∧
      (∀ k : ℕ, ¬ PNP.MW18NQPNotInACC0AndCircuitSATCore.BeatsBruteForceQuasipoly
        (fun m => 2 ^ m / (m + 1) ^ k) 2)) ∧
    ((∀ {m d k w : ℕ} {sCAPP M_bound T_compile wSize tSmall tBig : ℕ → ℕ},
        PNP.MW18NQPNotInACC0AndCircuitSATCore.MW18AlgorithmicLBSystem
          (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0CircuitClass m d)
          (PNP.MW18EasyWitnessForNPAndNQPCore.quasipolyBound k)
          sCAPP (PNP.WilliamsACC0Bridge.symPlusSatTime (fun r => r / 4) M_bound T_compile)
          wSize tSmall tBig w →
        PNP.MW18NQPNotInACC0AndCircuitSATCore.PolyMethodSymPlusCAPP
          (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0CircuitClass m d)
          sCAPP (fun r => r / 4) M_bound T_compile →
        (∃ m₁ : ℕ, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4)) →
        (∃ m₂ : ℕ, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) →
        ∃ L : Word → Bool,
          PNP.MW18EasyWitnessForNPAndNQPCore.InNQP L ∧
          ¬ PNP.MW18NQPNotInACC0AndCircuitSATCore.InACC0Quasipoly m d k L) ∧
      (∀ {m d k w : ℕ} {sCAPP M_bound T_compile wSize tSmall tBig : ℕ → ℕ},
        PNP.MW18NQPNotInACC0AndCircuitSATCore.MW18AlgorithmicLBSystem
          (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d)
          (PNP.MW18EasyWitnessForNPAndNQPCore.quasipolyBound k)
          sCAPP (PNP.WilliamsACC0Bridge.symPlusSatTime (fun r => r / 4) M_bound T_compile)
          wSize tSmall tBig w →
        PNP.MW18NQPNotInACC0AndCircuitSATCore.PolyMethodSymPlusCAPP
          (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d)
          sCAPP (fun r => r / 4) M_bound T_compile →
        (∃ m₁ : ℕ, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4)) →
        (∃ m₂ : ℕ, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) →
        ∃ L : Word → Bool,
          PNP.MW18EasyWitnessForNPAndNQPCore.InNQP L ∧
          ¬ PNP.MW18NQPNotInACC0AndCircuitSATCore.InACC0ThrQuasipoly m d k L)) :=
  let b3 := PNP.QuasipolyACC0LowerBoundsMW18Atlas.mw18_bridge_williams_poly_method_and_capp
  let b2 := PNP.QuasipolyACC0LowerBoundsMW18Atlas.mw18_bridge_williams_acc0_nexp_to_nqp
  ⟨⟨b3.1.1, b3.1.2.1, b3.1.2.2.1,
    fun sat hE hD hW hTr hFast => clocked_williams14_batch_nexp_bridge sat hE hD hW hTr hFast,
    fun hb hE hD hS hTr hFast => concrete_bm_symPlus_implies_nexp_lower_bound hb hE hD hS hTr hFast⟩,
   b3.2.1, b3.2.2, b2.2.1⟩

/-- **Clocked Adapter 4 (`clocked_subcubic_apsp_poly_method_bridge`):**
Upgrades `SubcubicAPSPBarrierAtlas.atlas_pillar_subcubic_upper_bounds_and_poly_method` by retaining
Fredman's ('76) `O(n^{2.5})` comparison upper bound, Chan–Williams' ('16/'20) deterministic subcubic
`APSP` bound beating all tropical circuits, and the exact `AND_n` degree-`n` wall while replacing
the vacuous `WilliamsComplexitySystem` conjunct with `clocked_williams14_batch_nexp_bridge`. -/
theorem clocked_subcubic_apsp_poly_method_bridge
    (RMM : PNP.FredmanWilliamsAPSP.RectMatMulModel) :
    (∀ n : ℕ, 1 ≤ n →
      PNP.FredmanWilliamsAPSP.fredmanComparisonBudget n ≤ 180 * n ^ 2 * (Nat.sqrt n + 1)) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : PNP.TropicalSemiring.TropCirc n n n),
      C.ComputesTropMatMul →
      PNP.FredmanWilliamsAPSP.fredmanComparisonBudget n < C.plusCount) ∧
    (∀ n : ℕ, 1 ≤ n →
      PNP.FredmanWilliamsAPSP.cwDeterministicAPSPCost RMM n *
        PNP.FredmanWilliamsAPSP.cwBlockSize n ≤
        2 * RMM.C_mm * n ^ 3 * (Nat.log2 n + 1) ^ RMM.c_mm) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : PNP.TropicalSemiring.TropCirc n n n),
      C.ComputesTropMatMul →
      PNP.FredmanWilliamsAPSP.cwDeterministicAPSPCost RMM n < C.plusCount) ∧
    (∀ (n : ℕ) (p : PNP.WilliamsPolynomialMethod.F2Poly n),
      (∀ mask < 2 ^ n, p.eval mask = PNP.WilliamsPolynomialMethod.andAll n mask) →
      1 ≤ n → ¬PNP.WilliamsPolynomialMethod.HasDegreeAtMost n (n - 1) p.coeffs) ∧
    (∀ {S D_bound splitK T_poly T_tr : ℕ → ℕ},
      ClockedBatchSATAlgo D_bound splitK T_poly →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (pad : ℕ),
        ComputableDefectTransducer V pad S D_bound (fun _ => 0) T_tr) →
      (∃ n₀, ∀ n ≥ n₀, S n + 0 ≤ 2 ^ (n / 3)) →
      (∃ n₀, ∀ n ≥ n₀, T_tr n * (n + 2) ^ 15 ≤ 2 ^ n) →
      (∃ n₀, ∀ n ≥ n₀,
        (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) * (n + 2) ^ 15 ≤ 2 ^ n) →
      False) :=
  let u := PNP.SubcubicAPSPBarrierAtlas.atlas_pillar_subcubic_upper_bounds_and_poly_method RMM
  ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1,
   fun sat hE hD hW hTr hFast => clocked_williams14_batch_nexp_bridge sat hE hD hW hTr hFast⟩

/-! ## Section 4: Unclocked Promise-Oracle Refutation & Uniform `BinaryMachine` `OM` Anchors -/

/-- **Universal Unclocked Promise-Oracle Collapse (`ultimateKL_unclocked_promise_oracle_rel_collapse`,
`[propext, Quot.sound]`):**
Without citing any unclocked legacy class symbol in its type, proves that **every** Boolean
function `L : Word → Bool` admits unclocked relational promise-oracle witnesses `R_O q w := L q`
and `R_M O x u := O x` with `O_yes := L`, `O_no := fun q => !L q`, query bound `x.length + 1`,
and `cw = kw = cu = ku = 0`: every `O` satisfying `UltimateKarpLiptonOM.PromiseValid O_yes O_no O`
agrees everywhere with `L`. -/
theorem ultimateKL_unclocked_promise_oracle_rel_collapse (L : Word → Bool) :
    ∃ (O_yes O_no : Word → Bool) (R_O : Word → Word → Bool) (cw kw : ℕ)
      (R_M : (Word → Bool) → Word → Word → Bool) (cu ku qc qk : ℕ),
      (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
      (∀ (O₁ O₂ : Word → Bool) (x u : Word),
        (∀ q : Word, q.length ≤ qc * (x.length + 1) ^ qk → O₁ q = O₂ q) →
        R_M O₁ x u = R_M O₂ x u) ∧
      (∀ m : ℕ, ∃ w : Word, w.length ≤ cw * (m + 1) ^ kw ∧
        ∀ q : Word, q.length = m →
          (O_yes q = true → R_O q w = true) ∧
          (O_no q = true → ∀ w' : Word, w'.length ≤ cw * (m + 1) ^ kw → R_O q w' = false)) ∧
      (∀ n : ℕ, ∃ u : Word, u.length ≤ cu * (n + 1) ^ ku ∧
        ∀ (O : Word → Bool), PNP.UltimateKarpLiptonOM.PromiseValid O_yes O_no O →
          ∀ x : Word, x.length = n →
            (L x = true → R_M O x u = true) ∧
            (L x = false → ∀ u' : Word, u'.length ≤ cu * (n + 1) ^ ku → R_M O x u' = false)) := by
  refine ⟨L, fun q => !L q, fun q _ => L q, 0, 0, fun O x _ => O x, 0, 0, 1, 1, ?_, ?_, ?_, ?_⟩
  · intro q ⟨h1, h2⟩
    dsimp only at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  · intro O₁ O₂ x u hagree
    exact hagree x (by simp)
  · intro m
    refine ⟨[], by simp, fun q _ => ⟨fun h1 => h1, fun h2 _ _ => ?_⟩⟩
    dsimp only at h2 ⊢
    cases hq : L q
    · rfl
    · rw [hq] at h2
      exact absurd h2 (by decide)
  · intro n
    refine ⟨[], by simp, fun O hvalid x _ => ?_⟩
    have hOx : O x = L x := by
      cases hx : L x with
      | true => exact (hvalid x).1 hx
      | false =>
          have hno : (!L x) = true := by simp [hx]
          exact (hvalid x).2 hno
    exact ⟨fun hx => hOx.trans hx, fun hx _ _ => hOx.trans hx⟩

/-- **Refutation of Unclocked `UltimateKarpLiptonOM.InPolyONP_prONP`:**
Directly applies `ultimateKL_unclocked_promise_oracle_rel_collapse` to establish that
`UltimateKarpLiptonOM.InPolyONP_prONP L` holds unconditionally for **every** `L : Word → Bool`. -/
theorem ultimateKL_inPolyONP_prONP_universal_collapse (L : Word → Bool) :
    PNP.UltimateKarpLiptonOM.InPolyONP_prONP L :=
  ultimateKL_unclocked_promise_oracle_rel_collapse L

/-- **Clocked Uniform `BinaryMachine` `OM` Lattice & Ultimate Karp–Lipton Synthesis Anchor
(`clocked_uniform_bm_om_synthesis`):**
Re-exports `UniformOMCollapse.uniform_bm_om_synthesis` covering the clocked `BinaryMachine`
inclusion lattice, unconditional `InPPoly` ceiling, and ultimate Karp–Lipton collapse
(`InPPoly satWord → PH ⊆ OM`). -/
theorem clocked_uniform_bm_om_synthesis :
    (∀ L : Word → Bool,
      (PNP.SATCertificate.InP L → PNP.UniformOMCollapse.InBM_ONP L) ∧
      (PNP.UniformOMCollapse.InBM_ONP L → PNP.UniformOMCollapse.InBM_OM L) ∧
      (PNP.UniformOMCollapse.InBM_OM L →
        PNP.UniformOMCollapse.InBM_OMIN L ∧
        PNP.UniformOMCollapse.InBM_O2P_Uniform L ∧
        PNP.ConstructiveKarpLipton.InPPoly L) ∧
      (PNP.UniformOMCollapse.InBM_OM L → PNP.UniformOMCollapse.InBM_OM (fun x => !L x)) ∧
      (PNP.UniformOMCollapse.InBM_OM_OGTD L →
        PNP.UniformOMCollapse.InBM_OM L ∧ PNP.UniformOMCollapse.InBM_OMA L) ∧
      (PNP.UniformOMCollapse.InBM_O2P_Uniform L ↔
        PNP.UniformOMCollapse.InBM_ONP_prONP L)) ∧
    (∀ L : Word → Bool, PNP.UniformOMCollapse.InBM_OMA L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      (∀ L : Word → Bool, PNP.SATCertificate.InNP L → PNP.UniformOMCollapse.InBM_ONP L) ∧
      (∀ L : Word → Bool, PNP.KannanTheorem.InBM_Sigma2P L → PNP.UniformOMCollapse.InBM_OM L) ∧
      (∀ L : Word → Bool, PNP.KannanTheorem.InBM_Pi2P L → PNP.UniformOMCollapse.InBM_OM L) ∧
      (∀ L : Word → Bool, PNP.UniformOMCollapse.InBM_PH L → PNP.UniformOMCollapse.InBM_OM L)) :=
  PNP.UniformOMCollapse.uniform_bm_om_synthesis

/-- **Constructive Zero-`LEM` Clocked `BinaryMachine` `OM` Finite-Window Dichotomy Anchor
(`clocked_uniform_bm_om_window_dichotomy`):**
Re-exports `UniformOMCollapse.constructive_uniform_bm_om_window_dichotomy` (`Kannan 1982`,
explicit circuit-list witness vs finite-window counterexample). -/
theorem clocked_uniform_bm_om_window_dichotomy (c k N₀ : ℕ) :
    let n₀ := PNP.SymmetricAlternationKannan.windowTargetLen c k N₀
    let S₀ := c * (n₀ + 1) ^ k
    let M₀ := PNP.KannanTheorem.synthMaxLen (PNP.KannanTheorem.prefixVarCount S₀) S₀
    (∃ l : ℕ, N₀ ≤ l ∧ l < M₀ ∧
      ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize PNP.SATCertificate.satWord l
        (c * (l + 1) ^ k)) ∨
    ((∃ clist₀ : Word, ∀ x : Word, x.length < M₀ →
        (PNP.SATCertificate.satWord x = true →
          BinaryMachine.evaluate PNP.UniformOMCollapse.satSelfReduceProg
            (PNP.UniformOMCollapse.pairPacket x clist₀)
            (PNP.UniformOMCollapse.bmClock (60000000000000 * 5 ^ 5 + 3) 5
              (PNP.UniformOMCollapse.pairPacket x clist₀)) = some true) ∧
        (PNP.SATCertificate.satWord x = false → ∀ cl' : Word,
          BinaryMachine.evaluate PNP.UniformOMCollapse.satSelfReduceProg
            (PNP.UniformOMCollapse.pairPacket x cl')
            (PNP.UniformOMCollapse.bmClock (60000000000000 * 5 ^ 5 + 3) 5
              (PNP.UniformOMCollapse.pairPacket x cl')) = some false)) ∧
      PNP.UniformOMCollapse.InBM_OM (PNP.SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
      N₀ ≤ n₀ ∧
      ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.SymmetricAlternationKannan.fixedTableDuelLang S₀) n₀ S₀) :=
  PNP.UniformOMCollapse.constructive_uniform_bm_om_window_dichotomy c k N₀

/-- **Concrete Anti-Collapse Witness Outside `InBM_ONP_prONP`
(`diagonalHardLang_not_inBM_ONP_prONP`):**
Unlike unclocked `InPolyONP_prONP`, the clocked uniform class `InBM_ONP_prONP` excludes
`ConstructiveKarpLipton.diagonalHardLang` via `inBM_O2P_Uniform_iff_inBM_ONP_prONP`,
`uniform_bm_om_ppoly_ceiling_blocks_superpoly`, and `diagonalHardLang_not_inPPoly`. -/
theorem diagonalHardLang_not_inBM_ONP_prONP :
    ¬ PNP.UniformOMCollapse.InBM_ONP_prONP PNP.ConstructiveKarpLipton.diagonalHardLang := by
  intro hONP
  have hO2P : PNP.UniformOMCollapse.InBM_O2P_Uniform PNP.ConstructiveKarpLipton.diagonalHardLang :=
    (PNP.UniformOMCollapse.inBM_O2P_Uniform_iff_inBM_ONP_prONP
      PNP.ConstructiveKarpLipton.diagonalHardLang).mpr hONP
  have hceil := PNP.UniformOMCollapse.uniform_bm_om_ppoly_ceiling_blocks_superpoly
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly
  exact hceil.2.2.2.2.2 hO2P

/-- **Clocked Uniform `InBM_ONP_prONP` Anti-Collapse:**
Not every `L : Word → Bool` belongs to `InBM_ONP_prONP` (witnessed explicitly by
`ConstructiveKarpLipton.diagonalHardLang`). -/
theorem clocked_bm_onp_pronp_anti_collapse :
    ¬ ∀ L : Word → Bool, PNP.UniformOMCollapse.InBM_ONP_prONP L :=
  fun hall => diagonalHardLang_not_inBM_ONP_prONP (hall PNP.ConstructiveKarpLipton.diagonalHardLang)

/-- **Full Clocked Uniform `BinaryMachine` `OM` Lattice Anti-Collapse:**
Explicit separation showing `ConstructiveKarpLipton.diagonalHardLang` lies outside all seven
uniform clocked `BinaryMachine` input-oblivious classes (`InBM_ONP`, `InBM_OMA`, `InBM_OM`,
`InBM_OM_OGTD`, `InBM_OMIN`, `InBM_O2P_Uniform`, and `InBM_ONP_prONP`). -/
theorem clocked_bm_om_lattice_anti_collapse :
    ∃ L : Word → Bool,
      ¬ PNP.UniformOMCollapse.InBM_ONP L ∧
      ¬ PNP.UniformOMCollapse.InBM_OMA L ∧
      ¬ PNP.UniformOMCollapse.InBM_OM L ∧
      ¬ PNP.UniformOMCollapse.InBM_OM_OGTD L ∧
      ¬ PNP.UniformOMCollapse.InBM_OMIN L ∧
      ¬ PNP.UniformOMCollapse.InBM_O2P_Uniform L ∧
      ¬ PNP.UniformOMCollapse.InBM_ONP_prONP L := by
  have hceil := PNP.UniformOMCollapse.uniform_bm_om_ppoly_ceiling_blocks_superpoly
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly
  exact ⟨PNP.ConstructiveKarpLipton.diagonalHardLang,
    hceil.1, hceil.2.1, hceil.2.2.1, hceil.2.2.2.1, hceil.2.2.2.2.1, hceil.2.2.2.2.2,
    diagonalHardLang_not_inBM_ONP_prONP⟩

end PNP.ClockedWilliamsPolyMethodAndONPRepairCore
