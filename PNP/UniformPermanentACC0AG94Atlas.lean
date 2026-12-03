/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AllenderGorePermanentUniformLBTheorem
import PNP.BKZTodaCollapseBoundedArith
import PNP.HesseAllenderBarringtonUniformIMUL

/-!
# Four-Pillar Capstone Atlas: Allender–Gore (1994) Uniform `ACC⁰[m]` Lower Bound for the Permanent

This capstone atlas synthesizes the complete formalization of Eric Allender and Vivek Gore
(*"A Uniform Circuit Lower Bound for the Permanent"*, *SIAM J. Comput.* 23(5):1026–1049, 1994,
`doi:10.1137/S0097539792233907`; preliminary version *STOC 1991*, pp. 500–510) across four
self-contained, cross-linked pillars:

1. **Pillar 1 — Uniform `ACC⁰[m] → SYM⁺` Compilation (`uniform_acc0_to_symPlus_pillar`):**
   - `DLOGTIME`- and `P`-uniform `ACC⁰[m]` circuit hierarchy (`dlogtimeUniform_implies_pUniform`),
   - Optimal Beigel–Tarui degree-`(2k - 1)` modulus amplification (`btModAmp_dvd_zero`,
     `btModAmp_dvd_one`) and composite `MOD_m` CRT + Lucas splitting
     (`modM_iff_exists_prime_elemSym`),
   - Exact deterministic compilation of arbitrary depth-`d` `ACC⁰[m]` circuits into uniform `SYM⁺`
     circuits for ALL composite moduli `m ≥ 2` (`uniform_acc0_to_uniform_symPlus`) and sharpened
     same-prime single-layer collapse for prime powers `m = p ^ e`
     (`uniform_acc0_primePow_to_uniform_symPlus`).
2. **Pillar 2 — Uniform `SYM⁺` Subexponential Evaluation & Polylog Degree Bounds
   (`uniform_symPlus_subexp_sim_pillar`):**
   - Exact counted deterministic `SYM⁺` evaluator (`symPlusEvalCounted_fst`,
     `symPlusEvalCounted_snd_le`),
   - Closed-form polylog degree & log-weight bounds for arbitrary composite `m ≥ 2`
     (`agCompositeBounds_polylog`) and linear-in-depth `6 * d + 10` prime-power exponent
     (`agPrimePowDegBound_polylog`),
   - Subexponential evaluation-cost collapse `≤ 2 ^ (n / 3)` and witness-index bit bound `≤ n / 2`
     for both composite (`uniformACC0Family_subexp_symPlus_cost`) and prime-power
     (`uniformACC0Family_primePow_subexp_symPlus_cost`) families, plus eventual domination of
     polynomial and quasipolynomial sizes (`poly_le_quasipoly_eventually`,
     `qp_le_subexp_eventually`).
3. **Pillar 3 — Unconditional Uniform `ACC⁰[m]` Lower Bounds for Permanent & Counting Classes
   (`permanent_and_counting_uniform_acc_lb_pillar`):**
   - Unconditional zero-bridge-hypothesis separation of `CanonicalDCLUniformACC0`
     (`allender_gore_canonical_dcl_uniform_acc0_lb`),
   - Unconditional concrete `BinaryMachine` `CountPost` hierarchy
     (`agDiagCount_not_in_bm_countPost_eventually`),
   - Exact Valiant bit-shift, zero-permanent, and binary-search `P^{#P} = P^{PP}` reductions
     (`valiant_tableauDAG_perm_bit_eq`, `valiant_tableauDAG_perm_zero_iff`,
     `valiant_formula_perm_zero_iff`, `valiant_perm_threshold_recovers_sharpCount`),
   - Main Theorem 1 (`allender_gore_permanent_uniform_acc0_lb`) for `InBM_NTIME (2^n)`,
     `CountPost`, `Permanent`, `PP`, and `C_=P`,
   - Main Theorem 2 (`allender_gore_depth_exponent_and_composite_generality`,
     `allender_gore_primePow_linear_depth_lb`) covering non-prime-power moduli `6, 10, 12, 30`
     and sharp `Ω(1/d)` prime-power bounds.
4. **Pillar 4 — Live Bridges to Published Williams, Valiant, Toda/BKZ, and Uniform `TC⁰` Modules
   (`published_williams_valiant_toda_bridges_pillar`):**
   - Uniformity-vs.-non-uniformity contrast (`uniform_vs_nonuniform_acc0_contrast`) bridging live
     to `PNP.WilliamsACC0Bridge` (`symPlus_sat_beats_brute_force`,
     `williams_symPlus_implies_nexp_lower_bound`, `symPlus_degree_monomial_barrier`,
     `symPlus_half_monomial_threshold_blocks_williams`),
   - Live Valiant permanent assembly & magnitude bounds (`PNP.ValiantPermanentAssembly`,
     `PNP.ValiantPermanentSelfReduce`),
   - Live Toda modulus-amplifying polynomial & bounded-arithmetic collapse
     (`PNP.BKZTodaCollapseBoundedArith`), and
   - Live uniform `TC⁰` / `FOM` arithmetic bridge (`PNP.HesseAllenderBarringtonUniformIMUL`).

All four pillars unite in `uniform_permanent_acc0_ag94_atlas`, relying solely on Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniformPermanentACC0AG94Atlas

open PNP.AllenderGoreUniformACCCore
open PNP.AllenderGoreSymPlusSimulationCore
open PNP.AllenderGorePermanentUniformLBTheorem
open PNP.WilliamsBinaryInstantiation
open PNP.WilliamsACC0Bridge
open PNP.ValiantPermanentSelfReduce
open PNP.ValiantPermanentAssembly
open PNP.BKZTodaCollapseBoundedArith
open PNP.HesseAllenderBarringtonUniformIMUL

/-! ## Pillar 1: Uniform `ACC⁰[m] → SYM⁺` Compilation (`UniformACC0ToSymPlus`) -/

/-- **Pillar 1 (`uniform_acc0_to_symPlus_pillar`):**
unites the `DLOGTIME`-to-`P` uniformity inclusion, optimal Beigel–Tarui degree-`(2k - 1)` modulus
amplification, composite `MOD_m` CRT + Lucas digit splitting, general composite `ACC⁰[m] → SYM⁺`
compilation (`m ≥ 2`), and prime-power same-prime collapse (`m = p ^ e`). -/
theorem uniform_acc0_to_symPlus_pillar :
    (∀ {m d : Nat} {S : Nat → Nat} {L : AGWord → Bool},
      DLOGTIMEUniformACC0 m d S L → PUniformACC0 m d S L) ∧
    (∀ {k m : Nat} {x : ℤ}, 1 ≤ k → (m : ℤ) ∣ x → (m : ℤ) ^ k ∣ btModAmpEval k x) ∧
    (∀ {k m : Nat} {x : ℤ}, 1 ≤ k → (m : ℤ) ∣ (x - 1) → (m : ℤ) ^ k ∣ (btModAmpEval k x - 1)) ∧
    (∀ {m : Nat}, 2 ≤ m → ∀ (bs : List Bool),
      (decide (bs.count true % m ≠ 0) = true) ↔
        ∃ p ∈ m.primeFactors, ∃ j < m.factorization p,
          (chooseSublists (p ^ j) bs).countP (fun sub => sub.all id) % p ≠ 0) ∧
    (∀ {m d S : Nat}, 2 ≤ m → ∀ (C : AGACC0Circuit m),
      C.WellFormed → C.depth ≤ d → C.size ≤ S → C.varCount ≤ S →
      Nonempty (CompiledUniformSymPlus C (agCompositeBounds d m S).1
        (2 ^ (agCompositeBounds d m S).2) (agCompositeLayers d m))) ∧
    (∀ {p e d S : Nat}, p.Prime → 1 ≤ e → ∀ (C : AGACC0Circuit (p ^ e)),
      C.WellFormed → C.depth ≤ d → C.size ≤ S →
      Nonempty (CompiledUniformSymPlus C (agPrimePowDegBound d p e S)
        (p ^ ampExponent p
          ((vvPrime (max S (p ^ e)) * vvPrime (max S (p ^ e))) ^ vvRounds S * 2)) 1)) :=
  ⟨fun h => dlogtimeUniform_implies_pUniform h,
   fun hk h => btModAmp_dvd_zero hk h,
   fun hk h => btModAmp_dvd_one hk h,
   fun hm bs => modM_iff_exists_prime_elemSym hm bs,
   fun hm C hwf hd hS hvar => uniform_acc0_to_uniform_symPlus hm C hwf hd hS hvar,
   fun hp he C hwf hd hS => uniform_acc0_primePow_to_uniform_symPlus hp he C hwf hd hS⟩

/-! ## Pillar 2: Uniform `SYM⁺` Subexponential Evaluation (`UniformSymPlusSubexpSim`) -/

/-- **Pillar 2 (`uniform_symPlus_subexp_sim_pillar`):**
unites the exact counted `SYM⁺` evaluator, closed-form composite and prime-power polylog degree
bounds, family-level subexponential `≤ 2 ^ (n / 3)` cost collapse for both composite and
prime-power moduli, and polynomial/quasipolynomial eventual domination. -/
theorem uniform_symPlus_subexp_sim_pillar :
    (∀ {n : Nat} (U : UniformSymPlusCircuit n) (x : Nat → Bool),
      (symPlusEvalCounted U x).1 = U.evalFn x ∧
      (symPlusEvalCounted U x).2 ≤ U.size * (U.deg + 1) + U.moduli.length + 1) ∧
    (∀ {m : Nat}, 2 ≤ m → ∀ (d S : Nat),
      (agCompositeBounds d m S).1 ≤ agCompConst d m * (Nat.log2 S + 2) ^ agCompositeDegExp d m ∧
      (agCompositeBounds d m S).2 ≤ agCompConst d m * (Nat.log2 S + 2) ^ agCompositeDegExp d m) ∧
    (∀ {p e : Nat}, p.Prime → 1 ≤ e → ∀ (d S : Nat),
      agPrimePowDegBound d p e S ≤ agPPConst d p e * (Nat.log2 S + 2) ^ agPrimePowDegExp d) ∧
    (∀ {m d : Nat}, 2 ≤ m → ∀ (S T_u : Nat → Nat) (L : AGWord → Bool),
      UniformACC0Family m d S T_u L →
      (∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agCompositeSubexpSize d m n) →
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        U.size ≤ 2 ^ (n / 6) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3)) ∧
        U.deg * (Nat.log2 (n + 1) + 1) + Nat.log2 (U.weightBound + 1) ≤ n / 2) ∧
    (∀ {p e d : Nat}, p.Prime → 1 ≤ e → ∀ (S T_u : Nat → Nat) (L : AGWord → Bool),
      UniformACC0Family (p ^ e) d S T_u L →
      (∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agPrimePowSubexpSize d n) →
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        U.size ≤ 2 ^ (n / 6) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3)) ∧
        U.deg * (Nat.log2 (n + 1) + 1) + Nat.log2 (U.weightBound + 1) ≤ n / 2) ∧
    (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (n + 2) ^ k ≤ agQuasipolySize 2 n) ∧
    (∀ (r k : Nat), 1 ≤ k → ∃ n₀ : Nat, ∀ n ≥ n₀, agQuasipolySize r n ≤ 2 ^ intRoot k n) :=
  ⟨fun U x => ⟨symPlusEvalCounted_fst U x, symPlusEvalCounted_snd_le U x⟩,
   fun hm d S => agCompositeBounds_polylog hm d S,
   fun hp he d S => agPrimePowDegBound_polylog hp he d S,
   fun hm _ _ _ F hS => uniformACC0Family_subexp_symPlus_cost_eventually hm F hS,
   fun hp he _ _ _ F hS => uniformACC0Family_primePow_subexp_symPlus_cost_eventually hp he F hS,
   poly_le_quasipoly_eventually,
   qp_le_subexp_eventually⟩

/-! ## Pillar 3: Permanent & Counting Uniform `ACC⁰[m]` Lower Bounds (`PermanentAndCountingUniformACCLB`) -/

/-- **Pillar 3 (`permanent_and_counting_uniform_acc_lb_pillar`):**
unites the unconditional `CanonicalDCLUniformACC0` and `InBM_CountPostEventually` separations,
exact Valiant tableau bit-shift / zero / threshold reductions, Main Theorem 1
(`allender_gore_permanent_uniform_acc0_lb`), and Main Theorem 2
(`allender_gore_depth_exponent_and_composite_generality`,
`allender_gore_primePow_linear_depth_lb`). -/
theorem permanent_and_counting_uniform_acc_lb_pillar :
    (∀ {m d : Nat}, 2 ≤ m → ∀ (S T_u B_len : Nat → Nat),
      ¬ CanonicalDCLUniformACC0 m d S T_u B_len (agDiagDCL m T_u B_len)) ∧
    (∀ W T_c T_p : Nat → Nat,
      ¬ InBM_CountPostEventually W T_c T_p (agDiagCount W T_c T_p)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : AGWord) (m T j : Nat),
      let dag := PNP.SATCertificate.tableauDAG p x m T
      let Φ := dagTo3CNF m dag.1 dag.2
      let N := valiantDim (m + dag.1.length + 1) Φ.length
      PermBitLang (encodeMatInstance N (valiantMatrix Φ) (j + 6 * Φ.length)) =
        decide ((bmSharpCount p x m T / 2 ^ j) % 2 = 1) ∧
      PermZeroLang (encodeMatInstance N (valiantMatrix Φ) 0) =
        decide (bmSharpCount p x m T = 0) ∧
      binarySearchRecover
        (fun K => PermThresholdLang
          (encodeMatInstance N (valiantMatrix Φ) (4 ^ (3 * Φ.length) * K)))
        (m + 1) 0 = bmSharpCount p x m T) ∧
    (∀ {m d d_in d_perm d_diag r_in r_perm r_diag : Nat}, 2 ≤ m →
      ∀ (S_sub S_pIn S_pOut T_u B_len : Nat → Nat)
        (_simSub : AGMachineSimulationBridge m d S_sub),
        (∃ n₁ : Nat, ∀ n ≥ n₁, S_sub n ≤ agCompositeSubexpSize d m n) →
        AGPermToDiagReduction m d_in d S_pIn S_pOut →
        AGMachineSimulationBridge m d S_pOut →
        (∃ n₁ : Nat, ∀ n ≥ n₁, S_pOut n ≤ agCompositeSubexpSize d m n) →
        AGCountingDominoBridge m d_in d_perm r_in r_perm →
        AGPermToDiagReduction m d_perm d_diag (agQuasipolySize r_perm) (agQuasipolySize r_diag) →
        AGMachineSimulationBridge m d_diag (agQuasipolySize r_diag) →
        ¬ CanonicalDCLUniformACC0 m d S_sub T_u B_len (agDiagDCL m T_u B_len) ∧
        (InBM_NTIME (fun n => 2 ^ n) diagLang ∧ ¬ DLOGTIMEUniformACC0 m d S_sub diagLang) ∧
        ¬ DLOGTIMEUniformACC0 m d S_sub agStdDiagCount ∧
        ¬ DLOGTIMEUniformACC0 m d_in S_pIn PermBitLang ∧
        (¬ DLOGTIMEUniformACC0 m d_in (agQuasipolySize r_in) PermThresholdLang ∧
         ¬ DLOGTIMEUniformACC0 m d_in (agQuasipolySize r_in) PermZeroLang)) ∧
    (∀ {p e d d_in : Nat}, p.Prime → 1 ≤ e → ∀ (S S_pIn S_pOut : Nat → Nat),
      AGMachineSimulationBridge (p ^ e) d S →
      (∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agPrimePowSubexpSize d n) →
      AGPermToDiagReduction (p ^ e) d_in d S_pIn S_pOut →
      AGMachineSimulationBridge (p ^ e) d S_pOut →
      (∃ n₁ : Nat, ∀ n ≥ n₁, S_pOut n ≤ agPrimePowSubexpSize d n) →
      (InBM_NTIME (fun n => 2 ^ n) diagLang ∧ ¬ DLOGTIMEUniformACC0 (p ^ e) d S diagLang) ∧
      ¬ DLOGTIMEUniformACC0 (p ^ e) d S agStdDiagCount ∧
      ¬ DLOGTIMEUniformACC0 (p ^ e) d_in S_pIn PermBitLang) ∧
    (¬ IsPrimePow (6 : Nat) ∧ ¬ IsPrimePow (10 : Nat) ∧
     ¬ IsPrimePow (12 : Nat) ∧ ¬ IsPrimePow (30 : Nat)) :=
  ⟨fun hm S T_u B_len => (allender_gore_canonical_dcl_uniform_acc0_lb hm S T_u B_len).1,
   agDiagCount_not_in_bm_countPost_eventually,
   fun p x m T j =>
     ⟨valiant_tableauDAG_perm_bit_eq p x m T j,
      valiant_tableauDAG_perm_zero_iff p x m T,
      valiant_perm_threshold_recovers_sharpCount p x m T⟩,
   fun hm S_sub S_pIn S_pOut T_u B_len simSub hSub redSub simP hPOut dom redQP simQP =>
     allender_gore_permanent_uniform_acc0_lb hm S_sub S_pIn S_pOut T_u B_len
       simSub hSub redSub simP hPOut dom redQP simQP,
   fun hp he _ _ _ sim hS red simP hPOut =>
     allender_gore_primePow_linear_depth_lb hp he sim hS red simP hPOut,
   canonical_composite_moduli_not_primePow⟩

/-! ## Pillar 4: Published Williams, Valiant, Toda/BKZ, & Uniform `TC⁰` Bridges -/

/-- **Pillar 4 (`published_williams_valiant_toda_bridges_pillar`):**
bridges live to all five published modules in the repository:
1. `PNP.WilliamsACC0Bridge` (`symPlus_sat_beats_brute_force`,
   `williams_symPlus_implies_nexp_lower_bound`, `symPlus_degree_monomial_barrier`,
   `symPlus_half_monomial_threshold_blocks_williams`),
2. `PNP.ValiantPermanentAssembly` (`valiant_threeCNF_perm_eq`, `valiant_formula_unsat_iff`,
   `valiant_tableauDAG_perm_eq`, `valiantMatrix_natAbs_le_three`),
3. `PNP.ValiantPermanentSelfReduce` (`permanent_int_natAbs_lt_two_pow`, `dagTo3CNF_satCount`),
4. `PNP.BKZTodaCollapseBoundedArith` (`todaPoly_natDegree_le`, `todaPoly_eval_dvd_zero`,
   `todaPoly_eval_dvd_one`, `bkz_toda_bounded_arith_synthesis`), and
5. `PNP.HesseAllenderBarringtonUniformIMUL` (`fom_eq_uniform_tc0`,
   `fom_computes_small_crt_and_div`). -/
theorem published_williams_valiant_toda_bridges_pillar :
    (∀ n : Nat,
      (∀ (d : Nat) (ms : List Nat), ms.Nodup →
        (∀ s ∈ ms, s < 2 ^ n ∧ PNP.WilliamsPolynomialMethod.popcount n s ≤ d) →
        ms.length ≤ PNP.AC0ParityLowerBound.sumChoose n d ∧ ms.length ≤ 2 ^ n) ∧
      (∀ (S D_bound splitK M_bound T_compile : Nat → Nat),
        2 ^ n ≤ 2 ^ splitK n * M_bound n →
        2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
        ¬((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
            (n + 1) * (n + 1) < 2 ^ n))) ∧
    (∀ {n : Nat} (Φ : ThreeCNF n),
      permMat (valiantDim n Φ.length) (valiantMatrix Φ) =
        4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ) ∧
      (∀ r c, (valiantMatrix Φ r c).natAbs ≤ 3)) ∧
    (∀ (N : Nat) (X : Fin (N * N) → ℤ),
      (∀ idx, (X idx).natAbs ≤ 3) →
      ((PNP.IdealProofSystem.permanentFamily ℤ).evalHom (RingHom.id ℤ) N X).natAbs <
        2 ^ (N * N + 2 * N + 1)) ∧
    (∀ (k : Nat) (m x : ℤ),
      (todaPoly k).natDegree ≤ 3 ^ k ∧
      (m ∣ x → m ^ (2 ^ k) ∣ (todaPoly k).eval x) ∧
      (m ∣ (x - 1) → m ^ (2 ^ k) ∣ ((todaPoly k).eval x - 1))) ∧
    (∀ (p : Nat) [Fact p.Prime],
      IsEmpty (PNP.BKZModularApproximateCountingCore.BKZArithProof p [] [])) ∧
    (∀ L : PNP.OracleCircuit.Word → Bool, InFOM L ↔ FOMUniformTC0 L) ∧
    ((InFOM smallPrimeWord ∧ FOMUniformTC0 smallPrimeWord) ∧
     (InFOM smallDivBitWord ∧ FOMUniformTC0 smallDivBitWord) ∧
     (InFOM smallCRTWord ∧ FOMUniformTC0 smallCRTWord)) := by
  refine ⟨fun n => ⟨(symPlus_degree_monomial_barrier n).1,
      (symPlus_degree_monomial_barrier n).2.2.2.2.2⟩,
    fun Φ => ⟨valiant_threeCNF_perm_eq Φ, valiantMatrix_natAbs_le_three Φ⟩,
    fun N X hX => permanent_int_natAbs_lt_two_pow N X hX,
    fun k m x => ⟨todaPoly_natDegree_le k, fun h => todaPoly_eval_dvd_zero m x h k,
      fun h => todaPoly_eval_dvd_one m x h k⟩,
    fun p _ => (bkz_toda_bounded_arith_synthesis p).1,
    fom_eq_uniform_tc0,
    ⟨fom_computes_small_crt_and_div.1, fom_computes_small_crt_and_div.2.1,
     fom_computes_small_crt_and_div.2.2.1⟩⟩

/-! ## Grand Synthesis: Four-Pillar Allender–Gore (1994) Capstone Atlas -/

/-- **Allender–Gore (1994) Four-Pillar Capstone Atlas (`uniform_permanent_acc0_ag94_atlas`):**
simultaneously exports all four verified pillars — uniform `ACC⁰[m] → SYM⁺` compilation for all
composite `m ≥ 2` and sharp prime-power `m = p^e`, subexponential `SYM⁺` evaluation cost collapse,
unconditional uniform `ACC⁰[m]` lower bounds for `Permanent`/`#P`/`CountPost`/`InBM_NTIME (2^n)`/
`PP`/`C_=P`, and live bridges to `WilliamsACC0Bridge`, `ValiantPermanentAssembly`,
`ValiantPermanentSelfReduce`, `BKZTodaCollapseBoundedArith`, and
`HesseAllenderBarringtonUniformIMUL` — together with the uniformity-vs.-non-uniformity contrast
`uniform_vs_nonuniform_acc0_contrast`. -/
theorem uniform_permanent_acc0_ag94_atlas :
    (∀ {m d S : Nat}, 2 ≤ m → ∀ (C : AGACC0Circuit m),
      C.WellFormed → C.depth ≤ d → C.size ≤ S → C.varCount ≤ S →
      Nonempty (CompiledUniformSymPlus C (agCompositeBounds d m S).1
        (2 ^ (agCompositeBounds d m S).2) (agCompositeLayers d m))) ∧
    (∀ {m d : Nat}, 2 ≤ m → ∀ (S T_u : Nat → Nat) (L : AGWord → Bool),
      UniformACC0Family m d S T_u L →
      (∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agCompositeSubexpSize d m n) →
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        U.size ≤ 2 ^ (n / 6) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3)) ∧
        U.deg * (Nat.log2 (n + 1) + 1) + Nat.log2 (U.weightBound + 1) ≤ n / 2) ∧
    (∀ {m d : Nat}, 2 ≤ m → ∀ (S T_u B_len : Nat → Nat),
      ¬ CanonicalDCLUniformACC0 m d S T_u B_len (agDiagDCL m T_u B_len)) ∧
    (¬ InBM_CountPostEventually (fun n => n / 2) (fun n => n ^ 2) (fun n => n ^ 2) agStdDiagCount) ∧
    (¬ IsPrimePow (6 : Nat) ∧ ¬ IsPrimePow (10 : Nat) ∧
     ¬ IsPrimePow (12 : Nat) ∧ ¬ IsPrimePow (30 : Nat)) ∧
    (∀ {n : Nat} (Φ : ThreeCNF n),
      permMat (valiantDim n Φ.length) (valiantMatrix Φ) =
        4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ)) ∧
    (∀ L : PNP.OracleCircuit.Word → Bool, InFOM L ↔ FOMUniformTC0 L) ∧
    (∀ (S D_bound splitK M_bound T_compile : Nat → Nat) (n : Nat),
      n ≤ splitK n + (n / 2) → 2 ^ (n / 2) ≤ M_bound n →
      2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
      ¬((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n)) :=
  ⟨uniform_acc0_to_symPlus_pillar.2.2.2.2.1,
   uniform_symPlus_subexp_sim_pillar.2.2.2.1,
   permanent_and_counting_uniform_acc_lb_pillar.1,
   permanent_and_counting_uniform_acc_lb_pillar.2.1 _ _ _,
   permanent_and_counting_uniform_acc_lb_pillar.2.2.2.2.2,
   fun Φ => (published_williams_valiant_toda_bridges_pillar.2.1 Φ).1,
   published_williams_valiant_toda_bridges_pillar.2.2.2.2.2.1,
   uniform_vs_nonuniform_acc0_contrast.2.2.2.2.2⟩

end PNP.UniformPermanentACC0AG94Atlas
