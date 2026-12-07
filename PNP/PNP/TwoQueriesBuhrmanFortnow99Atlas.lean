/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BF99TwoQPHCollapseTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Two Queries — Bounded-Query Oracle Collapses (Buhrman–Fortnow 1999)

This capstone atlas unifies our four-module formalization of Harry Buhrman and Lance Fortnow,
*"Two Queries"*, *Journal of Computer and System Sciences* **59**(2):182–194 (October 1999),
`doi:10.1006/jcss.1999.1647` (alongside Kadin 1988, Yap 1983, and Hemaspaandra–Hemaspaandra–Hempel
1997), and builds five structural bridges to live companion modules in `PNP`:

- `PNP.BF99TwoQBoundedQueryOracleCore`: concrete physical `BinaryMachine` polynomial-time
  computability (`InP ↔ BMPolyTimeFn`), recursive finite-alternation Polynomial Hierarchy
  (`InSigmaP`, `InPiP`, `InPH`, `ph_upward_collapse`), concrete `satWord ∈ InNP` / `unsatWord ∈ InCoNP`
  / `sat2Word ∈ InDP` / `coSat2Word ∈ InCoDP` / `sat3Word ∈ InBH 3 ∩ P^{NP[2]}`, explicit adaptive
  and parallel bounded-query oracle machines (`InPQuery`, `InPParallelQuery`), and exact structural
  equivalences (`P^{A[1]} = P^{A_{||}[1]}`, `P^{NP[1]} ⊆ DP ∩ co-DP ⊆ DP ∪ co-DP ⊆ P^{NP_{||}[2]} ⊆ P^{NP[2]}`,
  `DP = co-DP ↔ P^{NP_{||}[2]} = DP`, `P^{NP[1]} = P^{NP_{||}[2]} ↔ P^{NP[1]} = DP`).
- `PNP.BF99TwoQEasyHardStringAdviceCore`: concrete advice classes (`InSigmaPAdvice`, `InPiPAdvice`,
  `InNPAdvice`, `InCoNPAdvice`), Boolean Hierarchy upward collapse (`dp_eq_codp_implies_bh_collapse`),
  Kadin–Buhrman–Fortnow Easy/Hard String Dichotomy (`easy_witness_certifies_mem`,
  `hard_string_decides_mem_in_sigma`, `no_hard_string_means_all_easy`, and concrete `sat2Word` /
  `unsatWord` specializations), Kadin's `DP = co-DP → co-NP ⊆ NP/poly`, Yap's `co-NP ⊆ NP/poly → PH = Σ_3^P`,
  and Buhrman–Fortnow's level-`k` (`k ≥ 2`) No-Search Easy/Hard + concrete `CorePolyTimeFn`
  bit-by-bit prefix self-reduction (`core_selfReducePrefix`, `selfReducePrefix_spec`,
  `levelk_parallel2_collapse_pi_to_sigma`).
- `PNP.BF99TwoQPHCollapseTheorem`: flagship level-1 (`P^{NP[1]} = P^{NP[2]} → PH = Σ_3^P`) and
  level-`k` (`k ≥ 2`, including crown-jewel `k = 2`: `P^{Σ_2^P[1]} = P^{Σ_2^P[2]} → Σ_2^P = Π_2^P ∧ PH = Σ_2^P`)
  collapse theorems, unconditional black-box `1`-vs-`2` (`AND_NOT`) and `2`-parallel-vs-`3`-adaptive
  (`ptrChase3`) lower bounds, and exhaustive kernel-checked `decide` witnesses.
- `PNP.TwoQueriesBuhrmanFortnow99Atlas` (this module): five structural bridges to
  `PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`, `PNP.CKSAPTimeEqPSPACETheorem`,
  `PNP.SelfReduciblePSPACE`, and `PNP.GrandBarrierSynthesis`.

## Honest Scope Notes

- **Concrete Computational Model:** All polynomial-time query generators, post-processors, prefix
  self-reducers, and base verifiers are grounded in `PNP.HeytingFPBinaryBridge.CorePolyTimeFn`
  (`↔ BMPolyTimeFn`, physical clocked 3-symbol `BinaryMachine.Program` transducers), and `satWord`
  is `PNP.SATCertificate.satWord` proved in `InNP` via `OptimalProofSystems.satNPBlock`.
- **Exact Collapse Levels:** At level `k = 1`, `P^{NP[1]} = P^{NP[2]}` collapses `BH` to `DP` and
  `PH` to `Σ_3^P` via Kadin's `co-NP ⊆ NP/poly` + Yap (1983); whether `P^{NP[1]} = P^{NP[2]}`
  collapses `PH` unconditionally to `Σ_2^P` remains open and is not claimed. At every level `k ≥ 2`
  (in particular Buhrman–Fortnow's `k = 2` theorem), `P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]}` (and hence
  `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}`) collapses `Σ_k^P = Π_k^P` and `PH = Σ_k^P`.
- **Neutrality on Open Separations:** Whether `P^{NP[1]} ⊂ P^{NP[2]}` or `Σ_k^P ≠ Π_k^P` holds
  unrelativized remains open and unassumed; our unconditional separations (`oracle_sep_1_vs_2_queries`,
  `oracle_sep_2_parallel_vs_3_adaptive`) are black-box oracle lower bounds.
-/

set_option autoImplicit false

namespace PNP.BF99.Atlas

open PNP.BF99
open PNP.HeytingRefutationLattice (Word pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge

/-! ## Bridge 1: `PNP.FiniteAutomata` (Zero-Query Regular Languages Inside `P ⊆ P^{NP[1]} ⊆ P^{NP[2]}`) -/

/-- Membership in any explicit finite list of binary words is decidable in `InP` (0 oracle queries). -/
theorem inP_mem_wordList (words : List Word) :
    InP (fun input : Word => decide (input ∈ words)) := by
  induction words with
  | nil => exact inP_const false
  | cons w ws ih =>
      refine inP_of_eq (inP_or (inP_eq_word core_id (core_const w)) ih) fun input => ?_
      by_cases h : input = w <;> simp [h]

/-- The executable DFA decider `PNP.FiniteAutomata.decideWord words` belongs to `InP`, and hence
requires `0` oracle queries inside `P^{NP[0]} ⊆ P^{NP[1]} ⊆ P^{NP[2]}`. -/
theorem decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  refine inP_of_eq (inP_mem_wordList words) fun input => ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]

/-- **Bridge 1 (`bridge_finite_automata_zero_query_hierarchy`):**
Connects `PNP.FiniteAutomata`'s compiled DFAs to the bounded-query oracle hierarchy:
1. Every explicit finite word-list DFA decider `PNP.FiniteAutomata.decideWord words` lies in
   `InP = P^{SAT[0]} ⊆ P^{NP[1]} ⊆ P^{NP[2]}` (zero oracle queries);
2. Every explicit finite word-list language (`list_language_regular`) and finite diagonal language
   (`diagonal_language_regular`) is recognized by an actual compiled DFA;
3. Contrasting with `0`-query regular languages, `sat2Word` lies in `DP ⊆ P^{NP_{||}[2]}` and
   black-box `AND_NOT` unconditionally separates `1` query from `2` queries. -/
theorem bridge_finite_automata_zero_query_hierarchy :
    (∀ words : List Word,
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InPQuery 0 satWord (PNP.FiniteAutomata.decideWord words) ∧
      InPQueryClass 1 InNP (PNP.FiniteAutomata.decideWord words) ∧
      InPQueryClass 2 InNP (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (α : Type) [DecidableEq α] (words : List (List α)),
      Language.IsRegular ({ input : List α | input ∈ words } : Language α)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input : List Bool |
        PNP.FiniteDiagonal.language run p input = true } : Language Bool)) ∧
    (InDP sat2Word ∧ InPParallelQuery 2 satWord sat2Word ∧
      ∀ (x y : Word), x ≠ y →
        ∀ T : BlackBoxAdaptive Word 1, ∃ O : Word → Bool, T.eval O ≠ andNotOracle x y O) := by
  refine ⟨fun words => ?_, fun α _ words => PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.diagonal_language_regular,
    sat2Word_inDP, sat2Word_inParallel2, fun x y hxy => (oracle_sep_1_vs_2_queries hxy).2.1⟩
  have hp := decideWord_inP words
  have h0 : InPQuery 0 satWord (PNP.FiniteAutomata.decideWord words) :=
    (inPQuery_zero_iff_inP satWord _).mpr hp
  have h1 : InPQueryClass 1 InNP (PNP.FiniteAutomata.decideWord words) :=
    ⟨satWord, satWord_inNP, inPQuery_mono (by omega) h0⟩
  have h2 : InPQueryClass 2 InNP (PNP.FiniteAutomata.decideWord words) :=
    ⟨satWord, satWord_inNP, inPQuery_mono (by omega) h0⟩
  exact ⟨hp, h0, h1, h2⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` (Peano Proof-Verification Oracles in `P^{A[1]}` / `P^{A_{||}[2]}`) -/

/-- Decodes a binary word into a natural number in little-endian bit order. -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordToNat bs

/-- Concrete Peano proof-checking oracle on self-delimiting pairs `(d, φ)`: accepts `z` iff
`checkProofPeanoNat (wordToNat (fstWord z)) (wordToNat (sndWord z)) = true`. -/
def peanoProofOracle (z : Word) : Bool :=
  PNP.ComputablePeanoProof.checkProofPeanoNat (wordToNat (fstWord z)) (wordToNat (sndWord z))

/-- Concrete 2-query difference language over `peanoProofOracle`: accepts `pairWord z₁ z₂` iff
`z₁` encodes a valid Peano proof pair and `z₂` does not. -/
def peanoProofDiff (p : Word) : Bool :=
  peanoProofOracle (fstWord p) && !peanoProofOracle (sndWord p)

/-- `peanoProofOracle` is decided by 1 query to itself (`InPQuery 1 peanoProofOracle`). -/
theorem peanoProofOracle_inQuery1 : InPQuery 1 peanoProofOracle peanoProofOracle :=
  ⟨.query (fun x => x) core_id (.leaf (fun _ => false) (inP_const false))
    (.leaf (fun _ => true) (inP_const true)),
    fun x => by simp [AdaptiveOracleMachine.eval]⟩

/-- `peanoProofDiff` is decided by 2 parallel queries to `peanoProofOracle`. -/
theorem peanoProofDiff_inParallel2 : InPParallelQuery 2 peanoProofOracle peanoProofDiff := by
  let qs : Fin 2 → Word → Word := fun i => Fin.cases fstWord (fun _ => sndWord) i
  have hqs : ∀ i : Fin 2, CorePolyTimeFn (qs i) := fun i =>
    Fin.cases core_fst (fun _ => core_snd) i
  refine ⟨⟨qs, hqs, fun v _ => v 0 && !v 1, fun _ => inP_const _⟩, fun p => rfl⟩

/-- **Bridge 2 (`bridge_bounded_peano_proof_oracle_queries`):**
Connects `PNP.ComputablePeanoProof`'s primitive-recursive Peano proof verifier to our bounded-query
oracle classes:
1. `peanoProofOracle` exactly decides `Bootstrapping.Proof Peano` on decoded `(d, φ)` word pairs
   and lies in `P^{peanoProofOracle[1]} = P^{peanoProofOracle_{||}[1]}`;
2. `peanoProofDiff` lies in `P^{peanoProofOracle_{||}[2]} ⊆ P^{peanoProofOracle[2]}`;
3. `PNP.ComputablePeanoProof.checkProofPeanoNat` is primitive recursive (`Primrec₂`), matches
   `Proof Peano` (`checkProofPeanoNat_iff`), and verifies `FiniteObstruction.badCode` at Gödel
   code `13 = ⌜⊥⌝`. -/
theorem bridge_bounded_peano_proof_oracle_queries :
    ((∀ d φ : Word,
        peanoProofOracle (pairWord d φ) = true ↔
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano
            (wordToNat d) (wordToNat φ)) ∧
      InPQuery 1 peanoProofOracle peanoProofOracle ∧
      InPParallelQuery 1 peanoProofOracle peanoProofOracle ∧
      InPParallelQuery 2 peanoProofOracle peanoProofDiff ∧
      InPQuery 2 peanoProofOracle peanoProofDiff) ∧
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ d φ : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
      (∀ m : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
        PNP.FiniteObstruction.badCode m)) := by
  refine ⟨⟨fun d φ => ?_, peanoProofOracle_inQuery1,
      (inPQuery1_iff_parallel1 peanoProofOracle peanoProofOracle).mp peanoProofOracle_inQuery1,
      peanoProofDiff_inParallel2,
      inPParallelQuery_subset_adaptive peanoProofDiff_inParallel2⟩,
    PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff⟩
  simp only [peanoProofOracle, fstWord_pairWord, sndWord_pairWord]
  exact PNP.ComputablePeanoProof.checkProofPeanoNat_iff (wordToNat d) (wordToNat φ)

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` (`P^{Σ_k^P[2]} ⊆ Σ_{k+1}^P` & CKS `APTIME = PSPACE`) -/

/-- **Bridge 3 (`bridge_bounded_query_ph_and_cks_aptime_pspace`):**
Pairs bounded-query upper bounds and Buhrman–Fortnow's level-`k` (`k ≥ 2`) PH collapse with
Chandra–Kozen–Stockmeyer's alternating time/space theorems in `PNP.CKSAPTimeEqPSPACETheorem`:
1. For every `k` and `q`, `P^{Σ_k^P[q]} ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P` (in particular
   `P^{Σ_k^P[2]} ⊆ Σ_{k+1}^P`), and for every `k ≥ 2`, `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}` collapses
   `PH` to `Σ_k^P`;
2. CKS `APTIME = PSPACE` two-way simulations (`aptime_pspace_simulations`) and `APTIME`
   complement closure hold unconditionally;
3. `TQBF` is decided by `qbfATM` (`qbfATM_eval`), and `k`-block quantified predicates `QPred`
   are decided in `DSPACE(k(m + 1)) ⊆ PSPACE` (`sigma_in_dspace`). -/
theorem bridge_bounded_query_ph_and_cks_aptime_pspace :
    ((∀ k : Nat, ∀ L : Word → Bool,
        InPQueryClass 2 (InSigmaP k) L → InSigmaP (k + 1) L ∧ InPiP (k + 1) L) ∧
      (∀ k : Nat, 2 ≤ k →
        (∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InPQueryClass 2 (InSigmaP k) L) →
        ∀ L : Word → Bool, InPH L ↔ InSigmaP k L)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : Nat), ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
              (M.toATM x) M.init (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨⟨fun _ _ h => inPQueryClass_sigma_subset_sigma_pi_succ h,
    fun _ hk h => (bf99_levelk_two_query_collapse hk h).2.2.2⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` (Prefix Self-Reduction & Advice Collapse vs. `TQBF` Self-Reducibility) -/

/-- **Bridge 4 (`bridge_prefix_self_reduction_and_tqbf_self_reducibility`):**
Pairs our concrete polynomial-time prefix self-reducer (`core_selfReducePrefix`,
`selfReducePrefix_spec`) and Kadin/Yap advice collapse with downward self-reducibility of `TQBF`
in `PNP.SelfReduciblePSPACE`:
1. For any `InP` prefix-oracle predicate `isNeg`, `selfReducePrefix isNeg c₂ d₂` lies in
   `CorePolyTimeFn` (`↔ BMPolyTimeFn`) and extracts exact witnesses whenever `isNeg` agrees with
   prefix extendability;
2. `DP = co-DP → co-NP ⊆ NP/poly → PH = Σ_3^P`, while `P^{Σ_2^P[1]} = P^{Σ_2^P[2]} → PH = Σ_2^P`
   (powered directly by `selfReducePrefix`);
3. `TQBF` satisfies exact 3-call Bellman local downward self-reducibility
   (`passesQBFLocalTests_iff_correct`) with strict bit-length shrinkage under single-variable
   restriction (`encodeQBF_restrict_length_lt`), existential single-branch witnessing
   (`sat_one_branch_witness`), and the universal one-sided spoofing barrier
   (`universal_one_sided_spoofing_barrier`). -/
theorem bridge_prefix_self_reduction_and_tqbf_self_reducibility :
    ((∀ {isNeg : Word → Bool}, InP isNeg → ∀ c₂ d₂ : Nat,
        CorePolyTimeFn (selfReducePrefix isNeg c₂ d₂)) ∧
      ((∀ L : Word → Bool, InDP L ↔ InCoDP L) →
        (∀ L : Word → Bool, InCoNP L → InNPAdvice L) ∧
        (∀ L : Word → Bool, InPH L ↔ InSigmaP 3 L)) ∧
      ((∀ L : Word → Bool, InPQueryClass 1 (InSigmaP 2) L ↔ InPQueryClass 2 (InSigmaP 2) L) →
        ∀ L : Word → Bool, InPH L ↔ InSigmaP 2 L)) ∧
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
        (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
          (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length)) ∧
    ((∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
        ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
          f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
      (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
        ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
          ∃ s : PNP.FiniteSearch.Assignment qs.length,
            PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
            PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) =
              true)) := by
  refine ⟨⟨fun h => core_selfReducePrefix h,
      fun hdp => let hadv := (dp_eq_codp_implies_conp_in_np_poly hdp).1
        ⟨hadv, (conp_in_np_poly_implies_ph_sigma3 hadv).2⟩,
      fun h2 => (bf99_level2_two_query_collapse_to_sigma2 h2).2.2⟩,
    ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
      PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt⟩,
    ⟨fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
      fun qs hq Q hQ => ?_⟩⟩
  obtain ⟨s, h1, h2, _⟩ :=
    PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, h1, h2⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Grand Atlas Synthesis) -/

/-- **Bridge 5 — Grand Atlas Synthesis (`two_queries_bf99_grand_barrier_atlas`):**
Unites our four-pillar mechanization of Buhrman–Fortnow (1999) —
(1) concrete bounded-query oracle machines, `SAT`/`SAT_2`/`SAT_3` membership, and exact `DP`
structural equivalences,
(2) level-1 `P^{NP[1]} = P^{NP[2]} → DP = co-DP ∧ BH = DP ∧ co-NP ⊆ NP/poly ∧ PH = Σ_3^P` collapse,
(3) level-`k` (`k ≥ 2`) and crown-jewel `k = 2` `P^{Σ_k^P[1]} = P^{Σ_k^P[2]} → Σ_k^P = Π_k^P ∧ PH = Σ_k^P`
collapses, and
(4) unconditional black-box `1`-vs-`2` (`AND_NOT`) and `2`-parallel-vs-`3`-adaptive (`ptrChase3`)
separations plus kernel-checked `decide` witnesses —
with the unconditional choice-free separations (`unconditional_constructive_separations_choice_free`)
and four-barrier synthesis (`four_barrier_and_escape_route_synthesis`) of
`PNP.GrandBarrierSynthesis` (projecting strictly concrete non-wrapper conjuncts). -/
theorem two_queries_bf99_grand_barrier_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Concrete bounded-query hierarchy, `SAT_2`/`SAT_3`, and exact `DP` equivalences:
    ((∀ A L : Word → Bool, InPQuery 1 A L ↔ InPParallelQuery 1 A L) ∧
      (InNP satWord ∧ InCoNP unsatWord ∧ InDP sat2Word ∧ InCoDP coSat2Word ∧
        InBH 3 sat3Word ∧ InPQueryClass 2 InNP sat3Word) ∧
      (∀ k : Nat,
        ((∀ L : Word → Bool, InDP_over (InSigmaP k) L ↔ InCoDP_over (InSigmaP k) L) ↔
          (∀ L : Word → Bool, InPParallelQueryClass 2 (InSigmaP k) L ↔ InDP_over (InSigmaP k) L)) ∧
        ((∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InPParallelQueryClass 2 (InSigmaP k) L) ↔
          (∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InDP_over (InSigmaP k) L)))) ∧
    -- (2) Level-1 `Σ_3^P` collapse & Level-`k` (`k ≥ 2`, `k = 2` crown jewel) `Σ_k^P` collapses:
    (((∀ L : Word → Bool, InPQueryClass 1 InNP L ↔ InPQueryClass 2 InNP L) →
        (∀ L : Word → Bool, InDP L ↔ InCoDP L) ∧
        (∀ L : Word → Bool, InBHUnion L ↔ InDP L) ∧
        (∀ L : Word → Bool, InCoNP L → InNPAdvice L) ∧
        (∀ L : Word → Bool, InPH L ↔ InSigmaP 3 L)) ∧
      ((∀ L : Word → Bool, InPQueryClass 1 (InSigmaP 2) L ↔ InPQueryClass 2 (InSigmaP 2) L) →
        (∀ L : Word → Bool, InPiP 2 L ↔ InSigmaP 2 L) ∧
        (∀ L : Word → Bool, InPH L ↔ InSigmaP 2 L)) ∧
      (∀ k : Nat, 2 ≤ k →
        (∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InPQueryClass 2 (InSigmaP k) L) →
        (∀ L : Word → Bool, InPiP k L ↔ InSigmaP k L) ∧
        (∀ L : Word → Bool, InPH L ↔ InSigmaP k L))) ∧
    -- (3) Unconditional black-box query separations & kernel-checked `decide` witnesses:
    ((∀ {α : Type} [DecidableEq α] {x y : α}, x ≠ y →
        ∀ T : BlackBoxAdaptive α 1, ∃ O : α → Bool, T.eval O ≠ andNotOracle x y O) ∧
      (∀ M : BlackBoxParallel (Fin 7) 2, ∃ O : Fin 7 → Bool, M.eval O ≠ ptrChase3 O) ∧
      (∀ (q : Fin 2) (post : Bool → Bool), ∃ o : Fin 2 → Bool, post (o q) ≠ (o 0 && !o 1)) ∧
      (∀ x : Fin 8, finUnsat3 x = finHardU3 x 7)) ∧
    -- (4) `GrandBarrierSynthesis`: unconditional choice-free separations (non-wrapper conjuncts):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ c k : Nat, ∀ N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    -- (5) `GrandBarrierSynthesis`: four-barrier & escape-route synthesis (polarity & barriers):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨inPQuery1_iff_parallel1,
      ⟨satWord_inNP, unsatWord_inCoNP, sat2Word_inDP, coSat2Word_inCoDP,
        sat3Word_inBH3, sat3Word_inAdaptive2⟩,
      fun k => ⟨dp_eq_codp_iff_parallel2_eq_dp_over k,
        query1_eq_parallel2_iff_query1_eq_dp_over k⟩⟩,
    ⟨fun h => let r := bf99_level1_query_collapse_to_sigma3 h
        ⟨r.2.1, r.2.2.1.2, r.2.2.2.1.1, r.2.2.2.2.2⟩,
      fun h => let r := bf99_level2_two_query_collapse_to_sigma2 h
        ⟨r.1, r.2.2⟩,
      fun _ hk h => let r := bf99_levelk_two_query_collapse hk h
        ⟨r.1, r.2.2.2⟩⟩,
    ⟨fun hxy => (oracle_sep_1_vs_2_queries hxy).2.1,
      oracle_sep_2_parallel_vs_3_adaptive.2.1,
      witness_1query_cannot_compute_andNot,
      witness_easy_hard_dichotomy_n3_hard_case.2.2⟩,
    ⟨hunc.1, hunc.2.1, fun c k => (hunc.2.2.1 c k).2, fun c k => (hunc.2.2.2 c k).2⟩,
    ⟨hbar.1.1.1, hbar.2.1.1, hbar.2.2.2.2.2.2⟩⟩

end PNP.BF99.Atlas
