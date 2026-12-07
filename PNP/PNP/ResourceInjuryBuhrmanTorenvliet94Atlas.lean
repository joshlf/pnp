/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.

Atlas: Resource-Bounded Finite-Injury Priority Method (Buhrman–Torenvliet 1994).

Unifies the four-module formalization of Harry Buhrman and Leen Torenvliet (1994),
*"On the cutting edge of relativization: The resource bounded injury method"*,
*21st International Colloquium on Automata, Languages and Programming (ICALP '94)*,
LNCS **820**, pp. 263–273 (`doi:10.1007/3-540-58201-0_74`), and establishes five
structural bridges to live companion modules in `PNP`:

1. `PNP.ConstructiveKarpLipton` — contrasting relativized finite-injury separations of `P^O`,
   `NP^O`, and `NP^O`-completeness notions against non-uniform circuit lower bounds and
   constructive Karp–Lipton PH collapse.
2. `PNP.SelfReduciblePSPACE` — pairing global `NP` self-coding and polynomial query locality
   with downward self-reducibility of `TQBF` and the universal one-sided spoofing barrier.
3. `PNP.FiniteAutomata` — proving directly via `OracleProg.runDFA` that every regular language
   (and every compiled finite word-list / finite-diagonal DFA) lies inside `InPRel O` uniformly
   across every oracle `O`, including both limit oracles `A*` and `B*`, with zero oracle queries.
4. `PNP.CKSAPTimeEqPSPACETheorem` — connecting `P^{A*} ⊊ NP^{A*}` and `P^{B*} ⊊ NP^{B*}`
   with Chandra–Kozen–Stockmeyer's `APTIME = PSPACE` simulations, `TQBF` alternating evaluation,
   and bounded-alternation space bounds.
5. `PNP.GrandBarrierSynthesis` — uniting the Buhrman–Torenvliet (1994) engine, relativized
   completeness separations, sharpness contrasts, and `decide` witnesses with the concrete
   non-wrapper conjuncts of `unconditional_constructive_separations_choice_free` and
   `four_barrier_and_escape_route_synthesis` (isolating Peano consistency strictly to Bridge 5
   and the unified atlas theorem).
-/
import PNP.BT94SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

set_option autoImplicit false

namespace PNP.BT94.Atlas

open PNP.BT94

/-! ## Bridge 1: `PNP.ConstructiveKarpLipton` (Relativized Injury Separations vs. Circuit Bounds) -/

/-- **Bridge 1 (`bridge_bt94_constructive_karp_lipton`):**
Pairs Buhrman–Torenvliet (1994)'s relativized finite-injury separations (`P^{A*} ⊊ NP^{A*}` with
positive global self-coding, and `≤_{2-tt}`/`≤_T`-complete yet non-`≤_{1-tt}`/non-`≤_m`-complete
sets in `NP^{B*}`) against `PNP.ConstructiveKarpLipton`'s non-uniform circuit lower bounds and
constructive Karp–Lipton collapse:
1. Relativized `P^{A*} ⊊ NP^{A*}` with global `OR` coding (`A*`) and strict separation of
   `≤_{2-tt}`/`≤_T` from `≤_{1-tt}`/`≤_m` completeness in `NP^{B*}`;
2. Unconditional non-uniform separation `¬ InPPoly diagonalHardLang` and finite-slice Shannon
   counting lower bounds (`shannon_hard_slice_exists`);
3. Constructive Karp–Lipton collapse: `InPPoly SATCertificate.satWord` implies `Π_2^P` collapses
   to `Σ_2^P` via polynomial-size circuit packets (`inPPoly_satWord_imp_pi2_iff_sigma2`,
   `constructive_karp_lipton_word_packet`). -/
theorem bridge_bt94_constructive_karp_lipton :
    ((∃ A : Word → Bool,
        (∀ u : Word, univNP A u = orCodingWitness A u) ∧
        InNPRel A (diagLang A) ∧ ¬ InPRel A (diagLang A)) ∧
      (∃ B : Word → Bool, ∃ S : Word → Bool,
        InNPRel B S ∧ IsNPBoundedTTComplete B 2 S ∧ IsNPTuringComplete B S ∧
        ¬ IsNPBoundedTTComplete B 1 S ∧ ¬ IsNPManyOneComplete B S)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {n S : Nat}, S + 1 ≤ 2 ^ n →
        ∃ L : Word → Bool, ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n S) ∧
      (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
        ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
          PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
            ∃ Cs : List PNP.OracleCircuit.Circuit,
              Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
              (∀ (m : Nat) (hm : m < Cs.length),
                (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
              ∀ (u : Word) (hu : u.length = n₁),
                (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                  (fun i => PNP.OracleCircuit.lookup
                    (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                      (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) := by
  obtain ⟨A, _, hcode, ⟨_, hnp, hnotp⟩, _, _⟩ := bt94_injury_oracle_p_neq_np_and_self_coding
  obtain ⟨B, _, _, _, ⟨S, hSnp, hS2, hST, hSnot1, hSnotm⟩, _⟩ :=
    bt94_injury_separates_adaptive_and_many_one_completeness
  exact ⟨⟨⟨A, hcode, hnp, hnotp⟩, ⟨B, S, hSnp, hS2, hST, hSnot1, hSnotm⟩⟩,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    fun hS => PNP.ConstructiveKarpLipton.shannon_hard_slice_exists hS,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` (Global Coding vs. Downward `TQBF` Self-Reducibility) -/

/-- **Bridge 2 (`bridge_bt94_self_reducible_pspace`):**
Connects Buhrman–Torenvliet's global `NP` self-coding (`univNP A* = orCodingWitness A*` and
`univNP B* = xorCodingWitness B*`) and polynomial query locality with `PNP.SelfReduciblePSPACE`:
1. Both limit oracles `A*` and `B*` satisfy exact global self-coding of `univNP` and preserve
   every polynomial query footprint below the restraint horizon;
2. `TQBF` satisfies exact local downward self-reducibility (`passesQBFLocalTests_iff_correct`)
   with strict bit-length shrinkage under single-variable restriction
   (`encodeQBF_restrict_length_lt`);
3. Existential single-branch witnessing (`sat_one_branch_witness`) contrasts with the universal
   one-sided spoofing barrier (`universal_one_sided_spoofing_barrier`), mirroring the asymmetry
   between existential witness coding and universal query avoidance. -/
theorem bridge_bt94_self_reducible_pspace :
    ((∀ u : Word, univNP oracleAStar u = orCodingWitness oracleAStar u) ∧
      (∀ u : Word, univNP oracleBStar u = xorCodingWitness oracleBStar u) ∧
      (∀ (O₁ O₂ : Word → Bool) (fuel : Nat) (p : OracleProg) (x w : Word),
        (∀ q ∈ evalProgQueries O₁ fuel p x w, O₁ q = O₂ q) →
        evalProg O₁ fuel p x w = evalProg O₂ fuel p x w)) ∧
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
  refine ⟨⟨fun u => (btLimitOracle_global_coding .orCode u).1,
      fun u => (btLimitOracle_global_coding .xorCode u).2,
      fun O₁ O₂ fuel p x w hag => evalProg_congr O₁ O₂ fuel p x w hag⟩,
    ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
      PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt⟩,
    ⟨fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
      fun qs hq Q hQ => ?_⟩⟩
  obtain ⟨s, h1, h2, _⟩ :=
    PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, h1, h2⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` (Uniform Embedding of Regular Languages Into `P^O`) -/

/-- Exact simulation of any Mathlib finite-state `DFA Bool Q` by `runDFASteps` after indexing
states via an equivalence `e : Q ≃ Fin n`. -/
theorem runDFASteps_simulates_dfa {Q : Type} {n : Nat} (M : DFA Bool Q) (e : Q ≃ Fin n)
    (q : Q) (x : Word) :
    let stepF : List Nat := List.ofFn fun i : Fin n => (e (M.step (e.symm i) false)).val
    let stepT : List Nat := List.ofFn fun i : Fin n => (e (M.step (e.symm i) true)).val
    runDFASteps stepF stepT (e q).val x = (e (M.evalFrom q x)).val := by
  intro stepF stepT
  induction x generalizing q with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hlen : (e q).val < stepF.length := by simp [stepF]
      have hget : stepF.getD (e q).val (e q).val = (e (M.step q false)).val := by
        rw [List.getD_eq_getElem _ _ hlen]
        simp [stepF]
      simp only [runDFASteps, hget, DFA.evalFrom_cons]
      exact ih (M.step q false)
    | true =>
      have hlen : (e q).val < stepT.length := by simp [stepT]
      have hget : stepT.getD (e q).val (e q).val = (e (M.step q true)).val := by
        rw [List.getD_eq_getElem _ _ hlen]
        simp [stepT]
      simp only [runDFASteps, hget, DFA.evalFrom_cons]
      exact ih (M.step q true)

/-- **Uniform Regular-to-`InPRel` Embedding (`regular_subset_inPRel`):**
Every regular binary language (`Language.IsRegular {x | L x = true}`) is decided by a single
oracle-free `OracleProg.runDFA` program with `0` oracle queries, hence belongs to `InPRel O L`
(and therefore `InNPRel O L`) uniformly for EVERY oracle `O : Word → Bool`! -/
theorem regular_subset_inPRel (O : Word → Bool) (L : Word → Bool)
    (hreg : Language.IsRegular ({ x : Word | L x = true } : Language Bool)) :
    ∃ p : OracleProg,
      (∀ x : Word, evalProgOut O (polyBound 1 0 x.length) p x [] = L x) ∧
      (∀ x : Word, evalProgQueries O (polyBound 1 0 x.length) p x [] = []) := by
  classical
  rcases hreg with ⟨Q, hfin, M, hM⟩
  let e : Q ≃ Fin (@Fintype.card Q hfin) := @Fintype.equivFin Q hfin
  let n := @Fintype.card Q hfin
  let acc : List Bool := List.ofFn fun i : Fin n => decide (e.symm i ∈ M.accept)
  let stepF : List Nat := List.ofFn fun i : Fin n => (e (M.step (e.symm i) false)).val
  let stepT : List Nat := List.ofFn fun i : Fin n => (e (M.step (e.symm i) true)).val
  refine ⟨OracleProg.runDFA (e M.start).val acc stepF stepT, fun x => ?_, fun x => ?_⟩
  · unfold evalProgOut
    rw [evalProg]
    dsimp only [evalDFA]
    rw [runDFASteps_simulates_dfa M e M.start x]
    have hlt : (e (M.evalFrom M.start x)).val < acc.length := by
      simp [acc, n]
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [acc, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    have hmem : x ∈ M.accepts ↔ L x = true := by
      have h1 : x ∈ ({ y : Word | L y = true } : Language Bool) ↔ L x = true := Iff.rfl
      rw [← hM] at h1
      exact h1
    exact hmem
  · unfold evalProgQueries
    rw [evalProg]

/-- Every regular binary language lies in `InPRel O` uniformly for every oracle `O`. -/
theorem regular_inPRel (O : Word → Bool) (L : Word → Bool)
    (hreg : Language.IsRegular ({ x : Word | L x = true } : Language Bool)) :
    InPRel O L := by
  obtain ⟨p, hp, _⟩ := regular_subset_inPRel O L hreg
  exact ⟨p, 1, 0, hp⟩

/-- Every compiled finite word-list decider `PNP.FiniteAutomata.decideWord words` lies in
`InPRel O` uniformly across every oracle `O` (including `oracleAStar` and `oracleBStar`). -/
theorem decideWord_inPRel (O : Word → Bool) (words : List Word) :
    InPRel O (PNP.FiniteAutomata.decideWord words) := by
  apply regular_inPRel O
  have hset : ({ x : Word | PNP.FiniteAutomata.decideWord words x = true } : Language Bool) =
      ({ x : Word | x ∈ words } : Language Bool) := by
    ext x
    exact PNP.FiniteAutomata.decideWord_iff words x
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular words

/-- **Bridge 3 (`bridge_bt94_finite_automata_in_p_rel`):**
Places all regular languages — including every compiled finite word-list automaton
`PNP.FiniteAutomata.decideWord words` and every finite diagonal automaton
`PNP.FiniteDiagonal.language run p` — cleanly inside `P^O` with zero oracle queries uniformly
across every oracle `O`, contrasting with `diagLang A* ∉ P^{A*}` and `diagLang B* ∉ P^{B*}`:
1. Every regular language `L` lies in `InPRel O L` with a zero-query `OracleProg.runDFA`
   program uniformly for every oracle `O`;
2. In particular, every `PNP.FiniteAutomata.decideWord words` and every
   `PNP.FiniteDiagonal.language run p` lies in `InPRel oracleAStar ∩ InPRel oracleBStar`;
3. Neither `diagLang oracleAStar` nor `diagLang oracleBStar` is regular (since both lie outside
   `InPRel` of their respective limit oracles). -/
theorem bridge_bt94_finite_automata_in_p_rel :
    (∀ (O L : Word → Bool),
      Language.IsRegular ({ x : Word | L x = true } : Language Bool) →
      InPRel O L) ∧
    (∀ (O : Word → Bool) (words : List Word),
      InPRel O (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (O : Word → Bool) (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      InPRel O (PNP.FiniteDiagonal.language run p)) ∧
    (¬ Language.IsRegular ({ x : Word | diagLang oracleAStar x = true } : Language Bool) ∧
      ¬ Language.IsRegular ({ x : Word | diagLang oracleBStar x = true } : Language Bool)) := by
  refine ⟨regular_inPRel, decideWord_inPRel,
    fun O run p => regular_inPRel O _ (PNP.FiniteAutomata.diagonal_language_regular run p),
    fun hregA => diagLang_not_inPRel_btLimitOracle .orCode (regular_inPRel oracleAStar _ hregA),
    fun hregB => diagLang_not_inPRel_btLimitOracle .xorCode (regular_inPRel oracleBStar _ hregB)⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` (`P^{A*} ⊊ NP^{A*}` vs. `APTIME = PSPACE`) -/

/-- **Bridge 4 (`bridge_bt94_cks_aptime_pspace`):**
Connects Buhrman–Torenvliet's relativized `P^{A*} ⊊ NP^{A*}` / `P^{B*} ⊊ NP^{B*}` separations
with Chandra–Kozen–Stockmeyer's alternating time/space theorems in
`PNP.CKSAPTimeEqPSPACETheorem`:
1. Both limit oracles `A*` and `B*` satisfy `P^O ⊊ NP^O` alongside finite-injury cascading
   budgets `≤ 2^k - 1`;
2. CKS `APTIME = PSPACE` two-way simulations (`aptime_pspace_simulations`) and `APTIME`
   complement closure hold unconditionally;
3. `TQBF` is decided by `qbfATM` (`qbfATM_eval`), and `k`-block alternating quantifier
   predicates `QPred` lie in `DSPACE(k(m + 1))` (`sigma_in_dspace`). -/
theorem bridge_bt94_cks_aptime_pspace :
    (((∀ L : Word → Bool, InPRel oracleAStar L → InNPRel oracleAStar L) ∧
        InNPRel oracleAStar (diagLang oracleAStar) ∧
        ¬ InPRel oracleAStar (diagLang oracleAStar)) ∧
      ((∀ L : Word → Bool, InPRel oracleBStar L → InNPRel oracleBStar L) ∧
        InNPRel oracleBStar (diagLang oracleBStar) ∧
        ¬ InPRel oracleBStar (diagLang oracleBStar))) ∧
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
  ⟨⟨⟨fun _ h => inPRel_subset_inNPRel h, diagLang_inNPRel oracleAStar,
      diagLang_not_inPRel_btLimitOracle .orCode⟩,
    ⟨fun _ h => inPRel_subset_inNPRel h, diagLang_inNPRel oracleBStar,
      diagLang_not_inPRel_btLimitOracle .xorCode⟩⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 5 & Unified Atlas: `PNP.GrandBarrierSynthesis` -/

/-- **Bridge 5 (`bridge_bt94_grand_barrier_synthesis`):**
Unites Buhrman–Torenvliet (1994)'s relativized finite-injury priority separations with the
concrete non-wrapper conjuncts of `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`
and `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the
unified atlas theorem). -/
theorem bridge_bt94_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ c k : Nat, ∀ N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hunc.1, hunc.2.1, fun c k => (hunc.2.2.1 c k).2, fun c k => (hunc.2.2.2 c k).2⟩,
    ⟨hbar.1.1.1, hbar.2.1.1, hbar.2.2.2.2.2.2⟩⟩

/-- **Unified Atlas Theorem (`resource_injury_bt94_atlas`):**
Master capstone unifying all four modules of the Buhrman–Torenvliet (1994) formalization and
all five live public `PNP` bridges:
1. Abstract resource-bounded finite-injury engine (`bt94_cascading_injury_budget`,
   `bt94_finite_injury_stabilization`, `bt94_limit_oracle_agrees_on_restraint`);
2. Flagship Theorem 1 (`A*`: positive global `OR` coding + `P^{A*} ⊊ NP^{A*}` + `≤_{2-tt}`/`≤_T`
   vs `¬≤_m` completeness in `NP^{A*}` + `2^k - 1` injury budget);
3. Flagship Theorem 2 (`B*`: `XOR` coding + `P^{B*} ⊊ NP^{B*}` + `≤_{2-tt}`/`≤_T` vs `¬≤_{1-tt}`
   and `¬≤_m` completeness in `NP^{B*}` + `2^k - 1` injury budget);
4. Three sharpness contrasts and four kernel-checked `decide` witnesses
   (`bt94_sharpness_and_witnesses_bundle`);
5. All five live public bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem resource_injury_bt94_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Abstract resource-bounded finite-injury priority engine:
    ((∀ (actions : Nat → Nat),
        (∀ k : Nat, actions k ≤ 1 + ∑ j ∈ Finset.range k, actions j) →
        ∀ k : Nat, actions k ≤ 2 ^ k ∧ ∑ j ∈ Finset.range k, actions j ≤ 2 ^ k - 1) ∧
      (∀ (run : PriorityRun) (reqs : Nat → Requirement),
        (∀ k : Nat, ∃ s : Nat, run.finalStage k ≤ s ∧
          ∀ A : Word → Bool,
            (∀ q : Word, q.length < ((run.stages s).restraint k).bound →
              A q = (run.stages s).oracle q) →
            (reqs k).satisfied A) →
        (∀ k : Nat, (run.injurySet k).card ≤ ∑ j ∈ Finset.range k, run.actionBudget j) ∧
        (∀ k : Nat, ∀ s ≥ run.stabStage k, ∀ j < k, (run.stages s).acted ≠ some j) ∧
        (∀ q : Word, ∃ S : Nat, ∀ t ≥ S, (run.stages t).oracle q = run.limitOracle q) ∧
        (∀ k : Nat, (reqs k).satisfied run.limitOracle)) ∧
      (∀ (run : PriorityRun) (k s Q : Nat),
        run.finalStage k ≤ s →
        Q ≤ ((run.stages s).restraint k).bound →
        (∀ q : Word, q.length < Q → run.limitOracle q = (run.stages s).oracle q) ∧
        (∀ (fuel : Nat) (p : OracleProg) (x w : Word), fuel ≤ Q →
          evalProg run.limitOracle fuel p x w = evalProg (run.stages s).oracle fuel p x w))) ∧
    -- (2) Flagship Theorem 1 (`A*`):
    (∃ A : Word → Bool,
      A = (buildBT94Run .orCode).limitOracle ∧
      (∀ u : Word, univNP A u = orCodingWitness A u) ∧
      ((∀ L : Word → Bool, InPRel A L → InNPRel A L) ∧
        InNPRel A (diagLang A) ∧ ¬ InPRel A (diagLang A)) ∧
      (IsNPBoundedTTComplete A 2 (codedSet A) ∧
        IsNPTuringComplete A (codedSet A) ∧
        ¬ IsNPManyOneComplete A (codedSet A))) ∧
    -- (3) Flagship Theorem 2 (`B*`):
    (∃ B : Word → Bool,
      B = (buildBT94Run .xorCode).limitOracle ∧
      (∀ u : Word, univNP B u = xorCodingWitness B u) ∧
      ((∀ L : Word → Bool, InPRel B L → InNPRel B L) ∧
        InNPRel B (diagLang B) ∧ ¬ InPRel B (diagLang B)) ∧
      (∃ S : Word → Bool,
        InNPRel B S ∧
        IsNPBoundedTTComplete B 2 S ∧
        IsNPTuringComplete B S ∧
        ¬ IsNPBoundedTTComplete B 1 S ∧
        ¬ IsNPManyOneComplete B S)) ∧
    -- (4) Three sharpness contrasts and four `decide`-checked witnesses:
    ((∀ (target : Word) (st₀ : NaiveNoInjuryState),
        target ∈ st₀.restraints → st₀.oracle target = false →
        ∀ t : Nat, (naiveNoInjuryRun target st₀ t).oracle target = false) ∧
      (¬ ∃ A : Word → Bool, ∀ q : Word, ∃ S : Nat, ∀ s ≥ S, oscOracle s q = A q) ∧
      (∀ k : Fin 4, (witness1Trace 6).active k = true) ∧
      (∀ k : Fin 4, (cascadeTrace 15).injuries k = 2 ^ k.val - 1)) ∧
    -- (5) Live public `PNP` bridges (regular languages in `P^O`, circuit bounds, `TQBF`,
    --     `APTIME = PSPACE`, and `GrandBarrierSynthesis` non-wrapper conjuncts):
    ((∀ (O : Word → Bool) (words : List Word),
        InPRel O (PNP.FiniteAutomata.decideWord words)) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  obtain ⟨A, hA_eq, hA_code, hA_sep, hA_comp, _⟩ := bt94_injury_oracle_p_neq_np_and_self_coding
  obtain ⟨B, hB_eq, hB_code, hB_sep, hB_comp, _⟩ :=
    bt94_injury_separates_adaptive_and_many_one_completeness
  have hsh := bt94_sharpness_and_witnesses_bundle
  have hgb := bridge_bt94_grand_barrier_synthesis
  exact ⟨⟨fun actions hrec => bt94_cascading_injury_budget actions hrec,
      fun run reqs hlocal => bt94_finite_injury_stabilization run reqs hlocal,
      fun run k s Q hs hQ =>
        let r := bt94_limit_oracle_agrees_on_restraint run k s Q hs hQ
        ⟨r.1, r.2.1⟩⟩,
    ⟨A, hA_eq, hA_code, hA_sep, hA_comp⟩,
    ⟨B, hB_eq, hB_code, hB_sep, hB_comp⟩,
    ⟨hsh.1, hsh.2.1, hsh.2.2.2.1, hsh.2.2.2.2.1⟩,
    ⟨decideWord_inPRel,
      PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
      ⟨hgb.2.1, hgb.2.2.2⟩⟩⟩

end PNP.BT94.Atlas
