/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Beig89SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.ConstructiveKarpLipton
import PNP.GrandBarrierSynthesis

/-!
# Atlas: On the Relativized Power of Additional Accepting Paths (Beigel 1989)

This capstone atlas integrates our four-module formalization of Richard Beigel,
*"On the relativized power of additional accepting paths"* (*Proceedings of the Fourth Annual
Structure in Complexity Theory Conference (SCT '89)*, pp. 216–224, 1989,
`doi:10.1109/sct.1989.41827`) with five live structural bridges across `PNP`:

1. **Finite-Automata Compilation & Zero-Query `P^A ⊆ UP_1^A` Embedding (`PNP.FiniteAutomata`):**
   Compiles any explicit finite word list `words : List Word` into a zero-query, zero-witness
   clocked machine `wordListProg words` deciding `PNP.FiniteAutomata.decideWord words` inside
   `P^A ⊆ UP_1^A` for **every** oracle `A` (with exact path count `1` on hits and `0` on misses),
   compiles every length-`m` oracle band slice into a concrete `DFA` (`bandSliceDFA`), and
   contrasts zero-query regular languages with `bandLang 2 unifiedOracle ∈ UP_1^{A*} \ P^{A*}`.
2. **Alternating `sigmaATM` & `PSPACE` Path-Replay (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Compiles any clocked nondeterministic oracle machine `M : NondetOracleProg` at `(A, x)` into a
   1-block existential `CKSAPTimeEqPSPACETheorem.sigmaATM` whose `PSPACE` path-replay evaluator
   `dfsEval` decides `0 < accPaths M A x` identically with stack depth at most
   `M.wBound.eval |x| + 1`, placing the entire `P^A ⊆ UP_k^A ⊆ FewP^A ⊆ NP^A` lattice inside
   `APTIME = PSPACE`.
3. **Self-Reducible `TQBF` & Non-Uniform Collapsing Oracles (`PNP.SelfReduciblePSPACE`):**
   Pairs `UP_k^A ⊆ FewP^A ⊆ NP^A ⊆ PSPACE^A` and our `P^O = NP^O` collapse barrier with
   `SelfReduciblePSPACE.passesQBFLocalTests_iff_correct`, the `TQBF`-collapsing oracle `bstarQBF`,
   and the unconditional non-uniformity refutation `no_uniform_qbf_collapsing_solver` across finite
   oracle extensions (`finiteOracle bstarQBF [q]`).
4. **Constructive Karp–Lipton & Non-Uniform Circuit Barriers (`PNP.ConstructiveKarpLipton`):**
   Contrasts Beigel's relativized `P^{A*} ⊊ UP_1^{A*} ⊊ UP_2^{A*} ⊊ ... ⊊ FewP^{A*} ⊊ NP^{A*}`
   hierarchy and `P^O = NP^O` collapse barrier with Shannon's constructive non-uniform circuit
   lower bound (`diagonalHardLang_not_inPPoly`) and the constructive Karp–Lipton collapse
   (`inPPoly_satWord_imp_pi2_iff_sigma2`), while confirming every fixed-length slice of
   `diagonalHardLang` is zero-query `P^A` decidable.
5. **Grand Barrier Synthesis & Unified Beigel (1989) Atlas (`PNP.GrandBarrierSynthesis`):**
   Unites Beigel's structural lattice, greedy independent-set bottleneck, unified oracle
   separations, sharpness contrasts, and five `decide` witnesses with the choice-free constructive
   separations and four-barrier synthesis of `PNP.GrandBarrierSynthesis`. The arithmetic
   consistency assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly
   isolated to Bridge 5 and the unified atlas theorem.
-/

set_option autoImplicit false

namespace PNP.Beig89.Atlas

open PNP.Beig89

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Zero-Query `P^A ⊆ UP_1^A` & Band-Slice DFAs) -/

/-- Zero-query imperative statement deciding membership in an explicit list of binary words. -/
def wordListStmt : List Word → OracleStmt
  | [] => .setConst 0 []
  | w :: ws =>
      .seq (.setConst 2 w)
        (.seq (.eqWord 3 0 2)
          (.ite 3 (.setConst 0 [true]) (wordListStmt ws)))

/-- Sum of bit-lengths of all words in a list. -/
def sumWordLengths : List Word → Nat
  | [] => 0
  | w :: ws => w.length + sumWordLengths ws

/-- Zero-witness, zero-query clocked oracle machine deciding membership in `words : List Word`
relative to any oracle `A`. -/
def wordListProg (words : List Word) : NondetOracleProg :=
  ⟨wordListStmt words,
   ⟨words.length, 1, 2 * sumWordLengths words + 3 * words.length + 4⟩,
   PolyBound.const 0⟩

/-- Step lemma for `OracleStmt.seq` when the first statement finishes. -/
private theorem evalStmt_seq_step (A : Word → Bool) (f : Nat) (s1 s2 : OracleStmt) (e : RegEnv)
    {rem1 : Nat} {e1 : RegEnv} {qs1 : List Word}
    (h1 : evalStmt A f s1 e = ⟨true, rem1, e1, qs1⟩) :
    evalStmt A f (.seq s1 s2) e =
      let r2 := evalStmt A rem1 s2 e1
      ⟨r2.done, r2.remFuel, r2.env, qs1 ++ r2.queries⟩ := by
  simp [evalStmt, h1]

/-- Step lemma for `OracleStmt.ite`. -/
private theorem evalStmt_ite_branch (A : Word → Bool) (f : Nat) (cond : Nat) (t b : OracleStmt)
    (e : RegEnv) :
    evalStmt A f (.ite cond t b) e =
      if !(e cond).isEmpty then evalStmt A f t e else evalStmt A f b e := rfl

/-- Exact operational behavior of `wordListStmt words`: completes with zero oracle queries and
writes `[true]` into register `0` iff `e 0 ∈ words`. -/
private theorem evalStmt_wordListStmt (A : Word → Bool) (words : List Word) :
    ∀ (f : Nat) (e : RegEnv),
      words.length * (e 0).length + 2 * sumWordLengths words + 3 * words.length + 4 ≤ f →
      (evalStmt A f (wordListStmt words) e).done = true ∧
      (evalStmt A f (wordListStmt words) e).env 0 = (if e 0 ∈ words then [true] else []) ∧
      (evalStmt A f (wordListStmt words) e).queries = [] := by
  induction words with
  | nil =>
    intro f e hf
    simp only [wordListStmt, evalStmt, runPrim, List.length_nil, zero_add]
    have h1 : 1 ≤ f := by omega
    simp [h1]
  | cons w ws ih =>
    intro f e hf
    simp only [List.length_cons, sumWordLengths, Nat.add_mul, Nat.one_mul] at hf
    have hstep1 : evalStmt A f (.setConst 2 w) e =
        ⟨true, f - (w.length + 1), setReg e 2 w, []⟩ := by
      simp only [evalStmt, runPrim]
      have hc : w.length + 1 ≤ f := by omega
      simp [hc]
    unfold wordListStmt
    rw [evalStmt_seq_step A f _ _ e hstep1]
    set e1 := setReg e 2 w
    set f1 := f - (w.length + 1)
    have he1_0 : e1 0 = e 0 := by simp [e1]
    have he1_2 : e1 2 = w := by simp [e1]
    have hstep2 : evalStmt A f1 (.eqWord 3 0 2) e1 =
        ⟨true, f1 - ((e 0).length + w.length + 1),
         setReg e1 3 (if e 0 == w then [true] else []), []⟩ := by
      simp only [evalStmt, runPrim, he1_0, he1_2]
      have hc2 : (e 0).length + w.length + 1 ≤ f1 := by simp only [f1]; omega
      simp [hc2]
    rw [evalStmt_seq_step A f1 _ _ e1 hstep2]
    set e2 := setReg e1 3 (if e 0 == w then [true] else [])
    set f2 := f1 - ((e 0).length + w.length + 1)
    have he2_0 : e2 0 = e 0 := by simp [e2, he1_0]
    have he2_3 : e2 3 = if e 0 == w then [true] else [] := by simp [e2]
    rw [evalStmt_ite_branch, he2_3]
    by_cases hxw : e 0 = w
    · simp only [hxw, beq_self_eq_true, ↓reduceIte, List.isEmpty_cons, Bool.not_false,
        List.mem_cons, true_or]
      have hstep3 : evalStmt A f2 (.setConst 0 [true]) e2 =
          ⟨true, f2 - 2, setReg e2 0 [true], []⟩ := by
        simp only [evalStmt, runPrim, List.length_cons, List.length_nil]
        have hc3 : 2 ≤ f2 := by simp only [f2, f1]; omega
        simp [hc3]
      rw [hstep3]
      simp
    · have hbeq : (e 0 == w) = false := beq_false_of_ne hxw
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
        List.mem_cons, hxw, false_or]
      have hf2 : ws.length * (e2 0).length + 2 * sumWordLengths ws + 3 * ws.length + 4 ≤ f2 := by
        rw [he2_0]; simp only [f2, f1]; omega
      obtain ⟨hd, h0, hq⟩ := ih f2 e2 hf2
      rw [he2_0] at h0
      simp [hd, h0, hq]

/-- `wordListProg words` makes zero oracle queries on every `(A, x)` and accepts `(x, [])`
iff `x ∈ words`. -/
theorem wordListProg_spec (words : List Word) (A : Word → Bool) (x : Word) :
    (wordListProg words).acceptsPath A x [] = decide (x ∈ words) ∧
    (wordListProg words).queriesOn A x [] = [] := by
  have hf : words.length * (initEnv x [] 0).length + 2 * sumWordLengths words +
      3 * words.length + 4 ≤ (wordListProg words).tBound.eval x.length := by
    simp [wordListProg, PolyBound.eval]; omega
  obtain ⟨hd, h0, hq⟩ := evalStmt_wordListStmt A words ((wordListProg words).tBound.eval x.length)
    (initEnv x []) hf
  refine ⟨?_, hq⟩
  unfold NondetOracleProg.acceptsPath NondetOracleProg.run
  dsimp only [wordListProg] at hd h0 ⊢
  rw [hd, h0, initEnv_zero]
  by_cases hx : x ∈ words <;> simp [hx]

/-- Exact accepting-path count of `wordListProg words`: `1` on hits, `0` on misses. -/
theorem accPaths_wordListProg (words : List Word) (A : Word → Bool) (x : Word) :
    accPaths (wordListProg words) A x = if x ∈ words then 1 else 0 := by
  unfold accPaths
  have hw : (wordListProg words).wBound.eval x.length = 0 := by simp [wordListProg]
  rw [hw, wordsOfLen]
  have ha := (wordListProg_spec words A x).1
  by_cases hx : x ∈ words <;> simp [ha, hx]

/-- Every compiled finite-word-list DFA decider `PNP.FiniteAutomata.decideWord words` lies in
`P^A` (and hence `UP_1^A`) for **every** oracle `A : Word → Bool`. -/
theorem decideWord_inPRel (A : Word → Bool) (words : List Word) :
    InPRel A (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨wordListProg words, rfl, fun x => ?_⟩
  rw [PNP.FiniteAutomata.decideWord_iff, accPaths_wordListProg]
  by_cases hx : x ∈ words <;> simp [hx]

/-- Compiles the length-`m` witness slice of oracle band `b` relative to `A` into a concrete
product-union `DFA` via `PNP.FiniteAutomata.compile`. -/
def bandSliceDFA (A : Word → Bool) (b m : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState ((wordsOfLen m).filter (fun w => A (bandTag b ++ w)))) :=
  PNP.FiniteAutomata.compile ((wordsOfLen m).filter (fun w => A (bandTag b ++ w)))

/-- Exact language accepted by `bandSliceDFA A b m`: precisely length-`m` witnesses on band `b`. -/
theorem bandSliceDFA_accepts_iff (A : Word → Bool) (b m : Nat) (w : Word) :
    w ∈ (bandSliceDFA A b m).accepts ↔ w.length = m ∧ A (bandTag b ++ w) = true := by
  unfold bandSliceDFA
  rw [PNP.FiniteAutomata.compile_accepts, List.mem_filter, mem_wordsOfLen]

/-- **Bridge 1 (`bridge_finite_automata_in_p_and_up1`):**
Connects `PNP.FiniteAutomata` with Beigel's bounded-path hierarchy:
1. Every explicit finite word-list DFA decider `PNP.FiniteAutomata.decideWord words` belongs to
   `P^A ⊆ UP_1^A` for EVERY oracle `A`, with zero oracle queries and exact path count `≤ 1`;
2. Every length-`m` witness slice `{w | |w| = m ∧ A (bandTag b ++ w) = true}` is recognized by the
   explicit compiled DFA `bandSliceDFA A b m` (hence regular), as is every finite diagonal language;
3. Contrasting with zero-query regular languages in `P^A`, on `unifiedOracle` the band-`2` test
   language separates `UP_1^{A*}` strictly from `P^{A*}`. -/
theorem bridge_finite_automata_in_p_and_up1 :
    (∀ (A : Word → Bool) (words : List Word),
      InPRel A (PNP.FiniteAutomata.decideWord words) ∧
      InUPRel A (PNP.FiniteAutomata.decideWord words) ∧
      (∀ x : Word, (wordListProg words).queriesOn A x [] = [] ∧
        accPaths (wordListProg words) A x ≤ 1)) ∧
    (∀ (A : Word → Bool) (b m : Nat),
      Language.IsRegular ({w : Word | w.length = m ∧ A (bandTag b ++ w) = true} : Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input : List Bool |
        PNP.FiniteDiagonal.language run p input = true} : Language Bool)) ∧
    (InUPRel unifiedOracle (bandLang 2 unifiedOracle) ∧
      ¬ InPRel unifiedOracle (bandLang 2 unifiedOracle)) := by
  refine ⟨fun A words => ?_, fun A b m => ?_,
    PNP.FiniteAutomata.diagonal_language_regular, ⟨band2_inUPRel, band2_not_inPRel⟩⟩
  · have hP := decideWord_inPRel A words
    refine ⟨hP, inPRel_subset_inUPRel hP, fun x => ⟨(wordListProg_spec words A x).2, ?_⟩⟩
    rw [accPaths_wordListProg]
    split_ifs <;> omega
  · have hset : ({w : Word | w.length = m ∧ A (bandTag b ++ w) = true} : Language Bool) =
        ({input : Word |
          input ∈ (wordsOfLen m).filter (fun w => A (bandTag b ++ w))} : Language Bool) := by
      ext w
      simp [List.mem_filter, mem_wordsOfLen]
    rw [hset]
    exact PNP.FiniteAutomata.list_language_regular _

/-! ## Section 2: Bridge 2 — `PNP.CKSAPTimeEqPSPACETheorem` (`UP_k^A ⊆ FewP^A ⊆ NP^A ⊆ PSPACE`) -/

/-- Compiles a single instance `(M, A, x)` of a clocked nondeterministic oracle machine into a
1-block existential `CKSAPTimeEqPSPACETheorem.sigmaATM`. -/
def nondetSigmaATM (M : NondetOracleProg) (A : Word → Bool) (x : Word) :
    PNP.CKSAlternatingTMCore.ATM PNP.CKSAPTimeEqPSPACETheorem.QCfg :=
  PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (M.wBound.eval x.length)
    (fun ys => match ys with | [w] => M.acceptsPath A x w | _ => false)

/-- Exact compilation into CKS's `PSPACE` path-replay evaluator `dfsEval`: for EVERY clocked
nondeterministic oracle machine `M` (covering `P^A`, `UP_k^A`, `FewP^A`, and `NP^A`),
`0 < accPaths M A x` holds iff `dfsEval (nondetSigmaATM M A x)` accepts at depth
`M.wBound.eval |x| + 1`, with binary branch-stack depth bounded by `M.wBound.eval |x| + 1`. -/
theorem nondet_accPaths_iff_cks_dfsEval (M : NondetOracleProg) (A : Word → Bool) (x : Word) :
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (nondetSigmaATM M A x)
        ⟨1, true, [], []⟩ (M.wBound.eval x.length + 1) [] = true ↔
      0 < accPaths M A x) ∧
    ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (nondetSigmaATM M A x)
        ⟨1, true, [], []⟩ (M.wBound.eval x.length + 1) [] t' q →
      q.length ≤ M.wBound.eval x.length + 1 ∧ ∀ i ∈ q, i < 2 := by
  let V : List (List Bool) → Bool := fun ys =>
    match ys with | [w] => M.acceptsPath A x w | _ => false
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (M.wBound.eval x.length) V 1 true
  rw [Nat.one_mul] at hcks
  refine ⟨?_, hcks.2⟩
  unfold nondetSigmaATM
  rw [hcks.1, accPaths_pos_iff]
  simp [PNP.CKSAPTimeEqPSPACETheorem.QPred, V]

/-- **Bridge 2 (`bridge_cks_aptime_pspace_path_replay`):**
Connects the entire `P^A ⊆ UP_k^A ⊆ FewP^A ⊆ NP^A` lattice with CKS `APTIME = PSPACE`:
1. Every clocked nondeterministic oracle machine `M` compiles verbatim into `nondetSigmaATM M A x`
   evaluated by `CKSAlternatingTimeVsSpaceCore.dfsEval` with polynomial stack bound `M.wBound.eval |x| + 1`;
2. Every `k`-block alternating predicate `QPred` is decided by `dfsEval` with stack bound
   `k * (m + 1)`;
3. Every prenex `QBF` instance `(qs, f)` is decided by `dfsEval qbfATM` with stack bound `|qs|`. -/
theorem bridge_cks_aptime_pspace_path_replay :
    (∀ (M : NondetOracleProg) (A : Word → Bool) (x : Word),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (nondetSigmaATM M A x)
          ⟨1, true, [], []⟩ (M.wBound.eval x.length + 1) [] = true ↔
        0 < accPaths M A x) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (nondetSigmaATM M A x)
          ⟨1, true, [], []⟩ (M.wBound.eval x.length + 1) [] t' q →
        q.length ≤ M.wBound.eval x.length + 1 ∧ ∀ i ∈ q, i < 2) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
          ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨nondet_accPaths_iff_cks_dfsEval,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (`TQBF` Self-Reducibility & Collapsing Oracles) -/

/-- **Bridge 3 (`bridge_self_reducible_qbf_and_relativized_upk`):**
Unites Beigel's relativized bounded-path hierarchy (`UP_k^A ⊆ FewP^A ⊆ NP^A ⊆ PSPACE^A`) with
`PNP.SelfReduciblePSPACE`:
1. `TQBF` self-reducibility: passing the 3-call Bellman local test `qbfLocalTest` everywhere is
   equivalent to exact `evalQBF` computation (`passesQBFLocalTests_iff_correct`);
2. Collapsing vs. separating oracles: `bstarQBF` collapses `TQBF^{bstarQBF}` to polynomial time
   (`QBFCollapsingOracle bstarQBF`), whereas `unifiedOracle` strictly separates `P^{A*} ⊊ UP_1^{A*}
   ⊊ UP_2^{A*} ⊊ ... ⊊ FewP^{A*} ⊊ NP^{A*}`;
3. Non-uniformity across singleton oracle extensions: `no_uniform_qbf_collapsing_solver` proves no
   single oracle machine uniformly tracks finite extensions of `bstarQBF`, paralleling our
   `beig89_k_path_covering_obstruction` adversary over singleton extensions `oracleInsert O q`. -/
theorem bridge_self_reducible_qbf_and_relativized_upk :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ k : Nat, 1 ≤ k →
      ∃ L : Word → Bool, InUPkRel (k + 1) unifiedOracle L ∧ ¬ InUPkRel k unifiedOracle L) ∧
    (∃ L : Word → Bool, InNPRel unifiedOracle L ∧ ¬ InFewPRel unifiedOracle L) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun k hk => ⟨bandLang (k + 2) unifiedOracle, bandUpk_inUPkRel hk, bandUpk_not_inUPkRel hk⟩,
   ⟨bandLang 0 unifiedOracle, band0_inNPRel, band0_not_inFewPRel⟩⟩

/-! ## Section 4: Bridge 4 — `PNP.ConstructiveKarpLipton` (Non-Uniform Collapse vs. Relativized `UP_k`) -/

/-- Every fixed-length slice of any language `L : Word → Bool` (in particular
`ConstructiveKarpLipton.diagonalHardLang`) is decidable in `P^A ⊆ UP_1^A` with zero oracle queries
for every oracle `A`. -/
theorem fixed_length_slice_inPRel (A L : Word → Bool) (n : Nat) :
    InPRel A (fun x => decide (x.length = n) && L x) := by
  let ws := (wordsOfLen n).filter L
  refine ⟨wordListProg ws, rfl, fun x => ?_⟩
  rw [accPaths_wordListProg]
  have hmem : x ∈ ws ↔ x.length = n ∧ L x = true := by
    simp [ws, List.mem_filter, mem_wordsOfLen]
  by_cases hx : x ∈ ws
  · obtain ⟨hl, hL⟩ := hmem.mp hx
    simp [hx, hl, hL]
  · have hnot : ¬ (x.length = n ∧ L x = true) := fun h => hx (hmem.mpr h)
    simp only [hx, ↓reduceIte, Nat.lt_irrefl, iff_false, Bool.and_eq_true, decide_eq_true_eq]
    exact hnot

/-- **Bridge 4 (`bridge_constructive_karp_lipton_and_relativized_upk`):**
Contrasts relativized bounded-path separations against non-uniform circuit lower bounds and
collapse barriers in `PNP.ConstructiveKarpLipton`:
1. Unconditional non-uniform lower bound: `¬ InPPoly diagonalHardLang`, even though every
   fixed-length slice of `diagonalHardLang` lies in zero-query `P^A ⊆ UP_1^A`;
2. Constructive Karp–Lipton collapse: `InPPoly SATCertificate.satWord` collapses `Π_2` to `Σ_2`
   (`inPPoly_satWord_imp_pi2_iff_sigma2`);
3. Parallel collapse barrier for Beigel's hierarchy: `P^O = NP^O` collapses
   `P^O = UP_1^O = UP_k^O = FewP^O = NP^O`, whereas relative to `unifiedOracle` the entire tower
   `P^{A*} ⊊ UP_1^{A*} ⊊ UP_2^{A*} ⊊ ... ⊊ FewP^{A*} ⊊ NP^{A*}` is strictly separated. -/
theorem bridge_constructive_karp_lipton_and_relativized_upk :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ (A : Word → Bool) (n : Nat),
      InPRel A (fun x => decide (x.length = n) && PNP.ConstructiveKarpLipton.diagonalHardLang x)) ∧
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
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    (∀ O : Word → Bool, (∀ L, InNPRel O L → InPRel O L) →
      ∀ L, (InPRel O L ↔ InUPRel O L) ∧ (InFewPRel O L ↔ InNPRel O L)) ∧
    (∃ L : Word → Bool,
      InFewPRel unifiedOracle L ∧ ∀ k : Nat, 1 ≤ k → ¬ InUPkRel k unifiedOracle L) :=
  ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   fun A n => fixed_length_slice_inPRel A PNP.ConstructiveKarpLipton.diagonalHardLang n,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   fun O hEq L =>
     let h := (beig89_p_eq_np_collapses_upk_fewp O hEq).1 L
     ⟨h.1, h.2.2.2⟩,
   beig89_fewp_strictly_above_union_upk⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` & Unified Beigel (1989) Atlas -/

/-- **Bridge 5 (`bridge_grand_barrier_synthesis`):**
Unites Beigel's 1989 relativized bounded-path hierarchy and greedy independent-set path-forcing
adversary with the choice-free constructive core (active-variable SAT equivalence and Shannon's
`¬ InPPoly diagonalHardLang`) and the four-barrier synthesis (relativization, Razborov–Rudich
natural proofs, and indirect diagonalization quartic tableau bounds) of `PNP.GrandBarrierSynthesis`.
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this bridge
and the unified atlas theorem. -/
theorem bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Beigel (1989) Unified Oracle Hierarchy & `FewP ⊄ ⋃_k UP_k`:
    ((∃ L : Word → Bool, InUPRel unifiedOracle L ∧ ¬ InPRel unifiedOracle L) ∧
      (∀ k : Nat, 1 ≤ k →
        ∃ L : Word → Bool, InUPkRel (k + 1) unifiedOracle L ∧ ¬ InUPkRel k unifiedOracle L) ∧
      (∃ L : Word → Bool,
        InFewPRel unifiedOracle L ∧ ∀ k : Nat, 1 ≤ k → ¬ InUPkRel k unifiedOracle L) ∧
      (∃ L : Word → Bool, InNPRel unifiedOracle L ∧ ¬ InFewPRel unifiedOracle L) ∧
      (∀ k : Nat, 1 ≤ k →
        ∃ L : Word → Bool,
          InUPkRel k unifiedOracle L ∧ ¬ InUPkRel k unifiedOracle (fun x => !L x))) ∧
    -- (2) GrandBarrierSynthesis Constructive Choice-Free Core (non-wrapper conjuncts):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) GrandBarrierSynthesis Four-Barrier Synthesis Core:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨⟨bandLang 2 unifiedOracle, band2_inUPRel, band2_not_inPRel⟩,
           fun k hk => ⟨bandLang (k + 2) unifiedOracle, bandUpk_inUPkRel hk, bandUpk_not_inUPkRel hk⟩,
           beig89_fewp_strictly_above_union_upk,
           ⟨bandLang 0 unifiedOracle, band0_inNPRel, band0_not_inFewPRel⟩,
           fun k hk => ⟨bandLang 2 unifiedOracle, inUPkRel_mono hk band2_inUPRel, fun hco =>
             coBand2_not_inNPRel (inFewPRel_subset_inNPRel (inUPkRel_subset_inFewPRel hco))⟩⟩,
          ⟨hcf.1, hcf.2.1⟩,
          ⟨⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
           h4b.2.1.1,
           h4b.2.2.1.1⟩⟩

/-- **Unified Beigel (1989) Atlas Theorem (`beig89_additional_accepting_paths_atlas`):**
Master capstone theorem uniting:
1. The unconditional structural lattice & exact closure properties (`beig89_bounded_path_lattice`);
2. The single unified oracle `A* = unifiedOracle` separating the full infinite tower
   `P^{A*} ⊊ UP_1^{A*} ⊊ UP_2^{A*} ⊊ ... ⊊ FewP^{A*} ⊊ NP^{A*}`, `FewP^{A*} ⊄ ⋃_{k ≥ 1} UP_k^{A*}`,
   `UP_k^{A*} ≠ co-UP_k^{A*}`, and `FewP^{A*} ≠ co-FewP^{A*}`;
3. All three sharpness contrasts (`beig89_p_eq_np_collapses_upk_fewp`,
   `beig89_small_domain_breaks_independent_set`, and `beig89_promise_violation_sharpness`);
4. All five kernel-checked `decide` witnesses;
5. All five live `PNP` bridges (`FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`,
   `SelfReduciblePSPACE`, `ConstructiveKarpLipton`, and `GrandBarrierSynthesis`). -/
theorem beig89_additional_accepting_paths_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unconditional structural lattice & closures for every oracle `A`:
    (∀ A : Word → Bool,
      (∀ L, InPRel A L → InUPRel A L) ∧
      (∀ k₁ k₂, k₁ ≤ k₂ → ∀ L, InUPkRel k₁ A L → InUPkRel k₂ A L) ∧
      (∀ k L, InUPkRel k A L → InFewPRel A L) ∧
      (∀ L, InFewPRel A L → InNPRel A L) ∧
      (∀ k₁ k₂ L₁ L₂, InUPkRel k₁ A L₁ → InUPkRel k₂ A L₂ →
        InUPkRel (k₁ + k₂) A (fun x => L₁ x || L₂ x) ∧
        InUPkRel (k₁ * k₂) A (fun x => L₁ x && L₂ x)) ∧
      (∀ L₁ L₂, InFewPRel A L₁ → InFewPRel A L₂ →
        InFewPRel A (fun x => L₁ x || L₂ x) ∧
        InFewPRel A (fun x => L₁ x && L₂ x))) ∧
    -- (2) Unified oracle strict hierarchy, `FewP ⊄ ⋃_k UP_k`, and co-class separations:
    ((∃ L, InUPRel unifiedOracle L ∧ ¬ InPRel unifiedOracle L) ∧
      (∀ k, 1 ≤ k → ∃ L, InUPkRel (k + 1) unifiedOracle L ∧ ¬ InUPkRel k unifiedOracle L) ∧
      (∃ L, InFewPRel unifiedOracle L ∧ ∀ k, 1 ≤ k → ¬ InUPkRel k unifiedOracle L) ∧
      (∃ L, InNPRel unifiedOracle L ∧ ¬ InFewPRel unifiedOracle L) ∧
      (∀ k, 1 ≤ k → ∃ L, InUPkRel k unifiedOracle L ∧ ¬ InUPkRel k unifiedOracle (fun x => !L x)) ∧
      (∃ L, InFewPRel unifiedOracle L ∧ ¬ InFewPRel unifiedOracle (fun x => !L x))) ∧
    -- (3) Sharpness contrasts (`P = NP` collapse, tournament tightness + `lexFirstAccept`, promise):
    ((∀ O, (∀ L, InNPRel O L → InPRel O L) →
        ∀ L, (InPRel O L ↔ InUPRel O L) ∧ (InFewPRel O L ↔ InNPRel O L)) ∧
      (∀ m t, 1 ≤ m →
        ∀ S : Finset (Fin (m - 1) × Fin (2 * t + 1)),
          (∀ u ∈ S, ∀ v ∈ S, u ≠ v → v ∉ cyclicTournamentAdj (m - 1) t u) → S.card < m) ∧
      (∀ k, 1 ≤ k → ∀ M : NondetOracleProg,
        M.decides unifiedOracle (bandLang (k + 2) unifiedOracle) →
        ∃ x : Word, k + 1 ≤ accPaths M unifiedOracle x)) ∧
    -- (4) Concrete kernel-checked witness summary (`UP_1` vs `UP_2` + `UP_2` closure):
    (accPaths queryWitness3Prog (fun z => decide (z = [false, false, false] ∨ z = [true, true, true]))
        [true, true, true] = 2 ∧
      accPaths (unionProg twoPathProg twoPathProg) (fun _ => false) [] = 4 ∧
      accPaths (interProg twoPathProg twoPathProg) (fun _ => false) [] = 4) ∧
    -- (5) Five live `PNP` bridges summary:
    ((∀ A words, InPRel A (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ M A x,
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (nondetSigmaATM M A x)
            ⟨1, true, [], []⟩ (M.wBound.eval x.length + 1) [] = true ↔
          0 < accPaths M A x) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) := by
  have hgb := bridge_grand_barrier_synthesis
  refine ⟨fun A => ?_, ?_, ?_, ?_, ?_⟩
  · have hlat := beig89_bounded_path_lattice A
    exact ⟨hlat.1, hlat.2.1, hlat.2.2.1, hlat.2.2.2.1, hlat.2.2.2.2.2.1, hlat.2.2.2.2.2.2.1⟩
  · exact ⟨hgb.1.1, hgb.1.2.1, hgb.1.2.2.1, hgb.1.2.2.2.1, hgb.1.2.2.2.2,
      ⟨bandLang 2 unifiedOracle, inUPkRel_subset_inFewPRel band2_inUPRel, fun hco =>
        coBand2_not_inNPRel (inFewPRel_subset_inNPRel hco)⟩⟩
  · refine ⟨fun O hEq L => let h := (beig89_p_eq_np_collapses_upk_fewp O hEq).1 L; ⟨h.1, h.2.2.2⟩,
      fun m t hm => (beig89_small_domain_breaks_independent_set.1 m t hm).2.2,
      fun k hk => (beig89_promise_violation_sharpness k hk).2.2⟩
  · exact ⟨beig89_witness_up1_vs_up2_promise_break.2.2.2.2.2,
           beig89_witness_up2_union_inter_closure.2.1,
           beig89_witness_up2_union_inter_closure.2.2⟩
  · exact ⟨decideWord_inPRel,
           fun M A x => (nondet_accPaths_iff_cks_dfsEval M A x).1,
           PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
           hgb.2.1.2,
           hgb.2.1.1⟩

end PNP.Beig89.Atlas
