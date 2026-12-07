/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBF98OracleSeparationAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Beigel–Buhrman–Fortnow (1998) Parity-Oracle Barrier — Public `PNP` Atlas

This atlas integrates the formalization of Richard Beigel, Harry Buhrman, and Lance Fortnow,
*"NP might not be as easy as detecting unique solutions"*, *Proceedings of the Thirtieth Annual
ACM Symposium on Theory of Computing (STOC 1998)*, pp. 203–208, `doi:10.1145/276698.276737`,
and the relativized randomized isolation theorem of Leslie G. Valiant and Vijay V. Vazirani,
*"NP is as easy as detecting unique solutions"*, *Theoretical Computer Science*
**47**(1):85–93 (1986), `doi:10.1016/0304-3975(86)90135-0`, with five structural bridges across
the public `PNP` library:

1. **Finite-automata compilation (`PNP.FiniteAutomata`, Section 1).** Every finite language
   specified by a word list compiles to an exact `DFA` via `PNP.FiniteAutomata.compile`, is
   regular, and lies in `P^A = UP^A = ⊕P^A` relative to every parity-closed oracle `A` (in
   particular `bbf98Oracle`).
2. **Bounded Peano proof verification (`PNP.ComputablePeanoProof`, Section 2).** The tally
   language of bounded Peano proofs of a fixed sentence `φ` up to length `N` is finite, regular,
   and belongs to `P^{bbf98Oracle} = UP^{bbf98Oracle} = ⊕P^{bbf98Oracle}`, while the universal
   proof predicate is primitive recursive.
3. **Quantifier-block alternating machines (`PNP.CKSAPTimeEqPSPACETheorem`, Section 3).** The
   `NP^{bbf98Oracle}`-complete language `univEXP bbf98Oracle` at input `z` is a single-block
   existential quantified predicate (`QPred`) over `polyVal 4 1 |z|`-bit witnesses, decided by
   `sigmaATM` at depth `polyVal 4 1 |z| + 1` and by the `PSPACE` evaluator `dfsEval`.
4. **Self-reducible `QBF` and arbitrary parity-closed witness oracles (`PNP.SelfReduciblePSPACE`,
   Section 4).** Feeding the `PSPACE`-complete language `qbfWord` as the witness oracle into
   `closeParity` yields an oracle `A_QBF` relative to which `P^{A_QBF} = UP^{A_QBF} = ⊕P^{A_QBF}`
   and `PromiseUSAT^{A_QBF}` is solvable in `P^{A_QBF}`, while `A_QBF` preserves `qbfWord` on
   all witness-tagged words and satisfies the local self-reducibility characterization.
5. **Grand barrier synthesis (`PNP.GrandBarrierSynthesis`, Section 5).** The grand atlas
   theorem `bbf98_grand_atlas_synthesis` unites the complete `P^A = UP^A = ⊕P^A ⊊ RP^A = BPP^A =
   NP^A = EXP^A` separation, `PromiseUSAT^A ∈ P^A`, Papadimitriou–Zachos closure, `GF(2)`
   Chevalley–Warning sharpness, and the relativization and natural-proofs barrier conjuncts of
   `PNP.GrandBarrierSynthesis`.

## Attribution and Scope Notes

- **Concrete machine model.** All relativized complexity classes (`P^A`, `UP^A`, `⊕P^A`, `RP^A`,
  `BPP^A`, `NP^A`, `EXP^A`, and `PromiseUSAT^A`) are formalized on the total clocked `OracleProg`
  model of `PNP.BBF98ParityOracleAndGF2PolyCore`, with exact step counts and oracle query traces;
  a formal equivalence with multi-tape oracle Turing machines is not proved here.
- **Relativized barrier.** All oracle separations (`bbf98Oracle`) are relativized statements:
  they show that no relativizing technique can deduce `P = NP`, `P = RP`, or `P = BPP` from
  `P = ⊕P` (or from polynomial-time solvability of `PromiseUSAT`), while leaving unrelativized
  `P` versus `NP` completely open.
- **Consistency hypothesis.** The Peano consistency instance in `bbf98_grand_atlas_synthesis` is
  used solely by the barrier conjuncts imported from `PNP.GrandBarrierSynthesis`; conjuncts
  (1)–(4) are unconditional.
-/

set_option autoImplicit false

namespace PNP.BBF98.Atlas

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Boolean language recognizing membership in a finite list of binary words `ws`. -/
def finiteWordLang (ws : List Word) : Lang :=
  fun w => ws.any (fun u => u == w)

/-- Query-free `OracleProg` deciding membership in a fixed finite word list `ws`. -/
def finiteWordProg : List Word → OracleProg
  | [] => constProg [false]
  | u :: us =>
      .ite (.seq (.pair (.prim .id) (constProg u)) (.prim .eqPair))
        (constProg [true]) (finiteWordProg us)

/-- `finiteWordProg ws` is query-free and runs in polynomial time, outputting `[finiteWordLang ws x]`. -/
theorem polyQueryFree_finiteWordProg (ws : List Word) :
    PolyQueryFree (finiteWordProg ws) (fun x => [finiteWordLang ws x]) := by
  induction ws with
  | nil =>
      exact polyQueryFree_prim (.constWord [false])
  | cons u us ih =>
      have hcond : PolyQueryFree (.seq (.pair (.prim .id) (constProg u)) (.prim .eqPair))
          (fun x => [x == u]) := by
        simpa [evalPrim, constProg] using
          polyQueryFree_seq (polyQueryFree_pair (polyQueryFree_prim .id) (polyQueryFree_prim (.constWord u)))
            (polyQueryFree_prim .eqPair)
      have ht : PolyQueryFree (constProg [true]) (fun _ => [true]) :=
        polyQueryFree_prim (.constWord [true])
      have hite := polyQueryFree_ite hcond ht ih
      rcases hite with ⟨T, B, hTp, hBp, hlen, hrun⟩
      have heq : ∀ x : Word,
          (if headBit [x == u] = true then [true] else [finiteWordLang us x]) =
            [finiteWordLang (u :: us) x] := by
        intro x
        simp only [finiteWordLang, List.any_cons, headBit]
        by_cases hxu : x = u
        · subst hxu; simp
        · have h1 : (x == u) = false := beq_false_of_ne hxu
          have h2 : (u == x) = false := beq_false_of_ne (Ne.symm hxu)
          simp [h1, h2]
      refine ⟨T, B, hTp, hBp, fun x => by simpa only [heq x] using hlen x, fun A x => ?_⟩
      obtain ⟨s, hs, hr⟩ := hrun A x
      exact ⟨s, hs, by simpa only [finiteWordProg, heq x] using hr⟩

/-- Every finite word list defines a language in `P^A` for every oracle `A`. -/
theorem finiteWordLang_inP (A : Oracle) (ws : List Word) : InP A (finiteWordLang ws) := by
  rcases polyQueryFree_finiteWordProg ws with ⟨T, _, hTp, _, _, hrun⟩
  refine ⟨finiteWordProg ws, T, hTp, fun x => ?_⟩
  obtain ⟨s, _, hr⟩ := hrun A x
  exact ⟨[finiteWordLang ws x], s, [], hr, rfl⟩

/-- Compiles a finite word list `ws` to a deterministic finite automaton via
`PNP.FiniteAutomata.compile`. -/
def finiteWordDFA (ws : List Word) : DFA Bool (PNP.FiniteAutomata.ListState ws) :=
  PNP.FiniteAutomata.compile ws

/-- **Bridge 1 Summary (`PNP.FiniteAutomata`).** Every finite word list compiles to an exact
`DFA`, defines a regular language, matches `PNP.FiniteAutomata.decideWord`, and belongs to the
collapsed `P^A = UP^A = ⊕P^A` tier for every oracle `A` (in particular `bbf98Oracle`). -/
theorem bbf98_finite_automata_bridge :
    (∀ (ws : List Word) (w : Word),
      w ∈ (finiteWordDFA ws).accepts ↔ finiteWordLang ws w = true) ∧
    (∀ (ws : List Word) (w : Word),
      PNP.FiniteAutomata.decideWord ws w = finiteWordLang ws w) ∧
    (∀ ws : List Word,
      Language.IsRegular ({w : Word | finiteWordLang ws w = true} : Language Bool)) ∧
    (∀ (A : Oracle) (ws : List Word),
      InP A (finiteWordLang ws) ∧ InUP A (finiteWordLang ws) ∧ InParityP A (finiteWordLang ws)) := by
  have hmem : ∀ (ws : List Word) (w : Word), w ∈ ws ↔ finiteWordLang ws w = true := by
    intro ws w
    simp only [finiteWordLang, List.any_eq_true, beq_iff_eq, exists_eq_right]
  refine ⟨fun ws w => ?_, fun ws w => ?_, fun ws => ?_, fun A ws => ?_⟩
  · unfold finiteWordDFA
    rw [PNP.FiniteAutomata.compile_accepts, hmem]
  · apply Bool.eq_iff_iff.mpr
    rw [PNP.FiniteAutomata.decideWord_iff, hmem]
  · have hset : ({w : Word | finiteWordLang ws w = true} : Language Bool) =
        ({w : Word | w ∈ ws} : Language Bool) := by
      ext w; simp [hmem]
    rw [hset]
    exact PNP.FiniteAutomata.list_language_regular ws
  · have hP := finiteWordLang_inP A ws
    have hUP := inP_sub_inUP A hP
    exact ⟨hP, hUP, inUP_sub_inParityP A hUP⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Finite list of unary words `1^n` (`n ≤ N`) witnessing a bounded Peano proof `d ≤ n` of the
sentence with Gödel code `φ`. -/
def peanoBoundedTallyList (φ N : Nat) : List Word :=
  ((List.range (N + 1)).filter (fun n =>
    (List.range (n + 1)).any (fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ))).map unary

/-- Bounded Peano proof tally language `{1^n | n ≤ N ∧ ∃ d ≤ n, Proof Peano d φ}`. -/
def peanoBoundedProofTally (φ N : Nat) : Lang :=
  finiteWordLang (peanoBoundedTallyList φ N)

/-- Exact membership characterization of `peanoBoundedProofTally φ N`. -/
theorem peanoBoundedProofTally_iff (φ N : Nat) (w : Word) :
    peanoBoundedProofTally φ N w = true ↔
      ∃ n ≤ N, w = unary n ∧ ∃ d ≤ n,
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ := by
  simp only [peanoBoundedProofTally, finiteWordLang, peanoBoundedTallyList, List.any_eq_true,
    beq_iff_eq, List.mem_map, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff]
  constructor
  · rintro ⟨_, ⟨n, ⟨hn, d, hd, hpf⟩, rfl⟩, rfl⟩
    exact ⟨n, hn, rfl, d, hd, hpf⟩
  · rintro ⟨n, hn, rfl, d, hd, hpf⟩
    exact ⟨unary n, ⟨n, ⟨hn, d, hd, hpf⟩, rfl⟩, rfl⟩

/-- **Bridge 2 Summary (`PNP.ComputablePeanoProof`).** Every bounded Peano proof tally language
belongs to `P^{bbf98Oracle} = UP^{bbf98Oracle} = ⊕P^{bbf98Oracle}` and is regular, the Peano
proof predicate is primitive recursive, and yet `bbf98Oracle` still separates `NP` from `P`. -/
theorem bbf98_peano_proof_bridge :
    (∀ (φ N : Nat) (w : Word),
      peanoBoundedProofTally φ N w = true ↔
        ∃ n ≤ N, w = unary n ∧ ∃ d ≤ n,
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ φ N : Nat,
      InP bbf98Oracle (peanoBoundedProofTally φ N) ∧
      InUP bbf98Oracle (peanoBoundedProofTally φ N) ∧
      InParityP bbf98Oracle (peanoBoundedProofTally φ N) ∧
      Language.IsRegular ({w : Word | peanoBoundedProofTally φ N w = true} : Language Bool)) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) := by
  refine ⟨peanoBoundedProofTally_iff, fun φ N => ?_,
    PNP.ComputablePeanoProof.primrecPred_proof_peano⟩
  have h1 := bbf98_finite_automata_bridge.2.2.2 bbf98Oracle (peanoBoundedTallyList φ N)
  have h2 := bbf98_finite_automata_bridge.2.2.1 (peanoBoundedTallyList φ N)
  exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- One-block existential verifier for `univEXP bbf98Oracle` at input `z`: accepts the single
block `[w]` iff `bbf98Oracle (expWitWord z w) = true`. -/
noncomputable def expWitBlock (z : Word) : List Word → Bool
  | [w] => bbf98Oracle (expWitWord z w)
  | _ => false

/-- `univEXP bbf98Oracle z` is equivalent to the one-block existential quantified predicate
`QPred (polyVal 4 1 z.length) (expWitBlock z) 1 true []`. -/
theorem univEXP_bbf98Oracle_iff_QPred (z : Word) :
    univEXP bbf98Oracle z = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (polyVal 4 1 z.length) (expWitBlock z) 1 true [] := by
  rw [univEXP_bbf98Oracle_iff_exists_witness]
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, expWitBlock]

/-- **Bridge 3 Summary (`PNP.CKSAPTimeEqPSPACETheorem`).** The `NP^{bbf98Oracle}`-complete
language `univEXP bbf98Oracle` at any input `z` is a single-block existential quantified
predicate of block width `m = polyVal 4 1 z.length`: it is decided by the alternating machine
`sigmaATM` at depth `m + 1` and by the `PSPACE` depth-first path-replay evaluator `dfsEval`
with binary stack depth at most `m + 1`. -/
theorem bbf98_cks_sigmaATM_bridge (z : Word) :
    let m := polyVal 4 1 z.length
    (univEXP bbf98Oracle z = true ↔
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (expWitBlock z)).eval (1 * (m + 1))
        ⟨1, true, [], []⟩ = true) ∧
    (univEXP bbf98Oracle z = true ↔
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (expWitBlock z)) ⟨1, true, [], []⟩
        (1 * (m + 1)) [] = true) ∧
    (∀ t' q,
      PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (expWitBlock z)) ⟨1, true, [], []⟩
        (1 * (m + 1)) [] t' q → q.length ≤ 1 * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  intro m
  have hQ := univEXP_bbf98Oracle_iff_QPred z
  have hATM := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval m (expWitBlock z) 1 true []
  have hDS := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m (expWitBlock z) 1 true
  exact ⟨hQ.trans hATM.symm, hQ.trans hDS.1.symm, hDS.2⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- Parity-closed oracle whose witness region is populated by the `PSPACE`-complete language
`PNP.SelfReduciblePSPACE.qbfWord`. -/
noncomputable def qbfParityClosedOracle : Oracle :=
  closeParity PNP.SelfReduciblePSPACE.qbfWord

/-- **Bridge 4 Summary (`PNP.SelfReduciblePSPACE`).** The self-reducible `PSPACE`-complete
language `qbfWord` (characterized by `qbfLocalTest` on encodings) can serve directly as the
witness oracle of `closeParity`, producing an oracle `A_QBF = qbfParityClosedOracle` relative
to which `P^{A_QBF} = UP^{A_QBF} = ⊕P^{A_QBF}`, `PromiseUSAT^{A_QBF}` is solvable in `P^{A_QBF}`,
and every witness-tagged query reads `qbfWord` directly. -/
theorem bbf98_qbf_self_reducible_bridge :
    (∀ A : Lang,
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest
          (fun qs' f' => some (A (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        A (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ z w : Word, qbfParityClosedOracle (expWitWord z w) =
      PNP.SelfReduciblePSPACE.qbfWord (expWitWord z w)) ∧
    (∀ L : Lang, InP qbfParityClosedOracle L ↔ InParityP qbfParityClosedOracle L) ∧
    (∀ L : Lang, InP qbfParityClosedOracle L ↔ InUP qbfParityClosedOracle L) ∧
    (∃ D : Lang, InP qbfParityClosedOracle D ∧ SolvesPromiseUSAT qbfParityClosedOracle D) := by
  refine ⟨fun A => ?_, PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
    fun z w => closeParity_expWitWord PNP.SelfReduciblePSPACE.qbfWord z w,
    closeParity_P_eq_ParityP PNP.SelfReduciblePSPACE.qbfWord,
    closeParity_P_eq_UP PNP.SelfReduciblePSPACE.qbfWord,
    closeParity_solves_promiseUSAT PNP.SelfReduciblePSPACE.qbfWord⟩
  rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
  exact ⟨fun h qs f => Option.some.inj (h qs f), fun h qs f => congrArg some (h qs f)⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Grand Atlas Theorem -/

/-- **Grand Beigel–Buhrman–Fortnow (1998) Atlas Theorem.** Consolidates:
1. the algebraic and closure foundations: Papadimitriou–Zachos (`⊕P^{⊕P^A} = ⊕P^A`),
   `GF(2)` Chevalley–Warning non-zero root existence for `∑ deg < M`, and inductive parity
   closure (`closeParity` gives `P^A = ⊕P^A = UP^A` for every witness oracle);
2. Flagship Theorem 1 (`∃ A, P^A = ⊕P^A = UP^A ∧ NP^A = EXP^A ∧ P^A ≠ NP^A`) and Flagship
   Theorem 3 (`PromiseUSAT^A ∈ P^A` while `NP^A = EXP^A ≠ P^A`);
3. Flagship Theorem 2 (relativized Valiant–Vazirani collapse and non-derandomizability:
   `P^A = UP^A = ⊕P^A ⊊ RP^A = BPP^A = NP^A = EXP^A`);
4. exact sharpness theorems (`deg = M` Chevalley–Warning barrier, quadratic vs. linear coding
   length) and kernel-checked `decide` witnesses; and
5. the relativization and natural-proofs barrier conjuncts of `PNP.GrandBarrierSynthesis`. -/
theorem bbf98_grand_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Closure and algebraic engine:
    ((∀ (A B : Oracle) (L : Lang), InParityP A B → InParityP B L → InParityP A L) ∧
      (∀ (M : Nat) (Ps : List (GF2Poly M)), (Ps.map degPoly).sum < M →
        ∃ x : Fin M → Bool, x ≠ zeroVec ∧ ∀ P ∈ Ps, evalPoly P x = evalPoly P zeroVec) ∧
      (∀ (W : Oracle) (L : Lang),
        (InP (closeParity W) L ↔ InParityP (closeParity W) L) ∧
        (InP (closeParity W) L ↔ InUP (closeParity W) L))) ∧
    -- (2) Flagship Theorems 1 and 3 (`P^A = ⊕P^A = UP^A`, `PromiseUSAT^A ∈ P^A`, `NP^A = EXP^A ≠ P^A`):
    ((∃ A : Oracle,
        (∀ L : Lang, InP A L ↔ InParityP A L) ∧
        (∀ L : Lang, InP A L ↔ InUP A L) ∧
        (∀ L : Lang, InNP A L ↔ InEXP A L) ∧
        ¬ (∀ L : Lang, InNP A L → InP A L)) ∧
      (∃ (A : Oracle) (D : Lang),
        InP A D ∧ SolvesPromiseUSAT A D ∧
        (∀ L : Lang, InNP A L ↔ InEXP A L) ∧
        ¬ (∀ L : Lang, InNP A L → InP A L))) ∧
    -- (3) Flagship Theorem 2 (Valiant–Vazirani collapse and non-derandomizability):
    ((∀ (A : Oracle), (∀ L : Lang, InP A L ↔ InParityP A L) →
        ∀ L : Lang, InNP A L → InRP A L ∧ InBPP A L) ∧
      (∃ A : Oracle,
        (∀ L : Lang, InP A L ↔ InUP A L) ∧
        (∀ L : Lang, InP A L ↔ InParityP A L) ∧
        (∀ L : Lang, InRP A L ↔ InBPP A L) ∧
        (∀ L : Lang, InBPP A L ↔ InNP A L) ∧
        (∀ L : Lang, InNP A L ↔ InEXP A L) ∧
        ¬ (∀ L : Lang, InRP A L → InP A L) ∧
        ¬ (∀ L : Lang, InBPP A L → InP A L))) ∧
    -- (4) Sharpness and kernel-checked `decide` witnesses:
    ((∀ M : Nat, degPoly (zeroIndicatorPoly M) = M ∧
        (Finset.univ.filter (fun x : Fin M → Bool =>
          evalPoly (zeroIndicatorPoly M) x = evalPoly (zeroIndicatorPoly M) zeroVec)).card = 1) ∧
      ((∀ t L : Nat, t * t ≤ L → t * quadCodingBound t ≤ quadCodingBound L) ∧
        (∀ t k : Nat, linCodingDegree t k = t ^ k) ∧
        (∀ c d : Nat, ∃ k : Nat, polyVal c d k < linCodingDegree 2 k)) ∧
      (degPoly cw3Poly = 2 ∧
        ((allWords 6).filter (fun r =>
          (vv2Set.filter (fun w => evalFlatAffHash 2 2 r w)).length == 1)).length = 27)) ∧
    -- (5) `GrandBarrierSynthesis` separations and barrier core:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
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
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨inParityP_parityP_eq_inParityP, fun M Ps h => @gf2_chevalley_warning_nonzero_root M Ps h,
      fun W L => ⟨closeParity_P_eq_ParityP W L, closeParity_P_eq_UP W L⟩⟩,
    ⟨bbf98_exists_oracle_P_eq_ParityP_and_NP_eq_EXP, bbf98_unique_sat_easy_np_hard_rel⟩,
    ⟨valiant_vazirani_collapse_of_P_eq_ParityP, bbf98_valiant_vazirani_nonderandomizable_rel⟩,
    ⟨fun M => ⟨(gf2_chevalley_warning_degree_sharp M).1, (gf2_chevalley_warning_degree_sharp M).2.2⟩,
      coding_length_quadratic_vs_linear_sharpness,
      ⟨bbf98_decide_witnesses.1.1, bbf98_decide_witnesses.2.2.2⟩⟩,
    ⟨hcf.2.1,
      ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
      h4b.2.1.1⟩⟩

end PNP.BBF98.Atlas
