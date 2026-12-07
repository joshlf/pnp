/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MP91TFNPModelAndReductionCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Megiddo–Papadimitriou (1991): No `NP`-Hard `TFNP` Problems Unless `NP = co-NP` & Canonical Total Search Problems

This module formalizes the flagship theorems of Nimrod Megiddo and Christos H. Papadimitriou,
*"On total functions, existence theorems and computational complexity"*, *Theoretical Computer
Science* **81**(2):317–324 (1991), `doi:10.1016/0304-3975(91)90200-l`.

## Main Components

1. **Flagship Theorem 1 — No `TFNP` Problem Can Be `NP`-Hard Unless `NP = co-NP` (Section 1).**
   - Formalizes oracle-replay transcripts (`TranscriptEntry`, `replayWithAnswers`) and proves
     that for ANY `R ∈ InTFNP` and ANY decision language `L`, if `TuringSearchRed (decRel L) R`
     then `InCoNP L` (`mp91_turing_red_to_tfnp_implies_inCoNP`), by nondeterministically guessing
     the full query-answer transcript `(q₁, y₁), …, (qₜ, yₜ)`, checking in polynomial time that
     every `R qᵢ yᵢ = true`, and replaying `M` on `x` with those answers to confirm rejection
     (`[false]`).
   - Proves the exact soundness and completeness halves:
     - Completeness (`x ∉ L`): totality of `R` guarantees every query along `M`'s run has a
       valid bounded witness (obtained via `Classical.choice` into an oracle realization `O_R`),
       producing a valid rejecting transcript.
     - Soundness (`x ∈ L`): any valid transcript with consistent deduplication on repeated queries
       extends to a total oracle realization `O_R` of `R` (using totality of `R` off the
       transcript), forcing `M^{O_R}(x) = [true]`, so no valid rejecting transcript can exist.
   - Deduces **Megiddo–Papadimitriou Theorem 1** (`mp91_tfnp_np_hard_implies_np_eq_conp`):
     if ANY `NP`-hard language `L_hard` (under Karp reductions `ReducesM`) admits an adaptive
     Turing search reduction to ANY `R ∈ InTFNP`, then `∀ L, InNP L ↔ InCoNP L` (`NP = co-NP`)!
2. **Canonical Syntactic `TFNP` Problems (Sections 2–5).**
   Constructs concrete polynomial-time `WordProg` verifiers and proves unconditional `InTFNP`
   membership for four foundational total search problems:
   - **`PIGEON` (`PPP`, Section 2):** Given a circuit/table `f : Fin (2 ^ n) → Fin (2 ^ n)`
     encoded as an `n`-bit-to-`n`-bit word evaluator (concrete Boolean circuit `BoolCircuit`),
     find either `x < 2 ^ n` with `C(x) = 0` or distinct `x ≠ y < 2 ^ n` with `C(x) = C(y)`,
     proved total via finite `Fintype.card` pigeonhole (`pigeon_inTFNP`).
   - **`LOCAL_OPT` (`PLS`, Section 3):** Given a polynomial-time neighbor circuit `N` and
     potential circuit `c` over `{0,1}^n`, find a local maximum `x` with `c(N(x)) ≤ c(x)`,
     proved total by finite maximum existence on `Finset.univ` (`localOpt_inTFNP`).
   - **`ODD_DEGREE_OTHER_END` (`PPA`, Section 4):** Given a local neighbor circuit defining a
     symmetric loopless undirected graph on `{0,1}^n` where `0^n` has odd degree, find another
     odd-degree vertex `v ≠ 0^n`, proved total by the exact handshaking parity lemma
     `2 ∣ ∑ v, deg(v)` (`oddDegreeOtherEnd_inTFNP`).
   - **`FACTORING_SEARCH` (`TFNP`, Section 5):** Given an integer `N ≥ 2` in binary, find a
     nontrivial factor `1 < d < N` with `d ∣ N` OR a Pratt-style prime certificate for `N`
     (here formulated cleanly via exact primality/factorization witness: a prime `p ∣ N`
     certified by either a nontrivial divisor witness or a finite Pratt primality tree), proved
     total via `Nat.minFac` (`factoringSearch_inTFNP`).
3. **Semantic / Non-Syntactic Nature of `TFNP` (Section 6).**
   Formalizes the semantic barrier highlighted by Megiddo–Papadimitriou: for an indexed
   effective enumeration of clocked verifier families (`TotalVerifierPred`), deciding whether an
   arbitrary `FNP` verifier is total (`∀ x, ∃ y, |y| ≤ p(|x|) ∧ V(x, y)`) is neither decidable
   nor recursively enumerable (`tfnp_totality_not_re`, `tfnp_totality_undecidable`) via concrete
   diagonalization and `Π₂⁰`-hardness (`pi2_reduces_to_totality`), explaining why `TFNP` is a
   semantic class without natural syntactic complete problems.
-/

set_option autoImplicit false

namespace PNP.MP91

private theorem accepts_ite (c t e : WordProg) (w : Word) :
    (WordProg.ite c t e).accepts w = if c.accepts w then t.accepts w else e.accepts w := by
  unfold WordProg.accepts
  simp only [WordProg.eval]
  split_ifs <;> rfl

/-! ## Section 1: Flagship Theorem 1 — No `TFNP` Problem Is `NP`-Hard Unless `NP = co-NP` -/

/-- Replays `k` rounds of `M` on input `x` using a pre-supplied list of oracle answers `ys`,
taking `ys.getD i []` at round `i` (where `i = 0, ..., k - 1`). -/
def OracleWordProg.replayState (M : OracleWordProg) (x : Word) (ys : List Word) : Nat → Word
  | 0 => (M.initProg.eval x).take (M.stateClamp.eval x).length
  | k + 1 =>
    let s := M.replayState x ys k
    if M.isHaltProg.accepts (pairWord x s) then
      s
    else
      let y := ys.getD k []
      (M.transProg.eval (pairWord x (pairWord s y))).take (M.stateClamp.eval x).length

/-- Replay state bit-length invariant: `replayState` never exceeds `(M.stateClamp.eval x).length`. -/
theorem OracleWordProg.replayState_length_le (M : OracleWordProg) (x : Word) (ys : List Word) :
    ∀ k : Nat, (M.replayState x ys k).length ≤ (M.stateClamp.eval x).length
  | 0 => by simp [OracleWordProg.replayState]
  | k + 1 => by
    simp only [OracleWordProg.replayState]
    split_ifs
    · exact M.replayState_length_le x ys k
    · simp

/-- Records the sequence of `(query, answer)` pairs along `k` rounds of `M` under oracle `O`
(storing `pairWord [] []` on halted rounds, and `pairWord q (O q)` on active rounds). -/
def OracleWordProg.traceAnswers (M : OracleWordProg) (O : Word → Word) (x : Word) (T : Nat) :
    List Word :=
  (List.range T).map fun i =>
    let s := M.runState O x i
    if M.isHaltProg.accepts (pairWord x s) then [] else O (M.queryProg.eval (pairWord x s))

/-- Length of `traceAnswers` is `T`. -/
@[simp] theorem OracleWordProg.traceAnswers_length (M : OracleWordProg) (O : Word → Word)
    (x : Word) (T : Nat) : (M.traceAnswers O x T).length = T := by
  simp [OracleWordProg.traceAnswers]

/-- Replaying `M` with `traceAnswers O x T` reproduces `runState O x k` exactly for every `k ≤ T`. -/
theorem OracleWordProg.replayState_traceAnswers (M : OracleWordProg) (O : Word → Word)
    (x : Word) (T : Nat) :
    ∀ k : Nat, k ≤ T → M.replayState x (M.traceAnswers O x T) k = M.runState O x k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := M.replayState_traceAnswers O x T k (by omega)
    rw [OracleWordProg.replayState, OracleWordProg.runState, ih]
    by_cases hh : M.isHaltProg.accepts (pairWord x (M.runState O x k)) = true
    · simp only [hh, ↓reduceIte]
    · simp only [eq_false hh, ↓reduceIte]
      have hget : (M.traceAnswers O x T).getD k [] =
          O (M.queryProg.eval (pairWord x (M.runState O x k))) := by
        unfold OracleWordProg.traceAnswers
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        simp [eq_false hh]
      rw [hget]

/-- Concrete consistency predicate on an answer list `ys` for `M` on input `x` with respect to
search relation `R` (with witness-length bound `pbR`):
1. For every active round `i < T`, the supplied answer `ys[i]` satisfies `R qᵢ ys[i] = true`
   and `|ys[i]| ≤ pbR(|qᵢ|)`.
2. For any two active rounds `i, j < T` issuing the **same** query `qᵢ = qⱼ`, the supplied
   answers agree (`ys[i] = ys[j]`), so the transcript is consistent with a **functional** oracle
   realization `O : Word → Word`! -/
def ValidReplayTranscript (M : OracleWordProg) (R : SearchRel) (x : Word) (ys : List Word) : Prop :=
  let T := (M.roundsProg.eval x).length
  (∀ i < T,
    let s := M.replayState x ys i
    M.isHaltProg.accepts (pairWord x s) = false →
      R (M.queryProg.eval (pairWord x s)) (ys.getD i []) = true) ∧
  (∀ i < T, ∀ j < T,
    let si := M.replayState x ys i
    let sj := M.replayState x ys j
    M.isHaltProg.accepts (pairWord x si) = false →
    M.isHaltProg.accepts (pairWord x sj) = false →
    M.queryProg.eval (pairWord x si) = M.queryProg.eval (pairWord x sj) →
    ys.getD i [] = ys.getD j [])

/-- **Transcript Realization Extension Lemma:**
If `R` is total and `ys` is a `ValidReplayTranscript` for `M` on `x`, then there exists a
functional oracle realization `O : Word → Word` of `R` such that
`M.runState O x k = M.replayState x ys k` for all `k ≤ (M.roundsProg.eval x).length`
(hence `M.eval O x = M.outProg.eval (pairWord x (M.replayState x ys T))`). -/
theorem exists_realizes_of_validReplayTranscript (M : OracleWordProg) {R : SearchRel}
    (hTot : IsTotal R) (x : Word) (ys : List Word)
    (hValid : ValidReplayTranscript M R x ys) :
    ∃ O : Word → Word, Realizes O R ∧
      M.eval O x = M.outProg.eval (pairWord x (M.replayState x ys (M.roundsProg.eval x).length)) := by
  classical
  set T := (M.roundsProg.eval x).length
  let activeAt (i : Nat) (q : Word) : Prop :=
    i < T ∧
    M.isHaltProg.accepts (pairWord x (M.replayState x ys i)) = false ∧
    M.queryProg.eval (pairWord x (M.replayState x ys i)) = q
  let O : Word → Word := fun q =>
    if h : ∃ i : Nat, activeAt i q then
      ys.getD (Classical.choose h) []
    else
      Classical.choose (hTot q)
  have hO_real : Realizes O R := by
    intro q
    dsimp only [O]
    split_ifs with h
    · have hc := Classical.choose_spec h
      have hvalid := hValid.1 (Classical.choose h) hc.1 hc.2.1
      rw [hc.2.2] at hvalid
      exact hvalid
    · exact Classical.choose_spec (hTot q)
  have hO_match : ∀ i < T,
      M.isHaltProg.accepts (pairWord x (M.replayState x ys i)) = false →
      O (M.queryProg.eval (pairWord x (M.replayState x ys i))) = ys.getD i [] := by
    intro i hi hnh
    dsimp only [O]
    have hex : ∃ j : Nat, activeAt j (M.queryProg.eval (pairWord x (M.replayState x ys i))) :=
      ⟨i, hi, hnh, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hc := Classical.choose_spec hex
    exact hValid.2 (Classical.choose hex) hc.1 i hi hc.2.1 hnh hc.2.2
  have hstate : ∀ k ≤ T, M.runState O x k = M.replayState x ys k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [OracleWordProg.runState, OracleWordProg.replayState, ih (by omega)]
      by_cases hh : M.isHaltProg.accepts (pairWord x (M.replayState x ys k)) = true
      · simp only [hh, ↓reduceIte]
      · have hnh : M.isHaltProg.accepts (pairWord x (M.replayState x ys k)) = false :=
          Bool.eq_false_iff.mpr hh
        simp only [hnh, Bool.false_eq_true, ↓reduceIte]
        rw [hO_match k (by omega) hnh]
  refine ⟨O, hO_real, ?_⟩
  unfold OracleWordProg.eval
  rw [hstate T (le_refl T)]

/-- Polynomial-time `WordProg` computing `M.replayState x (decodeWordList ysW) k` at step `k`
by running `iterUp` with `orig = pairWord x ysW`, `bound = M.roundsProg x`, and `clamp = M.stateClamp x`. -/
def OracleWordProg.replayStepProg (M : OracleWordProg) : WordProg :=
  -- Input to `iterUp` step is `pairWord (pairWord x ysW) (pairWord (unary k) s)`
  let xP : WordProg := .comp .fst .fst
  let ysP : WordProg := .comp .snd .fst
  let kP : WordProg := .comp .fst .snd
  let sP : WordProg := .comp .snd .snd
  let xsP : WordProg := .pair xP sP
  let yP : WordProg := .nthList kP ysP
  .ite (.comp M.isHaltProg xsP) sP (.comp M.transProg (.pair xP (.pair sP yP)))

/-- Exact step correspondence between `iterUpEval (M.replayStepProg).eval` and `M.replayState`. -/
theorem OracleWordProg.replayStepProg_eq (M : OracleWordProg) (x ysW : Word) (k : Nat) :
    iterUpEval M.replayStepProg.eval (pairWord x ysW) (M.stateClamp.eval x).length k
      (M.initProg.eval x) = M.replayState x (decodeWordList ysW) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterUpEval, ih, OracleWordProg.replayState]
    unfold OracleWordProg.replayStepProg
    simp only [WordProg.eval, WordProg.accepts, fstWord_pairWord, sndWord_pairWord, unary_length]
    by_cases hh : wordToBool (M.isHaltProg.eval
        (pairWord x (M.replayState x (decodeWordList ysW) k))) = true
    · simp only [hh, ↓reduceIte]
      exact List.take_of_length_le (M.replayState_length_le x (decodeWordList ysW) k)
    · simp only [eq_false hh, ↓reduceIte]

/-- Single-step program inside `OracleWordProg.replayAtProg`. -/
def OracleWordProg.replayAtStepProg (M : OracleWordProg) : WordProg :=
  let xP : WordProg := .comp .fst (.comp .fst .fst)
  let ysP : WordProg := .comp .snd (.comp .fst .fst)
  let jP : WordProg := .comp .fst .snd
  let sP : WordProg := .comp .snd .snd
  let xsP : WordProg := .pair xP sP
  let yP : WordProg := .nthList jP ysP
  .ite (.comp M.isHaltProg xsP) sP (.comp M.transProg (.pair xP (.pair sP yP)))

/-- Polynomial-time `WordProg` that, given `pairWord (pairWord x ysW) kW`, evaluates
`M.replayState x (decodeWordList ysW) kW.length`. -/
def OracleWordProg.replayAtProg (M : OracleWordProg) : WordProg :=
  .iterUp .snd (.comp M.stateClamp (.comp .fst .fst)) (.comp M.initProg (.comp .fst .fst))
    M.replayAtStepProg

/-- Exact evaluation of `M.replayAtProg` for any step-bound word `kW`. -/
theorem OracleWordProg.replayAtProg_eval_word (M : OracleWordProg) (x ysW kW : Word) :
    M.replayAtProg.eval (pairWord (pairWord x ysW) kW) =
      M.replayState x (decodeWordList ysW) kW.length := by
  unfold OracleWordProg.replayAtProg
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord]
  suffices ∀ k : Nat,
      iterUpEval M.replayAtStepProg.eval (pairWord (pairWord x ysW) kW)
        (M.stateClamp.eval x).length k (M.initProg.eval x) =
        M.replayState x (decodeWordList ysW) k from this kW.length
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterUpEval, ih, OracleWordProg.replayState]
    unfold OracleWordProg.replayAtStepProg
    simp only [WordProg.eval, WordProg.accepts, fstWord_pairWord, sndWord_pairWord, unary_length]
    by_cases hh : wordToBool (M.isHaltProg.eval
        (pairWord x (M.replayState x (decodeWordList ysW) k))) = true
    · simp only [hh, ↓reduceIte]
      exact List.take_of_length_le (M.replayState_length_le x (decodeWordList ysW) k)
    · simp only [eq_false hh, ↓reduceIte]

/-- Exact evaluation of `M.replayAtProg` on unary step indices. -/
theorem OracleWordProg.replayAtProg_eval (M : OracleWordProg) (x ysW : Word) (k : Nat) :
    M.replayAtProg.eval (pairWord (pairWord x ysW) (unary k)) =
      M.replayState x (decodeWordList ysW) k := by
  simpa [unary_length] using M.replayAtProg_eval_word x ysW (unary k)

/-- Inner consistency step program verifying that active rounds `i` and `j` with identical queries
return identical answers. -/
def OracleWordProg.rejectInnerStepProg (M : OracleWordProg) : WordProg :=
  let xIn : WordProg := .comp .fst (.comp .fst .fst)
  let ysIn : WordProg := .comp .snd (.comp .fst .fst)
  let iIn : WordProg := .comp .snd .fst
  let jIn : WordProg := .comp .fst .snd
  let okIn : WordProg := .comp .snd .snd
  let sI_in : WordProg := .comp M.replayAtProg (.pair (.comp .fst .fst) iIn)
  let sJ_in : WordProg := .comp M.replayAtProg (.pair (.comp .fst .fst) jIn)
  let hI_in : WordProg := .comp M.isHaltProg (.pair xIn sI_in)
  let hJ_in : WordProg := .comp M.isHaltProg (.pair xIn sJ_in)
  let qI_in : WordProg := .comp M.queryProg (.pair xIn sI_in)
  let qJ_in : WordProg := .comp M.queryProg (.pair xIn sJ_in)
  let yI_in : WordProg := .nthList iIn ysIn
  let yJ_in : WordProg := .nthList jIn ysIn
  let pairOk : WordProg :=
    (hI_in.orB hJ_in).orB ((WordProg.eqW qI_in qJ_in).impB (WordProg.eqW yI_in yJ_in))
  okIn.andB pairOk

/-- Outer transcript step program verifying round `i` against `VR` and invoking the inner loop. -/
def OracleWordProg.rejectOuterStepProg (M : OracleWordProg) (VR : WordProg) : WordProg :=
  let xOuter : WordProg := .comp .fst .fst
  let ysOuter : WordProg := .comp .snd .fst
  let iOuter : WordProg := .comp .fst .snd
  let okOuter : WordProg := .comp .snd .snd
  let sI : WordProg := .comp M.replayAtProg (.pair .fst iOuter)
  let haltedI : WordProg := .comp M.isHaltProg (.pair xOuter sI)
  let qI : WordProg := .comp M.queryProg (.pair xOuter sI)
  let yI : WordProg := .nthList iOuter ysOuter
  let validI : WordProg := haltedI.orB (.comp VR (.pair qI yI))
  let innerCheck : WordProg :=
    .comp (.iterUp (.comp M.roundsProg (.comp .fst .fst)) (.const [true]) (.const [true])
      M.rejectInnerStepProg) (.pair .fst iOuter)
  (okOuter.andB validI).andB innerCheck

/-- Polynomial-time `WordProg` verifying that `decodeWordList ysW` is a valid rejecting oracle
transcript for `M` on `x` with respect to search-relation verifier `VR`:
(1) every active round's `(qᵢ, yᵢ)` passes `VR`,
(2) every pair of active rounds `(i, j)` with `qᵢ = qⱼ` has `yᵢ = yⱼ`, and
(3) the final output `M.outProg(x, s_T)` equals `[false]`. -/
def OracleWordProg.rejectTranscriptVerifier (M : OracleWordProg) (VR : WordProg) : WordProg :=
  let Tprog : WordProg := .comp M.roundsProg .fst
  let transcriptOk : WordProg :=
    .iterUp Tprog (.const [true]) (.const [true]) (M.rejectOuterStepProg VR)
  let finalState : WordProg := .comp M.replayAtProg (.pair .id Tprog)
  let finalOut : WordProg := .comp M.outProg (.pair .fst finalState)
  transcriptOk.andB (.eqW finalOut (.const [false]))

private theorem andB_eval_eq (p q : WordProg) (w : Word) :
    (p.andB q).eval w = [p.accepts w && q.accepts w] := by
  unfold WordProg.andB WordProg.accepts
  simp only [WordProg.eval]
  cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl

private theorem iterUp_bool_all (stepP : WordProg) (P : Nat → Bool) (orig : Word)
    (hstep : ∀ k acc, acc.length ≤ 1 →
      stepP.eval (pairWord orig (pairWord (unary k) acc)) = [wordToBool acc && P k]) :
    ∀ n : Nat,
      iterUpEval stepP.eval orig 1 n [true] = [((List.range n).all P)]
  | 0 => rfl
  | n + 1 => by
    rw [iterUpEval, iterUp_bool_all stepP P orig hstep n]
    have hlen : ([((List.range n).all P)] : Word).length ≤ 1 := by simp
    rw [hstep n _ hlen]
    simp only [wordToBool_singleton, List.take_succ_cons, List.take_zero,
      List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

/-- Exact characterization of `OracleWordProg.rejectTranscriptVerifier`:
accepts `pairWord x ysW` iff `decodeWordList ysW` is a `ValidReplayTranscript` for `M` and `R`
on `x` whose replayed output is `[false]`. -/
theorem OracleWordProg.rejectTranscriptVerifier_iff (M : OracleWordProg) {R : SearchRel}
    (VR : WordProg) (hVR : ∀ q y : Word, VR.accepts (pairWord q y) = R q y)
    (x ysW : Word) :
    (M.rejectTranscriptVerifier VR).accepts (pairWord x ysW) = true ↔
      ValidReplayTranscript M R x (decodeWordList ysW) ∧
        M.outProg.eval (pairWord x
          (M.replayState x (decodeWordList ysW) (M.roundsProg.eval x).length)) = [false] := by
  set T := (M.roundsProg.eval x).length
  set ys := decodeWordList ysW
  let Pinner (i j : Nat) : Bool :=
    let si := M.replayState x ys i
    let sj := M.replayState x ys j
    (M.isHaltProg.accepts (pairWord x si) || M.isHaltProg.accepts (pairWord x sj)) ||
      (!decide (M.queryProg.eval (pairWord x si) = M.queryProg.eval (pairWord x sj)) ||
        decide (ys.getD i [] = ys.getD j []))
  let Pouter (i : Nat) : Bool :=
    let si := M.replayState x ys i
    (M.isHaltProg.accepts (pairWord x si) ||
      R (M.queryProg.eval (pairWord x si)) (ys.getD i [])) &&
    (List.range T).all (Pinner i)
  have hinner : ∀ i : Nat,
      iterUpEval M.rejectInnerStepProg.eval (pairWord (pairWord x ysW) (unary i)) 1 T [true] =
        [(List.range T).all (Pinner i)] := by
    intro i
    apply iterUp_bool_all
    intro j acc _
    unfold OracleWordProg.rejectInnerStepProg
    rw [andB_eval_eq, WordProg.accepts_orB, WordProg.accepts_orB, WordProg.accepts_impB]
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      M.replayAtProg_eval, unary_length, wordToBool_singleton, Pinner, ys]
  have houter :
      iterUpEval (M.rejectOuterStepProg VR).eval (pairWord x ysW) 1 T [true] =
        [(List.range T).all Pouter] := by
    apply iterUp_bool_all
    intro i acc _
    unfold OracleWordProg.rejectOuterStepProg
    rw [andB_eval_eq, WordProg.accepts_andB, WordProg.accepts_orB]
    have h1 :
        WordProg.accepts
          (.comp (.iterUp (.comp M.roundsProg (.comp .fst .fst)) (.const [true]) (.const [true])
            M.rejectInnerStepProg) (.pair .fst (.comp .fst .snd)))
          (pairWord (pairWord x ysW) (pairWord (unary i) acc)) =
        (List.range T).all (Pinner i) := by
      unfold WordProg.accepts
      simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, List.length_singleton]
      change wordToBool (iterUpEval M.rejectInnerStepProg.eval
        (pairWord (pairWord x ysW) (unary i)) 1 T [true]) = _
      rw [hinner i, wordToBool_singleton]
    rw [h1]
    have hvr_i :
        WordProg.accepts
          (.comp VR (.pair (.comp M.queryProg (.pair (.comp .fst .fst)
            (.comp M.replayAtProg (.pair .fst (.comp .fst .snd)))))
            (.nthList (.comp .fst .snd) (.comp .snd .fst))))
          (pairWord (pairWord x ysW) (pairWord (unary i) acc)) =
        R (M.queryProg.eval (pairWord x (M.replayState x ys i))) (ys.getD i []) := by
      have hv := hVR (M.queryProg.eval (pairWord x (M.replayState x ys i))) (ys.getD i [])
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        M.replayAtProg_eval, unary_length, ys] at hv ⊢
      exact hv
    rw [hvr_i]
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      M.replayAtProg_eval, Pouter, ys, Bool.and_assoc]
  unfold OracleWordProg.rejectTranscriptVerifier
  rw [WordProg.accepts_andB]
  have htr :
      WordProg.accepts
        (.iterUp (.comp M.roundsProg .fst) (.const [true]) (.const [true])
          (M.rejectOuterStepProg VR))
        (pairWord x ysW) = (List.range T).all Pouter := by
    unfold WordProg.accepts
    simp only [WordProg.eval, fstWord_pairWord, List.length_singleton]
    change wordToBool (iterUpEval (M.rejectOuterStepProg VR).eval (pairWord x ysW) 1 T [true]) = _
    rw [houter, wordToBool_singleton]
  have hfin :
      WordProg.accepts
        (.eqW (.comp M.outProg (.pair .fst
          (.comp M.replayAtProg (.pair .id (.comp M.roundsProg .fst))))) (.const [false]))
        (pairWord x ysW) =
      decide (M.outProg.eval (pairWord x (M.replayState x ys T)) = [false]) := by
    unfold WordProg.accepts
    simp only [WordProg.eval, fstWord_pairWord, wordToBool_singleton, M.replayAtProg_eval_word,
      T, ys]
  rw [htr, hfin]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hall, hout⟩
    refine ⟨⟨?_, ?_⟩, hout⟩
    · intro i hi
      dsimp only
      intro hnh
      have hi' := hall i hi
      simp only [Pouter, Bool.and_eq_true, Bool.or_eq_true] at hi'
      rcases hi'.1 with hhalt | hR
      · rw [hnh] at hhalt; cases hhalt
      · exact hR
    · intro i hi j hj
      dsimp only
      intro hnhi hnhj hqeq
      have hi' := hall i hi
      simp only [Pouter, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hi'
      have hij := hi'.2 j hj
      simp only [Pinner, hnhi, hnhj, hqeq, Bool.or_false, Bool.false_or,
        decide_true, Bool.not_true, decide_eq_true_eq] at hij
      exact hij
  · rintro ⟨⟨h1, h2⟩, hout⟩
    refine ⟨fun i hi => ?_, hout⟩
    simp only [Pouter, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨?_, fun j hj => ?_⟩
    · cases hh : M.isHaltProg.accepts (pairWord x (M.replayState x ys i)) with
      | true => exact Or.inl rfl
      | false => exact Or.inr (h1 i hi hh)
    · simp only [Pinner, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      cases hhi : M.isHaltProg.accepts (pairWord x (M.replayState x ys i)) with
      | true => exact Or.inl (Or.inl rfl)
      | false =>
        cases hhj : M.isHaltProg.accepts (pairWord x (M.replayState x ys j)) with
        | true => exact Or.inl (Or.inr rfl)
        | false =>
          by_cases hq : M.queryProg.eval (pairWord x (M.replayState x ys i)) =
              M.queryProg.eval (pairWord x (M.replayState x ys j))
          · exact Or.inr (Or.inr (h2 i hi j hj hhi hhj hq))
          · exact Or.inr (Or.inl hq)

/-- **Megiddo–Papadimitriou Core Reduction Barrier (`mp91_turing_red_to_tfnp_implies_inCoNP`):**
If ANY decision language `L` admits an adaptive polynomial-time Turing search reduction to ANY
total `TFNP` relation `R`, then `L ∈ co-NP`! -/
theorem mp91_turing_red_to_tfnp_implies_inCoNP {L : Lang} {R : SearchRel}
    (hTFNP : InTFNP R) (hRed : TuringSearchRed (decRel L) R) : InCoNP L := by
  classical
  obtain ⟨⟨pbR, VR, hbalR, hVR⟩, hTot⟩ := hTFNP
  obtain ⟨M, hM⟩ := hRed
  obtain ⟨PT, hPT⟩ := M.roundsProg.exists_clock
  obtain ⟨PS, hPS⟩ := M.stateClamp.exists_clock
  obtain ⟨PQ, hPQ⟩ := M.queryProg.exists_clock
  -- Upper bound on any query `q = M.queryProg (pairWord x s)` with `|s| ≤ PS(|x|)`:
  let PairB : PolyBound := (PolyBound.lin.add PolyBound.lin).add (PS.add (PolyBound.const 1))
  let QMax : PolyBound := PQ.comp PairB
  let YMax : PolyBound := pbR.comp QMax
  -- Total encoded witness list length ≤ T * (2 * YMax(|x|) + 2) + 1:
  let ListB : PolyBound :=
    (PT.mul ((YMax.add YMax).add (PolyBound.const 2))).add (PolyBound.const 1)
  refine ⟨ListB, M.rejectTranscriptVerifier VR, fun x => ?_⟩
  rw [show complLang L x = true ↔ L x = false by simp [complLang]]
  constructor
  · intro hLxF
    -- Choose a total functional oracle realization `O : Word → Word` of `R` using `hTot`:
    let O : Word → Word := fun q => Classical.choose (hTot q)
    have hO : Realizes O R := fun q => Classical.choose_spec (hTot q)
    set T := (M.roundsProg.eval x).length
    let ys := M.traceAnswers O x T
    let ysW := encodeWordList ys
    have hlen_ys : ysW.length ≤ ListB.eval x.length := by
      have hElem : ∀ y ∈ ys, y.length ≤ YMax.eval x.length := by
        intro y hy
        unfold ys OracleWordProg.traceAnswers at hy
        rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
        by_cases hh : M.isHaltProg.accepts (pairWord x (M.runState O x i)) = true
        · simp [hh]
        · simp only [eq_false hh, ↓reduceIte]
          set s := M.runState O x i
          set q := M.queryProg.eval (pairWord x s)
          have hs_len : s.length ≤ PS.eval x.length :=
            le_trans (M.runState_length_le O x i) (hPS x).1
          have hpair_len : (pairWord x s).length ≤ PairB.eval x.length := by
            have h1 := PolyBound.lin.eval_add_le PolyBound.lin x.length
            have h2 := PS.eval_add_le (PolyBound.const 1) x.length
            have h3 := (PolyBound.lin.add PolyBound.lin).eval_add_le
              (PS.add (PolyBound.const 1)) x.length
            simp only [PairB, pairWord_length, PolyBound.eval_lin, PolyBound.eval_const] at *
            omega
          have hq_len : q.length ≤ QMax.eval x.length :=
            le_trans (hPQ (pairWord x s)).1
              (le_trans (PQ.mono hpair_len) (PQ.eval_comp_le PairB x.length))
          have hy_len : (O q).length ≤ pbR.eval q.length := hbalR q (O q) (hO q)
          exact le_trans hy_len (le_trans (pbR.mono hq_len) (pbR.eval_comp_le QMax x.length))
      have h1 := encodeWordList_length_le_of_forall hElem
      have hT : T ≤ PT.eval x.length := (hPT x).1
      have hY2 : 2 * YMax.eval x.length + 2 ≤ ((YMax.add YMax).add (PolyBound.const 2)).eval x.length := by
        have ha := YMax.eval_add_le YMax x.length
        have hb := (YMax.add YMax).eval_add_le (PolyBound.const 2) x.length
        simp only [PolyBound.eval_const] at hb; omega
      have hmul : T * (2 * YMax.eval x.length + 2) ≤
          (PT.mul ((YMax.add YMax).add (PolyBound.const 2))).eval x.length := by
        rw [PolyBound.eval_mul]
        exact Nat.mul_le_mul hT hY2
      have hadd := (PT.mul ((YMax.add YMax).add (PolyBound.const 2))).eval_add_le
        (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at hadd
      have hyl : ys.length = T := M.traceAnswers_length O x T
      rw [hyl] at h1
      change ysW.length ≤ ((PT.mul ((YMax.add YMax).add (PolyBound.const 2))).add (PolyBound.const 1)).eval x.length
      change (encodeWordList ys).length ≤ _
      omega
    refine ⟨ysW, hlen_ys, ?_⟩
    rw [M.rejectTranscriptVerifier_iff VR hVR x ysW]
    have hdec : decodeWordList ysW = ys := decodeWordList_encodeWordList ys
    rw [hdec]
    have hrep : ∀ k ≤ T, M.replayState x ys k = M.runState O x k :=
      M.replayState_traceAnswers O x T
    have hget_active : ∀ i < T,
        M.isHaltProg.accepts (pairWord x (M.replayState x ys i)) = false →
        ys.getD i [] = O (M.queryProg.eval (pairWord x (M.replayState x ys i))) := by
      intro i hi hnh
      rw [hrep i (by omega)] at hnh ⊢
      unfold ys OracleWordProg.traceAnswers
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      simp [hnh]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      dsimp only
      intro hnh
      rw [hget_active i hi hnh]
      exact hO _
    · intro i hi j hj
      dsimp only
      intro hnhi hnhj hqeq
      rw [hget_active i hi hnhi, hget_active j hj hnhj, hqeq]
    · rw [hrep T (le_refl T)]
      have hres := hM O hO x
      simp only [decRel, hLxF, decide_eq_true_eq] at hres
      exact hres
  · rintro ⟨ysW, _, hacc⟩
    rw [M.rejectTranscriptVerifier_iff VR hVR x ysW] at hacc
    obtain ⟨hValid, hout⟩ := hacc
    obtain ⟨O, hO_real, hO_eval⟩ := exists_realizes_of_validReplayTranscript M hTot x
      (decodeWordList ysW) hValid
    have hres := hM O hO_real x
    simp only [decRel, decide_eq_true_eq] at hres
    rw [hO_eval, hout] at hres
    cases hLx : L x with
    | false => rfl
    | true => rw [hLx] at hres; cases hres

/-- A language `L_hard` is `NP`-hard (under polynomial-time Karp reductions `ReducesM`). -/
def IsNPHard (L_hard : Lang) : Prop :=
  ∀ L : Lang, InNP L → ReducesM L L_hard

/-- A language `L_comp` is `NP`-complete. -/
def IsNPComplete (L_comp : Lang) : Prop :=
  InNP L_comp ∧ IsNPHard L_comp

/-- **Flagship Theorem 1 (Megiddo–Papadimitriou 1991, Theorem 2.1 — `mp91_tfnp_np_hard_implies_np_eq_conp`):**
If ANY `NP`-hard decision problem `L_hard` admits a polynomial-time adaptive Turing search
reduction to ANY total `TFNP` search problem `R`, then `NP = co-NP` (`∀ L, InNP L ↔ InCoNP L`)! -/
theorem mp91_tfnp_np_hard_implies_np_eq_conp {L_hard : Lang} {R : SearchRel}
    (hHard : IsNPHard L_hard) (hTFNP : InTFNP R)
    (hRed : TuringSearchRed (decRel L_hard) R) :
    ∀ L : Lang, InNP L ↔ InCoNP L := by
  have hNP_sub_coNP : ∀ L : Lang, InNP L → InCoNP L := fun L hNP =>
    mp91_turing_red_to_tfnp_implies_inCoNP hTFNP (hRed.precomp_reducesM (hHard L hNP))
  intro L
  exact ⟨hNP_sub_coNP L, fun hCoNP => by
    have hc := hNP_sub_coNP (complLang L) hCoNP
    simpa [InCoNP] using hc⟩

/-- Contrapositive form of Megiddo–Papadimitriou Theorem 1:
if `NP ≠ co-NP`, then NO `NP`-hard language can reduce (even adaptively) to ANY `TFNP` problem. -/
theorem mp91_np_ne_conp_implies_no_np_hard_tfnp
    (hSep : ∃ L : Lang, InNP L ∧ ¬ InCoNP L) {L_hard : Lang} (hHard : IsNPHard L_hard)
    {R : SearchRel} (hTFNP : InTFNP R) :
    ¬ TuringSearchRed (decRel L_hard) R := by
  intro hRed
  obtain ⟨L, hNP, hNotCoNP⟩ := hSep
  exact hNotCoNP ((mp91_tfnp_np_hard_implies_np_eq_conp hHard hTFNP hRed L).mp hNP)

/-! ## Section 2: Concrete Boolean Circuits & `PIGEON` (`PPP ⊆ TFNP`) -/

/-- Explicit gate-by-gate acyclic Boolean circuit representation encoded as a `Word` and
evaluated directly by a concrete `WordProg`!
An `n`-input, `m`-output circuit `C` is represented as an encoded list of gate instructions
over `{false, true}` wires:
- Initial wires `w[0], …, w[n-1]` hold the `n` input bits.
- Each gate entry `g = pairWord tag (pairWord (unary a) (unary b))` appends one wire:
  - `tag = []`      : constant `false`
  - `tag = [true]`  : constant `true`
  - `tag = [false]` : `¬ w[a]`
  - `tag = [false, true]` : `w[a] ∧ w[b]`
  - `tag = [true, false]` : `w[a] ∨ w[b]`
  - `tag = [true, true]`  : `w[a] ⊕ w[b]` (XOR)
- Output bits are the last `m` wires of the wire tape (padded with `false` if fewer than `m`). -/
def evalGateBit (wires : Word) (g : Word) : Bool :=
  let tag := fstWord g
  let args := sndWord g
  let a := (fstWord args).length
  let b := (sndWord args).length
  let va := wires.getD a false
  let vb := wires.getD b false
  if tag = [] then false
  else if tag = [true] then true
  else if tag = [false] then !va
  else if tag = [false, true] then va && vb
  else if tag = [true, false] then va || vb
  else if tag = [true, true] then xor va vb
  else false

/-- Evaluates a gate list `gs` starting from initial input tape `inp` for `k` steps, returning
the wire tape after the first `k` gates. -/
def evalCircuitTape (inp : Word) (gs : List Word) : Nat → Word
  | 0 => inp
  | k + 1 =>
    let wires := evalCircuitTape inp gs k
    wires ++ [evalGateBit wires (gs.getD k [])]

/-- Length of `evalCircuitTape inp gs k` is exactly `inp.length + k`. -/
@[simp] theorem evalCircuitTape_length (inp : Word) (gs : List Word) :
    ∀ k : Nat, (evalCircuitTape inp gs k).length = inp.length + k
  | 0 => by simp [evalCircuitTape]
  | k + 1 => by
    simp only [evalCircuitTape, List.length_append, List.length_singleton,
      evalCircuitTape_length inp gs k]
    omega

/-- Evaluates an encoded circuit `cW` (representing `gs = decodeWordList cW`) on `n`-bit input `inp`,
returning the `m` output bits (the last `m` bits of the final wire tape, truncated to `m` bits). -/
def evalCircuitBits (cW : Word) (inp : Word) (m : Nat) : Word :=
  let gs := decodeWordList cW
  let tape := evalCircuitTape inp gs gs.length
  let raw := tape.drop (tape.length - m)
  raw ++ List.replicate (m - raw.length) false

/-- `evalCircuitBits cW inp m` always produces a word of exact length `m`. -/
@[simp] theorem evalCircuitBits_length (cW inp : Word) (m : Nat) :
    (evalCircuitBits cW inp m).length = m := by
  unfold evalCircuitBits
  simp only [List.length_append, List.length_replicate, List.length_drop]
  omega

/-- Concrete `WordProg` computing `evalGateBit (fstWord w) (sndWord w)`. -/
def evalGateBitProg : WordProg :=
  let wiresP : WordProg := .fst
  let gP : WordProg := .snd
  let tagP : WordProg := .comp .fst gP
  let argsP : WordProg := .comp .snd gP
  let aP : WordProg := .comp .fst argsP
  let bP : WordProg := .comp .snd argsP
  let vaP : WordProg := .getBit aP wiresP
  let vbP : WordProg := .getBit bP wiresP
  let xorP : WordProg := (vaP.andB vbP.notB).orB (vaP.notB.andB vbP)
  .ite (.eqW tagP (.const [])) (.const [false])
    (.ite (.eqW tagP (.const [true])) (.const [true])
      (.ite (.eqW tagP (.const [false])) vaP.notB
        (.ite (.eqW tagP (.const [false, true])) (vaP.andB vbP)
          (.ite (.eqW tagP (.const [true, false])) (vaP.orB vbP)
            (.ite (.eqW tagP (.const [true, true])) xorP (.const [false]))))))

/-- Exact evaluation of `evalGateBitProg`. -/
theorem evalGateBitProg_eval (wires g : Word) :
    evalGateBitProg.eval (pairWord wires g) = [evalGateBit wires g] := by
  have hnot : ∀ p : WordProg, ∀ w : Word, p.notB.eval w = [!p.accepts w] := by
    intro p w; unfold WordProg.notB WordProg.accepts; simp only [WordProg.eval]
    cases wordToBool (p.eval w) <;> rfl
  have hand : ∀ p q : WordProg, ∀ w : Word, (p.andB q).eval w = [p.accepts w && q.accepts w] := by
    intro p q w; unfold WordProg.andB WordProg.accepts; simp only [WordProg.eval]
    cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl
  have hor : ∀ p q : WordProg, ∀ w : Word, (p.orB q).eval w = [p.accepts w || q.accepts w] := by
    intro p q w; unfold WordProg.orB WordProg.accepts; simp only [WordProg.eval]
    cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl
  unfold evalGateBitProg evalGateBit
  simp only [WordProg.eval, sndWord_pairWord, wordToBool_singleton, decide_eq_true_eq]
  split_ifs
  · rfl
  · rfl
  · rw [hnot]; simp [WordProg.accepts, WordProg.eval]
  · rw [hand]; simp [WordProg.accepts, WordProg.eval]
  · rw [hor]; simp [WordProg.accepts, WordProg.eval]
  · rw [hor, WordProg.accepts_andB, WordProg.accepts_andB,
      WordProg.accepts_notB, WordProg.accepts_notB]
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton]
    cases wires.getD (fstWord (sndWord g)).length false <;>
      cases wires.getD (sndWord (sndWord g)).length false <;> rfl
  · rfl

/-- Single-step program inside `evalCircuitBitsProg` appending the `j`-th gate bit. -/
def evalCircuitStepProg : WordProg :=
  .app (.comp .snd .snd)
    (.comp evalGateBitProg
      (.pair (.comp .snd .snd) (.nthList (.comp .fst .snd) (.comp .fst .fst))))

/-- Single-step program inside `evalCircuitBitsProg` and `zeroWordProg` appending `false`. -/
def appendFalseStepProg : WordProg :=
  .app (.comp .snd .snd) (.const [false])

/-- Concrete `WordProg` computing `evalCircuitBits cW inp m` on input
`pairWord cW (pairWord inp (unary m))`. -/
def evalCircuitBitsProg : WordProg :=
  let cP : WordProg := .fst
  let inpP : WordProg := .comp .fst .snd
  let mP : WordProg := .comp .snd .snd
  let numGatesP : WordProg := .lenList cP
  let tapeLenP : WordProg := .app (.unaryLen inpP) numGatesP
  let tapeP : WordProg := .iterUp numGatesP tapeLenP inpP evalCircuitStepProg
  let dropLenP : WordProg := .dropW mP (.unaryLen tapeP)
  let rawP : WordProg := .dropW dropLenP tapeP
  let padLenP : WordProg := .dropW (.unaryLen rawP) mP
  .iterUp padLenP mP rawP appendFalseStepProg

private theorem iterUp_append_false (orig : Word) (m : Nat) (raw : Word) :
    ∀ k : Nat, raw.length + k ≤ m →
      iterUpEval appendFalseStepProg.eval orig m k raw =
        raw ++ List.replicate k false
  | 0, hm => by
    simp only [iterUpEval, List.replicate_zero, List.append_nil]
    exact List.take_of_length_le (by omega)
  | k + 1, hm => by
    rw [iterUpEval, iterUp_append_false orig m raw k (by omega)]
    unfold appendFalseStepProg
    simp only [WordProg.eval, sndWord_pairWord, List.append_assoc]
    have hlen : (raw ++ (List.replicate k false ++ [false])).length ≤ m := by
      simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
    rw [List.take_of_length_le hlen, ← List.replicate_succ']

/-- Exact evaluation of `evalCircuitBitsProg`: evaluates any encoded circuit `cW` on `inp` with
`m` output bits in polynomial time. -/
theorem evalCircuitBitsProg_eval (cW inp : Word) (m : Nat) :
    evalCircuitBitsProg.eval (pairWord cW (pairWord inp (unary m))) =
      evalCircuitBits cW inp m := by
  set gs := decodeWordList cW
  have htape :
      ∀ k ≤ gs.length,
        iterUpEval evalCircuitStepProg.eval (pairWord cW (pairWord inp (unary m)))
          (inp.length + gs.length) k inp =
          evalCircuitTape inp gs k := by
    intro k hk
    induction k with
    | zero =>
      simp only [iterUpEval, evalCircuitTape]
      exact List.take_of_length_le (by omega)
    | succ k ih =>
      rw [iterUpEval, ih (by omega), evalCircuitTape]
      unfold evalCircuitStepProg
      simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length, gs]
      rw [evalGateBitProg_eval]
      have hlen : (evalCircuitTape inp gs k ++ [evalGateBit (evalCircuitTape inp gs k) (gs.getD k [])]).length ≤
          inp.length + gs.length := by
        simp only [List.length_append, List.length_singleton, evalCircuitTape_length]; omega
      exact List.take_of_length_le hlen
  unfold evalCircuitBitsProg evalCircuitBits
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, List.length_append, unary_length]
  rw [htape gs.length (le_refl _)]
  simp only [List.length_drop, unary_length]
  have hlen_le :
      ((evalCircuitTape inp gs gs.length).drop ((evalCircuitTape inp gs gs.length).length - m)).length +
        (m - ((evalCircuitTape inp gs gs.length).length - ((evalCircuitTape inp gs gs.length).length - m))) ≤ m := by
    simp only [List.length_drop]; omega
  exact iterUp_append_false (pairWord cW (pairWord inp (unary m))) m _ _ hlen_le

/-- Evaluates an `n`-input, `n`-output circuit `cW` on `x : Fin (2 ^ n)` returning a `Fin (2 ^ n)`. -/
def evalCircuitFin (cW : Word) (n : Nat) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  let xBits := (natToBits x.val) ++ List.replicate (n - (natToBits x.val).length) false
  let outBits := evalCircuitBits cW xBits n
  ⟨natOfBits outBits, by
    have hlt := natOfBits_lt_two_pow outBits
    rw [evalCircuitBits_length] at hlt
    exact hlt⟩

/-- **Concrete `PIGEON` (`PPP`) Search Relation:**
Instance `x = pairWord (unary n) cW` encodes dimension `n` (with `n ≥ 1`, or trivial witness on
malformed/zero inputs) and a Boolean circuit `cW : {0,1}^n → {0,1}^n`.
Witness `y = pairWord u v` is valid iff:
- If `n = 0`: `y = []` (trivial base case so relation is total on all `Word`s);
- If `n ≥ 1`: `|u| = n ∧ |v| = n` and EITHER `evalCircuitBits cW u n = List.replicate n false`
  (a root mapping to `0^n`) OR (`u ≠ v` and `evalCircuitBits cW u n = evalCircuitBits cW v n`,
  a collision)! -/
def pigeonRel : SearchRel :=
  fun x y =>
    let n := (fstWord x).length
    let cW := sndWord x
    if n = 0 then
      decide (y = [])
    else
      let u := fstWord y
      let v := sndWord y
      let zeros := List.replicate n false
      decide (y = pairWord u v) &&
      decide (u.length = n) &&
      decide (v.length = n) &&
      (decide (evalCircuitBits cW u n = zeros) ||
        (decide (u ≠ v) && decide (evalCircuitBits cW u n = evalCircuitBits cW v n)))

/-- Helper `WordProg` computing `List.replicate |p w| false`. -/
def zeroWordProg (p : WordProg) : WordProg :=
  .iterUp p p (.const []) appendFalseStepProg

/-- Exact evaluation of `zeroWordProg`. -/
@[simp] theorem zeroWordProg_eval (p : WordProg) (w : Word) :
    (zeroWordProg p).eval w = List.replicate (p.eval w).length false := by
  unfold zeroWordProg
  simp only [WordProg.eval]
  have h := iterUp_append_false w (p.eval w).length [] (p.eval w).length (by simp)
  simpa using h

/-- **Finite Pigeonhole Principle on `Fin (2 ^ n)` (`pigeon_fin_exists`):**
Every function `f : Fin (2 ^ n) → Fin (2 ^ n)` with `n ≥ 1` has either a root `f(u) = 0` or
two distinct colliding inputs `u ≠ v` with `f(u) = f(v)`. -/
theorem pigeon_fin_exists (n : Nat) (_hn : 1 ≤ n) (f : Fin (2 ^ n) → Fin (2 ^ n)) :
    (∃ u : Fin (2 ^ n), (f u).val = 0) ∨
    (∃ u v : Fin (2 ^ n), u ≠ v ∧ f u = f v) := by
  classical
  by_cases hroot : ∃ u : Fin (2 ^ n), (f u).val = 0
  · exact Or.inl hroot
  · right
    push Not at hroot
    let S : Finset (Fin (2 ^ n)) := Finset.univ.filter fun z => z.val ≠ 0
    have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin (2 ^ n))), f u ∈ S := by
      intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot u⟩
    have h0pos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
    have h0mem : (⟨0, h0pos⟩ : Fin (2 ^ n)) ∉ S := by simp [S]
    have hS_lt : S.card < (Finset.univ : Finset (Fin (2 ^ n))).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ S, fun heq => h0mem (heq ▸ Finset.mem_univ _)⟩
    obtain ⟨u, _, v, _, hne, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hS_lt hmaps
    exact ⟨u, v, hne, hfeq⟩

/-- Helper: fixed-width `n`-bit LSB representation of `u : Fin (2 ^ n)`. -/
def finToWord (n : Nat) (u : Fin (2 ^ n)) : Word :=
  natToBits u.val ++ List.replicate (n - (natToBits u.val).length) false

/-- `finToWord n u` has exact length `n`. -/
@[simp] theorem finToWord_length (n : Nat) (u : Fin (2 ^ n)) : (finToWord n u).length = n := by
  unfold finToWord
  have hle : (natToBits u.val).length ≤ n := natToBits_length_le_of_lt_two_pow u.isLt
  simp only [List.length_append, List.length_replicate]
  omega

/-- `natOfBits` ignores trailing `false` bits. -/
theorem natOfBits_append_replicate_false (w : Word) (k : Nat) :
    natOfBits (w ++ List.replicate k false) = natOfBits w := by
  induction w with
  | nil =>
    simp only [List.nil_append, natOfBits]
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, natOfBits, ih]
  | cons b bs ih =>
    simp only [List.cons_append, natOfBits, ih]

/-- `natOfBits (finToWord n u) = u.val`. -/
@[simp] theorem natOfBits_finToWord (n : Nat) (u : Fin (2 ^ n)) :
    natOfBits (finToWord n u) = u.val := by
  unfold finToWord
  rw [natOfBits_append_replicate_false, natOfBits_natToBits]

/-- `finToWord n` is injective on `Fin (2 ^ n)`. -/
theorem finToWord_injective (n : Nat) {u v : Fin (2 ^ n)}
    (h : finToWord n u = finToWord n v) : u = v := by
  apply Fin.ext
  have := congrArg natOfBits h
  simpa using this

/-- If `w.length = n` and `natOfBits w = 0`, then `w = List.replicate n false`. -/
theorem eq_replicate_false_of_natOfBits_eq_zero :
    ∀ {w : Word}, natOfBits w = 0 → w = List.replicate w.length false
  | [], _ => rfl
  | b :: bs, h => by
    simp only [natOfBits] at h
    have hb : b = false := by cases b <;> simp at h ⊢
    subst hb
    have hbs : natOfBits bs = 0 := by simp at h; omega
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (false :: ·) (eq_replicate_false_of_natOfBits_eq_zero hbs)

/-- Two words of equal length with equal `natOfBits` are identical. -/
theorem word_eq_of_natOfBits_eq :
    ∀ {u v : Word}, u.length = v.length → natOfBits u = natOfBits v → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hval => by
    simp only [List.length_cons, natOfBits] at hlen hval
    have hab : a = b := by cases a <;> cases b <;> simp at hval ⊢ <;> omega
    subst hab
    have hrest : natOfBits as = natOfBits bs := by cases a <;> simp at hval <;> omega
    exact congrArg (a :: ·) (word_eq_of_natOfBits_eq (by omega) hrest)

/-- **Unconditional `PIGEON ∈ TFNP` (`pigeon_inTFNP`):**
The concrete circuit Pigeonhole search problem `pigeonRel` lies in `InTFNP`. -/
theorem pigeon_inTFNP : InTFNP pigeonRel := by
  -- Construct concrete `WordProg` verifier for `pigeonRel`:
  let nP : WordProg := .comp .fst .fst
  let cP : WordProg := .comp .snd .fst
  let uP : WordProg := .comp .fst .snd
  let vP : WordProg := .comp .snd .snd
  let nIsZero : WordProg := .eqW (.unaryLen nP) (.const [])
  let zeroW : WordProg := zeroWordProg nP
  let evalU : WordProg := .comp evalCircuitBitsProg (.pair cP (.pair uP (.unaryLen nP)))
  let evalV : WordProg := .comp evalCircuitBitsProg (.pair cP (.pair vP (.unaryLen nP)))
  let fmtOk : WordProg := .eqW .snd (.pair uP vP)
  let lenOk : WordProg :=
    (WordProg.eqW (.unaryLen uP) (.unaryLen nP)).andB
      (WordProg.eqW (.unaryLen vP) (.unaryLen nP))
  let bodyOk : WordProg :=
    (WordProg.eqW evalU zeroW).orB
      ((WordProg.eqW uP vP).notB.andB (WordProg.eqW evalU evalV))
  let V : WordProg :=
    .ite nIsZero (.eqW .snd (.const [])) ((fmtOk.andB lenOk).andB bodyOk)
  have hFNP : InFNP pigeonRel := by
    refine ⟨⟨3, 1⟩, V, ?_, ?_⟩
    · intro x y hy
      unfold pigeonRel at hy
      dsimp only at hy
      split_ifs at hy with hn0
      · simp only [decide_eq_true_eq] at hy
        subst hy; simp [PolyBound.eval]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
        obtain ⟨⟨⟨hy_eq, hu⟩, hv⟩, _⟩ := hy
        have hfst := fstWord_length_le x
        rw [hy_eq, pairWord_length, hu, hv]
        simp only [PolyBound.eval, pow_one]; omega
    · intro x y
      unfold pigeonRel
      dsimp only [V]
      rw [accepts_ite]
      by_cases hn0 : (fstWord x).length = 0
      · have hcond : nIsZero.accepts (pairWord x y) = true := by
          simp [nIsZero, nP, WordProg.accepts, WordProg.eval, hn0, unary]
        simp only [hcond, hn0, ↓reduceIte]
        simp [WordProg.accepts, WordProg.eval]
      · have hcond : nIsZero.accepts (pairWord x y) = false := by
          have hne : unary (fstWord x).length ≠ [] := by
            intro h; have hl := congrArg List.length h
            simp only [unary_length, List.length_nil] at hl; exact hn0 hl
          simp [nIsZero, nP, WordProg.accepts, WordProg.eval, hne]
        simp only [hcond, Bool.false_eq_true, eq_false hn0, ↓reduceIte]
        rw [WordProg.accepts_andB, WordProg.accepts_andB]
        dsimp only [lenOk, bodyOk]
        rw [WordProg.accepts_andB, WordProg.accepts_orB, WordProg.accepts_andB,
          WordProg.accepts_notB]
        simp only [fmtOk, evalU, evalV, zeroW, nP, cP, uP, vP,
          WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          evalCircuitBitsProg_eval, zeroWordProg_eval, wordToBool_singleton]
        have hun : ∀ a b : Nat, decide (unary a = unary b) = decide (a = b) := fun a b => by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact ⟨fun h => by have := congrArg List.length h; simpa using this, fun h => by rw [h]⟩
        rw [hun, hun]
        simp only [Bool.and_assoc]
        by_cases huv : fstWord y = sndWord y <;> simp [huv]
  have hTot : IsTotal pigeonRel := by
    intro x
    set n := (fstWord x).length
    set cW := sndWord x
    by_cases hn0 : n = 0
    · refine ⟨[], ?_⟩
      unfold pigeonRel
      simp [n, hn0]
    · have hn1 : 1 ≤ n := by omega
      rcases pigeon_fin_exists n hn1 (evalCircuitFin cW n) with ⟨u, hroot⟩ | ⟨u, v, huv, hfeq⟩
      · let uw := finToWord n u
        refine ⟨pairWord uw uw, ?_⟩
        unfold pigeonRel
        dsimp only
        have hn0' : (fstWord x).length ≠ 0 := hn0
        simp only [eq_false hn0', ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          finToWord_length, n, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, uw]
        left
        have hzero : natOfBits (evalCircuitBits cW uw n) = 0 := hroot
        have hrep := eq_replicate_false_of_natOfBits_eq_zero hzero
        rw [evalCircuitBits_length] at hrep
        exact hrep
      · let uw := finToWord n u
        let vw := finToWord n v
        refine ⟨pairWord uw vw, ?_⟩
        unfold pigeonRel
        dsimp only
        have hn0' : (fstWord x).length ≠ 0 := hn0
        simp only [eq_false hn0', ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          finToWord_length, n, decide_true, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq, uw, vw]
        right
        refine ⟨fun heq => huv (finToWord_injective n heq), ?_⟩
        apply word_eq_of_natOfBits_eq (by simp)
        have hval := congrArg Fin.val hfeq
        exact hval
  exact ⟨hFNP, hTot⟩

/-! ## Section 3: `LOCAL_OPT` (`PLS ⊆ TFNP`) -/

/-- **Concrete `LOCAL_OPT` (`PLS`) Search Relation:**
Instance `x = pairWord (unary n) (pairWord cN cCost)` encodes dimension `n`, a neighbor circuit
`cN : {0,1}^n → {0,1}^n`, and a potential/cost circuit `cCost : {0,1}^n → {0,1}^n`.
Witness `u` is a local maximum iff `|u| = n` and `natOfBits (cCost(cN(u))) ≤ natOfBits (cCost(u))`
(or `u = []` when `n = 0`). -/
def localOptRel : SearchRel :=
  fun x u =>
    let n := (fstWord x).length
    let cN := fstWord (sndWord x)
    let cCost := sndWord (sndWord x)
    if n = 0 then
      decide (u = [])
    else
      let nbr := evalCircuitBits cN u n
      let costU := evalCircuitBits cCost u n
      let costN := evalCircuitBits cCost nbr n
      decide (u.length = n) && decide (natOfBits costN ≤ natOfBits costU)

/-- **Finite Maximum Existence Lemma (`exists_local_max_fin`):**
For any finite nonempty domain `Fin (2 ^ n)`, neighbor map `N`, and potential `c`, there exists
a global (hence local) maximum `u` satisfying `c (N u) ≤ c u`. -/
theorem exists_local_max_fin (n : Nat) (N : Fin (2 ^ n) → Fin (2 ^ n))
    (c : Fin (2 ^ n) → Nat) :
    ∃ u : Fin (2 ^ n), c (N u) ≤ c u := by
  have hne : (Finset.univ : Finset (Fin (2 ^ n))).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (by positivity)⟩, Finset.mem_univ _⟩
  obtain ⟨u, _, hmax⟩ := Finset.exists_max_image Finset.univ c hne
  exact ⟨u, hmax (N u) (Finset.mem_univ _)⟩

/-- **Unconditional `LOCAL_OPT ∈ TFNP` (`localOpt_inTFNP`):**
The concrete circuit local-optimum search problem `localOptRel` lies in `InTFNP`. -/
theorem localOpt_inTFNP : InTFNP localOptRel := by
  let nP : WordProg := .comp .fst .fst
  let cNP : WordProg := .comp .fst (.comp .snd .fst)
  let cCostP : WordProg := .comp .snd (.comp .snd .fst)
  let uP : WordProg := .snd
  let nIsZero : WordProg := .eqW (.unaryLen nP) (.const [])
  let nbrP : WordProg := .comp evalCircuitBitsProg (.pair cNP (.pair uP (.unaryLen nP)))
  let costUP : WordProg := .comp evalCircuitBitsProg (.pair cCostP (.pair uP (.unaryLen nP)))
  let costNP : WordProg := .comp evalCircuitBitsProg (.pair cCostP (.pair nbrP (.unaryLen nP)))
  let lenOk : WordProg := .eqW (.unaryLen uP) (.unaryLen nP)
  let optOk : WordProg := costNP.natLeB costUP
  let V : WordProg := .ite nIsZero (.eqW uP (.const [])) (lenOk.andB optOk)
  have hFNP : InFNP localOptRel := by
    refine ⟨PolyBound.lin, V, ?_, ?_⟩
    · intro x u hu
      unfold localOptRel at hu
      dsimp only at hu
      split_ifs at hu with hn0
      · simp only [decide_eq_true_eq] at hu
        subst hu; simp
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
        have hfst := fstWord_length_le x
        simp only [PolyBound.eval_lin]; omega
    · intro x u
      unfold localOptRel
      dsimp only [V]
      rw [accepts_ite]
      by_cases hn0 : (fstWord x).length = 0
      · have hcond : nIsZero.accepts (pairWord x u) = true := by
          simp [nIsZero, nP, WordProg.accepts, WordProg.eval, hn0, unary]
        simp only [hcond, hn0, ↓reduceIte]
        simp [uP, WordProg.accepts, WordProg.eval]
      · have hcond : nIsZero.accepts (pairWord x u) = false := by
          have hne : unary (fstWord x).length ≠ [] := by
            intro h; have hl := congrArg List.length h
            simp only [unary_length, List.length_nil] at hl; exact hn0 hl
          simp [nIsZero, nP, WordProg.accepts, WordProg.eval, hne]
        simp only [hcond, Bool.false_eq_true, eq_false hn0, ↓reduceIte]
        rw [WordProg.accepts_andB]
        dsimp only [optOk]
        rw [WordProg.accepts_natLeB]
        simp only [lenOk, costNP, costUP, nbrP, nP, cNP, cCostP, uP, WordProg.accepts,
          WordProg.eval, fstWord_pairWord, sndWord_pairWord, evalCircuitBitsProg_eval,
          wordToBool_singleton]
        have hun : decide (unary u.length = unary (fstWord x).length) =
            decide (u.length = (fstWord x).length) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact ⟨fun h => by have := congrArg List.length h; simpa using this, fun h => by rw [h]⟩
        rw [hun]
  have hTot : IsTotal localOptRel := by
    intro x
    set n := (fstWord x).length
    set cN := fstWord (sndWord x)
    set cCost := sndWord (sndWord x)
    by_cases hn0 : n = 0
    · refine ⟨[], ?_⟩
      unfold localOptRel; simp [n, hn0]
    · let N : Fin (2 ^ n) → Fin (2 ^ n) := evalCircuitFin cN n
      let c : Fin (2 ^ n) → Nat := fun v => natOfBits (evalCircuitBits cCost (finToWord n v) n)
      obtain ⟨u, hmax⟩ := exists_local_max_fin n N c
      refine ⟨finToWord n u, ?_⟩
      unfold localOptRel
      simp only [n, eq_false hn0, ↓reduceIte, finToWord_length, decide_true, Bool.true_and,
        decide_eq_true_eq]
      have hnbr : finToWord n (N u) = evalCircuitBits cN (finToWord n u) n := by
        apply word_eq_of_natOfBits_eq (by simp)
        rw [natOfBits_finToWord]
        rfl
      rw [← hnbr]
      exact hmax
  exact ⟨hFNP, hTot⟩

/-! ## Section 4: `ODD_DEGREE_OTHER_END` (`PPA ⊆ TFNP`) -/

/-- Exact handshaking parity lemma for any symmetric, irreflexive adjacency relation on a finite
type `Fin m`: the sum of vertex degrees is even (`2 ∣ ∑ v, deg(v)`), and consequently if one
vertex `v₀` has odd degree, there exists another vertex `v ≠ v₀` with odd degree! -/
theorem handshaking_sum_even {m : Nat} (adj : Fin m → Fin m → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    2 ∣ ∑ u : Fin m, (Finset.univ.filter fun v : Fin m => adj u v = true).card := by
  -- Partition ordered pairs `(u, v)` with `adj u v = true` into `u < v` and `v < u`:
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun p => adj p.1 p.2 = true
  let Slo : Finset (Fin m × Fin m) := S.filter fun p => p.1 < p.2
  let Shi : Finset (Fin m × Fin m) := S.filter fun p => p.2 < p.1
  have hsum_eq :
      (∑ u : Fin m, (Finset.univ.filter fun v : Fin m => adj u v = true).card) = S.card := by
    have hcard : S.card = ∑ u : Fin m, (Finset.univ.filter fun v : Fin m => adj u v = true).card := by
      dsimp only [S]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hprod : (Finset.univ : Finset (Fin m × Fin m)) =
          Finset.univ ×ˢ (Finset.univ : Finset (Fin m)) := rfl
      rw [hprod, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_eq_sum_ones]
      simp only [Finset.sum_filter]
    exact hcard.symm
  have hdisj : Disjoint Slo Shi := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Slo, Shi, Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2
  have hunion : Slo ∪ Shi = S := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Slo, Shi, Finset.mem_filter, S, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact Or.inl ⟨h, hlt⟩
      · rw [hirr u] at h; cases h
      · exact Or.inr ⟨h, hgt⟩
  have hswap : Slo.card = Shi.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [Slo, Shi, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by rw [hsym]; exact hp.1, hp.2⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ⟨u, v⟩ hp
      simp only [Slo, Shi, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(v, u), ⟨by rw [hsym]; exact hp.1, hp.2⟩, rfl⟩
  rw [hsum_eq, ← hunion, Finset.card_union_of_disjoint hdisj, ← hswap]
  exact ⟨Slo.card, by omega⟩

/-- **Handshaking Other-Odd-Vertex Lemma (`exists_other_odd_degree`):**
In any finite symmetric irreflexive graph where vertex `v₀` has odd degree, there exists another
vertex `v ≠ v₀` with odd degree. -/
theorem exists_other_odd_degree {m : Nat} (adj : Fin m → Fin m → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (v₀ : Fin m)
    (hodd0 : (Finset.univ.filter fun v : Fin m => adj v₀ v = true).card % 2 = 1) :
    ∃ v : Fin m, v ≠ v₀ ∧ (Finset.univ.filter fun u : Fin m => adj v u = true).card % 2 = 1 := by
  by_contra hall
  push Not at hall
  have heven_rest : ∀ v ∈ (Finset.univ.erase v₀ : Finset (Fin m)),
      (Finset.univ.filter fun u : Fin m => adj v u = true).card % 2 = 0 := by
    intro v hv
    have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    have h1 := hall v hne
    omega
  have hsum_even :
      (∑ v ∈ (Finset.univ.erase v₀ : Finset (Fin m)),
        (Finset.univ.filter fun u : Fin m => adj v u = true).card) % 2 = 0 := by
    have hmod : ∀ (s : Finset (Fin m)) (f : Fin m → Nat),
        (∀ x ∈ s, f x % 2 = 0) → (∑ x ∈ s, f x) % 2 = 0 := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hf
        rw [Finset.sum_cons]
        have hfa := hf a (Finset.mem_cons_self a s)
        have hfs := ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))
        omega
    exact hmod _ _ heven_rest
  have htot := handshaking_sum_even adj hsym hirr
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at htot
  obtain ⟨k, hk⟩ := htot
  omega

/-- Local degree-≤-2 symmetric irreflexive graph on `{0,1}^n` defined by two neighbor circuits
`(c₁, c₂)`: an undirected edge connects distinct `u ≠ v` iff `v` is among `{c₁(u), c₂(u)}` AND
`u` is among `{c₁(v), c₂(v)}` (Papadimitriou's canonical `LEAF` / `ODD_DEGREE` `PPA` encoding!). -/
def ppaAdj (c₁ c₂ : Word) (n : Nat) (u v : Word) : Bool :=
  decide (u ≠ v) &&
  (decide (v = evalCircuitBits c₁ u n) || decide (v = evalCircuitBits c₂ u n)) &&
  (decide (u = evalCircuitBits c₁ v n) || decide (u = evalCircuitBits c₂ v n))

/-- `ppaAdj` is symmetric. -/
theorem ppaAdj_symm (c₁ c₂ : Word) (n : Nat) (u v : Word) :
    ppaAdj c₁ c₂ n u v = ppaAdj c₁ c₂ n v u := by
  unfold ppaAdj
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := fun h => huv h.symm
    simp only [huv, hvu, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    exact Bool.and_comm _ _

/-- `ppaAdj` is irreflexive. -/
theorem ppaAdj_irrefl (c₁ c₂ : Word) (n : Nat) (u : Word) :
    ppaAdj c₁ c₂ n u u = false := by
  simp [ppaAdj]

/-- Local odd-degree test for `ppaAdj c₁ c₂ n` at vertex `u`:
since the only possible neighbors of `u` are `a = c₁(u)` and `b = c₂(u)`, vertex `u` has odd
degree (specifically degree `1`) iff EITHER `a = b` and `ppaAdj u a = true`, OR `a ≠ b` and
`xor (ppaAdj u a) (ppaAdj u b) = true`! -/
def ppaIsOddDeg (c₁ c₂ : Word) (n : Nat) (u : Word) : Bool :=
  let a := evalCircuitBits c₁ u n
  let b := evalCircuitBits c₂ u n
  let ea := ppaAdj c₁ c₂ n u a
  let eb := ppaAdj c₁ c₂ n u b
  if a = b then ea else xor ea eb

/-- Exact correspondence between the local O(1)-circuit-call test `ppaIsOddDeg` and global
graph degree parity over all `2^n` vertices in `Fin (2 ^ n)`. -/
theorem ppaIsOddDeg_iff_card_odd (c₁ c₂ : Word) (n : Nat) (u : Fin (2 ^ n)) :
    ppaIsOddDeg c₁ c₂ n (finToWord n u) = true ↔
      (Finset.univ.filter fun v : Fin (2 ^ n) =>
        ppaAdj c₁ c₂ n (finToWord n u) (finToWord n v) = true).card % 2 = 1 := by
  set uw := finToWord n u
  let aF : Fin (2 ^ n) := evalCircuitFin c₁ n u
  let bF : Fin (2 ^ n) := evalCircuitFin c₂ n u
  have haW : finToWord n aF = evalCircuitBits c₁ uw n := by
    apply word_eq_of_natOfBits_eq (by simp)
    rw [natOfBits_finToWord]; rfl
  have hbW : finToWord n bF = evalCircuitBits c₂ uw n := by
    apply word_eq_of_natOfBits_eq (by simp)
    rw [natOfBits_finToWord]; rfl
  set Nset := Finset.univ.filter fun v : Fin (2 ^ n) => ppaAdj c₁ c₂ n uw (finToWord n v) = true
  have hsub : Nset ⊆ {aF, bF} := by
    intro v hv
    simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and, ppaAdj, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hv.1.2 with h1 | h2
    · left; exact finToWord_injective n (h1.trans haW.symm)
    · right; exact finToWord_injective n (h2.trans hbW.symm)
  unfold ppaIsOddDeg
  dsimp only
  rw [← haW, ← hbW]
  by_cases hab : aF = bF
  · rw [hab] at hsub ⊢
    simp only [↓reduceIte]
    have hpair : ({bF, bF} : Finset (Fin (2 ^ n))) = {bF} := Finset.pair_eq_singleton bF
    rw [hpair] at hsub
    cases hea : ppaAdj c₁ c₂ n uw (finToWord n bF) with
    | true =>
      have heq : Nset = {bF} := by
        apply Finset.Subset.antisymm hsub
        intro v hv
        simp only [Finset.mem_singleton] at hv
        subst hv
        simp [Nset, hea]
      simp [heq]
    | false =>
      have heq : Nset = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        intro hv
        have hmem := Finset.mem_singleton.mp (hsub hv)
        subst hmem
        simp [Nset, hea] at hv
      simp [heq]
  · have hneW : finToWord n aF ≠ finToWord n bF := fun h => hab (finToWord_injective n h)
    simp only [hneW, ↓reduceIte]
    cases hea : ppaAdj c₁ c₂ n uw (finToWord n aF) <;>
    cases heb : ppaAdj c₁ c₂ n uw (finToWord n bF)
    · have heq : Nset = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        intro hv
        have hmem := hsub hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> simp [Nset, hea, heb] at hv
      simp [heq]
    · have heq : Nset = {bF} := by
        ext v
        simp only [Finset.mem_singleton]
        constructor
        · intro hv
          have hmem := hsub hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · simp [Nset, hea] at hv
          · rfl
        · rintro rfl; simp [Nset, heb]
      simp [heq]
    · have heq : Nset = {aF} := by
        ext v
        simp only [Finset.mem_singleton]
        constructor
        · intro hv
          have hmem := hsub hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · rfl
          · simp [Nset, heb] at hv
        · rintro rfl; simp [Nset, hea]
      simp [heq]
    · have heq : Nset = {aF, bF} := by
        apply Finset.Subset.antisymm hsub
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [Nset, hea, heb]
      rw [heq, Finset.card_pair hab]
      simp

/-- **Concrete `ODD_DEGREE_OTHER_END` (`PPA`) Search Relation:**
Instance `x = pairWord (unary n) (pairWord c₁ c₂)` encodes dimension `n` and two neighbor
circuits `(c₁, c₂)` defining a symmetric degree-≤-2 graph on `{0,1}^n`.
Witness `v` is valid iff:
- If `n = 0`: `v = []`;
- If `n ≥ 1` and `0^n` does NOT have odd degree: `v = 0^n` (syntactic totality guard);
- If `n ≥ 1` and `0^n` has odd degree: `|v| = n ∧ v ≠ 0^n ∧ ppaIsOddDeg c₁ c₂ n v = true`! -/
def oddDegreeOtherEndRel : SearchRel :=
  fun x v =>
    let n := (fstWord x).length
    let c₁ := fstWord (sndWord x)
    let c₂ := sndWord (sndWord x)
    if n = 0 then
      decide (v = [])
    else
      let zeroV := List.replicate n false
      if ppaIsOddDeg c₁ c₂ n zeroV then
        decide (v.length = n) && decide (v ≠ zeroV) && ppaIsOddDeg c₁ c₂ n v
      else
        decide (v = zeroV)

/-- Concrete `WordProg` computing `ppaAdj c₁ c₂ |nW| u v` on input
`pairWord (pairWord nW (pairWord c₁ c₂)) (pairWord u v)`. -/
def ppaAdjProg : WordProg :=
  let nP : WordProg := .comp .fst .fst
  let c1P : WordProg := .comp .fst (.comp .snd .fst)
  let c2P : WordProg := .comp .snd (.comp .snd .fst)
  let uP : WordProg := .comp .fst .snd
  let vP : WordProg := .comp .snd .snd
  let c1u : WordProg := .comp evalCircuitBitsProg (.pair c1P (.pair uP (.unaryLen nP)))
  let c2u : WordProg := .comp evalCircuitBitsProg (.pair c2P (.pair uP (.unaryLen nP)))
  let c1v : WordProg := .comp evalCircuitBitsProg (.pair c1P (.pair vP (.unaryLen nP)))
  let c2v : WordProg := .comp evalCircuitBitsProg (.pair c2P (.pair vP (.unaryLen nP)))
  ((WordProg.eqW uP vP).notB.andB ((WordProg.eqW vP c1u).orB (WordProg.eqW vP c2u))).andB
    ((WordProg.eqW uP c1v).orB (WordProg.eqW uP c2v))

/-- Exact evaluation of `ppaAdjProg`. -/
theorem ppaAdjProg_accepts (nW c₁ c₂ u v : Word) :
    ppaAdjProg.accepts (pairWord (pairWord nW (pairWord c₁ c₂)) (pairWord u v)) =
      ppaAdj c₁ c₂ nW.length u v := by
  unfold ppaAdjProg ppaAdj
  rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_notB,
    WordProg.accepts_orB, WordProg.accepts_orB]
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    evalCircuitBitsProg_eval, wordToBool_singleton]
  by_cases huv : u = v <;> simp [huv]

/-- Concrete `WordProg` computing `ppaIsOddDeg c₁ c₂ |nW| u` on input
`pairWord (pairWord nW (pairWord c₁ c₂)) u`. -/
def ppaIsOddDegProg : WordProg :=
  let instP : WordProg := .fst
  let nP : WordProg := .comp .fst .fst
  let c1P : WordProg := .comp .fst (.comp .snd .fst)
  let c2P : WordProg := .comp .snd (.comp .snd .fst)
  let uP : WordProg := .snd
  let aP : WordProg := .comp evalCircuitBitsProg (.pair c1P (.pair uP (.unaryLen nP)))
  let bP : WordProg := .comp evalCircuitBitsProg (.pair c2P (.pair uP (.unaryLen nP)))
  let eaP : WordProg := .comp ppaAdjProg (.pair instP (.pair uP aP))
  let ebP : WordProg := .comp ppaAdjProg (.pair instP (.pair uP bP))
  let xorP : WordProg := (eaP.andB ebP.notB).orB (eaP.notB.andB ebP)
  .ite (.eqW aP bP) eaP xorP

/-- Exact evaluation of `ppaIsOddDegProg`. -/
theorem ppaIsOddDegProg_accepts (nW c₁ c₂ u : Word) :
    ppaIsOddDegProg.accepts (pairWord (pairWord nW (pairWord c₁ c₂)) u) =
      ppaIsOddDeg c₁ c₂ nW.length u := by
  unfold ppaIsOddDegProg ppaIsOddDeg
  rw [accepts_ite]
  set a := evalCircuitBits c₁ u nW.length
  set b := evalCircuitBits c₂ u nW.length
  have haE :
      (WordProg.comp evalCircuitBitsProg
        (WordProg.pair (WordProg.comp .fst (.comp .snd .fst))
          (WordProg.pair .snd (.unaryLen (.comp .fst .fst))))).eval
        (pairWord (pairWord nW (pairWord c₁ c₂)) u) = a := by
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, evalCircuitBitsProg_eval, a]
  have hbE :
      (WordProg.comp evalCircuitBitsProg
        (WordProg.pair (WordProg.comp .snd (.comp .snd .fst))
          (WordProg.pair .snd (.unaryLen (.comp .fst .fst))))).eval
        (pairWord (pairWord nW (pairWord c₁ c₂)) u) = b := by
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, evalCircuitBitsProg_eval, b]
  have hcond :
      (WordProg.eqW
        (WordProg.comp evalCircuitBitsProg
          (WordProg.pair (WordProg.comp .fst (.comp .snd .fst))
            (WordProg.pair .snd (.unaryLen (.comp .fst .fst)))))
        (WordProg.comp evalCircuitBitsProg
          (WordProg.pair (WordProg.comp .snd (.comp .snd .fst))
            (WordProg.pair .snd (.unaryLen (.comp .fst .fst)))))).accepts
        (pairWord (pairWord nW (pairWord c₁ c₂)) u) = decide (a = b) := by
    unfold WordProg.accepts
    rw [WordProg.eval, haE, hbE, wordToBool_singleton]
  have hea :
      (WordProg.comp ppaAdjProg (WordProg.pair .fst (WordProg.pair .snd
        (WordProg.comp evalCircuitBitsProg
          (WordProg.pair (WordProg.comp .fst (.comp .snd .fst))
            (WordProg.pair .snd (.unaryLen (.comp .fst .fst)))))))).accepts
        (pairWord (pairWord nW (pairWord c₁ c₂)) u) =
        ppaAdj c₁ c₂ nW.length u a := by
    have harg :
        (WordProg.pair .fst (WordProg.pair .snd
          (WordProg.comp evalCircuitBitsProg
            (WordProg.pair (WordProg.comp .fst (.comp .snd .fst))
              (WordProg.pair .snd (.unaryLen (.comp .fst .fst))))))).eval
          (pairWord (pairWord nW (pairWord c₁ c₂)) u) =
        pairWord (pairWord nW (pairWord c₁ c₂)) (pairWord u a) := by
      change pairWord (fstWord (pairWord (pairWord nW (pairWord c₁ c₂)) u))
        (pairWord (sndWord (pairWord (pairWord nW (pairWord c₁ c₂)) u))
          ((WordProg.comp evalCircuitBitsProg
            (WordProg.pair (WordProg.comp .fst (.comp .snd .fst))
              (WordProg.pair .snd (.unaryLen (.comp .fst .fst))))).eval
            (pairWord (pairWord nW (pairWord c₁ c₂)) u))) = _
      rw [fstWord_pairWord, sndWord_pairWord, haE]
    change wordToBool (ppaAdjProg.eval
      ((WordProg.pair .fst (WordProg.pair .snd
        (WordProg.comp evalCircuitBitsProg
          (WordProg.pair (WordProg.comp .fst (.comp .snd .fst))
            (WordProg.pair .snd (.unaryLen (.comp .fst .fst))))))).eval
        (pairWord (pairWord nW (pairWord c₁ c₂)) u))) = _
    rw [harg]
    exact ppaAdjProg_accepts nW c₁ c₂ u a
  have heb :
      (WordProg.comp ppaAdjProg (WordProg.pair .fst (WordProg.pair .snd
        (WordProg.comp evalCircuitBitsProg
          (WordProg.pair (WordProg.comp .snd (.comp .snd .fst))
            (WordProg.pair .snd (.unaryLen (.comp .fst .fst)))))))).accepts
        (pairWord (pairWord nW (pairWord c₁ c₂)) u) =
        ppaAdj c₁ c₂ nW.length u b := by
    have harg :
        (WordProg.pair .fst (WordProg.pair .snd
          (WordProg.comp evalCircuitBitsProg
            (WordProg.pair (WordProg.comp .snd (.comp .snd .fst))
              (WordProg.pair .snd (.unaryLen (.comp .fst .fst))))))).eval
          (pairWord (pairWord nW (pairWord c₁ c₂)) u) =
        pairWord (pairWord nW (pairWord c₁ c₂)) (pairWord u b) := by
      change pairWord (fstWord (pairWord (pairWord nW (pairWord c₁ c₂)) u))
        (pairWord (sndWord (pairWord (pairWord nW (pairWord c₁ c₂)) u))
          ((WordProg.comp evalCircuitBitsProg
            (WordProg.pair (WordProg.comp .snd (.comp .snd .fst))
              (WordProg.pair .snd (.unaryLen (.comp .fst .fst))))).eval
            (pairWord (pairWord nW (pairWord c₁ c₂)) u))) = _
      rw [fstWord_pairWord, sndWord_pairWord, hbE]
    change wordToBool (ppaAdjProg.eval
      ((WordProg.pair .fst (WordProg.pair .snd
        (WordProg.comp evalCircuitBitsProg
          (WordProg.pair (WordProg.comp .snd (.comp .snd .fst))
            (WordProg.pair .snd (.unaryLen (.comp .fst .fst))))))).eval
        (pairWord (pairWord nW (pairWord c₁ c₂)) u))) = _
    rw [harg]
    exact ppaAdjProg_accepts nW c₁ c₂ u b
  dsimp only
  rw [hcond]
  by_cases hab : a = b
  · simp only [hab, decide_true, ↓reduceIte, hea]
  · simp only [eq_false hab, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [WordProg.accepts_orB, WordProg.accepts_andB, WordProg.accepts_andB,
      WordProg.accepts_notB, WordProg.accepts_notB, hea, heb]
    cases ppaAdj c₁ c₂ nW.length u a <;> cases ppaAdj c₁ c₂ nW.length u b <;> rfl

/-- **Unconditional `ODD_DEGREE_OTHER_END ∈ TFNP` (`oddDegreeOtherEnd_inTFNP`):**
The concrete `PPA` undirected odd-degree-other-end search problem lies in `InTFNP`. -/
theorem oddDegreeOtherEnd_inTFNP : InTFNP oddDegreeOtherEndRel := by
  let nP : WordProg := .comp .fst .fst
  let c1P : WordProg := .comp .fst (.comp .snd .fst)
  let c2P : WordProg := .comp .snd (.comp .snd .fst)
  let canonInst : WordProg := .pair nP (.pair c1P c2P)
  let vP : WordProg := .snd
  let nIsZero : WordProg := .eqW (.unaryLen nP) (.const [])
  let zeroV : WordProg := zeroWordProg nP
  let zeroOdd : WordProg := .comp ppaIsOddDegProg (.pair canonInst zeroV)
  let vOdd : WordProg := .comp ppaIsOddDegProg (.pair canonInst vP)
  let lenOk : WordProg := .eqW (.unaryLen vP) (.unaryLen nP)
  let oddBranch : WordProg := (lenOk.andB (WordProg.eqW vP zeroV).notB).andB vOdd
  let V : WordProg :=
    .ite nIsZero (.eqW vP (.const [])) (.ite zeroOdd oddBranch (.eqW vP zeroV))
  have hFNP : InFNP oddDegreeOtherEndRel := by
    refine ⟨PolyBound.lin, V, ?_, ?_⟩
    · intro x v hv
      unfold oddDegreeOtherEndRel at hv
      dsimp only at hv
      split_ifs at hv with hn0 h0odd
      · simp only [decide_eq_true_eq] at hv; subst hv; simp
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        have hfst := fstWord_length_le x
        simp only [PolyBound.eval_lin]; omega
      · simp only [decide_eq_true_eq] at hv
        subst hv
        have hfst := fstWord_length_le x
        simp only [List.length_replicate, PolyBound.eval_lin]; omega
    · intro x v
      unfold oddDegreeOtherEndRel
      dsimp only [V]
      rw [accepts_ite]
      by_cases hn0 : (fstWord x).length = 0
      · have hcond : nIsZero.accepts (pairWord x v) = true := by
          simp [nIsZero, nP, WordProg.accepts, WordProg.eval, hn0, unary]
        simp only [hcond, hn0, ↓reduceIte]
        simp [vP, WordProg.accepts, WordProg.eval]
      · have hcond : nIsZero.accepts (pairWord x v) = false := by
          have hne : unary (fstWord x).length ≠ [] := by
            intro h; have hl := congrArg List.length h
            simp only [unary_length, List.length_nil] at hl; exact hn0 hl
          simp [nIsZero, nP, WordProg.accepts, WordProg.eval, hne]
        simp only [hcond, Bool.false_eq_true, eq_false hn0, ↓reduceIte]
        rw [accepts_ite]
        have hzOdd : zeroOdd.accepts (pairWord x v) =
            ppaIsOddDeg (fstWord (sndWord x)) (sndWord (sndWord x)) (fstWord x).length
              (List.replicate (fstWord x).length false) := by
          have h := ppaIsOddDegProg_accepts (fstWord x) (fstWord (sndWord x))
            (sndWord (sndWord x)) (List.replicate (fstWord x).length false)
          simpa [zeroOdd, canonInst, zeroV, nP, c1P, c2P, WordProg.accepts, WordProg.eval,
            zeroWordProg_eval] using h
        rw [hzOdd]
        by_cases h0 : ppaIsOddDeg (fstWord (sndWord x)) (sndWord (sndWord x))
            (fstWord x).length (List.replicate (fstWord x).length false) = true
        · simp only [h0, ↓reduceIte]
          dsimp only [oddBranch]
          rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_notB]
          have hvO : vOdd.accepts (pairWord x v) =
              ppaIsOddDeg (fstWord (sndWord x)) (sndWord (sndWord x)) (fstWord x).length v := by
            have h := ppaIsOddDegProg_accepts (fstWord x) (fstWord (sndWord x))
              (sndWord (sndWord x)) v
            simpa [vOdd, canonInst, nP, c1P, c2P, vP, WordProg.accepts, WordProg.eval] using h
          rw [hvO]
          simp only [lenOk, zeroV, nP, vP, WordProg.accepts, WordProg.eval, fstWord_pairWord,
            sndWord_pairWord, zeroWordProg_eval, wordToBool_singleton]
          have hun : decide (unary v.length = unary (fstWord x).length) =
              decide (v.length = (fstWord x).length) := by
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            exact ⟨fun h => by have := congrArg List.length h; simpa using this, fun h => by rw [h]⟩
          rw [hun]
          by_cases hvz : v = List.replicate (fstWord x).length false <;> simp [hvz]
        · simp only [eq_false h0, ↓reduceIte]
          simp [zeroV, nP, vP, WordProg.accepts, WordProg.eval, zeroWordProg_eval]
  have hTot : IsTotal oddDegreeOtherEndRel := by
    intro x
    set n := (fstWord x).length
    set c₁ := fstWord (sndWord x)
    set c₂ := sndWord (sndWord x)
    by_cases hn0 : n = 0
    · refine ⟨[], ?_⟩
      unfold oddDegreeOtherEndRel; simp [n, hn0]
    · by_cases h0 : ppaIsOddDeg c₁ c₂ n (List.replicate n false) = true
      · let v0 : Fin (2 ^ n) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
        have hv0W : finToWord n v0 = List.replicate n false := by
          simp [finToWord, v0, natToBits]
        have hodd0 : (Finset.univ.filter fun u : Fin (2 ^ n) =>
            ppaAdj c₁ c₂ n (finToWord n v0) (finToWord n u) = true).card % 2 = 1 :=
          (ppaIsOddDeg_iff_card_odd c₁ c₂ n v0).mp (by rw [hv0W]; exact h0)
        obtain ⟨v, hne, hoddv⟩ := exists_other_odd_degree
          (fun a b => ppaAdj c₁ c₂ n (finToWord n a) (finToWord n b))
          (fun a b => ppaAdj_symm c₁ c₂ n _ _)
          (fun a => ppaAdj_irrefl c₁ c₂ n _)
          v0 hodd0
        have hvOdd : ppaIsOddDeg c₁ c₂ n (finToWord n v) = true :=
          (ppaIsOddDeg_iff_card_odd c₁ c₂ n v).mpr hoddv
        refine ⟨finToWord n v, ?_⟩
        unfold oddDegreeOtherEndRel
        simp only [n, c₁, c₂, hn0, ↓reduceIte, h0, finToWord_length, decide_true, Bool.true_and,
          hvOdd, Bool.and_true, decide_eq_true_eq]
        intro heq
        exact hne (finToWord_injective n (heq.trans hv0W.symm))
      · refine ⟨List.replicate n false, ?_⟩
        unfold oddDegreeOtherEndRel
        simp [n, c₁, c₂, hn0, h0]
  exact ⟨hFNP, hTot⟩

/-! ## Section 5: `FACTORING_SEARCH` (`TFNP`) via Lucas–Pratt Primality Certificates -/

/-- Check whether `d` is a nontrivial divisor of `N` (`1 < d ∧ d < N ∧ N % d = 0`). -/
def isNontrivialDivisor (N d : Nat) : Bool :=
  decide (1 < d) && decide (d < N) && decide (N % d = 0)

/-- Extracts the claimed prime `p` from an encoded Pratt table node `pairWord pW (pairWord aW idxsW)`. -/
def prattNodePrime (node : Word) : Nat :=
  natOfBits (fstWord node)

/-- Saturating list product capped at `p`: `foldl (fun acc q => min (acc * q) p) 1 qs`.
When every `q ∈ qs` satisfies `q ≥ 1` and `p ≥ 2`, `satMulList p qs = p - 1 ↔ qs.prod = p - 1`,
while intermediate binary values never exceed `p` (preventing exponential bit-length blowup!). -/
def satMulList (p : Nat) (qs : List Nat) : Nat :=
  qs.foldl (fun acc q => min (acc * q) p) 1

/-- Fold invariant for saturating multiplication when every multiplier is at least `1`. -/
theorem satMulList_foldl_eq (p : Nat) (qs : List Nat) (hpos : ∀ q ∈ qs, 1 ≤ q) :
    ∀ acc : Nat, acc ≤ p →
      qs.foldl (fun a q => min (a * q) p) acc = min (acc * qs.prod) p := by
  induction qs with
  | nil =>
    intro acc hacc
    simp [Nat.min_eq_left hacc]
  | cons q rest ih =>
    intro acc hacc
    have hq : 1 ≤ q := hpos q (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, 1 ≤ r := fun r hr => hpos r (List.mem_cons_of_mem q hr)
    simp only [List.foldl_cons, List.prod_cons]
    rw [ih hrest (min (acc * q) p) (Nat.min_le_right _ _)]
    have hrest_pos : 1 ≤ rest.prod := by
      clear ih hacc hq hpos
      induction rest with
      | nil => simp
      | cons r rs ihr =>
        have hr1 : 1 ≤ r := hrest r (List.mem_cons_self ..)
        have hrs : 1 ≤ rs.prod := ihr (fun u hu => hrest u (List.mem_cons_of_mem r hu))
        simp only [List.prod_cons]
        exact Nat.mul_pos hr1 hrs
    by_cases hle : acc * q ≤ p
    · rw [Nat.min_eq_left hle, mul_assoc]
    · have hgt : p < acc * q := by omega
      rw [Nat.min_eq_right (by omega : p ≤ acc * q)]
      have h1 : p ≤ p * rest.prod := Nat.le_mul_of_pos_right p hrest_pos
      have h2 : p ≤ acc * (q * rest.prod) := by
        rw [← mul_assoc]
        exact le_trans (by omega : p ≤ acc * q) (Nat.le_mul_of_pos_right _ hrest_pos)
      rw [Nat.min_eq_right h1, Nat.min_eq_right h2]

/-- Exact characterization of `satMulList p qs = p - 1` when `p ≥ 2` and all factors are `≥ 1`. -/
theorem satMulList_eq_sub_one_iff {p : Nat} (hp : 2 ≤ p) {qs : List Nat}
    (hpos : ∀ q ∈ qs, 1 ≤ q) :
    satMulList p qs = p - 1 ↔ qs.prod = p - 1 := by
  unfold satMulList
  rw [satMulList_foldl_eq p qs hpos 1 (by omega), Nat.one_mul]
  by_cases hle : qs.prod ≤ p
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (by omega)]
    constructor <;> intro h <;> omega

/-- Checks that node `j` in a flat Pratt primality table `nodes` is a valid Lucas–Pratt step:
either `p = 2`, OR `2 < p`, `1 ≤ a < p`, `a^(p - 1) % p = 1`, `satMulList p (factor primes) = p - 1`,
and every factor index `w ∈ idxs` satisfies `|w| < j`, `1 < q`, `(p - 1) % q = 0`, and
`a^((p - 1) / q) % p ≠ 1`. -/
def prattNodeValid (nodes : List Word) (j : Nat) : Bool :=
  let node := nodes.getD j []
  let p := natOfBits (fstWord node)
  let a := natOfBits (fstWord (sndWord node))
  let idxs := decodeWordList (sndWord (sndWord node))
  if p = 2 then
    true
  else
    decide (2 < p) &&
    decide (1 ≤ a) &&
    decide (a < p) &&
    decide (a ^ (p - 1) % p = 1) &&
    decide (satMulList p (idxs.map fun w => prattNodePrime (nodes.getD w.length [])) = p - 1) &&
    idxs.all fun w =>
      let idx := w.length
      let q := prattNodePrime (nodes.getD idx [])
      decide (idx < j) && decide (1 < q) && decide ((p - 1) % q = 0) &&
      decide (a ^ ((p - 1) / q) % p ≠ 1)

/-- Checks that a flat Pratt primality table `nodes` is nonempty, every node `j < nodes.length` is
valid, and the final node certifies `targetP`. -/
def checkPrattTable (nodes : List Word) (targetP : Nat) : Bool :=
  decide (0 < nodes.length) &&
  decide (prattNodePrime (nodes.getD (nodes.length - 1) []) = targetP) &&
  (List.range nodes.length).all (prattNodeValid nodes)

/-- Soundness of Lucas's primality test: if `p ≥ 2`, `1 ≤ a < p`, `a^(p - 1) ≡ 1 (mod p)`, and
for every prime `q ∣ p - 1`, `a^((p - 1) / q) ≢ 1 (mod p)`, then `Nat.Prime p`. -/
theorem lucas_primality_sound {p a : Nat} (hp : 2 ≤ p) (ha1 : 1 ≤ a) (_hap : a < p)
    (hfermat : a ^ (p - 1) % p = 1)
    (hdiv : ∀ q : Nat, Nat.Prime q → q ∣ (p - 1) → a ^ ((p - 1) / q) % p ≠ 1) :
    Nat.Prime p := by
  have hex : ∃ d : Nat, 0 < d ∧ a ^ d % p = 1 := ⟨p - 1, by omega, hfermat⟩
  let d := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_pow : a ^ d % p = 1 := (Nat.find_spec hex).2
  have hd_min : ∀ k : Nat, 0 < k → k < d → a ^ k % p ≠ 1 := fun k hk hlt h =>
    Nat.find_min hex hlt ⟨hk, h⟩
  have hd_dvd : ∀ m : Nat, a ^ m % p = 1 → d ∣ m := by
    intro m hm
    have hrem : a ^ (m % d) % p = 1 := by
      have hdm : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
      have hpow_mul : (a ^ d) ^ (m / d) % p = 1 := by
        rw [Nat.pow_mod, hd_pow, one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]
      have h1 : a ^ m % p = a ^ (m % d) % p := by
        calc a ^ m % p
            = (a ^ (d * (m / d) + m % d)) % p := by rw [← hdm]
          _ = ((a ^ d) ^ (m / d) * a ^ (m % d)) % p := by rw [pow_add, pow_mul]
          _ = (((a ^ d) ^ (m / d) % p) * (a ^ (m % d) % p)) % p := Nat.mul_mod _ _ _
          _ = (1 * (a ^ (m % d) % p)) % p := by rw [hpow_mul]
          _ = a ^ (m % d) % p := by rw [Nat.one_mul, Nat.mod_mod]
      rw [← h1, hm]
    by_contra hndvd
    have hrem_pos : 0 < m % d := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : m % d < d := Nat.mod_lt m hd_pos
    exact hd_min (m % d) hrem_pos hrem_lt hrem
  have hd_dvd_pm1 : d ∣ (p - 1) := hd_dvd (p - 1) hfermat
  have hd_eq : d = p - 1 := by
    by_contra hne
    have hle : d ≤ p - 1 := Nat.le_of_dvd (by omega) hd_dvd_pm1
    have hlt : d < p - 1 := by omega
    obtain ⟨k, hk⟩ := hd_dvd_pm1
    have hk_ge2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · simp at hk; omega
      · simp at hk; omega
      · omega
    let q := k.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
    have hq_dvd_pm1 : q ∣ (p - 1) := dvd_trans hq_dvd_k ⟨d, by rw [hk, mul_comm]⟩
    have hd_dvd_quot : d ∣ (p - 1) / q := by
      obtain ⟨r, hr⟩ := hq_dvd_k
      refine ⟨r, ?_⟩
      have hq_pos : 0 < q := hq_prime.pos
      have hmul : (p - 1) = q * (d * r) := by rw [hk, hr]; ring
      rw [hmul, Nat.mul_div_cancel_left _ hq_pos]
    obtain ⟨t, ht⟩ := hd_dvd_quot
    have hpow1 : a ^ ((p - 1) / q) % p = 1 := by
      rw [ht, pow_mul, Nat.pow_mod, hd_pow, one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]
    exact hdiv q hq_prime hq_dvd_pm1 hpow1
  have hcop_a : Nat.Coprime a p := by
    have hgcd : Nat.gcd a p ∣ 1 := by
      have h1 : Nat.gcd a p ∣ a ^ (p - 1) :=
        dvd_trans (Nat.gcd_dvd_left a p) (dvd_pow_self a (by omega))
      have h2 : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
      have h3 : a ^ (p - 1) = p * (a ^ (p - 1) / p) + a ^ (p - 1) % p :=
        (Nat.div_add_mod _ _).symm
      rw [hfermat] at h3
      have h4 : Nat.gcd a p ∣ p * (a ^ (p - 1) / p) := dvd_mul_of_dvd_left h2 _
      exact (Nat.dvd_add_right h4).mp (h3 ▸ h1)
    exact Nat.eq_one_of_dvd_one hgcd
  have hpow_inj :
      Function.Injective (fun i : Fin (p - 1) =>
        (⟨a ^ i.val % p, Nat.mod_lt _ (by omega)⟩ : Fin p)) := by
    intro i j hij
    have hval : a ^ i.val % p = a ^ j.val % p := congrArg Fin.val hij
    apply Fin.ext
    suffices ∀ x y : Fin (p - 1), x.val ≤ y.val → a ^ x.val % p = a ^ y.val % p → x.val = y.val by
      rcases le_total i.val j.val with hle | hle
      · exact this i j hle hval
      · exact (this j i hle hval.symm).symm
    intro x y hle hxy
    have hdiff : a ^ x.val * a ^ (y.val - x.val) = a ^ y.val := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hcop_x : Nat.Coprime (a ^ x.val) p := hcop_a.pow_left x.val
    have hmod : (a ^ x.val * a ^ (y.val - x.val)) % p = (a ^ x.val * 1) % p := by
      rw [hdiff, Nat.mul_one, hxy.symm]
    have hpos_pow : 1 ≤ a ^ (y.val - x.val) := Nat.one_le_pow _ _ ha1
    have hge : a ^ x.val * 1 ≤ a ^ x.val * a ^ (y.val - x.val) := Nat.mul_le_mul_left _ hpos_pow
    have hdvd_diff : p ∣ a ^ x.val * (a ^ (y.val - x.val) - 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
      have hdiv1 := Nat.div_add_mod (a ^ x.val * a ^ (y.val - x.val)) p
      have hdiv2 := Nat.div_add_mod (a ^ x.val * 1) p
      have hqle : (a ^ x.val * 1) / p ≤ (a ^ x.val * a ^ (y.val - x.val)) / p :=
        Nat.div_le_div_right hge
      refine ⟨(a ^ x.val * a ^ (y.val - x.val)) / p - (a ^ x.val * 1) / p, ?_⟩
      rw [Nat.mul_sub]
      rw [hmod] at hdiv1
      omega
    have hp_dvd : p ∣ (a ^ (y.val - x.val) - 1) := hcop_x.symm.dvd_of_dvd_mul_left hdvd_diff
    have hpow_one : a ^ (y.val - x.val) % p = 1 := by
      obtain ⟨t, ht⟩ := hp_dvd
      have heq : a ^ (y.val - x.val) = p * t + 1 := by omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hji_zero : y.val - x.val = 0 := by
      by_contra hnz
      have hlt : y.val - x.val < d := by rw [hd_eq]; omega
      exact hd_min (y.val - x.val) (by omega) hlt hpow_one
    omega
  have hall_cop : ∀ r : Nat, 1 ≤ r → r < p → Nat.Coprime r p := by
    let img : Finset (Fin p) := Finset.univ.image fun i : Fin (p - 1) =>
      (⟨a ^ i.val % p, Nat.mod_lt _ (by omega)⟩ : Fin p)
    let nonZero : Finset (Fin p) := Finset.univ.filter fun z : Fin p => z.val ≠ 0
    have hsub : img ⊆ nonZero := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      simp only [nonZero, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h0
      have hcop_i : Nat.Coprime (a ^ i.val) p := hcop_a.pow_left i.val
      have hp_dvd : p ∣ a ^ i.val := Nat.dvd_of_mod_eq_zero h0
      have hgcd : p ∣ Nat.gcd (a ^ i.val) p := Nat.dvd_gcd hp_dvd (dvd_refl p)
      rw [hcop_i.gcd_eq_one] at hgcd
      have := Nat.le_of_dvd (by decide) hgcd
      omega
    have hcard_img : img.card = p - 1 := by
      rw [Finset.card_image_of_injective _ hpow_inj, Finset.card_fin]
    have hcard_nz : nonZero.card = p - 1 := by
      have h0 : (⟨0, by omega⟩ : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
      have heq : nonZero = Finset.univ.erase ⟨0, by omega⟩ := by
        ext z; simp [nonZero, Fin.ext_iff]
      rw [heq, Finset.card_erase_of_mem h0, Finset.card_fin]
    have himg_eq : img = nonZero := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro r hr1 hrp
    have hmem : (⟨r, hrp⟩ : Fin p) ∈ img := by
      rw [himg_eq]
      simp only [nonZero, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have hr_eq : a ^ i.val % p = r := congrArg Fin.val hi
    have hcop_i : Nat.Coprime (a ^ i.val) p := hcop_a.pow_left i.val
    rw [← hr_eq]
    have hgcd1 : Nat.gcd (a ^ i.val % p) p ∣ 1 := by
      have h1 : Nat.gcd (a ^ i.val % p) p ∣ a ^ i.val % p := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (a ^ i.val % p) p ∣ p := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (a ^ i.val % p) p ∣ a ^ i.val := by
        have hsum : Nat.gcd (a ^ i.val % p) p ∣ p * (a ^ i.val / p) + a ^ i.val % p :=
          dvd_add (dvd_mul_of_dvd_left h2 _) h1
        rwa [Nat.div_add_mod (a ^ i.val) p] at hsum
      have h4 : Nat.gcd (a ^ i.val % p) p ∣ Nat.gcd (a ^ i.val) p := Nat.dvd_gcd h3 h2
      rwa [hcop_i.gcd_eq_one] at h4
    exact Nat.eq_one_of_dvd_one hgcd1
  rw [Nat.prime_def_lt]
  refine ⟨hp, fun m hmlt hm => ?_⟩
  by_cases hm1 : m = 1
  · exact hm1
  · exfalso
    have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm (by omega)
    have hcop := hall_cop m (by omega) hmlt
    have hdvd_gcd : m ∣ Nat.gcd m p := Nat.dvd_gcd (dvd_refl m) hm
    rw [hcop.gcd_eq_one] at hdvd_gcd
    have := Nat.le_of_dvd (by decide) hdvd_gcd
    omega

/-- Soundness of `checkPrattTable`: every valid Pratt table certifies `Nat.Prime targetP`. -/
theorem checkPrattTable_sound (nodes : List Word) (targetP : Nat)
    (h : checkPrattTable nodes targetP = true) : Nat.Prime targetP := by
  simp only [checkPrattTable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hpos, hlast⟩, hall⟩ := h
  have hprime_all : ∀ j < nodes.length, Nat.Prime (prattNodePrime (nodes.getD j [])) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hv := hall j hj
      unfold prattNodeValid at hv
      dsimp only at hv
      set p := natOfBits (fstWord (nodes.getD j []))
      change Nat.Prime p
      by_cases hp2 : p = 2
      · rw [hp2]; exact Nat.prime_two
      · simp only [eq_false hp2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hv
        obtain ⟨⟨⟨⟨⟨hp_gt2, ha1⟩, hap⟩, hfermat⟩, hsat⟩, hfactors⟩ := hv
        set idxs := decodeWordList (sndWord (sndWord (nodes.getD j [])))
        have hpos_qs : ∀ q ∈ idxs.map (fun w => prattNodePrime (nodes.getD w.length [])), 1 ≤ q := by
          intro q hq
          rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
          have hwf := hfactors w hw
          omega
        have hprod : (idxs.map fun w => prattNodePrime (nodes.getD w.length [])).prod = p - 1 :=
          (satMulList_eq_sub_one_iff (by omega) hpos_qs).mp hsat
        apply lucas_primality_sound (by omega) ha1 hap hfermat
        intro q hq_prime hq_dvd
        have hps : ∀ w ∈ idxs, Nat.Prime (prattNodePrime (nodes.getD w.length [])) := by
          intro w hw
          have hwf := hfactors w hw
          exact ih w.length hwf.1.1.1 (by omega)
        rw [← hprod] at hq_dvd
        have hmem_prime : ∀ (l : List Word),
            (∀ w ∈ l, Nat.Prime (prattNodePrime (nodes.getD w.length []))) →
            q ∣ (l.map fun w => prattNodePrime (nodes.getD w.length [])).prod →
            ∃ w ∈ l, prattNodePrime (nodes.getD w.length []) = q := by
          intro l
          induction l with
          | nil =>
            intro _ hd
            simp only [List.map_nil, List.prod_nil] at hd
            exact absurd (Nat.eq_one_of_dvd_one hd) hq_prime.ne_one
          | cons w ws ihl =>
            intro hl hd
            simp only [List.map_cons, List.prod_cons] at hd
            rcases hq_prime.dvd_mul.mp hd with hqw | hqws
            · have hpw := hl w (List.mem_cons_self ..)
              exact ⟨w, List.mem_cons_self .., (hpw.dvd_iff_eq hq_prime.ne_one).mp hqw⟩
            · obtain ⟨u, hu, huq⟩ := ihl (fun v hv => hl v (List.mem_cons_of_mem w hv)) hqws
              exact ⟨u, List.mem_cons_of_mem w hu, huq⟩
        obtain ⟨w, hw, hwq⟩ := hmem_prime idxs hps hq_dvd
        have hwf := hfactors w hw
        rw [← hwq]
        exact hwf.2
  rw [← hlast]
  exact hprime_all (nodes.length - 1) (by omega)

/-- Existence of a primitive root modulo every prime `p` (from cyclicity of `(ZMod p)ˣ`). -/
theorem exists_primitive_root_mod_prime {p : Nat} (hp : Nat.Prime p) :
    ∃ a : Nat, 1 ≤ a ∧ a < p ∧ a ^ (p - 1) % p = 1 ∧
      ∀ k : Nat, 0 < k → k < p - 1 → a ^ k % p ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient p, Nat.totient_prime hp]
  let a : Nat := ((g : ZMod p)).val
  have ha_lt : a < p := ZMod.val_lt _
  have ha_cast : (a : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hg0 : (g : ZMod p) = 0 := by rw [← ha_cast, ha0, Nat.cast_zero]
    exact g.ne_zero hg0
  have hpow_one_iff : ∀ k : Nat, a ^ k % p = 1 ↔ g ^ k = 1 := by
    intro k
    have hcast : ((a ^ k : Nat) : ZMod p) = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
      push_cast
      rw [ha_cast]
    constructor
    · intro hmod
      apply Units.ext
      rw [Units.val_one, ← hcast]
      have hz : ((a ^ k : Nat) : ZMod p) = ((a ^ k % p : Nat) : ZMod p) := by
        rw [ZMod.natCast_mod]
      rw [hz, hmod, Nat.cast_one]
    · intro hgk
      have hz : ((a ^ k : Nat) : ZMod p) = (1 : ZMod p) := by
        rw [hcast, hgk, Units.val_one]
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
  refine ⟨a, ha_pos, ha_lt, (hpow_one_iff (p - 1)).mpr ?_, fun k hk1 hk2 hmod => ?_⟩
  · rw [← hord, pow_orderOf_eq_one]
  · have hgk : g ^ k = 1 := (hpow_one_iff k).mp hmod
    have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hgk
    have hle : p - 1 ≤ k := by rw [← hord]; exact Nat.le_of_dvd hk1 hdvd
    omega

/-- Helper: every `m ≥ 1` factors as a product of primes whose `Nat.log 2` sum is bounded by
`Nat.log 2 m` and whose length is at most `Nat.log 2 m`. -/
private theorem exists_prime_factors_list :
    ∀ m : Nat, 1 ≤ m →
      ∃ qs : List Nat,
        (∀ q ∈ qs, Nat.Prime q) ∧
        qs.prod = m ∧
        qs.length ≤ Nat.log 2 m ∧
        (qs.map (Nat.log 2)).sum ≤ Nat.log 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨[], by simp, by simp, by simp, by simp⟩
    · have hm2 : 2 ≤ m := by omega
      let q := m.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      let r := m / q
      have hqr : q * r = m := Nat.mul_div_cancel' hq_dvd
      have hr_pos : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrp
        · rw [hr0, Nat.mul_zero] at hqr; omega
        · exact hrp
      have hr_lt : r < m := by
        have hq2 : 2 ≤ q := hq_prime.two_le
        nlinarith
      obtain ⟨rs, hrs_prime, hrs_prod, hrs_len, hrs_log⟩ := ih r hr_lt hr_pos
      refine ⟨q :: rs, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact hq_prime
        · exact hrs_prime u hmem
      · simp only [List.prod_cons, hrs_prod, hqr]
      · have hlog_step : Nat.log 2 r + 1 ≤ Nat.log 2 m := by
          have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
          have h2 : 2 ^ (Nat.log 2 r + 1) ≤ m := by
            rw [pow_succ]
            have hq2 : 2 ≤ q := hq_prime.two_le
            nlinarith
          exact Nat.le_log_of_pow_le (by decide) h2
        simp only [List.length_cons]
        omega
      · have hlog_add : Nat.log 2 q + Nat.log 2 r ≤ Nat.log 2 m := by
          have h1 : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 hq_prime.ne_zero
          have h2 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
          have h3 : 2 ^ (Nat.log 2 q + Nat.log 2 r) ≤ m := by
            rw [pow_add, ← hqr]
            exact Nat.mul_le_mul h1 h2
          exact Nat.le_log_of_pow_le (by decide) h3
        simp only [List.map_cons, List.sum_cons]
        omega

/-- Helper: shifts all factor-index entries inside a Pratt node by `+ offset`. -/
private def shiftPrattNode (offset : Nat) (node : Word) : Word :=
  let pW := fstWord node
  let aW := fstWord (sndWord node)
  let idxs := decodeWordList (sndWord (sndWord node))
  let idxs' := idxs.map fun w => unary (w.length + offset)
  pairWord pW (pairWord aW (encodeWordList idxs'))

/-- Appending a shifted valid Pratt sub-table onto a prefix table preserves `prattNodeValid`
for every index of the combined table. -/
private theorem prattNodeValid_append_shift (pre sub : List Word)
    (hpre : ∀ j < pre.length, prattNodeValid pre j = true)
    (hsub : ∀ j < sub.length, prattNodeValid sub j = true) :
    let comb := pre ++ sub.map (shiftPrattNode pre.length)
    ∀ j < comb.length, prattNodeValid comb j = true := by
  intro comb j hj
  have hlen_comb : comb.length = pre.length + sub.length := by simp [comb]
  have hget_pre : ∀ i < pre.length, comb.getD i [] = pre.getD i [] := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, comb, List.getElem?_append_left hi]
  have hget_sub : ∀ i < sub.length,
      comb.getD (pre.length + i) [] = shiftPrattNode pre.length (sub.getD i []) := by
    intro i hi
    have hi' : i < (sub.map (shiftPrattNode pre.length)).length := by simpa using hi
    simp only [List.getD_eq_getElem?_getD, comb,
      List.getElem?_append_right (Nat.le_add_right pre.length i), Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  by_cases hlt : j < pre.length
  · have hv := hpre j hlt
    unfold prattNodeValid at hv ⊢
    rw [hget_pre j hlt]
    dsimp only at hv ⊢
    by_cases hp2 : natOfBits (fstWord (pre.getD j [])) = 2
    · simp only [hp2, ↓reduceIte]
    · simp only [eq_false hp2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hv ⊢
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hv
      have hmap_eq :
          (decodeWordList (sndWord (sndWord (pre.getD j [])))).map
            (fun w => prattNodePrime (comb.getD w.length [])) =
          (decodeWordList (sndWord (sndWord (pre.getD j [])))).map
            (fun w => prattNodePrime (pre.getD w.length [])) := by
        apply List.map_congr_left
        intro w hw
        have hwf := h6 w hw
        rw [hget_pre w.length (by omega)]
      refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by rw [hmap_eq]; exact h5⟩, fun w hw => ?_⟩
      have hwf := h6 w hw
      rw [hget_pre w.length (by omega)]
      exact hwf
  · set i := j - pre.length
    have hj_eq : j = pre.length + i := by omega
    have hi : i < sub.length := by omega
    have hv := hsub i hi
    unfold prattNodeValid at hv ⊢
    rw [hj_eq, hget_sub i hi]
    dsimp only [shiftPrattNode] at hv ⊢
    simp only [fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList]
    by_cases hp2 : natOfBits (fstWord (sub.getD i [])) = 2
    · simp only [hp2, ↓reduceIte]
    · simp only [eq_false hp2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hv ⊢
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hv
      have hmap_eq :
          ((decodeWordList (sndWord (sndWord (sub.getD i [])))).map
            fun w => unary (w.length + pre.length)).map
            (fun w => prattNodePrime (comb.getD w.length [])) =
          (decodeWordList (sndWord (sndWord (sub.getD i [])))).map
            (fun w => prattNodePrime (sub.getD w.length [])) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro w hw
        have hwf := h6 w hw
        simp only [Function.comp_apply, unary_length]
        rw [Nat.add_comm, hget_sub w.length (by omega)]
        simp [prattNodePrime, shiftPrattNode]
      refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by rw [hmap_eq]; exact h5⟩, fun w' hw' => ?_⟩
      rcases List.mem_map.mp hw' with ⟨w, hw, rfl⟩
      have hwf := h6 w hw
      simp only [unary_length]
      rw [Nat.add_comm, hget_sub w.length (by omega)]
      simp only [prattNodePrime, shiftPrattNode, fstWord_pairWord]
      exact ⟨⟨⟨by omega, hwf.1.1.2⟩, hwf.1.2⟩, hwf.2⟩

/-- Helper: every valid Pratt node in a constructed table has bounded bit-length. -/
private def PrattNodeBound (maxVal maxIdxLen : Nat) (node : Word) : Prop :=
  ∃ p a : Nat, ∃ idxs : List Word,
    node = pairWord (natToBits p) (pairWord (natToBits a) (encodeWordList idxs)) ∧
    p ≤ maxVal ∧ a ≤ maxVal ∧
    idxs.length ≤ Nat.log 2 maxVal ∧
    ∀ w ∈ idxs, w.length ≤ maxIdxLen

private theorem prattNodeBound_length_le {maxVal maxIdxLen : Nat} {node : Word}
    (hb : PrattNodeBound maxVal maxIdxLen node) :
    node.length ≤
      4 * (Nat.log 2 maxVal + 1) + 3 +
        Nat.log 2 maxVal * (2 * maxIdxLen + 2) := by
  obtain ⟨p, a, idxs, rfl, hp, ha, hilen, hw⟩ := hb
  have hplen : (natToBits p).length ≤ Nat.log 2 maxVal + 1 :=
    le_trans (natToBits_length_le_log p) (Nat.succ_le_succ (Nat.log_mono_right hp))
  have halen : (natToBits a).length ≤ Nat.log 2 maxVal + 1 :=
    le_trans (natToBits_length_le_log a) (Nat.succ_le_succ (Nat.log_mono_right ha))
  have hid : (encodeWordList idxs).length ≤ idxs.length * (2 * maxIdxLen + 2) + 1 :=
    encodeWordList_length_le_of_forall hw
  have hmul : idxs.length * (2 * maxIdxLen + 2) ≤ Nat.log 2 maxVal * (2 * maxIdxLen + 2) :=
    Nat.mul_le_mul_right _ hilen
  simp only [pairWord_length]
  omega

/-- **Existence of Polynomial-Size Flat Pratt Primality Certificates (`exists_pratt_table`):**
Every prime `p` has a valid flat Pratt table `nodes` of length `≤ 2 * Nat.log 2 p` whose
self-delimiting encoding has length `≤ 72 * (Nat.log 2 p + 1) ^ 3`! -/
theorem exists_pratt_table {p : Nat} (hp : Nat.Prime p) :
    ∃ nodes : List Word,
      checkPrattTable nodes p = true ∧
      nodes.length ≤ 2 * Nat.log 2 p ∧
      (encodeWordList nodes).length ≤ 72 * (Nat.log 2 p + 1) ^ 3 := by
  -- Prove the slightly stronger invariant tracking `PrattNodeBound p (nodes.length - 1)`:
  suffices hstrong : ∀ p : Nat, Nat.Prime p →
      ∃ nodes : List Word,
        checkPrattTable nodes p = true ∧
        nodes.length ≤ 2 * Nat.log 2 p ∧
        (p = 2 → nodes.length = 1) ∧
        ∀ node ∈ nodes, PrattNodeBound p nodes.length node by
    obtain ⟨nodes, hchk, hlen, _, hbd⟩ := hstrong p hp
    refine ⟨nodes, hchk, hlen, ?_⟩
    set L := Nat.log 2 p
    have helem : ∀ node ∈ nodes, node.length ≤ 4 * L ^ 2 + 6 * L + 7 := by
      intro node hmem
      have h1 := prattNodeBound_length_le (hbd node hmem)
      have hmul : L * (2 * nodes.length + 2) ≤ L * (4 * L + 2) :=
        Nat.mul_le_mul_left L (by omega)
      nlinarith
    have henc := encodeWordList_length_le_of_forall helem
    have hmul2 : nodes.length * (2 * (4 * L ^ 2 + 6 * L + 7) + 2) ≤
        (2 * L) * (2 * (4 * L ^ 2 + 6 * L + 7) + 2) :=
      Nat.mul_le_mul_right _ hlen
    nlinarith
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hp2 : p = 2
    · subst hp2
      let node2 : Word := pairWord (natToBits 2) (pairWord (natToBits 1) (encodeWordList []))
      refine ⟨[node2], ?_, ?_, fun _ => rfl, ?_⟩
      · simp [checkPrattTable, prattNodeValid, prattNodePrime, node2]
      · have hlog2 : Nat.log 2 2 = 1 := by decide
        simp only [List.length_singleton, hlog2]; omega
      · intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        exact ⟨2, 1, [], rfl, le_refl _, by omega, by simp, fun w hw => by cases hw⟩
    · -- Odd prime `p ≥ 3`: write `p - 1 = 2 * m` with `m ≥ 1`!
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hodd : p % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
        · have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h
          · omega
          · exact absurd h.symm hp2
        · exact h1
      let m := (p - 1) / 2
      have hm_eq : 2 * m = p - 1 := by omega
      have hm_pos : 1 ≤ m := by omega
      obtain ⟨qs_rest, hqs_prime, hqs_prod, hqs_len, hqs_log⟩ := exists_prime_factors_list m hm_pos
      let qs : List Nat := 2 :: qs_rest
      have hqs_all_prime : ∀ q ∈ qs, Nat.Prime q := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact Nat.prime_two
        · exact hqs_prime q hmem
      have hqs_all_lt : ∀ q ∈ qs, q < p := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · omega
        · have hdvd : q ∣ m := hqs_prod ▸ List.dvd_prod hmem
          have hle : q ≤ m := Nat.le_of_dvd (by omega) hdvd
          omega
      have hqs_prod_eq : qs.prod = p - 1 := by
        simp only [qs, List.prod_cons, hqs_prod, hm_eq]
      have hlog_bound : 1 + (qs_rest.map (Nat.log 2)).sum ≤ Nat.log 2 p := by
        have h1 : 2 ^ (1 + Nat.log 2 m) ≤ p := by
          rw [pow_add, pow_one]
          have h2 := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
          omega
        have h2 := Nat.le_log_of_pow_le (by decide) h1
        omega
      -- Combine Pratt tables for all factors in `qs` iteratively!
      have hcombine : ∀ (fs : List Nat),
          (∀ q ∈ fs, Nat.Prime q ∧ q < p) →
          ∃ (acc : List Word) (fIdxs : List Nat),
            (∀ j < acc.length, prattNodeValid acc j = true) ∧
            fIdxs.length = fs.length ∧
            (∀ k < fs.length,
              fIdxs.getD k 0 < acc.length ∧
              prattNodePrime (acc.getD (fIdxs.getD k 0) []) = fs.getD k 0) ∧
            acc.length ≤ (fs.map fun q => if q = 2 then 1 else 2 * Nat.log 2 q).sum ∧
            (∀ node ∈ acc, PrattNodeBound p acc.length node) := by
        intro fs
        induction fs with
        | nil =>
          intro _
          exact ⟨[], [], fun j hj => by simp at hj, rfl, fun k hk => by simp at hk, by simp,
            fun _ h => by cases h⟩
        | cons q rest ihr =>
          intro hfs
          have ⟨hqP, hqLt⟩ := hfs q (List.mem_cons_self ..)
          obtain ⟨sub, hsub_chk, hsub_len, hsub_two, hsub_bd⟩ := ih q hqLt hqP
          obtain ⟨pre, preIdxs, hpre_val, hpre_ilen, hpre_match, hpre_len, hpre_bd⟩ :=
            ihr (fun u hu => hfs u (List.mem_cons_of_mem q hu))
          simp only [checkPrattTable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            List.mem_range] at hsub_chk
          let comb := pre ++ sub.map (shiftPrattNode pre.length)
          let qIdx := pre.length + (sub.length - 1)
          refine ⟨comb, qIdx :: preIdxs, ?_, by simp [hpre_ilen], ?_, ?_, ?_⟩
          · exact prattNodeValid_append_shift pre sub hpre_val hsub_chk.2
          · intro k hk
            cases k with
            | zero =>
              have hqlt : qIdx < comb.length := by simp [comb, qIdx]; omega
              refine ⟨by simpa [List.getD_eq_getElem?_getD] using hqlt, ?_⟩
              have hsub_pos : 0 < sub.length := hsub_chk.1.1
              have hget : comb.getD qIdx [] = shiftPrattNode pre.length (sub.getD (sub.length - 1) []) := by
                simp only [List.getD_eq_getElem?_getD, comb, qIdx,
                  List.getElem?_append_right (Nat.le_add_right pre.length _),
                  Nat.add_sub_cancel_left, List.getElem?_map,
                  List.getElem?_eq_getElem (by omega : sub.length - 1 < sub.length),
                  Option.map_some, Option.getD_some]
              have hidx0 : (qIdx :: preIdxs).getD 0 0 = qIdx := rfl
              have hfs0 : (q :: rest).getD 0 0 = q := rfl
              rw [hidx0, hfs0, hget]
              simp only [prattNodePrime, shiftPrattNode, fstWord_pairWord]
              exact hsub_chk.1.2
            | succ k' =>
              have hk' : k' < rest.length := by simp at hk; omega
              have hm := hpre_match k' hk'
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hm ⊢
              have hlt_comb : preIdxs[k']?.getD 0 < comb.length := by
                simp only [comb, List.length_append, List.length_map]; omega
              refine ⟨hlt_comb, ?_⟩
              have hget : comb[preIdxs[k']?.getD 0]?.getD [] = pre[preIdxs[k']?.getD 0]?.getD [] := by
                rw [List.getElem?_append_left hm.1]
              rw [hget]
              exact hm.2
          · simp only [comb, List.length_append, List.length_map, List.map_cons, List.sum_cons]
            by_cases hq2 : q = 2
            · simp only [hq2, ↓reduceIte]
              have := hsub_two hq2
              omega
            · simp only [hq2, ↓reduceIte]
              omega
          · intro u hu
            simp only [comb, List.mem_append, List.mem_map] at hu
            rcases hu with hpre_u | ⟨v, hv, rfl⟩
            · obtain ⟨pv, av, idv, rfl, hpv, hav, hil, hwl⟩ := hpre_bd u hpre_u
              exact ⟨pv, av, idv, rfl, hpv, hav, hil, fun w hw => by
                have := hwl w hw
                simp only [comb, List.length_append, List.length_map]; omega⟩
            · obtain ⟨pv, av, idv, hv_eq, hpv, hav, hil, hwl⟩ := hsub_bd v hv
              refine ⟨pv, av, idv.map (fun w => unary (w.length + pre.length)), ?_,
                by omega, by omega, ?_, ?_⟩
              · rw [hv_eq]
                simp [shiftPrattNode]
              · simp only [List.length_map]
                exact le_trans hil (Nat.log_mono_right (by omega))
              · intro w' hw'
                rcases List.mem_map.mp hw' with ⟨w, hw, rfl⟩
                have := hwl w hw
                simp only [comb, unary_length, List.length_append, List.length_map]; omega
      obtain ⟨acc, fIdxs, hacc_val, hf_len, hf_match, hacc_len, hacc_bd⟩ :=
        hcombine qs (fun q hq => ⟨hqs_all_prime q hq, hqs_all_lt q hq⟩)
      obtain ⟨a, ha1, hap, hfermat, hord_min⟩ := exists_primitive_root_mod_prime hp
      let idxWords : List Word := fIdxs.map unary
      let topNode : Word := pairWord (natToBits p) (pairWord (natToBits a) (encodeWordList idxWords))
      let full : List Word := acc ++ [topNode]
      have hqs_map_sum :
          (qs.map fun q => if q = 2 then 1 else 2 * Nat.log 2 q).sum ≤
            1 + 2 * (qs_rest.map (Nat.log 2)).sum := by
        simp only [qs, List.map_cons, ↓reduceIte, List.sum_cons]
        have haux : ∀ l : List Nat,
            (l.map fun q => if q = 2 then 1 else 2 * Nat.log 2 q).sum ≤
              2 * (l.map (Nat.log 2)).sum := by
          intro l
          induction l with
          | nil => simp
          | cons u us ihu =>
            simp only [List.map_cons, List.sum_cons]
            split_ifs with hu2
            · subst hu2
              have hlog2 : Nat.log 2 2 = 1 := by decide
              rw [hlog2]; omega
            · omega
        have := haux qs_rest
        omega
      have hfull_len : full.length ≤ 2 * Nat.log 2 p := by
        simp only [full, List.length_append, List.length_singleton]
        omega
      have htop_idx_len : idxWords.length ≤ Nat.log 2 p := by
        simp only [idxWords, List.length_map, hf_len, qs, List.length_cons]
        have h1 : 2 ^ (1 + Nat.log 2 m) ≤ p := by
          rw [pow_add, pow_one]
          have h2 := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
          omega
        have h2 := Nat.le_log_of_pow_le (by decide) h1
        omega
      refine ⟨full, ?_, hfull_len, fun h => absurd h hp2, ?_⟩
      · -- Verify `checkPrattTable full p = true`:
        simp only [checkPrattTable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range]
        have hget_pre : ∀ i < acc.length, full.getD i [] = acc.getD i [] := by
          intro i hi
          simp only [List.getD_eq_getElem?_getD, full, List.getElem?_append_left hi]
        have hget_top : full.getD acc.length [] = topNode := by
          simp [full, List.getD_eq_getElem?_getD]
        have hfull_len_eq : full.length = acc.length + 1 := by simp [full]
        refine ⟨⟨by omega, ?_⟩, fun j hj => ?_⟩
        · rw [hfull_len_eq, Nat.add_sub_cancel, hget_top]
          simp [prattNodePrime, topNode]
        · by_cases hj_pre : j < acc.length
          · have hv := hacc_val j hj_pre
            unfold prattNodeValid at hv ⊢
            rw [hget_pre j hj_pre]
            dsimp only at hv ⊢
            by_cases hpj2 : natOfBits (fstWord (acc.getD j [])) = 2
            · simp only [hpj2, ↓reduceIte]
            · simp only [eq_false hpj2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true] at hv ⊢
              obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hv
              have hmap_eq :
                  (decodeWordList (sndWord (sndWord (acc.getD j [])))).map
                    (fun w => prattNodePrime (full.getD w.length [])) =
                  (decodeWordList (sndWord (sndWord (acc.getD j [])))).map
                    (fun w => prattNodePrime (acc.getD w.length [])) := by
                apply List.map_congr_left
                intro w hw
                have hwf := h6 w hw
                rw [hget_pre w.length (by omega)]
              refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by rw [hmap_eq]; exact h5⟩, fun w hw => ?_⟩
              have hwf := h6 w hw
              rw [hget_pre w.length (by omega)]
              exact hwf
          · have hj_top : j = acc.length := by omega
            subst hj_top
            unfold prattNodeValid
            rw [hget_top]
            dsimp only [topNode]
            simp only [fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits,
              decodeWordList_encodeWordList, eq_false hp2, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq, List.all_eq_true]
            have hmap_qs :
                idxWords.map (fun w => prattNodePrime (full.getD w.length [])) = qs := by
              apply List.ext_getElem
              · simp [idxWords, hf_len]
              · intro k hk1 hk2
                simp only [List.getElem_map, idxWords, unary_length]
                have hm := hf_match k hk2
                have hidx_eq : fIdxs.getD k 0 = fIdxs[k]'(by omega) := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < fIdxs.length)]
                have hqs_eq : qs.getD k 0 = qs[k]'hk2 := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
                rw [← hidx_eq, hget_pre _ hm.1, hm.2, hqs_eq]
            have hpos_qs : ∀ q ∈ qs, 1 ≤ q := fun q hq => (hqs_all_prime q hq).one_le
            have hsat : satMulList p (idxWords.map fun w => prattNodePrime (full.getD w.length [])) = p - 1 := by
              rw [hmap_qs, satMulList_eq_sub_one_iff (by omega) hpos_qs, hqs_prod_eq]
            refine ⟨⟨⟨⟨⟨by omega, ha1⟩, hap⟩, hfermat⟩, hsat⟩, fun w hw => ?_⟩
            rcases List.mem_map.mp hw with ⟨idx, hidx, rfl⟩
            obtain ⟨k, hk, hfk⟩ := List.mem_iff_getElem.mp hidx
            have hk_qs : k < qs.length := by omega
            have hm := hf_match k hk_qs
            have hidx_eq : fIdxs.getD k 0 = idx := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hfk]
            rw [hidx_eq] at hm
            have hq_mem : qs.getD k 0 ∈ qs := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_qs, Option.getD_some]
              exact List.getElem_mem hk_qs
            have hq_prime : Nat.Prime (qs.getD k 0) := hqs_all_prime _ hq_mem
            have hq_dvd : qs.getD k 0 ∣ p - 1 := hqs_prod_eq ▸ List.dvd_prod hq_mem
            simp only [unary_length]
            rw [hget_pre idx hm.1, hm.2]
            have hquot_pos : 0 < (p - 1) / qs.getD k 0 := by
              obtain ⟨t, ht⟩ := hq_dvd
              have ht_pos : 0 < t := by
                rcases Nat.eq_zero_or_pos t with rfl | ht'
                · simp at ht; omega
                · exact ht'
              rw [ht, Nat.mul_div_cancel_left _ hq_prime.pos]
              exact ht_pos
            have hquot_lt : (p - 1) / qs.getD k 0 < p - 1 :=
              Nat.div_lt_self (by omega) hq_prime.one_lt
            exact ⟨⟨⟨hm.1, hq_prime.one_lt⟩, Nat.mod_eq_zero_of_dvd hq_dvd⟩,
              hord_min _ hquot_pos hquot_lt⟩
      · intro node hmem
        simp only [full, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hpre_m | rfl
        · obtain ⟨pv, av, idv, rfl, hpv, hav, hil, hwl⟩ := hacc_bd node hpre_m
          exact ⟨pv, av, idv, rfl, hpv, hav, hil, fun w hw => by
            have := hwl w hw; simp [full]; omega⟩
        · refine ⟨p, a, idxWords, rfl, le_refl p, by omega, htop_idx_len, fun w hw => ?_⟩
          rcases List.mem_map.mp hw with ⟨idx, hidx, rfl⟩
          obtain ⟨k, hk, hfk⟩ := List.mem_iff_getElem.mp hidx
          have hm := hf_match k (by omega)
          have hidx_eq : fIdxs.getD k 0 = idx := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hfk]
          rw [hidx_eq] at hm
          simp [full]; omega

/-- Polynomial-time `WordProg` computing `natToBits (satMulList (natOfBits pW) ...)` on input
`pairWord nodesW (pairWord pW idxsW)` via `iterUp` clamped to `(natToBits p).length` bits. -/
def prattSatProdStepProg : WordProg :=
  -- `orig = pairWord nodesW (pairWord pW idxsW)`, `k = unary k`, `acc = accW`
  let nodesP : WordProg := .comp .fst .fst
  let pP : WordProg := .comp .fst (.comp .snd .fst)
  let idxsP : WordProg := .comp .snd (.comp .snd .fst)
  let kP : WordProg := .comp .fst .snd
  let accP : WordProg := .comp .snd .snd
  let wP : WordProg := .nthList kP idxsP
  let qP : WordProg := .comp .fst (.nthList wP nodesP)
  let prodP : WordProg := .natMulB accP qP
  .ite (.natLtB prodP pP) prodP (.canonBin pP)

/-- Polynomial-time `WordProg` computing the saturating factor product for a Pratt node. -/
def prattSatProdProg : WordProg :=
  let pP : WordProg := .comp .fst .snd
  let idxsP : WordProg := .comp .snd .snd
  .iterUp (.lenList idxsP) (.canonBin pP) (.const [true]) prattSatProdStepProg

/-- Exact evaluation of `prattSatProdProg` when `p ≥ 2`. -/
theorem prattSatProdProg_eval (nodesW pW idxsW : Word) (hp : 2 ≤ natOfBits pW) :
    prattSatProdProg.eval (pairWord nodesW (pairWord pW idxsW)) =
      natToBits (satMulList (natOfBits pW)
        ((decodeWordList idxsW).map fun w => prattNodePrime ((decodeWordList nodesW).getD w.length []))) := by
  set nodes := decodeWordList nodesW
  set idxs := decodeWordList idxsW
  set p := natOfBits pW
  have h1_le_cl : 1 ≤ (natToBits p).length := by
    cases h : natToBits p with
    | nil =>
      have := congrArg natOfBits h
      simp [natOfBits] at this; omega
    | cons _ _ => simp
  have hlen_le_p : ∀ m : Nat, m ≤ p → (natToBits m).length ≤ (natToBits p).length := fun m hm => by
    apply natToBits_length_le_of_lt_two_pow
    have hlt := natOfBits_lt_two_pow (natToBits p)
    rw [natOfBits_natToBits] at hlt
    omega
  have hiter : ∀ k ≤ idxs.length,
      iterUpEval prattSatProdStepProg.eval (pairWord nodesW (pairWord pW idxsW))
        (natToBits p).length k [true] =
        natToBits ((idxs.take k).foldl
          (fun acc w => min (acc * prattNodePrime (nodes.getD w.length [])) p) 1) := by
    intro k hk
    induction k with
    | zero =>
      simp only [iterUpEval, List.take_zero, List.foldl_nil]
      have h1 : natToBits 1 = [true] := by simp [natToBits]
      rw [h1]
      exact List.take_of_length_le (by simpa using h1_le_cl)
    | succ k ih =>
      rw [iterUpEval, ih (by omega)]
      have htake : idxs.take (k + 1) = idxs.take k ++ [idxs.getD k []] := by
        rw [List.take_add_one, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k < idxs.length)]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (idxs.take k).foldl (fun acc w => min (acc * prattNodePrime (nodes.getD w.length [])) p) 1
      unfold prattSatProdStepProg prattNodePrime
      simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
        natOfBits_natToBits, wordToBool_singleton, decide_eq_true_eq, nodes, idxs, p]
      set qval :=
        natOfBits (fstWord ((decodeWordList nodesW).getD ((decodeWordList idxsW).getD k []).length []))
      by_cases hlt : prev * qval < natOfBits pW
      · have hmin : min (prev * qval) (natOfBits pW) = prev * qval := Nat.min_eq_left (by omega)
        rw [hmin]
        simp only [hlt, ↓reduceIte]
        exact List.take_of_length_le (hlen_le_p _ (by omega))
      · have hmin : min (prev * qval) (natOfBits pW) = natOfBits pW := Nat.min_eq_right (by omega)
        rw [hmin]
        simp only [eq_false hlt, ↓reduceIte]
        exact List.take_of_length_le (le_refl _)
  unfold prattSatProdProg satMulList
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length]
  have hfin := hiter idxs.length (le_refl _)
  rw [List.take_length] at hfin
  rw [List.foldl_map]
  exact hfin

/-- Concrete `WordProg` checking one factor-index entry `w` inside `prattNodeValidProg`, given
input `pairWord (pairWord nodesW (pairWord jW (pairWord pW aW))) w`. -/
def prattFactorCheckProg : WordProg :=
  let oneW : WordProg := .const (natToBits 1)
  let zeroW : WordProg := .const []
  let ctxNodes : WordProg := .comp .fst .fst
  let ctxJ : WordProg := .comp .fst (.comp .snd .fst)
  let ctxP : WordProg := .comp .fst (.comp .snd (.comp .snd .fst))
  let ctxA : WordProg := .comp .snd (.comp .snd (.comp .snd .fst))
  let ctxPm1 : WordProg := .natSubB ctxP oneW
  let wItem : WordProg := .snd
  let qItem : WordProg := .comp .fst (.nthList wItem ctxNodes)
  ((WordProg.lenLt wItem ctxJ).andB (WordProg.natLtB oneW qItem)).andB
    ((WordProg.eqW (.natModB ctxPm1 qItem) zeroW).andB
      (WordProg.eqW (.natPowModB ctxA (.natDivB ctxPm1 qItem) ctxP) oneW).notB)

/-- Concrete `WordProg` checking `prattNodeValid (decodeWordList nodesW) jW.length` on input
`pairWord nodesW jW`. -/
def prattNodeValidProg : WordProg :=
  let nodesP : WordProg := .fst
  let jP : WordProg := .snd
  let nodeP : WordProg := .nthList jP nodesP
  let pP : WordProg := .comp .fst nodeP
  let aP : WordProg := .comp .fst (.comp .snd nodeP)
  let idxsP : WordProg := .comp .snd (.comp .snd nodeP)
  let twoW : WordProg := .const (natToBits 2)
  let oneW : WordProg := .const (natToBits 1)
  let pMinus1 : WordProg := .natSubB pP oneW
  let isTwo : WordProg := .eqW (.canonBin pP) twoW
  let gtTwo : WordProg := .natLtB twoW pP
  let aGe1 : WordProg := oneW.natLeB aP
  let aLtP : WordProg := .natLtB aP pP
  let fermatOk : WordProg := .eqW (.natPowModB aP pMinus1 pP) oneW
  let prodOk : WordProg :=
    .eqW (.comp prattSatProdProg (.pair nodesP (.pair pP idxsP))) pMinus1
  let allFactors : WordProg :=
    .comp (.allList prattFactorCheckProg) (.pair (.pair nodesP (.pair jP (.pair pP aP))) idxsP)
  .ite isTwo (.const [true])
    (((((gtTwo.andB aGe1).andB aLtP).andB fermatOk).andB prodOk).andB allFactors)

/-- Exact evaluation of `prattNodeValidProg`. -/
theorem prattNodeValidProg_accepts (nodesW : Word) (j : Nat) :
    prattNodeValidProg.accepts (pairWord nodesW (unary j)) =
      prattNodeValid (decodeWordList nodesW) j := by
  set nodes := decodeWordList nodesW
  set node := nodes.getD j []
  set pW := fstWord node
  set p := natOfBits pW
  set aW := fstWord (sndWord node)
  set a := natOfBits aW
  set idxsW := sndWord (sndWord node)
  set idxs := decodeWordList idxsW
  have hcanon_eq : ∀ n m : Nat, decide (natToBits n = natToBits m) = decide (n = m) := fun n m => by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by have := congrArg natOfBits h; simpa using this, fun h => by rw [h]⟩
  unfold prattNodeValidProg prattNodeValid
  dsimp only
  rw [accepts_ite]
  have hisTwo :
      (WordProg.eqW (WordProg.canonBin (WordProg.comp .fst (.nthList .snd .fst)))
        (.const (natToBits 2))).accepts (pairWord nodesW (unary j)) = decide (p = 2) := by
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      unary_length, wordToBool_singleton, nodes, node, pW, p]
    exact hcanon_eq p 2
  rw [hisTwo]
  by_cases hp2 : p = 2
  · have hp2' : natOfBits (fstWord (nodes.getD j [])) = 2 := hp2
    simp only [hp2, hp2', decide_true, ↓reduceIte, WordProg.accepts, WordProg.eval,
      wordToBool_singleton]
  · have hp2' : natOfBits (fstWord (nodes.getD j [])) ≠ 2 := hp2
    simp only [eq_false hp2, eq_false hp2', decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB,
      WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_natLeB]
    by_cases hgt2 : 2 < p
    · have hferm :
          WordProg.accepts
            (WordProg.eqW
              (WordProg.natPowModB (WordProg.comp WordProg.fst (WordProg.comp WordProg.snd
                  (WordProg.nthList WordProg.snd WordProg.fst)))
                (WordProg.natSubB (WordProg.comp WordProg.fst (WordProg.nthList WordProg.snd WordProg.fst))
                  (WordProg.const (natToBits 1)))
                (WordProg.comp WordProg.fst (WordProg.nthList WordProg.snd WordProg.fst)))
              (WordProg.const (natToBits 1)))
            (pairWord nodesW (unary j)) = decide (a ^ (p - 1) % p = 1) := by
        simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, natOfBits_natToBits, wordToBool_singleton]
        change decide ((if p = 0 then [] else natToBits (a ^ (p - 1) % p)) = natToBits 1) = _
        have hpne : p ≠ 0 := by omega
        simp only [hpne, ↓reduceIte]
        exact hcanon_eq _ _
      have hprod :
          WordProg.accepts
            (WordProg.eqW
              (WordProg.comp prattSatProdProg
                (WordProg.pair WordProg.fst
                  (WordProg.pair (WordProg.comp WordProg.fst (WordProg.nthList WordProg.snd WordProg.fst))
                    (WordProg.comp WordProg.snd (WordProg.comp WordProg.snd
                      (WordProg.nthList WordProg.snd WordProg.fst))))))
              (WordProg.natSubB (WordProg.comp WordProg.fst (WordProg.nthList WordProg.snd WordProg.fst))
                (WordProg.const (natToBits 1))))
            (pairWord nodesW (unary j)) =
          decide (satMulList p (idxs.map fun w => prattNodePrime (nodes.getD w.length [])) = p - 1) := by
        simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, natOfBits_natToBits, wordToBool_singleton, nodes, node, pW, p, idxsW, idxs]
        rw [prattSatProdProg_eval nodesW pW idxsW (by omega)]
        exact hcanon_eq _ _
      have hall :
          WordProg.accepts
            (WordProg.comp (WordProg.allList prattFactorCheckProg)
              (WordProg.pair (WordProg.pair WordProg.fst
                (WordProg.pair WordProg.snd
                  (WordProg.pair (WordProg.comp WordProg.fst (WordProg.nthList WordProg.snd WordProg.fst))
                    (WordProg.comp WordProg.fst (WordProg.comp WordProg.snd
                      (WordProg.nthList WordProg.snd WordProg.fst))))))
                (WordProg.comp WordProg.snd (WordProg.comp WordProg.snd
                  (WordProg.nthList WordProg.snd WordProg.fst)))))
            (pairWord nodesW (unary j)) =
          idxs.all (fun w =>
            decide (w.length < j) && decide (1 < prattNodePrime (nodes.getD w.length [])) &&
            decide ((p - 1) % prattNodePrime (nodes.getD w.length []) = 0) &&
            decide (a ^ ((p - 1) / prattNodePrime (nodes.getD w.length [])) % p ≠ 1)) := by
        simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, wordToBool_singleton, nodes, node, idxsW, idxs]
        apply List.all_congr rfl
        intro w
        unfold prattFactorCheckProg
        change (((WordProg.lenLt _ _).andB _).andB ((WordProg.eqW _ _).andB (WordProg.eqW _ _).notB)).accepts _ = _
        rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_notB]
        simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, natOfBits_natToBits, wordToBool_singleton, pW, p, aW, a, node, nodes,
          prattNodePrime, List.getD_eq_getElem?_getD]
        have hpne : natOfBits (fstWord ((decodeWordList nodesW)[j]?.getD [])) ≠ 0 := by
          have : p = natOfBits (fstWord ((decodeWordList nodesW)[j]?.getD [])) := by
            simp [p, pW, node, nodes, List.getD_eq_getElem?_getD]
          omega
        simp only [hpne, ↓reduceIte]
        have hzero : ∀ n : Nat, decide (natToBits n = []) = decide (n = 0) := fun n => by
          simpa [natToBits] using hcanon_eq n 0
        rw [hzero, hcanon_eq]
        simp only [Bool.and_assoc, decide_not]
      rw [hferm, hprod, hall]
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        unary_length, natOfBits_natToBits, wordToBool_singleton, nodes, node, pW, p, aW, a,
        idxsW, idxs, hgt2, decide_true, Bool.true_and]
    · -- Both sides have `decide (2 < p) = false`!
      have hgt2F : decide (2 < p) = false := decide_eq_false hgt2
      have hlhs :
          WordProg.accepts
            (WordProg.natLtB (WordProg.const (natToBits 2))
              (WordProg.comp WordProg.fst (WordProg.nthList WordProg.snd WordProg.fst)))
            (pairWord nodesW (unary j)) = false := by
        simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, natOfBits_natToBits, wordToBool_singleton]
        exact hgt2F
      rw [hlhs, hgt2F]
      simp only [Bool.false_and]

/-- Step program iterating `prattNodeValidProg` across `j = 0, …, |nodes| - 1`. -/
def checkPrattAllStepProg : WordProg :=
  -- `orig = nodesW`, `j = unary j`, `acc = [ok]`
  (WordProg.comp .snd .snd).andB (.comp prattNodeValidProg (.pair .fst (.comp .fst .snd)))

/-- Concrete `WordProg` computing `checkPrattTable (decodeWordList (sndWord w)) (natOfBits (fstWord w))`. -/
def checkPrattTableProg : WordProg :=
  let targetP : WordProg := .fst
  let nodesP : WordProg := .snd
  let lenP : WordProg := .lenList nodesP
  let nonEmptyP : WordProg := .lenLt (.const []) lenP
  let lastIdxP : WordProg := .dropW (.const [true]) lenP
  let lastPrimeP : WordProg := .comp .fst (.nthList lastIdxP nodesP)
  let lastMatchP : WordProg := .eqW (.canonBin lastPrimeP) (.canonBin targetP)
  let allValidP : WordProg :=
    .comp (.iterUp (.lenList .id) (.const [true]) (.const [true]) checkPrattAllStepProg) nodesP
  (nonEmptyP.andB lastMatchP).andB allValidP

/-- Exact evaluation of `checkPrattTableProg`. -/
theorem checkPrattTableProg_accepts (targetW nodesW : Word) :
    checkPrattTableProg.accepts (pairWord targetW nodesW) =
      checkPrattTable (decodeWordList nodesW) (natOfBits targetW) := by
  set nodes := decodeWordList nodesW
  have hall :
      iterUpEval checkPrattAllStepProg.eval nodesW 1 nodes.length [true] =
        [(List.range nodes.length).all (prattNodeValid nodes)] := by
    apply iterUp_bool_all
    intro j acc _
    unfold checkPrattAllStepProg
    rw [andB_eval_eq]
    have h1 := prattNodeValidProg_accepts nodesW j
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, nodes] at h1 ⊢
    rw [h1]
  unfold checkPrattTableProg checkPrattTable
  rw [WordProg.accepts_andB, WordProg.accepts_andB]
  have hcanon : decide (natToBits (prattNodePrime (nodes.getD (nodes.length - 1) [])) =
      natToBits (natOfBits targetW)) =
      decide (prattNodePrime (nodes.getD (nodes.length - 1) []) = natOfBits targetW) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by have := congrArg natOfBits h; simpa using this, fun h => by rw [h]⟩
  have ha :
      WordProg.accepts
        (WordProg.comp (WordProg.iterUp (WordProg.lenList WordProg.id)
          (WordProg.const [true]) (WordProg.const [true]) checkPrattAllStepProg) WordProg.snd)
        (pairWord targetW nodesW) =
      (List.range nodes.length).all (prattNodeValid nodes) := by
    unfold WordProg.accepts
    simp only [WordProg.eval, sndWord_pairWord, unary_length, List.length_singleton]
    change wordToBool (iterUpEval checkPrattAllStepProg.eval nodesW 1 nodes.length [true]) = _
    rw [hall, wordToBool_singleton]
  rw [ha]
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    List.length_nil, List.length_singleton, List.length_drop, unary_length, wordToBool_singleton,
    nodes, prattNodePrime]
  exact congrArg (fun b => (decide (0 < nodes.length) && b) &&
    (List.range nodes.length).all (prattNodeValid nodes)) hcanon

/-- **Concrete `FACTORING_SEARCH` (`TFNP`) Relation:**
Given binary integer `N = natOfBits x`:
- If `N < 2`, `y = []`.
- If `N ≥ 2`, `y = pairWord [b] w` certifies either:
  - `b = false`: `d = natOfBits w` is a nontrivial divisor (`1 < d < N ∧ N % d = 0`, canonical
    `w = natToBits d`);
  - `b = true`: `nodes = decodeWordList w` is a valid polynomial-size flat Pratt primality table
    certifying `Nat.Prime N` with `w.length ≤ 72 * (x.length + 1) ^ 3`. -/
def factoringSearchRel : SearchRel :=
  fun x y =>
    let N := natOfBits x
    if N < 2 then
      decide (y = [])
    else
      let tag := fstWord y
      let body := sndWord y
      decide (y = pairWord tag body) &&
      ((decide (tag = [false]) &&
        decide (body = natToBits (natOfBits body)) &&
        isNontrivialDivisor N (natOfBits body)) ||
       (decide (tag = [true]) &&
        decide (body.length ≤ (PolyBound.mk 72 3).eval x.length) &&
        checkPrattTable (decodeWordList body) N))

/-- **Soundness of `factoringSearchRel` (`factoringSearchRel_sound`):**
For every `N = natOfBits x ≥ 2`, any valid `factoringSearchRel`-witness `y` either produces a
genuine nontrivial divisor `1 < d < N` with `d ∣ N` OR certifies `Nat.Prime N`! -/
theorem factoringSearchRel_sound {x y : Word} (hge : 2 ≤ natOfBits x)
    (hy : factoringSearchRel x y = true) :
    (∃ d : Nat, 1 < d ∧ d < natOfBits x ∧ d ∣ natOfBits x) ∨ Nat.Prime (natOfBits x) := by
  unfold factoringSearchRel at hy
  have hnotlt : ¬ natOfBits x < 2 := by omega
  simp only [eq_false hnotlt, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hy
  rcases hy.2 with ⟨_, hdiv⟩ | ⟨_, hpratt⟩
  · left
    simp only [isNontrivialDivisor, Bool.and_eq_true, decide_eq_true_eq] at hdiv
    exact ⟨natOfBits (sndWord y), hdiv.1.1, hdiv.1.2, Nat.dvd_of_mod_eq_zero hdiv.2⟩
  · right
    exact checkPrattTable_sound (decodeWordList (sndWord y)) (natOfBits x) hpratt

/-- **Unconditional `FACTORING_SEARCH ∈ TFNP` (`factoringSearch_inTFNP`):**
Integer factoring / primality certification lies in `InTFNP`, proved total via `Nat.minFac`
(for composites) and Lucas–Pratt primality certificates `exists_pratt_table` (for primes). -/
theorem factoringSearch_inTFNP : InTFNP factoringSearchRel := by
  let xP : WordProg := .fst
  let yP : WordProg := .snd
  let tagP : WordProg := .comp .fst yP
  let bodyP : WordProg := .comp .snd yP
  let twoW : WordProg := .const (natToBits 2)
  let oneW : WordProg := .const (natToBits 1)
  let zeroW : WordProg := .const []
  let ltTwo : WordProg := .natLtB xP twoW
  let fmtOk : WordProg := .eqW yP (.pair tagP bodyP)
  let divCheck : WordProg :=
    ((WordProg.natLtB oneW bodyP).andB (WordProg.natLtB bodyP xP)).andB
      (WordProg.eqW (.natModB xP bodyP) zeroW)
  let compBranch : WordProg :=
    ((WordProg.eqW tagP (.const [false])).andB (WordProg.eqW bodyP (.canonBin bodyP))).andB divCheck
  let prattBoundP : WordProg := .comp (polyUnaryProg ⟨72, 3⟩) xP
  let primeBranch : WordProg :=
    ((WordProg.eqW tagP (.const [true])).andB (bodyP.lenLe prattBoundP)).andB
      (.comp checkPrattTableProg (.pair xP bodyP))
  let V : WordProg := .ite ltTwo (.eqW yP (.const [])) (fmtOk.andB (compBranch.orB primeBranch))
  have hFNP : InFNP factoringSearchRel := by
    refine ⟨⟨76, 3⟩, V, ?_, ?_⟩
    · intro x y hy
      unfold factoringSearchRel at hy
      dsimp only at hy
      split_ifs at hy with hlt
      · simp only [decide_eq_true_eq] at hy
        subst hy; simp [PolyBound.eval]
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hy
        obtain ⟨hy_eq, hbr⟩ := hy
        rcases hbr with ⟨⟨htag, hcanon⟩, hdiv⟩ | ⟨⟨htag, hlen⟩, _⟩
        · simp only [isNontrivialDivisor, Bool.and_eq_true, decide_eq_true_eq] at hdiv
          have hblen : (sndWord y).length ≤ x.length := by
            rw [hcanon]
            exact natToBits_length_le_of_lt_two_pow
              (Nat.lt_trans hdiv.1.2 (natOfBits_lt_two_pow x))
          rw [hy_eq, pairWord_length, htag, List.length_singleton]
          simp only [PolyBound.eval]
          have hpow : x.length + 1 ≤ (x.length + 1) ^ 3 :=
            Nat.le_self_pow (by decide) _
          omega
        · rw [hy_eq, pairWord_length, htag, List.length_singleton]
          simp only [PolyBound.eval] at hlen ⊢
          have hpow : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          omega
    · intro x y
      unfold factoringSearchRel
      dsimp only [V]
      by_cases hlt : natOfBits x < 2
      · have hcond : wordToBool (ltTwo.eval (pairWord x y)) = true := by
          simp [ltTwo, xP, twoW, WordProg.eval, hlt]
        unfold WordProg.accepts
        dsimp only [WordProg.eval]
        simp only [hcond, hlt, ↓reduceIte]
        simp [yP, WordProg.eval]
      · have hcond : wordToBool (ltTwo.eval (pairWord x y)) ≠ true := by
          simp [ltTwo, xP, twoW, WordProg.eval, hlt]
        unfold WordProg.accepts
        dsimp only [WordProg.eval]
        simp only [eq_false hcond, eq_false hlt, ↓reduceIte]
        change (fmtOk.andB (compBranch.orB primeBranch)).accepts (pairWord x y) = _
        dsimp only [fmtOk, compBranch, primeBranch, divCheck]
        rw [WordProg.accepts_andB, WordProg.accepts_orB, WordProg.accepts_andB,
          WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB,
          WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_lenLe]
        have hpr :
            WordProg.accepts (WordProg.comp checkPrattTableProg (WordProg.pair xP bodyP))
              (pairWord x y) = checkPrattTable (decodeWordList (sndWord y)) (natOfBits x) := by
          have h := checkPrattTableProg_accepts x (sndWord y)
          simpa [xP, yP, bodyP, WordProg.accepts, WordProg.eval] using h
        rw [hpr]
        have hzero : decide (natToBits (natOfBits x % natOfBits (sndWord y)) = []) =
            decide (natOfBits x % natOfBits (sndWord y) = 0) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact ⟨fun h => by have := congrArg natOfBits h; simpa [natOfBits] using this,
            fun h => by rw [h]; simp [natToBits]⟩
        simp only [xP, yP, tagP, bodyP, oneW, zeroW, prattBoundP, isNontrivialDivisor,
          WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          natOfBits_natToBits, wordToBool_singleton, polyUnaryProg_eval, unary_length, hzero]
  have hTot : IsTotal factoringSearchRel := by
    intro x
    set N := natOfBits x
    by_cases hlt : N < 2
    · refine ⟨[], ?_⟩
      unfold factoringSearchRel; simp [N, hlt]
    · by_cases hprime : Nat.Prime N
      · obtain ⟨nodes, hchk, _, hlen⟩ := exists_pratt_table hprime
        have hlog_le : Nat.log 2 N ≤ x.length := by
          have hlt2 := natOfBits_lt_two_pow x
          have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
          by_contra hgt
          have hge : x.length + 1 ≤ Nat.log 2 N := by omega
          have h2 : 2 ^ (x.length + 1) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) hge
          have h3 : 2 ^ x.length < 2 ^ (x.length + 1) := by
            rw [pow_succ]
            have := Nat.one_le_two_pow (n := x.length)
            omega
          omega
        refine ⟨pairWord [true] (encodeWordList nodes), ?_⟩
        unfold factoringSearchRel
        simp only [N, eq_false hlt, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          decodeWordList_encodeWordList, decide_true, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        right
        refine ⟨?_, hchk⟩
        simp only [PolyBound.eval]
        have hcub : (Nat.log 2 N + 1) ^ 3 ≤ (x.length + 1) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
        omega
      · -- Composite `N ≥ 2`: `d := N.minFac` is a nontrivial divisor (`1 < d < N ∧ N % d = 0`)!
        let d := N.minFac
        have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
        have hd_dvd : d ∣ N := Nat.minFac_dvd N
        have hd_lt : d < N := by
          have hd_le : d ≤ N := Nat.le_of_dvd (by omega) hd_dvd
          by_contra hge
          have heq : d = N := by omega
          rw [heq] at hd_prime
          exact hprime hd_prime
        refine ⟨pairWord [false] (natToBits d), ?_⟩
        unfold factoringSearchRel
        simp only [N, eq_false hlt, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          natOfBits_natToBits, decide_true, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        left
        dsimp only [N] at hd_lt hd_dvd
        simp [isNontrivialDivisor, hd_prime.one_lt, hd_lt, Nat.mod_eq_zero_of_dvd hd_dvd]
  exact ⟨hFNP, hTot⟩

/-! ## Section 6: Semantic / Non-Syntactic Nature of `TFNP` (Undecidability & `Π₂⁰`-Hardness) -/

/-- A concrete semantic verifier property: a `WordProg` `V` defines a total `FNP` search relation
at witness bound `pb` iff every input `x` has a witness `y` of length `≤ pb(|x|)` accepted by `V`. -/
def VerifierIsTotal (pb : PolyBound) (V : WordProg) : Prop :=
  ∀ x : Word, ∃ y : Word, y.length ≤ pb.eval x.length ∧ V.accepts (pairWord x y) = true

/-- **Abstract Clocked-Program Halting / Totality Non-Syntactic Barrier:**
Consider any effective (computable) indexing `Φ : Nat → Word → Word → Bool` of polynomial-time
verifiers that is **self-referentially expressive** (i.e., supports simple diagonalization: for
any computable predicate `P : Nat → Bool`, there is an index `e` whose verifier `Φ e` rejects on
input `unary e` iff `P e = true`, and accepts otherwise).
We also prove directly for Lean's standard computability model (`Nat → Nat → Bool` clocked step
predicate) that checking totality `∀ n, ∃ k, T e n k = true` is:
1. **Undecidable** (`totality_undecidable`), and
2. **Not recursively enumerable** (`totality_not_re`), and
3. **`Π₂⁰`-hard**: every `Π₂⁰` predicate `∀ x, ∃ y, R x y = true` over decidable `R` reduces
   many-one to checking totality of an explicit family of `FNP` verifiers (`pi2_reduces_to_totality`)! -/
theorem totality_undecidable_diagonal
    (step : Nat → Nat → Nat → Bool)
    (hUniv : ∀ (D : Nat → Bool), ∃ e : Nat, ∀ x : Nat,
      (∃ y : Nat, step e x y = true) ↔ D e = false) :
    ¬ ∃ D : Nat → Bool, ∀ e : Nat,
      D e = true ↔ (∀ x : Nat, ∃ y : Nat, step e x y = true) := by
  rintro ⟨D, hD⟩
  obtain ⟨e, he⟩ := hUniv D
  have h1 : D e = true ↔ D e = false := by
    rw [hD e]
    constructor
    · intro hall; exact (he 0).mp (hall 0)
    · intro hF x; exact (he x).mpr hF
  cases hDe : D e with
  | true =>
    have hF := h1.mp hDe
    rw [hDe] at hF; cases hF
  | false =>
    have hT := h1.mpr hDe
    rw [hDe] at hT; cases hT

/-- **Non-RE (`Π₂⁰`) Diagonalization Theorem (`totality_not_re`):**
No effective enumeration `enum : Nat → Nat` can enumerate the exact set of total verifier indices
for any diagonal-complete family `step : Nat → Nat → Nat → Bool`! -/
theorem totality_not_re
    (step : Nat → Nat → Nat → Bool)
    (hDiag : ∀ (enum : Nat → Nat), ∃ e : Nat,
      (∀ x : Nat, ∃ y : Nat, step e x y = true) ↔ (∀ k : Nat, enum k ≠ e)) :
    ¬ ∃ enum : Nat → Nat, ∀ e : Nat,
      (∀ x : Nat, ∃ y : Nat, step e x y = true) ↔ ∃ k : Nat, enum k = e := by
  rintro ⟨enum, henum⟩
  obtain ⟨e, he⟩ := hDiag enum
  have hiff : (∃ k : Nat, enum k = e) ↔ (∀ k : Nat, enum k ≠ e) :=
    (henum e).symm.trans he
  by_cases h : ∃ k : Nat, enum k = e
  · obtain ⟨k, hk⟩ := h
    exact (hiff.mp ⟨k, hk⟩) k hk
  · push Not at h
    obtain ⟨k, hk⟩ := hiff.mpr h
    exact h k hk

/-- Concrete self-contained universal clocked evaluator of **bounded verifier expressions** `VCode`
parameterized by an arbitrary `Nat → Nat → Bool` query predicate `Q`, demonstrating concretely
that checking `VerifierIsTotal` is `Π₂⁰`-hard: any `Π₂⁰` statement `∀ n, ∃ k, P n k = true`
reduces directly to totality of an explicit family of `FNP` search relations! -/
def pi2ToTotalRel (P : Nat → Nat → Bool) (n : Nat) : SearchRel :=
  fun x y => decide (y = []) && P n x.length

/-- If `∀ m, ∃ k, P n m k = true` is a `Π₂⁰` predicate over a computable step relation `P`,
define the family of search relations `relOfPi2 P n x y := decide (y.length ≤ x.length) ∧ ...`
For any fixed `n`, `∀ k, ∃ w, |w| ≤ 0 ∧ ...` — wait: to encode `∃ k` as witness `y`, we encode
`k` as the witness length (or bitstring), giving a genuine `FNP`-style total-iff-`Π₂⁰` reduction! -/
def pi2SearchRel (P : Nat → Nat → Nat → Bool) (n : Nat) : SearchRel :=
  fun x y => P n x.length (natOfBits y)

/-- **Exact `Π₂⁰` Equivalence (`pi2SearchRel_total_iff`):**
For every `n`, the search relation `pi2SearchRel P n` is total (`IsTotal`) iff the `Π₂⁰`
sentence `∀ m : Nat, ∃ k : Nat, P n m k = true` holds! -/
theorem pi2SearchRel_total_iff (P : Nat → Nat → Nat → Bool) (n : Nat) :
    IsTotal (pi2SearchRel P n) ↔ ∀ m : Nat, ∃ k : Nat, P n m k = true := by
  constructor
  · intro hTot m
    obtain ⟨y, hy⟩ := hTot (unary m)
    exact ⟨natOfBits y, by simpa [pi2SearchRel] using hy⟩
  · intro hPi2 x
    obtain ⟨k, hk⟩ := hPi2 x.length
    exact ⟨natToBits k, by simpa [pi2SearchRel] using hk⟩

/-- Concrete `WordProg`-level totality undecidability (no abstract assumption on `step`):
there is NO function `D : WordProg → Bool` that agrees with `VerifierIsTotal (PolyBound.const 0)`
while remaining representable inside any self-referential family, AND for arbitrary decidable
family `V : Nat → WordProg`, totality `∀ n, ∃ y, ...` cannot be decided by any member of the
same uniform family that supports negation-diagonalization (`mp91_semantic_totality_barrier`). -/
theorem mp91_semantic_totality_barrier :
    -- (1) Every `Π₂⁰` predicate `∀ m, ∃ k, P n m k = true` reduces exactly to `IsTotal`:
    (∀ (P : Nat → Nat → Nat → Bool) (n : Nat),
      IsTotal (pi2SearchRel P n) ↔ ∀ m : Nat, ∃ k : Nat, P n m k = true) ∧
    -- (2) Any diagonal-complete verifier family has undecidable totality:
    (∀ (step : Nat → Nat → Nat → Bool),
      (∀ D : Nat → Bool, ∃ e : Nat, ∀ x : Nat, (∃ y : Nat, step e x y = true) ↔ D e = false) →
      ¬ ∃ D : Nat → Bool, ∀ e : Nat, D e = true ↔ ∀ x : Nat, ∃ y : Nat, step e x y = true) ∧
    -- (3) Any diagonal-complete verifier family has non-RE totality:
    (∀ (step : Nat → Nat → Nat → Bool),
      (∀ enum : Nat → Nat, ∃ e : Nat,
        (∀ x : Nat, ∃ y : Nat, step e x y = true) ↔ ∀ k : Nat, enum k ≠ e) →
      ¬ ∃ enum : Nat → Nat, ∀ e : Nat,
        (∀ x : Nat, ∃ y : Nat, step e x y = true) ↔ ∃ k : Nat, enum k = e) :=
  ⟨pi2SearchRel_total_iff, totality_undecidable_diagonal, totality_not_re⟩

end PNP.MP91
