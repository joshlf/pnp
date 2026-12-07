/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Relativized Interactive Proof Systems and `co-NP^A` Unary Witness Languages (Fortnow–Sipser 1988)

This module builds the concrete operational foundation for Lance Fortnow and Michael Sipser,
*"Are there interactive protocols for co-NP languages?"*, *Information Processing Letters*
28(5):249–251 (August 1988), `doi:10.1016/0020-0190(88)90199-8`.

## Core Components

1. **Binary Words, Oracles, and Fixed-Length Domains (`Word`, `Oracle`, `allWordsOfLen`):**
   - Explicit computable enumeration `wordList n` and finite set `allWordsOfLen n : Finset Word`
     of all `2 ^ n` binary strings of length `n`, together with single-point oracle insertion
     (`insertOracle`) and flipping (`flipOracle`).
2. **Concrete Interactive Oracle Verifiers (`OracleIPVerifier`):**
   - Multi-round interactive verifiers with explicit query-count bound `queryBound n`, maximum
     query-length bound `maxQueryLen n`, round bound `rounds n`, finite coin-space
     `Fin (2 ^ coinBits n)`, and concrete step-by-step execution (`execSteps`, `runProtocol`,
     `queriedStrings`) against any oracle `A : Oracle` and unbounded prover `P : Prover`.
   - Structural proofs that `|queriedStrings| ≤ queryBound |x|`, every queried string has
     length `≤ maxQueryLen |x|`, and oracle agreement on queried strings forces bit-for-bit
     identical transcripts and decisions (`runProtocolPair_eq_of_oracle_agree_on_queried`).
3. **Exact Rational Acceptance Probabilities (`acceptProb`, `maxAcceptProb`):**
   - Exact rational acceptance probability `acceptProb V P A x : ℚ` over `Fin (2 ^ r(|x|))`
     and exact attained optimal prover value `maxAcceptProb V A x : ℚ`.
4. **Countable Polynomial-Query Interactive Verifier Programs (`OracleIPProgram`, `InOracleIP`):**
   - Concrete `Nat.Partrec.Code`-backed interactive verifier programs with explicit polynomial
     query, query-length, round, and coin bounds, and an explicit surjective enumeration
     `enumProgram : ℕ → OracleIPProgram` (`enumProgram_surjective`).
5. **Relativized `co-NP^A`, `NP^A`, and `PSPACE^A` (`CoUnaryLang`, `UnaryLang`):**
   - Concrete deterministic polynomial-query witness verifiers (`OracleWitnessVerifier`)
     defining `InOracleCoNP`, `InOracleNP`, and alternating-block `InOraclePSPACE`, together
     with the 1-query universal verifier `coUnaryVerifier` proving
     `coUnaryLang_mem_coNP A` and `coUnaryLang_mem_pspace A` for every oracle `A`.
-/

namespace PNP.FS88

/-! ## Section 1: Binary Words, Oracles, and Fixed-Length Word Finsets -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Boolean decision oracle mapping binary words to Booleans. -/
abbrev Oracle := Word → Bool

/-- The unary word `1^n` consisting of `n` copies of `true`. -/
def unaryWord (n : ℕ) : Word := List.replicate n true

/-- The unary word `1^n` has length `n`. -/
@[simp] theorem unaryWord_length (n : ℕ) : (unaryWord n).length = n :=
  List.length_replicate

/-- Computable list enumerating all `2 ^ n` binary words of length `n` without duplicates. -/
def wordList : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordList n).map (false :: ·) ++ (wordList n).map (true :: ·)

/-- `wordList n` contains exactly `2 ^ n` words. -/
theorem wordList_length (n : ℕ) : (wordList n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [wordList, ih, Nat.pow_succ, Nat.mul_two]

/-- A word belongs to `wordList n` iff its length equals `n`. -/
theorem mem_wordList_iff (n : ℕ) (w : Word) : w ∈ wordList n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [wordList]
    | cons b bs => simp [wordList]
  | succ n ih =>
    cases w with
    | nil => simp [wordList]
    | cons b bs =>
      cases b <;> simp [wordList, ih]

/-- `wordList n` has no duplicate words. -/
theorem wordList_nodup (n : ℕ) : (wordList n).Nodup := by
  induction n with
  | zero => simp [wordList]
  | succ n ih =>
    rw [wordList, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨u, _, rfl⟩ := ha
    obtain ⟨v, _, rfl⟩ := hb
    simp

/-- Computable `Finset` of all `2 ^ n` binary words of length `n`. -/
def allWordsOfLen (n : ℕ) : Finset Word :=
  ⟨Multiset.ofList (wordList n), wordList_nodup n⟩

/-- Membership in `allWordsOfLen n` characterizes words of length `n`. -/
@[simp] theorem mem_allWordsOfLen (n : ℕ) (w : Word) :
    w ∈ allWordsOfLen n ↔ w.length = n :=
  mem_wordList_iff n w

/-- The finite set `allWordsOfLen n` has cardinality `2 ^ n`. -/
@[simp] theorem card_allWordsOfLen (n : ℕ) : (allWordsOfLen n).card = 2 ^ n :=
  wordList_length n

/-- The everywhere-false oracle. -/
def emptyOracle : Oracle := fun _ => false

/-- Oracle obtained from `A` by forcing `A w* = true` while leaving all other words unchanged. -/
def insertOracle (A : Oracle) (w : Word) : Oracle :=
  fun u => if u = w then true else A u

/-- Oracle obtained from `A` by flipping the bit at `w` while leaving all other words unchanged. -/
def flipOracle (A : Oracle) (w : Word) : Oracle :=
  fun u => if u = w then !A w else A u

/-- Predicate asserting that oracle `A` answers `false` on every word of length `n`. -/
def IsEmptyAtLen (A : Oracle) (n : ℕ) : Prop :=
  ∀ w : Word, w.length = n → A w = false

/-- Inserting `w` into `A` sets the oracle answer at `w` to `true`. -/
@[simp] theorem insertOracle_self (A : Oracle) (w : Word) : insertOracle A w w = true := by
  simp [insertOracle]

/-- Inserting `w` into `A` leaves every other word `u ≠ w` unchanged. -/
theorem insertOracle_ne (A : Oracle) {u w : Word} (h : u ≠ w) :
    insertOracle A w u = A u := by
  simp [insertOracle, h]

/-- Flipping `w` in `A` leaves every other word `u ≠ w` unchanged. -/
theorem flipOracle_ne (A : Oracle) {u w : Word} (h : u ≠ w) :
    flipOracle A w u = A u := by
  simp [flipOracle, h]

/-- When `A w = false`, `insertOracle A w` coincides pointwise with `flipOracle A w`. -/
theorem insertOracle_eq_flipOracle {A : Oracle} {w : Word} (hw : A w = false) :
    insertOracle A w = flipOracle A w := by
  funext u
  by_cases h : u = w
  · subst h; simp [insertOracle, flipOracle, hw]
  · simp [insertOracle, flipOracle, h]

/-! ## Section 2: Concrete Relativized Interactive Proof Verifiers -/

/-- A computationally unbounded deterministic interactive prover strategy: given input `x`,
round index `roundIdx`, and list of verifier challenges sent so far, returns a reply word. -/
abbrev Prover := Word → ℕ → List Word → Word

/-- A single operational step of an interactive oracle verifier. -/
inductive VAction where
  -- Halt and output the given Boolean acceptance decision.
  | halt (accept : Bool)
  -- Query the oracle on `w`, branching to `nextFalse` or `nextTrue`.
  | query (w : Word) (nextFalse nextTrue : ℕ)
  -- Send `challenge` to the prover and transition via `nextState reply`.
  | askProver (challenge : Word) (nextState : Word → ℕ)

/-- Concrete relativized interactive proof verifier with explicit query-count, query-length,
round-count, and finite random-coin bounds. -/
structure OracleIPVerifier where
  -- Maximum number of oracle queries allowed per coin outcome on inputs of length `n`.
  queryBound : ℕ → ℕ
  -- Maximum length of any queried word on inputs of length `n`.
  maxQueryLen : ℕ → ℕ
  -- Maximum number of prover interaction rounds on inputs of length `n`.
  rounds : ℕ → ℕ
  -- Number of random coin bits `r(n)`, yielding coin space `Fin (2 ^ r(n))`.
  coinBits : ℕ → ℕ
  -- Initial control state.
  initState : ℕ
  -- Deterministic transition function `step x coins state`.
  step : Word → ℕ → ℕ → VAction

/-- Structural-recursion executor running `V` against prover `P` and oracle `A` on input `x`
and coin value `coins`, returning both the final acceptance bit and the `Finset` of all oracle
queries issued during execution. -/
def execSteps (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) (coins : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List Word → ℕ → Bool × Finset Word
  | 0, _, _, _, _, _ => (false, ∅)
  | fuel + 1, qRem, rRem, roundIdx, transcript, state =>
    match V.step x coins state with
    | .halt b => (b, ∅)
    | .query w sF sT =>
      if w.length ≤ V.maxQueryLen x.length then
        match qRem with
        | 0 => (false, ∅)
        | q' + 1 =>
          let next := if A w then sT else sF
          let res := execSteps V P A x coins fuel q' rRem roundIdx transcript next
          (res.1, insert w res.2)
      else
        (false, ∅)
    | .askProver ch next =>
      match rRem with
      | 0 => (false, ∅)
      | r' + 1 =>
        let tr' := transcript ++ [ch]
        let reply := P x roundIdx tr'
        execSteps V P A x coins fuel qRem r' (roundIdx + 1) tr' (next reply)

/-- Full execution pair `(accepted, queriedStrings)` for verifier `V`, prover `P`, oracle `A`,
input `x`, and random coin outcome `c : Fin (2 ^ V.coinBits x.length)`. -/
def runProtocolPair (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (c : Fin (2 ^ V.coinBits x.length)) : Bool × Finset Word :=
  execSteps V P A x c.val
    (V.queryBound x.length + V.rounds x.length + 1)
    (V.queryBound x.length) (V.rounds x.length) 0 [] V.initState

/-- Final Boolean acceptance decision of interactive protocol `(V, P)` against oracle `A`. -/
def runProtocol (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (c : Fin (2 ^ V.coinBits x.length)) : Bool :=
  (runProtocolPair V P A x c).1

/-- Finite set of all oracle queries made by `V` during interactive execution `(V, P, A, x, c)`. -/
def queriedStrings (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (c : Fin (2 ^ V.coinBits x.length)) : Finset Word :=
  (runProtocolPair V P A x c).2

/-- Every step execution issues at most `qRem` distinct oracle queries. -/
theorem card_execSteps_le (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) (coins : ℕ) :
    ∀ fuel qRem rRem roundIdx transcript state,
      (execSteps V P A x coins fuel qRem rRem roundIdx transcript state).2.card ≤ qRem := by
  intro fuel
  induction fuel with
  | zero =>
    intro qRem _ _ _ _
    simp [execSteps]
  | succ fuel ih =>
    intro qRem rRem roundIdx transcript state
    simp only [execSteps]
    cases V.step x coins state with
    | halt b => simp
    | query w sF sT =>
      dsimp only
      by_cases hlen : w.length ≤ V.maxQueryLen x.length
      · simp only [hlen, ↓reduceIte]
        cases qRem with
        | zero => simp
        | succ q' =>
          dsimp only
          have hcard := ih q' rRem roundIdx transcript (if A w then sT else sF)
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ hcard)
      · simp [hlen]
    | askProver ch next =>
      dsimp only
      cases rRem with
      | zero => simp
      | succ r' =>
        exact ih qRem r' (roundIdx + 1) (transcript ++ [ch])
          (next (P x roundIdx (transcript ++ [ch])))

/-- Structural query-count bound: on every coin outcome, `|queriedStrings| ≤ V.queryBound |x|`. -/
theorem card_queriedStrings_le (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (c : Fin (2 ^ V.coinBits x.length)) :
    (queriedStrings V P A x c).card ≤ V.queryBound x.length :=
  card_execSteps_le V P A x c.val _ _ _ _ _ _

/-- Every word queried during `execSteps` has length at most `V.maxQueryLen x.length`. -/
theorem execSteps_len_le (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) (coins : ℕ) :
    ∀ fuel qRem rRem roundIdx transcript state w,
      w ∈ (execSteps V P A x coins fuel qRem rRem roundIdx transcript state).2 →
      w.length ≤ V.maxQueryLen x.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ hw
    simp [execSteps] at hw
  | succ fuel ih =>
    intro qRem rRem roundIdx transcript state w hw
    simp only [execSteps] at hw
    cases hst : V.step x coins state with
    | halt b =>
      rw [hst] at hw
      simp at hw
    | query q sF sT =>
      rw [hst] at hw
      dsimp only at hw
      by_cases hlen : q.length ≤ V.maxQueryLen x.length
      · simp only [hlen, ↓reduceIte] at hw
        cases qRem with
        | zero => simp at hw
        | succ q' =>
          dsimp only at hw
          simp only [Finset.mem_insert] at hw
          rcases hw with rfl | hmem
          · exact hlen
          · exact ih q' rRem roundIdx transcript (if A q then sT else sF) w hmem
      · simp [hlen] at hw
    | askProver ch next =>
      rw [hst] at hw
      dsimp only at hw
      cases rRem with
      | zero => simp at hw
      | succ r' =>
        exact ih qRem r' (roundIdx + 1) (transcript ++ [ch])
          (next (P x roundIdx (transcript ++ [ch]))) w hw

/-- Structural query-length bound: every queried word has length `≤ V.maxQueryLen |x|`. -/
theorem queriedStrings_len_le (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (c : Fin (2 ^ V.coinBits x.length)) {w : Word} (hw : w ∈ queriedStrings V P A x c) :
    w.length ≤ V.maxQueryLen x.length :=
  execSteps_len_le V P A x c.val _ _ _ _ _ _ w hw

/-- **Core Oracle-Agreement Coupling Lemma:** If `A'` agrees with `A` on every word queried by
`execSteps` under `A`, then the entire execution `(accepted, queriedStrings)` under `A'` is
identical to execution under `A`. -/
theorem execSteps_eq_of_oracle_agree (V : OracleIPVerifier) (P : Prover) (A A' : Oracle)
    (x : Word) (coins : ℕ) :
    ∀ fuel qRem rRem roundIdx transcript state,
      (∀ w ∈ (execSteps V P A x coins fuel qRem rRem roundIdx transcript state).2, A' w = A w) →
      execSteps V P A' x coins fuel qRem rRem roundIdx transcript state =
        execSteps V P A x coins fuel qRem rRem roundIdx transcript state := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _
    rfl
  | succ fuel ih =>
    intro qRem rRem roundIdx transcript state hAgree
    simp only [execSteps] at hAgree ⊢
    cases hst : V.step x coins state with
    | halt b => rfl
    | query q sF sT =>
      rw [hst] at hAgree
      dsimp only at hAgree ⊢
      by_cases hlen : q.length ≤ V.maxQueryLen x.length
      · simp only [hlen, ↓reduceIte] at hAgree ⊢
        cases qRem with
        | zero => rfl
        | succ q' =>
          dsimp only at hAgree ⊢
          have hq : A' q = A q := hAgree q (Finset.mem_insert_self q _)
          have hSub : ∀ w ∈ (execSteps V P A x coins fuel q' rRem roundIdx transcript
              (if A q then sT else sF)).2, A' w = A w :=
            fun w hw => hAgree w (Finset.mem_insert_of_mem hw)
          rw [hq]
          have hRec := ih q' rRem roundIdx transcript (if A q then sT else sF) hSub
          rw [hRec]
      · simp [hlen]
    | askProver ch next =>
      rw [hst] at hAgree
      dsimp only at hAgree ⊢
      cases rRem with
      | zero => rfl
      | succ r' =>
        exact ih qRem r' (roundIdx + 1) (transcript ++ [ch])
          (next (P x roundIdx (transcript ++ [ch]))) hAgree

/-- Protocol-level oracle agreement: if `A'` agrees with `A` on `queriedStrings V P A x c`,
then `(runProtocol, queriedStrings)` is identical under `A'` and `A`. -/
theorem runProtocolPair_eq_of_oracle_agree_on_queried (V : OracleIPVerifier) (P : Prover)
    (A A' : Oracle) (x : Word) (c : Fin (2 ^ V.coinBits x.length))
    (hAgree : ∀ w ∈ queriedStrings V P A x c, A' w = A w) :
    runProtocolPair V P A' x c = runProtocolPair V P A x c :=
  execSteps_eq_of_oracle_agree V P A A' x c.val _ _ _ _ _ _ hAgree

/-- Acceptance-bit consequence of `runProtocolPair_eq_of_oracle_agree_on_queried`. -/
theorem runProtocol_eq_of_oracle_agree_on_queried (V : OracleIPVerifier) (P : Prover)
    (A A' : Oracle) (x : Word) (c : Fin (2 ^ V.coinBits x.length))
    (hAgree : ∀ w ∈ queriedStrings V P A x c, A' w = A w) :
    runProtocol V P A' x c = runProtocol V P A x c :=
  congrArg Prod.fst (runProtocolPair_eq_of_oracle_agree_on_queried V P A A' x c hAgree)

/-- Length-bounded oracle agreement: if `A'` agrees with `A` on all words of length at most
`V.maxQueryLen x.length`, then `runProtocolPair` is identical under `A'` and `A`. -/
theorem runProtocolPair_eq_of_oracle_agree_le_len (V : OracleIPVerifier) (P : Prover)
    (A A' : Oracle) (x : Word) (c : Fin (2 ^ V.coinBits x.length))
    (hAgree : ∀ w : Word, w.length ≤ V.maxQueryLen x.length → A' w = A w) :
    runProtocolPair V P A' x c = runProtocolPair V P A x c :=
  runProtocolPair_eq_of_oracle_agree_on_queried V P A A' x c
    fun w hw => hAgree w (queriedStrings_len_le V P A x c hw)

/-! ## Section 3: Exact Rational Acceptance Probability & Optimal Prover Value -/

/-- Set of coin outcomes on which interactive protocol `(V, P)` accepts `x` given oracle `A`. -/
def acceptCoins (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) :
    Finset (Fin (2 ^ V.coinBits x.length)) :=
  Finset.univ.filter (fun c => runProtocol V P A x c = true)

/-- Exact rational acceptance probability `Pr_c [V^{A,P}(x; c) = true]` over `Fin (2 ^ r(|x|))`. -/
def acceptProb (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) : ℚ :=
  ((acceptCoins V P A x).card : ℚ) / (2 ^ V.coinBits x.length : ℚ)

/-- Helper: `(2 ^ k : ℚ) > 0` for every natural number `k`. -/
theorem two_pow_rat_pos (k : ℕ) : (0 : ℚ) < (2 ^ k : ℚ) := by
  exact_mod_cast Nat.pow_pos (by decide : 0 < 2) (n := k)

/-- Every acceptance probability is nonnegative. -/
theorem acceptProb_nonneg (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) :
    0 ≤ acceptProb V P A x := by
  unfold acceptProb
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (two_pow_rat_pos _))

/-- Every acceptance probability is at most `1`. -/
theorem acceptProb_le_one (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) :
    acceptProb V P A x ≤ 1 := by
  unfold acceptProb
  rw [div_le_one (two_pow_rat_pos _)]
  have hle : (acceptCoins V P A x).card ≤ 2 ^ V.coinBits x.length := by
    calc (acceptCoins V P A x).card
        ≤ (Finset.univ : Finset (Fin (2 ^ V.coinBits x.length))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ V.coinBits x.length := by simp
  exact_mod_cast hle

/-- If `V` accepts on every coin outcome, then `acceptProb = 1`. -/
theorem acceptProb_eq_one_of_forall (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (h : ∀ c, runProtocol V P A x c = true) :
    acceptProb V P A x = 1 := by
  unfold acceptProb acceptCoins
  have hfilt : Finset.univ.filter (fun c => runProtocol V P A x c = true) = Finset.univ := by
    ext c; simp [h c]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hne : (2 ^ V.coinBits x.length : ℚ) ≠ 0 := ne_of_gt (two_pow_rat_pos _)
  exact_mod_cast div_self hne

/-- If `V` rejects on every coin outcome, then `acceptProb = 0`. -/
theorem acceptProb_eq_zero_of_forall (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (h : ∀ c, runProtocol V P A x c = false) :
    acceptProb V P A x = 0 := by
  unfold acceptProb acceptCoins
  have hfilt : Finset.univ.filter (fun c => runProtocol V P A x c = true) = ∅ := by
    ext c; simp [h c]
  rw [hfilt, Finset.card_empty]
  simp

/-- Length-bounded oracle invariance of exact acceptance probability. -/
theorem acceptProb_eq_of_oracle_agree_le_len (V : OracleIPVerifier) (P : Prover)
    (A A' : Oracle) (x : Word)
    (hAgree : ∀ w : Word, w.length ≤ V.maxQueryLen x.length → A' w = A w) :
    acceptProb V P A' x = acceptProb V P A x := by
  have hcoins : acceptCoins V P A' x = acceptCoins V P A x := by
    ext c
    simp only [acceptCoins, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [runProtocol, runProtocol, runProtocolPair_eq_of_oracle_agree_le_len V P A A' x c hAgree]
  rw [acceptProb, acceptProb, hcoins]

/-- Nonempty finite set of all acceptance counts achievable by some prover `P`. -/
noncomputable def achievableAcceptCounts (V : OracleIPVerifier) (A : Oracle) (x : Word) :
    Finset ℕ :=
  letI := Classical.decPred (fun k : ℕ => ∃ P : Prover, (acceptCoins V P A x).card = k)
  (Finset.range (2 ^ V.coinBits x.length + 1)).filter
    (fun k => ∃ P : Prover, (acceptCoins V P A x).card = k)

/-- `achievableAcceptCounts` is nonempty (witnessed by the constant empty-reply prover). -/
theorem achievableAcceptCounts_nonempty (V : OracleIPVerifier) (A : Oracle) (x : Word) :
    (achievableAcceptCounts V A x).Nonempty := by
  let P₀ : Prover := fun _ _ _ => []
  refine ⟨(acceptCoins V P₀ A x).card, ?_⟩
  classical
  simp only [achievableAcceptCounts, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, P₀, rfl⟩
  have hle : (acceptCoins V P₀ A x).card ≤ 2 ^ V.coinBits x.length := by
    calc (acceptCoins V P₀ A x).card
        ≤ (Finset.univ : Finset (Fin (2 ^ V.coinBits x.length))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ V.coinBits x.length := by simp
  omega

/-- Maximum number of accepting coins achievable by any prover against `V` and `A` on `x`. -/
noncomputable def maxAcceptCount (V : OracleIPVerifier) (A : Oracle) (x : Word) : ℕ :=
  (achievableAcceptCounts V A x).max' (achievableAcceptCounts_nonempty V A x)

/-- Exact optimal prover acceptance probability `max_P acceptProb V P A x : ℚ`. -/
noncomputable def maxAcceptProb (V : OracleIPVerifier) (A : Oracle) (x : Word) : ℚ :=
  (maxAcceptCount V A x : ℚ) / (2 ^ V.coinBits x.length : ℚ)

/-- Every prover's acceptance probability is bounded above by `maxAcceptProb V A x`. -/
theorem acceptProb_le_maxAcceptProb (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) :
    acceptProb V P A x ≤ maxAcceptProb V A x := by
  unfold acceptProb maxAcceptProb maxAcceptCount
  apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_rat_pos _))
  have hmem : (acceptCoins V P A x).card ∈ achievableAcceptCounts V A x := by
    classical
    simp only [achievableAcceptCounts, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, P, rfl⟩
    have hle : (acceptCoins V P A x).card ≤ 2 ^ V.coinBits x.length := by
      calc (acceptCoins V P A x).card
          ≤ (Finset.univ : Finset (Fin (2 ^ V.coinBits x.length))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ V.coinBits x.length := by simp
    omega
  exact_mod_cast Finset.le_max' (achievableAcceptCounts V A x) _ hmem

/-- There exists an optimal prover attaining `maxAcceptProb V A x` exactly. -/
theorem exists_optimal_prover (V : OracleIPVerifier) (A : Oracle) (x : Word) :
    ∃ P : Prover, acceptProb V P A x = maxAcceptProb V A x := by
  have hmem : maxAcceptCount V A x ∈ achievableAcceptCounts V A x :=
    Finset.max'_mem (achievableAcceptCounts V A x) (achievableAcceptCounts_nonempty V A x)
  classical
  simp only [achievableAcceptCounts, Finset.mem_filter] at hmem
  obtain ⟨P, hP⟩ := hmem.2
  exact ⟨P, by unfold acceptProb maxAcceptProb; rw [hP]⟩

/-! ## Section 4: Countable Polynomial-Query Interactive Programs & `InOracleIP` -/

/-- Canonical `ℕ`-encoding of a binary word via Mathlib's `Encodable (List Bool)`. -/
def encodeWord (w : Word) : ℕ := Encodable.encode w

/-- Total inverse decoder mapping `ℕ` back to a binary word (defaulting to `[]`). -/
def decodeWord (n : ℕ) : Word := (Encodable.decode (α := Word) n).getD []

/-- Decoding an encoded word recovers it verbatim. -/
@[simp] theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  simp [decodeWord, encodeWord]

/-- Totalized evaluation of a `Nat.Partrec.Code`, returning `0` on non-halting inputs. -/
noncomputable def evalTotal (c : Nat.Partrec.Code) (n : ℕ) : ℕ :=
  letI := Classical.dec (c.eval n).Dom
  if h : (c.eval n).Dom then (c.eval n).get h else 0

/-- If `c.eval n = Part.some v`, then `evalTotal c n = v`. -/
theorem evalTotal_of_eval_eq_some {c : Nat.Partrec.Code} {n v : ℕ}
    (h : c.eval n = Part.some v) : evalTotal c n = v := by
  classical
  unfold evalTotal
  have hdom : (c.eval n).Dom := by rw [h]; trivial
  simp only [hdom, ↓reduceDIte]
  exact (Part.get_eq_iff_eq_some).mpr h

/-- Every computable function `f : ℕ → ℕ` is realized by a concrete `Nat.Partrec.Code`
under `evalTotal`. -/
theorem exists_code_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Nat.Partrec.Code, ∀ n : ℕ, evalTotal c n = f n := by
  have hpart : Nat.Partrec (fun n => Part.some (f n)) := Partrec.nat_iff.mp hf.partrec
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  refine ⟨c, fun n => evalTotal_of_eval_eq_some ?_⟩
  exact congrFun hc n

/-- Concrete polynomial-bounded, `Nat.Partrec.Code`-backed interactive oracle verifier program.
Every field is a natural number or `Nat.Partrec.Code`, making the class explicitly countable. -/
structure OracleIPProgram where
  -- Coefficient `C` in polynomial query bound `C * (n + 1) ^ queryDeg`.
  queryCoeff : ℕ
  -- Degree `d` in polynomial query bound `queryCoeff * (n + 1) ^ d`.
  queryDeg : ℕ
  -- Coefficient in polynomial query-length bound.
  lenCoeff : ℕ
  -- Degree in polynomial query-length bound.
  lenDeg : ℕ
  -- Coefficient in polynomial round-count bound.
  roundCoeff : ℕ
  -- Degree in polynomial round-count bound.
  roundDeg : ℕ
  -- Coefficient in polynomial random-coin-bit bound.
  coinCoeff : ℕ
  -- Degree in polynomial random-coin-bit bound.
  coinDeg : ℕ
  -- Initial control state.
  initState : ℕ
  -- Program mapping `Nat.pair (Nat.pair (encodeWord x) coins) state` to an encoded `VAction`.
  actionCode : Nat.Partrec.Code
  -- Program mapping `Nat.pair state (encodeWord reply)` to the next control state.
  replyCode : Nat.Partrec.Code

/-- Polynomial query-count bound of an `OracleIPProgram`. -/
def OracleIPProgram.queryBound (prog : OracleIPProgram) (n : ℕ) : ℕ :=
  prog.queryCoeff * (n + 1) ^ prog.queryDeg

/-- Polynomial maximum query-length bound of an `OracleIPProgram`. -/
def OracleIPProgram.maxQueryLen (prog : OracleIPProgram) (n : ℕ) : ℕ :=
  prog.lenCoeff * (n + 1) ^ prog.lenDeg

/-- Polynomial round-count bound of an `OracleIPProgram`. -/
def OracleIPProgram.rounds (prog : OracleIPProgram) (n : ℕ) : ℕ :=
  prog.roundCoeff * (n + 1) ^ prog.roundDeg

/-- Polynomial random-coin-bit bound of an `OracleIPProgram`. -/
def OracleIPProgram.coinBits (prog : OracleIPProgram) (n : ℕ) : ℕ :=
  prog.coinCoeff * (n + 1) ^ prog.coinDeg

/-- Decode a natural-number action code into a concrete `VAction`:
`0` = halt `false`, `1` = halt `true`, `2 + 2*m` = oracle query, `3 + 2*m` = prover round. -/
noncomputable def decodeVAction (replyCode : Nat.Partrec.Code) (state code : ℕ) : VAction :=
  match code with
  | 0 => .halt false
  | 1 => .halt true
  | k + 2 =>
    let m := k / 2
    if k % 2 = 0 then
      let qWord := decodeWord m.unpair.1
      let sF := m.unpair.2.unpair.1
      let sT := m.unpair.2.unpair.2
      .query qWord sF sT
    else
      .askProver (decodeWord m) (fun reply => evalTotal replyCode (Nat.pair state (encodeWord reply)))

/-- Encode a `.query` action into the `2 + 2 * m` branch of `decodeVAction`. -/
def encodeQueryAction (w : Word) (sF sT : ℕ) : ℕ :=
  2 * Nat.pair (encodeWord w) (Nat.pair sF sT) + 2

/-- Encode an `.askProver` action into the `3 + 2 * m` branch of `decodeVAction`. -/
def encodeAskProverAction (ch : Word) : ℕ :=
  2 * encodeWord ch + 3

/-- Decoding `encodeQueryAction w sF sT` recovers `.query w sF sT`. -/
@[simp] theorem decodeVAction_encodeQueryAction (rc : Nat.Partrec.Code) (st : ℕ)
    (w : Word) (sF sT : ℕ) :
    decodeVAction rc st (encodeQueryAction w sF sT) = .query w sF sT := by
  unfold decodeVAction encodeQueryAction
  simp

/-- Decoding `encodeAskProverAction ch` recovers `.askProver ch ...`. -/
@[simp] theorem decodeVAction_encodeAskProverAction (rc : Nat.Partrec.Code) (st : ℕ) (ch : Word) :
    decodeVAction rc st (encodeAskProverAction ch) =
      .askProver ch (fun reply => evalTotal rc (Nat.pair st (encodeWord reply))) := by
  unfold decodeVAction encodeAskProverAction
  have hmod : (2 * encodeWord ch + 1) % 2 = 1 := by omega
  have hdiv : (2 * encodeWord ch + 1) / 2 = encodeWord ch := by omega
  simp [hmod, hdiv]

/-- Compile a countable `OracleIPProgram` into a concrete `OracleIPVerifier`. -/
noncomputable def OracleIPProgram.toVerifier (prog : OracleIPProgram) : OracleIPVerifier where
  queryBound := prog.queryBound
  maxQueryLen := prog.maxQueryLen
  rounds := prog.rounds
  coinBits := prog.coinBits
  initState := prog.initState
  step x coins state :=
    decodeVAction prog.replyCode state
      (evalTotal prog.actionCode (Nat.pair (Nat.pair (encodeWord x) coins) state))

/-- Encode an `OracleIPProgram` injectively into `ℕ`. -/
def encodeProgram (p : OracleIPProgram) : ℕ :=
  Nat.pair p.queryCoeff <| Nat.pair p.queryDeg <| Nat.pair p.lenCoeff <| Nat.pair p.lenDeg <|
    Nat.pair p.roundCoeff <| Nat.pair p.roundDeg <| Nat.pair p.coinCoeff <| Nat.pair p.coinDeg <|
      Nat.pair p.initState <| Nat.pair (Nat.Partrec.Code.encodeCode p.actionCode)
        (Nat.Partrec.Code.encodeCode p.replyCode)

/-- Effective surjective enumeration `ℕ → OracleIPProgram` decoding all 11 components. -/
def enumProgram (e : ℕ) : OracleIPProgram :=
  let (qc, r1) := e.unpair
  let (qd, r2) := r1.unpair
  let (lc, r3) := r2.unpair
  let (ld, r4) := r3.unpair
  let (rc, r5) := r4.unpair
  let (rd, r6) := r5.unpair
  let (cc, r7) := r6.unpair
  let (cd, r8) := r7.unpair
  let (st, r9) := r8.unpair
  let (ac, rep) := r9.unpair
  { queryCoeff := qc
    queryDeg := qd
    lenCoeff := lc
    lenDeg := ld
    roundCoeff := rc
    roundDeg := rd
    coinCoeff := cc
    coinDeg := cd
    initState := st
    actionCode := Nat.Partrec.Code.ofNatCode ac
    replyCode := Nat.Partrec.Code.ofNatCode rep }

/-- Left-inverse property: `enumProgram (encodeProgram p) = p`. -/
theorem enumProgram_encodeProgram (p : OracleIPProgram) :
    enumProgram (encodeProgram p) = p := by
  cases p
  simp only [enumProgram, encodeProgram, Nat.unpair_pair]
  have h1 : ∀ c : Nat.Partrec.Code,
      Nat.Partrec.Code.ofNatCode (Nat.Partrec.Code.encodeCode c) = c := fun c => by
    exact Denumerable.ofNat_encode c
  simp [h1]

/-- The effective enumeration `enumProgram : ℕ → OracleIPProgram` is literally surjective. -/
theorem enumProgram_surjective : Function.Surjective enumProgram :=
  fun p => ⟨encodeProgram p, enumProgram_encodeProgram p⟩

/-- Effective enumeration of all polynomial-query interactive oracle verifiers. -/
noncomputable def enumV (e : ℕ) : OracleIPVerifier :=
  (enumProgram e).toVerifier

/-- Acceptance specification: interactive verifier `V` decides `L` relative to oracle `A`
with completeness `≥ 2/3` and soundness `≤ 1/3`. -/
def DecidesInOracleIP (V : OracleIPVerifier) (A : Oracle) (L : Word → Prop) : Prop :=
  (∀ x : Word, L x → ∃ P : Prover, (2 : ℚ) / 3 ≤ acceptProb V P A x) ∧
  (∀ x : Word, ¬ L x → ∀ P : Prover, acceptProb V P A x ≤ (1 : ℚ) / 3)

/-- Concrete relativized class `IP^A`: languages decided with completeness `≥ 2/3` and
soundness `≤ 1/3` by some polynomial-query countable `OracleIPProgram`. -/
def InOracleIP (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ prog : OracleIPProgram, DecidesInOracleIP prog.toVerifier A L

/-! ## Section 5: Relativized `co-NP^A`, `NP^A`, `PSPACE^A` and `CoUnaryLang A` -/

/-- The Fortnow–Sipser `co-NP^A` test language: `1^n ∈ CoUnaryLang A` iff `A` contains no
strings of length `n`. -/
def CoUnaryLang (A : Oracle) (x : Word) : Prop :=
  x = unaryWord x.length ∧ ∀ w : Word, w.length = x.length → A w = false

/-- The dual `NP^A` test language: `1^n ∈ UnaryLang A` iff `A` contains at least one string
of length `n`. -/
def UnaryLang (A : Oracle) (x : Word) : Prop :=
  x = unaryWord x.length ∧ ∃ w : Word, w.length = x.length ∧ A w = true

/-- On unary inputs `1^n`, `CoUnaryLang A (1^n)` holds iff `A` is empty at length `n`. -/
theorem mem_coUnaryLang_unaryWord (A : Oracle) (n : ℕ) :
    CoUnaryLang A (unaryWord n) ↔ IsEmptyAtLen A n := by
  simp [CoUnaryLang, IsEmptyAtLen]

/-- On unary inputs `1^n`, `UnaryLang A (1^n)` holds iff `A` accepts some word of length `n`. -/
theorem mem_unaryLang_unaryWord (A : Oracle) (n : ℕ) :
    UnaryLang A (unaryWord n) ↔ ∃ w : Word, w.length = n ∧ A w = true := by
  simp [UnaryLang]

/-- Concrete deterministic polynomial-query oracle verifier taking an input `x` and a witness
`w` of polynomial length `witnessLen |x|`. -/
structure OracleWitnessVerifier where
  -- Witness length coefficient `a` in `a * n ^ d + b`.
  witnessCoeff : ℕ
  -- Witness length degree `d` in `a * n ^ d + b`.
  witnessDeg : ℕ
  -- Witness length additive constant `b` in `a * n ^ d + b`.
  witnessConst : ℕ
  -- Polynomial query-count coefficient.
  queryCoeff : ℕ
  -- Polynomial query-count degree.
  queryDeg : ℕ
  -- Polynomial query-length coefficient.
  lenCoeff : ℕ
  -- Polynomial query-length degree.
  lenDeg : ℕ
  -- Initial control state.
  initState : ℕ
  -- Transition program mapping `Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) state` to
  -- `0` (halt false), `1` (halt true), or `2 + 2 * m` (query word and branch).
  actionCode : Nat.Partrec.Code

/-- Polynomial witness-length function of an `OracleWitnessVerifier`. -/
def OracleWitnessVerifier.witnessLen (V : OracleWitnessVerifier) (n : ℕ) : ℕ :=
  V.witnessCoeff * n ^ V.witnessDeg + V.witnessConst

/-- Polynomial query-count bound of an `OracleWitnessVerifier`. -/
def OracleWitnessVerifier.queryBound (V : OracleWitnessVerifier) (n : ℕ) : ℕ :=
  V.queryCoeff * (n + 1) ^ V.queryDeg

/-- Polynomial query-length bound of an `OracleWitnessVerifier`. -/
def OracleWitnessVerifier.maxQueryLen (V : OracleWitnessVerifier) (n : ℕ) : ℕ :=
  V.lenCoeff * (n + 1) ^ V.lenDeg

/-- Deterministic oracle-querying step loop for `OracleWitnessVerifier`. -/
noncomputable def execWitnessSteps (V : OracleWitnessVerifier) (A : Oracle) (x w : Word) :
    ℕ → ℕ → Bool
  | 0, _ => false
  | qRem + 1, state =>
    let code := evalTotal V.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) state)
    match code with
    | 0 => false
    | 1 => true
    | k + 2 =>
      let m := k / 2
      if k % 2 = 0 then
        let qWord := decodeWord m.unpair.1
        let sF := m.unpair.2.unpair.1
        let sT := m.unpair.2.unpair.2
        if qWord.length ≤ V.maxQueryLen x.length then
          execWitnessSteps V A x w qRem (if A qWord then sT else sF)
        else false
      else false

/-- Deterministic Boolean decision `V.check A x w` making at most `V.queryBound |x|` queries. -/
noncomputable def OracleWitnessVerifier.check (V : OracleWitnessVerifier) (A : Oracle)
    (x w : Word) : Bool :=
  execWitnessSteps V A x w (V.queryBound x.length + 1) V.initState

/-- Concrete relativized class `co-NP^A`: universal quantification over polynomial-length
witnesses checked by a deterministic polynomial-query oracle verifier. -/
def InOracleCoNP (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ V : OracleWitnessVerifier, ∀ x : Word,
    L x ↔ ∀ w : Word, w.length = V.witnessLen x.length → V.check A x w = true

/-- Concrete relativized class `NP^A`: existential quantification over polynomial-length
witnesses checked by a deterministic polynomial-query oracle verifier. -/
def InOracleNP (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ V : OracleWitnessVerifier, ∀ x : Word,
    L x ↔ ∃ w : Word, w.length = V.witnessLen x.length ∧ V.check A x w = true

/-- Alternating quantifier block evaluator over fixed-length binary words (`true` = `∃`,
`false` = `∀`). -/
def evalQuantBlocks : List Bool → ℕ → (Word → Bool) → Word → Prop
  | [], _, f, acc => f acc = true
  | true :: qs, m, f, acc => ∃ w : Word, w.length = m ∧ evalQuantBlocks qs m f (acc ++ w)
  | false :: qs, m, f, acc => ∀ w : Word, w.length = m → evalQuantBlocks qs m f (acc ++ w)

/-- Concrete relativized `PSPACE^A` modeled via polynomial-depth alternating quantifier
prefixes (`qs : ℕ → List Bool` of polynomial length) over a polynomial-query deterministic
oracle verifier. -/
def InOraclePSPACE (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ (V : OracleWitnessVerifier) (qs : ℕ → List Bool) (c d : ℕ),
    (∀ n, (qs n).length ≤ c * (n + 1) ^ d) ∧
    (∀ x : Word, L x ↔ evalQuantBlocks (qs x.length) (V.witnessLen x.length) (V.check A x) [])

/-- Unconditional inclusion `co-NP^A ⊆ PSPACE^A` for every oracle `A` (single universal block). -/
theorem inOracleCoNP_subset_inOraclePSPACE {A : Oracle} {L : Word → Prop}
    (h : InOracleCoNP A L) : InOraclePSPACE A L := by
  obtain ⟨V, hV⟩ := h
  refine ⟨V, fun _ => [false], 1, 0, fun _ => by simp, fun x => ?_⟩
  simpa [evalQuantBlocks] using hV x

/-- Unconditional inclusion `NP^A ⊆ PSPACE^A` for every oracle `A` (single existential block). -/
theorem inOracleNP_subset_inOraclePSPACE {A : Oracle} {L : Word → Prop}
    (h : InOracleNP A L) : InOraclePSPACE A L := by
  obtain ⟨V, hV⟩ := h
  refine ⟨V, fun _ => [true], 1, 0, fun _ => by simp, fun x => ?_⟩
  simpa [evalQuantBlocks] using hV x

/-- Helper: `encodeWord : Word → ℕ` is `Primrec`. -/
theorem primrec_encodeWord : Primrec encodeWord :=
  Primrec.encode

/-- Helper: `decodeWord : ℕ → Word` is `Primrec`. -/
theorem primrec_decodeWord : Primrec decodeWord :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

/-- Helper: `unaryWord : ℕ → Word` is `Primrec`. -/
theorem primrec_unaryWord : Primrec unaryWord := by
  have hmap : Primrec (fun n : ℕ => (List.range n).map (fun _ => true)) :=
    Primrec.list_map Primrec.list_range (Primrec.const true)
  refine hmap.of_eq fun n => ?_
  simp [unaryWord, List.map_const']

/-- Helper: `encodeQueryAction` is `Primrec`. -/
theorem primrec_encodeQueryAction {α : Type*} [Primcodable α]
    {w : α → Word} {sF sT : α → ℕ}
    (hw : Primrec w) (hsF : Primrec sF) (hsT : Primrec sT) :
    Primrec (fun a => encodeQueryAction (w a) (sF a) (sT a)) := by
  unfold encodeQueryAction
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (primrec_encodeWord.comp hw) (Primrec₂.natPair.comp hsF hsT)))
    (Primrec.const 2)

/-- Transition function for the 1-query universal `co-NP^A` verifier deciding `CoUnaryLang A`. -/
def coUnaryActionFn (n : ℕ) : ℕ :=
  let (xw, st) := n.unpair
  let x := decodeWord xw.unpair.1
  let w := decodeWord xw.unpair.2
  if st = 0 then
    if x = unaryWord x.length then
      encodeQueryAction w 1 2
    else 0
  else if st = 1 then 1
  else 0

/-- `coUnaryActionFn` is primitive recursive (hence computable). -/
theorem primrec_coUnaryActionFn : Primrec coUnaryActionFn := by
  unfold coUnaryActionFn
  have hx : Primrec (fun n : ℕ => decodeWord n.unpair.1.unpair.1) :=
    primrec_decodeWord.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hw : Primrec (fun n : ℕ => decodeWord n.unpair.1.unpair.2) :=
    primrec_decodeWord.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hst : Primrec (fun n : ℕ => n.unpair.2) :=
    Primrec.snd.comp Primrec.unpair
  have hst0 : PrimrecPred (fun n : ℕ => n.unpair.2 = 0) :=
    Primrec.eq.comp hst (Primrec.const 0)
  have hst1 : PrimrecPred (fun n : ℕ => n.unpair.2 = 1) :=
    Primrec.eq.comp hst (Primrec.const 1)
  have hun : PrimrecPred (fun n : ℕ =>
      decodeWord n.unpair.1.unpair.1 = unaryWord (decodeWord n.unpair.1.unpair.1).length) :=
    Primrec.eq.comp hx (primrec_unaryWord.comp (Primrec.list_length.comp hx))
  have hq : Primrec (fun n : ℕ => encodeQueryAction (decodeWord n.unpair.1.unpair.2) 1 2) :=
    primrec_encodeQueryAction hw (Primrec.const 1) (Primrec.const 2)
  exact Primrec.ite hst0
    (Primrec.ite hun hq (Primrec.const 0))
    (Primrec.ite hst1 (Primrec.const 1) (Primrec.const 0))

/-- `coUnaryActionFn` is computable, so it compiles to a `Nat.Partrec.Code`. -/
theorem computable_coUnaryActionFn : Computable coUnaryActionFn :=
  primrec_coUnaryActionFn.to_comp

/-- Concrete 1-query universal `co-NP^A` verifier for `CoUnaryLang A`. -/
noncomputable def coUnaryVerifier : OracleWitnessVerifier where
  witnessCoeff := 1
  witnessDeg := 1
  witnessConst := 0
  queryCoeff := 1
  queryDeg := 0
  lenCoeff := 1
  lenDeg := 1
  initState := 0
  actionCode := Classical.choose (exists_code_of_computable computable_coUnaryActionFn)

/-- Evaluation spec for `coUnaryVerifier.actionCode`. -/
theorem coUnaryVerifier_actionCode_spec (n : ℕ) :
    evalTotal coUnaryVerifier.actionCode n = coUnaryActionFn n :=
  Classical.choose_spec (exists_code_of_computable computable_coUnaryActionFn) n

/-- Exact behavior of `coUnaryVerifier.check A x w` when `w.length = x.length`. -/
theorem coUnaryVerifier_check_iff (A : Oracle) (x w : Word) (hw : w.length = x.length) :
    coUnaryVerifier.check A x w = true ↔ x = unaryWord x.length ∧ A w = false := by
  unfold OracleWitnessVerifier.check
  have hqb : coUnaryVerifier.queryBound x.length = 1 := by
    simp [OracleWitnessVerifier.queryBound, coUnaryVerifier]
  have hml : coUnaryVerifier.maxQueryLen x.length = x.length + 1 := by
    simp [OracleWitnessVerifier.maxQueryLen, coUnaryVerifier]
  have hinit : coUnaryVerifier.initState = 0 := rfl
  rw [hqb, hinit]
  dsimp only [execWitnessSteps]
  rw [coUnaryVerifier_actionCode_spec]
  simp only [coUnaryActionFn, Nat.unpair_pair, decodeWord_encodeWord, ↓reduceIte]
  split_ifs with hx
  · simp only [encodeQueryAction]
    have hmod : (2 * Nat.pair (encodeWord w) (Nat.pair 1 2)) % 2 = 0 := by omega
    have hdiv : (2 * Nat.pair (encodeWord w) (Nat.pair 1 2)) / 2 =
        Nat.pair (encodeWord w) (Nat.pair 1 2) := by omega
    have hlen : w.length ≤ coUnaryVerifier.maxQueryLen x.length := by
      rw [hml, hw]; omega
    simp only [hmod, hdiv, Nat.unpair_pair, decodeWord_encodeWord, ↓reduceIte, hlen]
    cases hAw : A w with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [coUnaryVerifier_actionCode_spec]
      simp only [coUnaryActionFn, Nat.unpair_pair, ↓reduceIte]
      exact iff_of_true rfl ⟨hx, trivial⟩
    | true =>
      simp only [↓reduceIte]
      rw [coUnaryVerifier_actionCode_spec]
      simp [coUnaryActionFn]
  · simp [hx]

/-- **Unconditional `co-NP^A` Membership (`coUnaryLang_mem_coNP`):** For EVERY oracle `A`,
`CoUnaryLang A` belongs to `co-NP^A`, witnessed by the concrete 1-query verifier
`coUnaryVerifier`. -/
theorem coUnaryLang_mem_coNP (A : Oracle) : InOracleCoNP A (CoUnaryLang A) := by
  refine ⟨coUnaryVerifier, fun x => ?_⟩
  have hwl : coUnaryVerifier.witnessLen x.length = x.length := by
    simp [OracleWitnessVerifier.witnessLen, coUnaryVerifier]
  rw [hwl]
  constructor
  · rintro ⟨hx, hA⟩ w hw
    exact (coUnaryVerifier_check_iff A x w hw).mpr ⟨hx, hA w hw⟩
  · intro h
    have hw0 : (unaryWord x.length).length = x.length := unaryWord_length _
    have hx := ((coUnaryVerifier_check_iff A x (unaryWord x.length) hw0).mp (h _ hw0)).1
    exact ⟨hx, fun w hw => ((coUnaryVerifier_check_iff A x w hw).mp (h w hw)).2⟩

/-- For EVERY oracle `A`, `CoUnaryLang A ∈ PSPACE^A`. -/
theorem coUnaryLang_mem_pspace (A : Oracle) : InOraclePSPACE A (CoUnaryLang A) :=
  inOracleCoNP_subset_inOraclePSPACE (coUnaryLang_mem_coNP A)

/-- Transition function for the 1-query existential `NP^A` verifier deciding `UnaryLang A`. -/
def unaryActionFn (n : ℕ) : ℕ :=
  let (xw, st) := n.unpair
  let x := decodeWord xw.unpair.1
  let w := decodeWord xw.unpair.2
  if st = 0 then
    if x = unaryWord x.length then
      encodeQueryAction w 2 1
    else 0
  else if st = 1 then 1
  else 0

/-- `unaryActionFn` is primitive recursive. -/
theorem primrec_unaryActionFn : Primrec unaryActionFn := by
  unfold unaryActionFn
  have hx : Primrec (fun n : ℕ => decodeWord n.unpair.1.unpair.1) :=
    primrec_decodeWord.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hw : Primrec (fun n : ℕ => decodeWord n.unpair.1.unpair.2) :=
    primrec_decodeWord.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hst : Primrec (fun n : ℕ => n.unpair.2) :=
    Primrec.snd.comp Primrec.unpair
  have hst0 : PrimrecPred (fun n : ℕ => n.unpair.2 = 0) :=
    Primrec.eq.comp hst (Primrec.const 0)
  have hst1 : PrimrecPred (fun n : ℕ => n.unpair.2 = 1) :=
    Primrec.eq.comp hst (Primrec.const 1)
  have hun : PrimrecPred (fun n : ℕ =>
      decodeWord n.unpair.1.unpair.1 = unaryWord (decodeWord n.unpair.1.unpair.1).length) :=
    Primrec.eq.comp hx (primrec_unaryWord.comp (Primrec.list_length.comp hx))
  have hq : Primrec (fun n : ℕ => encodeQueryAction (decodeWord n.unpair.1.unpair.2) 2 1) :=
    primrec_encodeQueryAction hw (Primrec.const 2) (Primrec.const 1)
  exact Primrec.ite hst0
    (Primrec.ite hun hq (Primrec.const 0))
    (Primrec.ite hst1 (Primrec.const 1) (Primrec.const 0))

/-- `unaryActionFn` is computable. -/
theorem computable_unaryActionFn : Computable unaryActionFn :=
  primrec_unaryActionFn.to_comp

/-- Concrete 1-query existential `NP^A` verifier for `UnaryLang A`. -/
noncomputable def unaryNPVerifier : OracleWitnessVerifier where
  witnessCoeff := 1
  witnessDeg := 1
  witnessConst := 0
  queryCoeff := 1
  queryDeg := 0
  lenCoeff := 1
  lenDeg := 1
  initState := 0
  actionCode := Classical.choose (exists_code_of_computable computable_unaryActionFn)

/-- Evaluation spec for `unaryNPVerifier.actionCode`. -/
theorem unaryNPVerifier_actionCode_spec (n : ℕ) :
    evalTotal unaryNPVerifier.actionCode n = unaryActionFn n :=
  Classical.choose_spec (exists_code_of_computable computable_unaryActionFn) n

/-- Exact behavior of `unaryNPVerifier.check A x w` when `w.length = x.length`. -/
theorem unaryNPVerifier_check_iff (A : Oracle) (x w : Word) (hw : w.length = x.length) :
    unaryNPVerifier.check A x w = true ↔ x = unaryWord x.length ∧ A w = true := by
  unfold OracleWitnessVerifier.check
  have hqb : unaryNPVerifier.queryBound x.length = 1 := by
    simp [OracleWitnessVerifier.queryBound, unaryNPVerifier]
  have hml : unaryNPVerifier.maxQueryLen x.length = x.length + 1 := by
    simp [OracleWitnessVerifier.maxQueryLen, unaryNPVerifier]
  have hinit : unaryNPVerifier.initState = 0 := rfl
  rw [hqb, hinit]
  dsimp only [execWitnessSteps]
  rw [unaryNPVerifier_actionCode_spec]
  simp only [unaryActionFn, Nat.unpair_pair, decodeWord_encodeWord, ↓reduceIte]
  split_ifs with hx
  · simp only [encodeQueryAction]
    have hmod : (2 * Nat.pair (encodeWord w) (Nat.pair 2 1)) % 2 = 0 := by omega
    have hdiv : (2 * Nat.pair (encodeWord w) (Nat.pair 2 1)) / 2 =
        Nat.pair (encodeWord w) (Nat.pair 2 1) := by omega
    have hlen : w.length ≤ unaryNPVerifier.maxQueryLen x.length := by
      rw [hml, hw]; omega
    simp only [hmod, hdiv, Nat.unpair_pair, decodeWord_encodeWord, ↓reduceIte, hlen]
    cases hAw : A w with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [unaryNPVerifier_actionCode_spec]
      simp [unaryActionFn]
    | true =>
      simp only [↓reduceIte]
      rw [unaryNPVerifier_actionCode_spec]
      simp only [unaryActionFn, Nat.unpair_pair, ↓reduceIte]
      exact iff_of_true rfl ⟨hx, trivial⟩
  · simp [hx]

/-- **Unconditional `NP^A` Membership (`unaryLang_mem_np`):** For EVERY oracle `A`,
`UnaryLang A` belongs to `NP^A`, witnessed by the concrete 1-query verifier `unaryNPVerifier`. -/
theorem unaryLang_mem_np (A : Oracle) : InOracleNP A (UnaryLang A) := by
  refine ⟨unaryNPVerifier, fun x => ?_⟩
  have hwl : unaryNPVerifier.witnessLen x.length = x.length := by
    simp [OracleWitnessVerifier.witnessLen, unaryNPVerifier]
  rw [hwl]
  constructor
  · rintro ⟨hx, w, hw, hAw⟩
    exact ⟨w, hw, (unaryNPVerifier_check_iff A x w hw).mpr ⟨hx, hAw⟩⟩
  · rintro ⟨w, hw, hcheck⟩
    have ⟨hx, hAw⟩ := (unaryNPVerifier_check_iff A x w hw).mp hcheck
    exact ⟨hx, w, hw, hAw⟩

end PNP.FS88
