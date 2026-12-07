/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BLS84PositiveAndBoundedRelCore
import Mathlib.Data.Nat.Pairing

/-!
# Sharpness Contrast with Baker–Gill–Solovay Unbounded `NP(A)` & Concrete Witnesses (BLS 1984)

This module proves that the polynomial tree-wide query-pool bound `|AllTreeQueries M A x| ≤ p(|x|)`
in Book–Long–Selman (1984) is **strictly indispensable**, directly contrasting positive
relativization (`P = NP ↔ ∀ A, P(A) = NP_B(A)`) against the Baker–Gill–Solovay (1975)
relativization barrier for unbounded `NP(A)`:

1. **Baker–Gill–Solovay Unary Test Language & Exponential Query Pool (Section 1):**
   Defines `bgsUnaryLang A := { 1^n | ∃ w ∈ {0,1}^n, A w = true }` and its concrete
   `NDetOracleMachine` `bgsUnaryMachine`. Proves:
   - `bgsUnaryMachine_in_NPA`: `bgsUnaryLang A ∈ NP(A)` for every oracle `A`;
   - `bgsUnaryMachine_one_query_per_branch`: EVERY nondeterministic branch makes at most **1**
     oracle query;
   - **`unbounded_np_query_pool_exp`**: the total tree-wide query pool on `1^n` has exact
     exponential cardinality **`(AllTreeQueries bgsUnaryMachine A (1^n)).card = 2 ^ n`**!
2. **Exact Adversary Query Lower Bound (Section 2):**
   Proves **`bgs_single_branch_query_lower_bound`**: any deterministic `DetOracleTree` making
   strictly fewer than `2 ^ n` queries on `emptyOracle` (in particular any tree of depth `< 2 ^ n`)
   fails to distinguish `emptyOracle` from a single-string oracle `A_w*` agreeing on every queried
   string while flipping `bgsUnaryLang _ (1^n)`!
3. **Explicit Diagonalizing Baker–Gill–Solovay Separating Oracle & Dichotomy (Section 3):**
   Constructs an explicit injective Gödel encoding of `PolyOracleWord` / `PolyOracleBool` into `Nat`,
   performs constructive stagewise diagonalization to build a concrete oracle `bgsSepOracle` with
   `bgsUnaryLang bgsSepOracle ∈ NP(bgsSepOracle) \ P(bgsSepOracle)` (`exists_bgs_separating_oracle`),
   and proves **`bls84_barrier_bypass_dichotomy`** alongside the conditional strict separation
   `P = NP → ∃ A L, InNPA A L ∧ ¬InNPB A L` (`bls84_strict_inclusion_under_P_eq_NP`).
4. **Concrete Kernel-Checked `rfl` / `decide` Witnesses (Section 4):**
   Defines executable `discoverQueryPool` on `NDetOracleTree` and proves by `decide` / `rfl`:
   - On a branching-factor-2 tree with query pool size `3`, `discoverQueryPool` finds every active
     query in `≤ 3` rounds and matches `t.eval A` across ALL `8` Boolean truth assignments;
   - For `n = 3`, concrete depth-2 deterministic query tree adversary witnesses `advOracle1`,
     `advOracle2` agree on all queried strings yet disagree on `bgsUnaryLang _ [true, true, true]`.
-/

set_option autoImplicit false

namespace PNP.BLS84

/-! ## Section 1: Baker–Gill–Solovay Unary Language & Exponential Query Pool -/

/-- Classic Baker–Gill–Solovay unary test language:
`bgsUnaryLang A x = true` iff `x = 1^n` and some length-`n` binary string `w` lies in `A`. -/
def bgsUnaryLang (A : Word → Bool) (x : Word) : Bool :=
  x.all (· == true) && (wordsOfLen x.length).any A

/-- Concrete `NDetOracleMachine` accepting `bgsUnaryLang A` with at most **1** oracle query
per branch (`wCoeff = 1, wDeg = 1` so `wBound n = n + 1 ≥ n`). -/
def bgsUnaryMachine : NDetOracleMachine where
  wCoeff := 1
  wDeg := 1
  verifier :=
    .ite (.and (.isTally (.fst .id))
           (.and (.leLen (.fst .id) (.snd .id)) (.leLen (.snd .id) (.fst .id))))
      (.query (.snd .id))
      (.const false)

/-- `bgsUnaryMachine` accepts `bgsUnaryLang A` for every oracle `A`. -/
theorem bgsUnaryMachine_accepts (A : Word → Bool) (x : Word) :
    bgsUnaryMachine.accepts A x = bgsUnaryLang A x := by
  apply Bool.eq_iff_iff.mpr
  rw [NDetOracleMachine.accepts_eq_true_iff]
  simp only [bgsUnaryLang, Bool.and_eq_true, List.any_eq_true, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨w, _, hv⟩
    simp only [bgsUnaryMachine, evalB, evalW, unpairWord_pairWord, Option.map_some,
      Option.getD_some] at hv
    split_ifs at hv with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.1, w, Nat.le_antisymm hcond.2.2 hcond.2.1, hv⟩
  · rintro ⟨htally, w, hlen, hAw⟩
    refine ⟨w, ?_, ?_⟩
    · simp only [bgsUnaryMachine, NDetOracleMachine.wBound, Nat.one_mul, Nat.pow_one]
      omega
    · simp only [bgsUnaryMachine, evalB, evalW, unpairWord_pairWord, Option.map_some,
        Option.getD_some, htally, hlen, Nat.le_refl, decide_true, Bool.and_self, ↓reduceIte, hAw]

/-- `bgsUnaryLang A` belongs to `NP(A)` for every oracle `A`. -/
theorem bgsUnaryMachine_in_NPA (A : Word → Bool) : InNPA A (bgsUnaryLang A) :=
  ⟨bgsUnaryMachine, bgsUnaryMachine_accepts A⟩

/-- Every single nondeterministic branch of `bgsUnaryMachine` issues at most **1** oracle query! -/
theorem bgsUnaryMachine_one_query_per_branch (A : Word → Bool) (x w : Word) :
    (queriesB A bgsUnaryMachine.verifier (pairWord x w)).length ≤ 1 := by
  simp only [bgsUnaryMachine, queriesB, queriesW, evalB, evalW, unpairWord_pairWord,
    Option.map_some, Option.getD_some, List.nil_append]
  split_ifs <;> simp

/-- Exact query pool of `bgsUnaryMachine` on unary input `1^n` is the entire hypercube `{0,1}^n`. -/
theorem allTreeQueries_bgsUnaryMachine_eq (A : Word → Bool) (n : Nat) :
    AllTreeQueries bgsUnaryMachine A (List.replicate n true) = (wordsOfLen n).toFinset := by
  ext q
  rw [mem_allTreeQueries_iff, List.mem_toFinset, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨w, _, hq⟩
    simp only [bgsUnaryMachine, queriesB, queriesW, evalB, evalW, unpairWord_pairWord,
      Option.map_some, Option.getD_some, List.nil_append] at hq
    split_ifs at hq with hcond
    · simp only [List.mem_singleton] at hq
      subst hq
      simp only [Bool.and_eq_true, List.length_replicate, decide_eq_true_eq] at hcond
      exact Nat.le_antisymm hcond.2.2 hcond.2.1
    · simp at hq
  · intro hqlen
    refine ⟨q, ?_, ?_⟩
    · simp only [bgsUnaryMachine, NDetOracleMachine.wBound, List.length_replicate, Nat.one_mul,
        Nat.pow_one]
      omega
    · simp [bgsUnaryMachine, queriesB, queriesW, evalB, evalW, hqlen]

/-- **Flagship Theorem 3a (`unbounded_np_query_pool_exp`):**
Even though `bgsUnaryMachine` makes at most **1** oracle query on each individual branch, its
tree-wide total query pool on `1^n` has exact **exponential** cardinality `2 ^ n` for every
oracle `A` and every `n : Nat`. -/
theorem unbounded_np_query_pool_exp (A : Word → Bool) (n : Nat) :
    (AllTreeQueries bgsUnaryMachine A (List.replicate n true)).card = 2 ^ n := by
  rw [allTreeQueries_bgsUnaryMachine_eq A n, List.toFinset_card_of_nodup (wordsOfLen_nodup n),
    wordsOfLen_length n]

/-! ## Section 2: Exact Adversary Query Lower Bound (`2 ^ n` Queries Required) -/

/-- Helper: if a list `qs` has length strictly less than `2 ^ n`, some length-`n` word avoids `qs`. -/
theorem exists_word_not_mem_of_length_lt (n : Nat) (qs : List Word) (hlt : qs.length < 2 ^ n) :
    ∃ w : Word, w.length = n ∧ w ∉ qs := by
  by_contra hall
  push Not at hall
  have hsub : (wordsOfLen n).toFinset ⊆ qs.toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    exact hall w (mem_wordsOfLen_iff.mp hw)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (wordsOfLen_nodup n), wordsOfLen_length] at hcard
  have hle := List.toFinset_card_le qs
  omega

/-- Point-flip oracle accepting ONLY the single string `wStar`. -/
def singletonOracle (wStar : Word) : Word → Bool :=
  fun q => decide (q = wStar)

/-- `bgsUnaryLang` rejects `1^n` on `emptyOracle`. -/
@[simp] theorem bgsUnaryLang_emptyOracle (n : Nat) :
    bgsUnaryLang emptyOracle (List.replicate n true) = false := by
  simp [bgsUnaryLang, emptyOracle]

/-- `bgsUnaryLang` accepts `1^n` on `singletonOracle wStar` whenever `wStar.length = n`. -/
theorem bgsUnaryLang_singletonOracle {n : Nat} {wStar : Word} (hlen : wStar.length = n) :
    bgsUnaryLang (singletonOracle wStar) (List.replicate n true) = true := by
  simp only [bgsUnaryLang, List.length_replicate, Bool.and_eq_true, List.all_replicate,
    beq_self_eq_true, List.any_eq_true, mem_wordsOfLen_iff, singletonOracle, decide_eq_true_eq]
  refine ⟨by cases n <;> rfl, wStar, hlen, rfl⟩

/-- **Flagship Theorem 3b (`bgs_single_branch_query_lower_bound`):**
For ANY deterministic adaptive query tree `t : DetOracleTree` making strictly fewer than `2 ^ n`
queries on `emptyOracle` (in particular, ANY tree with `t.depth < 2 ^ n`), there exists an
adversarial single-string oracle `A_adv` agreeing with `emptyOracle` on ALL queries made by `t`
such that `t.eval A_adv = t.eval emptyOracle` while `bgsUnaryLang A_adv (1^n) ≠ bgsUnaryLang
emptyOracle (1^n)`. Consequently, no `< 2 ^ n`-query deterministic tree can decide `bgsUnaryLang`
across all oracles. -/
theorem bgs_single_branch_query_lower_bound (n : Nat) (t : DetOracleTree)
    (hlt : (t.pathQueries emptyOracle).length < 2 ^ n) :
    ∃ A_adv : Word → Bool,
      (∀ q ∈ t.pathQueries emptyOracle, A_adv q = emptyOracle q) ∧
      t.eval A_adv = t.eval emptyOracle ∧
      bgsUnaryLang A_adv (List.replicate n true) ≠
        bgsUnaryLang emptyOracle (List.replicate n true) ∧
      (t.eval emptyOracle ≠ bgsUnaryLang emptyOracle (List.replicate n true) ∨
        t.eval A_adv ≠ bgsUnaryLang A_adv (List.replicate n true)) := by
  obtain ⟨wStar, hlen, hnotmem⟩ := exists_word_not_mem_of_length_lt n (t.pathQueries emptyOracle) hlt
  refine ⟨singletonOracle wStar, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hne : q ≠ wStar := fun h => hnotmem (h ▸ hq)
    simp [singletonOracle, emptyOracle, hne]
  · exact (DetOracleValTree.eval_and_queries_congr t fun q hq => by
      have hne : q ≠ wStar := fun h => hnotmem (h ▸ hq)
      simp [singletonOracle, emptyOracle, hne]).1
  · rw [bgsUnaryLang_singletonOracle hlen, bgsUnaryLang_emptyOracle]
    decide
  · have heq : t.eval (singletonOracle wStar) = t.eval emptyOracle :=
      (DetOracleValTree.eval_and_queries_congr t fun q hq => by
        have hne : q ≠ wStar := fun h => hnotmem (h ▸ hq)
        simp [singletonOracle, emptyOracle, hne]).1
    rw [heq, bgsUnaryLang_singletonOracle hlen, bgsUnaryLang_emptyOracle]
    cases t.eval emptyOracle <;> simp

/-- Depth-bound corollary of `bgs_single_branch_query_lower_bound`: every deterministic tree
of depth `< 2 ^ n` fails to decide `bgsUnaryLang _ (1^n)` uniformly over all oracles. -/
theorem bgs_depth_lower_bound (n : Nat) (t : DetOracleTree) (hdepth : t.depth < 2 ^ n) :
    ∃ A : Word → Bool, t.eval A ≠ bgsUnaryLang A (List.replicate n true) := by
  have hlt : (t.pathQueries emptyOracle).length < 2 ^ n :=
    Nat.lt_of_le_of_lt (DetOracleValTree.pathQueries_length_le_depth emptyOracle t) hdepth
  obtain ⟨A_adv, _, _, _, hfail⟩ := bgs_single_branch_query_lower_bound n t hlt
  rcases hfail with h0 | h1
  · exact ⟨emptyOracle, h0⟩
  · exact ⟨A_adv, h1⟩

/-! ## Section 3: Explicit Countable Baker–Gill–Solovay Separating Oracle & Dichotomy -/

/-- Explicit injective Gödel encoding of `Word` into `Nat`. -/
def codeWord : Word → Nat
  | [] => 0
  | b :: rest => Nat.pair (if b then 1 else 0) (codeWord rest) + 1

/-- Injectivity of `codeWord`. -/
theorem codeWord_injective : Function.Injective codeWord := by
  intro w₁ w₂ h
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp [codeWord] at h
  | cons b₁ r₁ ih =>
    cases w₂ with
    | nil => simp [codeWord] at h
    | cons b₂ r₂ =>
      simp only [codeWord, Nat.add_right_cancel_iff] at h
      have hp := Nat.pair_eq_pair.mp h
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      rw [hb, ih hp.2]

/-- Encodes a 4-tuple of natural numbers injectively via nested `Nat.pair`. -/
def pair4 (a b c d : Nat) : Nat := Nat.pair a (Nat.pair b (Nat.pair c d))

/-- Injectivity of `pair4`. -/
theorem pair4_injective {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Nat}
    (h : pair4 a₁ b₁ c₁ d₁ = pair4 a₂ b₂ c₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  simp only [pair4, Nat.pair_eq_pair] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

mutual
  /-- Explicit injective Gödel numbering of `PolyOracleWord` into `Nat`. -/
  def codeProgW : PolyOracleWord → Nat
    | .id => Nat.pair 0 0
    | .const w => Nat.pair 1 (codeWord w)
    | .cons b e => Nat.pair 2 (Nat.pair (if b then 1 else 0) (codeProgW e))
    | .tail e => Nat.pair 3 (codeProgW e)
    | .append e₁ e₂ => Nat.pair 4 (Nat.pair (codeProgW e₁) (codeProgW e₂))
    | .pair e₁ e₂ => Nat.pair 5 (Nat.pair (codeProgW e₁) (codeProgW e₂))
    | .fst e => Nat.pair 6 (codeProgW e)
    | .snd e => Nat.pair 7 (codeProgW e)
    | .takeLen eB e => Nat.pair 8 (Nat.pair (codeProgW eB) (codeProgW e))
    | .polyPad c d e => Nat.pair 9 (Nat.pair c (Nat.pair d (codeProgW e)))
    | .ite b e₁ e₂ => Nat.pair 10 (Nat.pair (codeProgB b) (Nat.pair (codeProgW e₁) (codeProgW e₂)))
    | .comp e₁ e₂ => Nat.pair 11 (Nat.pair (codeProgW e₁) (codeProgW e₂))
    | .iter eS eC init step =>
      Nat.pair 12 (pair4 (codeProgW eS) (codeProgW eC) (codeProgW init) (codeProgW step))

  /-- Explicit injective Gödel numbering of `PolyOracleBool` into `Nat`. -/
  def codeProgB : PolyOracleBool → Nat
    | .const b => Nat.pair 0 (if b then 1 else 0)
    | .eq e₁ e₂ => Nat.pair 1 (Nat.pair (codeProgW e₁) (codeProgW e₂))
    | .leLen e₁ e₂ => Nat.pair 2 (Nat.pair (codeProgW e₁) (codeProgW e₂))
    | .isPrefix e₁ e₂ => Nat.pair 3 (Nat.pair (codeProgW e₁) (codeProgW e₂))
    | .isTally e => Nat.pair 4 (codeProgW e)
    | .headIsTrue e => Nat.pair 5 (codeProgW e)
    | .tableHas eT eQ => Nat.pair 6 (Nat.pair (codeProgW eT) (codeProgW eQ))
    | .tableGet eT eQ => Nat.pair 7 (Nat.pair (codeProgW eT) (codeProgW eQ))
    | .not p => Nat.pair 8 (codeProgB p)
    | .and p₁ p₂ => Nat.pair 9 (Nat.pair (codeProgB p₁) (codeProgB p₂))
    | .or p₁ p₂ => Nat.pair 10 (Nat.pair (codeProgB p₁) (codeProgB p₂))
    | .ite b p₁ p₂ => Nat.pair 11 (Nat.pair (codeProgB b) (Nat.pair (codeProgB p₁) (codeProgB p₂)))
    | .query e => Nat.pair 12 (codeProgW e)
    | .comp p e => Nat.pair 13 (Nat.pair (codeProgB p) (codeProgW e))
end

/-- Mutual injectivity of `codeProgW` and `codeProgB`. -/
theorem codeProg_injective :
    Function.Injective codeProgW ∧ Function.Injective codeProgB := by
  have hrec : ∀ e₁ e₂, codeProgW e₁ = codeProgW e₂ → e₁ = e₂ := fun e₁ =>
    PolyOracleWord.rec
      (motive_1 := fun e₁ => ∀ e₂, codeProgW e₁ = codeProgW e₂ → e₁ = e₂)
      (motive_2 := fun p₁ => ∀ p₂, codeProgB p₁ = codeProgB p₂ → p₁ = p₂)
      (fun e₂ h => by cases e₂ <;> simp [codeProgW, Nat.pair_eq_pair] at h; rfl)
      (fun w₁ e₂ h => by
        cases e₂ <;> simp [codeProgW, Nat.pair_eq_pair] at h
        exact congrArg PolyOracleWord.const (codeWord_injective h))
      (fun b₁ e₁ ih e₂ h => by
        cases e₂ <;> simp [codeProgW, Nat.pair_eq_pair] at h
        rename_i b₂ e₂'
        have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
        rw [hb, ih e₂' h.2])
      (fun e₁ ih e₂ h => by
        cases e₂ <;> simp [codeProgW, Nat.pair_eq_pair] at h
        exact congrArg PolyOracleWord.tail (ih _ h))
      (fun e₁ e₂ ih₁ ih₂ e' h => by
        cases e' <;> simp [codeProgW, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun e₁ e₂ ih₁ ih₂ e' h => by
        cases e' <;> simp [codeProgW, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun e₁ ih e₂ h => by
        cases e₂ <;> simp [codeProgW, Nat.pair_eq_pair] at h
        exact congrArg PolyOracleWord.fst (ih _ h))
      (fun e₁ ih e₂ h => by
        cases e₂ <;> simp [codeProgW, Nat.pair_eq_pair] at h
        exact congrArg PolyOracleWord.snd (ih _ h))
      (fun e₁ e₂ ih₁ ih₂ e' h => by
        cases e' <;> simp [codeProgW, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun c₁ d₁ e₁ ih e' h => by
        cases e' <;> simp [codeProgW, Nat.pair_eq_pair] at h
        rcases h with ⟨rfl, rfl, he⟩
        rw [ih _ he])
      (fun b₁ e₁ e₂ ihb ih₁ ih₂ e' h => by
        cases e' <;> simp [codeProgW, Nat.pair_eq_pair] at h
        rw [ihb _ h.1, ih₁ _ h.2.1, ih₂ _ h.2.2])
      (fun e₁ e₂ ih₁ ih₂ e' h => by
        cases e' <;> simp [codeProgW, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun eS eC eI eSt ihS ihC ihI ihSt e' h => by
        cases e' <;> simp [codeProgW, Nat.pair_eq_pair] at h
        obtain ⟨h1, h2, h3, h4⟩ := pair4_injective h
        rw [ihS _ h1, ihC _ h2, ihI _ h3, ihSt _ h4])
      (fun b₁ p₂ h => by
        cases p₂ <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rename_i b₂
        have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
        rw [hb])
      (fun e₁ e₂ ih₁ ih₂ p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun e₁ e₂ ih₁ ih₂ p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun e₁ e₂ ih₁ ih₂ p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun e₁ ih p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        exact congrArg PolyOracleBool.isTally (ih _ h))
      (fun e₁ ih p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        exact congrArg PolyOracleBool.headIsTrue (ih _ h))
      (fun e₁ e₂ ih₁ ih₂ p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun e₁ e₂ ih₁ ih₂ p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun p₁ ih p₂ h => by
        cases p₂ <;> simp [codeProgB, Nat.pair_eq_pair] at h
        exact congrArg PolyOracleBool.not (ih _ h))
      (fun p₁ p₂ ih₁ ih₂ p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun p₁ p₂ ih₁ ih₂ p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rw [ih₁ _ h.1, ih₂ _ h.2])
      (fun b₁ p₁ p₂ ihb ih₁ ih₂ p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rw [ihb _ h.1, ih₁ _ h.2.1, ih₂ _ h.2.2])
      (fun e₁ ih p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        exact congrArg PolyOracleBool.query (ih _ h))
      (fun p₁ e₁ ihp ihe p' h => by
        cases p' <;> simp [codeProgB, Nat.pair_eq_pair] at h
        rw [ihp _ h.1, ihe _ h.2])
      e₁
  refine ⟨hrec, fun p₁ p₂ h => ?_⟩
  have hite : PolyOracleWord.ite p₁ .id .id = PolyOracleWord.ite p₂ .id .id :=
    hrec _ _ (by simp [codeProgW, h])
  injection hite

/-- Explicit surjection `decodeProgB : Nat → PolyOracleBool` inverting `codeProgB`. -/
noncomputable def decodeProgB (k : Nat) : PolyOracleBool :=
  letI := Classical.propDecidable
  if h : ∃ p : PolyOracleBool, codeProgB p = k then Classical.choose h else .const false

/-- Every `PolyOracleBool` program `p` is hit by `decodeProgB` at index `codeProgB p`. -/
theorem decodeProgB_codeProgB (p : PolyOracleBool) : decodeProgB (codeProgB p) = p := by
  unfold decodeProgB
  have hex : ∃ p' : PolyOracleBool, codeProgB p' = codeProgB p := ⟨p, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact codeProg_injective.2 (Classical.choose_spec hex)

/-- Elementary exponential dominance: `k ^ 2 ≤ 2 ^ k` for all `k ≥ 4`. -/
private theorem sq_le_two_pow : ∀ k : Nat, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h4 : k = 3
    · subst h4; decide
    · have hk4 : 4 ≤ k := by omega
      have hprev := ih hk4
      have h2k : 2 * k + 1 ≤ k * k := by nlinarith
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hsq : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
      omega

/-- Explicit constructive exponential-beats-polynomial threshold:
`diagLen c d L₀ := (d + 1) * (max (c + 1) (d + 1) + L₀ + 4)` satisfies BOTH
`L₀ ≤ diagLen c d L₀` AND `c * (diagLen c d L₀ + 1) ^ d < 2 ^ (diagLen c d L₀)`. -/
def diagLen (c d L₀ : Nat) : Nat :=
  (d + 1) * (max (c + 1) (d + 1) + L₀ + 4)

/-- `diagLen c d L₀` is strictly above `L₀` and strictly beats `c * (n + 1) ^ d` with `2 ^ n`. -/
theorem diagLen_spec (c d L₀ : Nat) :
    L₀ + 1 ≤ diagLen c d L₀ ∧
      c * (diagLen c d L₀ + 1) ^ d < 2 ^ (diagLen c d L₀) := by
  set k := max (c + 1) (d + 1) + L₀ + 4
  set n := (d + 1) * k
  have hk4 : 4 ≤ k := by omega
  have hkc : c < k := by omega
  have hkd : d + 1 < k := by omega
  have hkL : L₀ + 1 ≤ k := by omega
  have hnL : L₀ + 1 ≤ n := by
    have : 1 * k ≤ (d + 1) * k := Nat.mul_le_mul_right k (Nat.succ_pos d)
    omega
  have hc_lt : c < 2 ^ k := Nat.lt_trans hkc Nat.lt_two_pow_self
  have hbase_le : n + 1 ≤ 2 ^ k := by
    have h1 : (d + 1) * k + 1 ≤ k * k := by nlinarith
    exact Nat.le_trans h1 (sq_le_two_pow k hk4)
  have hpow_le : (n + 1) ^ d ≤ (2 ^ k) ^ d := Nat.pow_le_pow_left hbase_le d
  have hpos : 0 < (2 ^ k) ^ d := Nat.pos_of_ne_zero (by positivity)
  have hmul_lt : c * (n + 1) ^ d < 2 ^ k * (2 ^ k) ^ d := by
    calc c * (n + 1) ^ d ≤ c * (2 ^ k) ^ d := Nat.mul_le_mul_left c hpow_le
      _ < 2 ^ k * (2 ^ k) ^ d := Nat.mul_lt_mul_of_pos_right hc_lt hpos
  have hrhs : 2 ^ k * (2 ^ k) ^ d = 2 ^ n := by
    rw [← Nat.pow_succ', ← Nat.pow_mul, Nat.mul_comm k (d + 1)]
  exact ⟨hnL, hrhs ▸ hmul_lt⟩

/-- State of the stagewise Baker–Gill–Solovay diagonalization after `k` stages:
- `guardLen`: strict lower bound on all future stage lengths (`>` every query asked in stages `< k`),
- `oracleWords`: finite list of strings placed into the separating oracle so far. -/
structure BGSState where
  guardLen : Nat
  oracleWords : List Word

/-- Stagewise BGS diagonalization: at stage `k`, picks length `n_k = diagLen c_k d_k st.guardLen`,
evaluates `decodeProgB k` on `1^{n_k}` using the finite oracle `st.oracleWords`, and if it rejects,
inserts a fresh unqueried word of length `n_k`. -/
noncomputable def bgsStage : Nat → BGSState
  | 0 => ⟨0, []⟩
  | k + 1 =>
    let st := bgsStage k
    let p := decodeProgB k
    let b := polyBoundB p
    let n := diagLen b.1 b.2 st.guardLen
    let Acur : Word → Bool := fun w => decide (w ∈ st.oracleWords)
    let inp := List.replicate n true
    let qs := queriesB Acur p inp
    let nextGuard := max n (b.1 * (n + 1) ^ b.2)
    if evalB Acur p inp then
      ⟨nextGuard, st.oracleWords⟩
    else
      match (wordsOfLen n).find? (fun w => decide (w ∉ qs)) with
      | some wStar => ⟨nextGuard, wStar :: st.oracleWords⟩
      | none => ⟨nextGuard, st.oracleWords⟩

/-- Length chosen at stage `k` of `bgsStage`. -/
noncomputable def bgsStageLen (k : Nat) : Nat :=
  let b := polyBoundB (decodeProgB k)
  diagLen b.1 b.2 (bgsStage k).guardLen

/-- Exact `guardLen` recurrence of `bgsStage (k + 1)`. -/
theorem bgsStage_guardLen_succ (k : Nat) :
    (bgsStage (k + 1)).guardLen =
      max (bgsStageLen k)
        ((polyBoundB (decodeProgB k)).1 * (bgsStageLen k + 1) ^ (polyBoundB (decodeProgB k)).2) := by
  unfold bgsStage bgsStageLen
  dsimp only
  split_ifs
  · rfl
  · cases (wordsOfLen _).find? _ <;> rfl

/-- Every string in `(bgsStage (k + 1)).oracleWords` is either in `(bgsStage k).oracleWords`
or has exact length `bgsStageLen k`. -/
theorem bgsStage_oracleWords_succ_mem (k : Nat) (w : Word)
    (hw : w ∈ (bgsStage (k + 1)).oracleWords) :
    w ∈ (bgsStage k).oracleWords ∨ w.length = bgsStageLen k := by
  unfold bgsStage at hw
  dsimp only at hw
  split_ifs at hw
  · exact Or.inl hw
  · split at hw
    · rename_i wStar hfind
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Or.inr (mem_wordsOfLen_iff.mp (List.mem_of_find?_eq_some hfind))
      · exact Or.inl hw
    · exact Or.inl hw

/-- Monotonicity of `oracleWords` at each stage: `(bgsStage k).oracleWords ⊆ (bgsStage (k + 1)).oracleWords`. -/
theorem bgsStage_oracleWords_sub_succ (k : Nat) (w : Word)
    (hw : w ∈ (bgsStage k).oracleWords) :
    w ∈ (bgsStage (k + 1)).oracleWords := by
  unfold bgsStage
  dsimp only
  split_ifs
  · exact hw
  · split
    · exact List.Mem.tail _ hw
    · exact hw

/-- Every string in `(bgsStage k).oracleWords` has length at most `(bgsStage k).guardLen`. -/
theorem bgsStage_words_le_guard :
    ∀ k : Nat, ∀ w ∈ (bgsStage k).oracleWords, w.length ≤ (bgsStage k).guardLen := by
  intro k
  induction k with
  | zero => intro w hw; simp [bgsStage] at hw
  | succ k ih =>
    intro w hw
    have hgt : (bgsStage k).guardLen + 1 ≤ bgsStageLen k := (diagLen_spec _ _ _).1
    have hguard_ge : bgsStageLen k ≤ (bgsStage (k + 1)).guardLen := by
      rw [bgsStage_guardLen_succ]; exact Nat.le_max_left _ _
    rcases bgsStage_oracleWords_succ_mem k w hw with hprev | hlen
    · have := ih w hprev; omega
    · omega

/-- `guardLen` strictly increases at every stage: `(bgsStage k).guardLen < (bgsStage (k + 1)).guardLen`. -/
theorem bgsStage_guard_strict_mono (k : Nat) :
    (bgsStage k).guardLen < (bgsStage (k + 1)).guardLen := by
  have h1 : (bgsStage k).guardLen + 1 ≤ bgsStageLen k := (diagLen_spec _ _ _).1
  have h2 : bgsStageLen k ≤ (bgsStage (k + 1)).guardLen := by
    rw [bgsStage_guardLen_succ]; exact Nat.le_max_left _ _
  omega

/-- Lower bound `k ≤ (bgsStage k).guardLen` for all `k`. -/
theorem le_bgsStage_guard (k : Nat) : k ≤ (bgsStage k).guardLen := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt := bgsStage_guard_strict_mono k
    omega

/-- Monotonicity of `guardLen` for `k ≤ m`. -/
theorem bgsStage_guard_mono {k m : Nat} (h : k ≤ m) :
    (bgsStage k).guardLen ≤ (bgsStage m).guardLen := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (bgsStage_guard_strict_mono _))

/-- Stability of finite oracle membership: for any word `w` with `w.length ≤ (bgsStage k).guardLen`
and any later stage `m ≥ k`, `w ∈ (bgsStage m).oracleWords ↔ w ∈ (bgsStage k).oracleWords`. -/
theorem bgsStage_stable {k m : Nat} (hkm : k ≤ m) {w : Word}
    (hw : w.length ≤ (bgsStage k).guardLen) :
    w ∈ (bgsStage m).oracleWords ↔ w ∈ (bgsStage k).oracleWords := by
  induction hkm with
  | refl => exact Iff.rfl
  | @step j hkj ih =>
    rw [← ih]
    have hgj : w.length ≤ (bgsStage j).guardLen := Nat.le_trans hw (bgsStage_guard_mono hkj)
    have hgt : (bgsStage j).guardLen + 1 ≤ bgsStageLen j := (diagLen_spec _ _ _).1
    constructor
    · intro hmem
      rcases bgsStage_oracleWords_succ_mem j w hmem with hprev | hlen
      · exact hprev
      · omega
    · exact bgsStage_oracleWords_sub_succ j w

/-- The limiting Baker–Gill–Solovay separating oracle `bgsSepOracle`:
`w` is in `bgsSepOracle` iff `w` appears by stage `w.length` (after which membership of `w` is frozen). -/
noncomputable def bgsSepOracle (w : Word) : Bool :=
  decide (w ∈ (bgsStage w.length).oracleWords)

/-- For every stage `k` and every word `w` with `w.length ≤ (bgsStage k).guardLen`,
`bgsSepOracle w = decide (w ∈ (bgsStage k).oracleWords)`. -/
theorem bgsSepOracle_eq_stage {k : Nat} {w : Word} (hw : w.length ≤ (bgsStage k).guardLen) :
    bgsSepOracle w = decide (w ∈ (bgsStage k).oracleWords) := by
  unfold bgsSepOracle
  apply decide_eq_decide.mpr
  by_cases hkw : k ≤ w.length
  · exact bgsStage_stable hkw hw
  · have hwk : w.length ≤ k := by omega
    have hw_guard : w.length ≤ (bgsStage w.length).guardLen := le_bgsStage_guard w.length
    exact (bgsStage_stable hwk hw_guard).symm

/-- **Baker–Gill–Solovay Separation Theorem (`exists_bgs_separating_oracle`):**
There exists a concrete oracle `bgsSepOracle` for which `bgsUnaryLang bgsSepOracle ∈ NP(bgsSepOracle)`
yet `bgsUnaryLang bgsSepOracle ∉ P(bgsSepOracle)`. -/
theorem exists_bgs_separating_oracle :
    ∃ A : Word → Bool, ∃ L : Word → Bool, InNPA A L ∧ ¬InPA A L := by
  refine ⟨bgsSepOracle, bgsUnaryLang bgsSepOracle, bgsUnaryMachine_in_NPA bgsSepOracle, ?_⟩
  rintro ⟨p, hp⟩
  set k := codeProgB p
  have hpk : decodeProgB k = p := decodeProgB_codeProgB p
  set b := polyBoundB p
  set n := bgsStageLen k
  have hn_def : n = diagLen b.1 b.2 (bgsStage k).guardLen := by
    simp [n, bgsStageLen, b, hpk]
  set Acur : Word → Bool := fun w => decide (w ∈ (bgsStage k).oracleWords)
  set inp := List.replicate n true
  set qs := queriesB Acur p inp
  have hqlen_bound : ∀ q ∈ qs, q.length ≤ (bgsStage (k + 1)).guardLen := by
    intro q hq
    have h1 := (polyBoundB_sound p Acur inp).2 q hq
    have h2 : b.1 * (n + 1) ^ b.2 ≤ (bgsStage (k + 1)).guardLen := by
      rw [bgsStage_guardLen_succ, hpk]
      exact Nat.le_max_right _ _
    simp only [inp, List.length_replicate] at h1
    exact Nat.le_trans h1 h2
  have hn_le_guard : n ≤ (bgsStage (k + 1)).guardLen := by
    rw [bgsStage_guardLen_succ]
    exact Nat.le_max_left _ _
  have hno_prev_n : ∀ w : Word, w.length = n → w ∉ (bgsStage k).oracleWords := by
    intro w hlen hmem
    have h1 := bgsStage_words_le_guard k w hmem
    have h2 : (bgsStage k).guardLen + 1 ≤ n := hn_def ▸ (diagLen_spec _ _ _).1
    omega
  cases hev : evalB Acur p inp
  · -- `p` rejected `1^n` on `Acur`: stage `k + 1` inserts an unqueried `wStar` of length `n`!
    have hq_lt : qs.length < 2 ^ n := by
      have h1 := (polyBoundB_sound p Acur inp).1
      simp only [inp, List.length_replicate] at h1
      have h2 : b.1 * (n + 1) ^ b.2 < 2 ^ n := hn_def ▸ (diagLen_spec _ _ _).2
      exact Nat.lt_of_le_of_lt h1 h2
    obtain ⟨wAny, hwAnyLen, hwAnyNot⟩ := exists_word_not_mem_of_length_lt n qs hq_lt
    have hfind_some : ((wordsOfLen n).find? (fun w => decide (w ∉ qs))).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨wAny, mem_wordsOfLen_iff.mpr hwAnyLen, by simp [hwAnyNot]⟩
    rcases Option.isSome_iff_exists.mp hfind_some with ⟨wStar, hwStar⟩
    have hwStar_len : wStar.length = n := mem_wordsOfLen_iff.mp (List.mem_of_find?_eq_some hwStar)
    have hwStar_not_qs : wStar ∉ qs := by
      have hpred := List.find?_some hwStar
      simpa using hpred
    have hnext_words : (bgsStage (k + 1)).oracleWords = wStar :: (bgsStage k).oracleWords := by
      conv_lhs => rw [bgsStage]
      simp only [hpk]
      have hev' : evalB (fun w => decide (w ∈ (bgsStage k).oracleWords)) p
          (List.replicate (diagLen (polyBoundB p).1 (polyBoundB p).2 (bgsStage k).guardLen) true) = false := by
        simpa [Acur, inp, hn_def, b] using hev
      rw [hev']
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hwStar' : (wordsOfLen (diagLen (polyBoundB p).1 (polyBoundB p).2 (bgsStage k).guardLen)).find?
          (fun w => decide (w ∉ queriesB (fun w => decide (w ∈ (bgsStage k).oracleWords)) p
            (List.replicate (diagLen (polyBoundB p).1 (polyBoundB p).2 (bgsStage k).guardLen) true))) =
          some wStar := by
        simpa [Acur, inp, qs, hn_def, b] using hwStar
      rw [hwStar']
    have hagree : ∀ q ∈ qs, bgsSepOracle q = Acur q := by
      intro q hq
      rw [bgsSepOracle_eq_stage (hqlen_bound q hq), hnext_words]
      have hne : q ≠ wStar := fun h => hwStar_not_qs (h ▸ hq)
      simp [Acur, hne]
    have hp_sep : evalB bgsSepOracle p inp = false := by
      rw [(evalB_and_queriesB_congr p inp hagree).1, hev]
    have hL_sep : bgsUnaryLang bgsSepOracle inp = true := by
      simp only [bgsUnaryLang, inp, List.length_replicate, Bool.and_eq_true, List.all_replicate,
        beq_self_eq_true, List.any_eq_true, mem_wordsOfLen_iff]
      refine ⟨by cases n <;> rfl, wStar, hwStar_len, ?_⟩
      rw [bgsSepOracle_eq_stage (hwStar_len ▸ hn_le_guard), hnext_words]
      simp
    have hcontra := hp inp
    rw [hp_sep, hL_sep] at hcontra
    simp at hcontra
  · -- `p` accepted `1^n` on `Acur`: stage `k + 1` leaves all length-`n` strings OUT of `bgsSepOracle`!
    have hnext_words : (bgsStage (k + 1)).oracleWords = (bgsStage k).oracleWords := by
      conv_lhs => rw [bgsStage]
      simp only [hpk]
      have hev' : evalB (fun w => decide (w ∈ (bgsStage k).oracleWords)) p
          (List.replicate (diagLen (polyBoundB p).1 (polyBoundB p).2 (bgsStage k).guardLen) true) = true := by
        simpa [Acur, inp, hn_def, b] using hev
      rw [hev']
      simp
    have hagree : ∀ q ∈ qs, bgsSepOracle q = Acur q := by
      intro q hq
      rw [bgsSepOracle_eq_stage (hqlen_bound q hq), hnext_words]
    have hp_sep : evalB bgsSepOracle p inp = true := by
      rw [(evalB_and_queriesB_congr p inp hagree).1, hev]
    have hL_sep : bgsUnaryLang bgsSepOracle inp = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      simp only [bgsUnaryLang, inp, List.length_replicate, Bool.and_eq_true, List.any_eq_true,
        mem_wordsOfLen_iff] at htrue
      obtain ⟨_, w, hwlen, hBw⟩ := htrue
      rw [bgsSepOracle_eq_stage (hwlen ▸ hn_le_guard), hnext_words] at hBw
      exact hno_prev_n w hwlen (of_decide_eq_true hBw)
    have hcontra := hp inp
    rw [hp_sep, hL_sep] at hcontra
    simp at hcontra

/-- **Conditional Strict Inclusion Corollary (`bls84_strict_inclusion_under_P_eq_NP`):**
If unrelativized `P = NP`, then there exists an oracle `A` for which `NP_B(A) ⊊ NP(A)` strictly. -/
theorem bls84_strict_inclusion_under_P_eq_NP (hPNP : ∀ L : Word → Bool, InP L ↔ InNP L) :
    ∃ (A : Word → Bool) (L : Word → Bool), InNPA A L ∧ ¬InNPB A L := by
  obtain ⟨A, L, hNPA, hnotPA⟩ := exists_bgs_separating_oracle
  refine ⟨A, L, hNPA, fun hNPB => hnotPA ?_⟩
  exact (bls84_positive_relativization_P_eq_NP.mp hPNP A L).mpr hNPB

/-- **Flagship Theorem 3c (`bls84_barrier_bypass_dichotomy`):**
Synthesizes the sharp Book–Long–Selman (1984) vs. Baker–Gill–Solovay (1975) dichotomy:
1. Unrestricted relativized `∀ A, P(A) = NP(A)` is unconditionally **FALSE** (`∃ A L, InNPA A L ∧ ¬InPA A L`);
2. Query-pool-bounded `∀ A, P(A) = NP_B(A)` is **EXACTLY EQUIVALENT** to unrelativized `P = NP`;
3. `∀ A, NP_B(A) = co-NP_B(A)` is **EXACTLY EQUIVALENT** to unrelativized `NP = co-NP`;
4. `∀ A, P(A) = PSPACE_B(A)` is **EXACTLY EQUIVALENT** to unrelativized `P = PSPACE`;
5. The exact separating witness `bgsUnaryMachine` uses `≤ 1` query per branch yet has tree-wide
   query pool `2 ^ n` and deterministic query lower bound `2 ^ n`. -/
theorem bls84_barrier_bypass_dichotomy :
    (¬ ∀ (A L : Word → Bool), InPA A L ↔ InNPA A L) ∧
    ((∀ L : Word → Bool, InP L ↔ InNP L) ↔
      (∀ (A L : Word → Bool), InPA A L ↔ InNPB A L)) ∧
    ((∀ L : Word → Bool, InNP L ↔ InCoNP L) ↔
      (∀ (A L : Word → Bool), InNPB A L ↔ InCoNPB A L)) ∧
    ((∀ L : Word → Bool, InP L ↔ InPSPACE L) ↔
      (∀ (A L : Word → Bool), InPA A L ↔ InPSPACEB A L)) ∧
    (∀ A n, (AllTreeQueries bgsUnaryMachine A (List.replicate n true)).card = 2 ^ n) ∧
    (∀ n (t : DetOracleTree), t.depth < 2 ^ n →
      ∃ A : Word → Bool, t.eval A ≠ bgsUnaryLang A (List.replicate n true)) :=
  ⟨fun hall => by
      obtain ⟨A, L, hNPA, hnotPA⟩ := exists_bgs_separating_oracle
      exact hnotPA ((hall A L).mpr hNPA),
    bls84_positive_relativization_P_eq_NP,
    bls84_positive_relativization_NP_eq_coNP,
    bls84_positive_relativization_P_eq_PSPACE,
    unbounded_np_query_pool_exp,
    bgs_depth_lower_bound⟩

/-! ## Section 4: Concrete Kernel-Checked `rfl` / `decide` Witnesses -/

/-- Structurally recursive first-fresh-query lookup on a concrete `List (Word × Bool)` table
(enabling fast kernel reduction via `decide`/`rfl`). -/
def firstFreshList (T : List (Word × Bool)) : NDetOracleTree → Option Word
  | .leaf _ => none
  | .choice l r =>
    match firstFreshList T l with
    | some q => some q
    | none => firstFreshList T r
  | .query q lo hi =>
    match T.lookup q with
    | none => some q
    | some false => firstFreshList T lo
    | some true => firstFreshList T hi

/-- Total oracle induced by a concrete `List (Word × Bool)` partial table. -/
def listTableOracle (T : List (Word × Bool)) : Word → Bool :=
  fun q => (T.lookup q).getD false

/-- `firstFreshList T t` agrees identically with `t.firstFreshQuery (encodeTable T)`. -/
theorem firstFreshList_eq_firstFreshQuery (T : List (Word × Bool)) (t : NDetOracleTree) :
    firstFreshList T t = t.firstFreshQuery (encodeTable T) := by
  induction t with
  | leaf _ => rfl
  | choice l r ihl ihr => simp [firstFreshList, NDetOracleTree.firstFreshQuery, ihl, ihr]; rfl
  | query q lo hi ihlo ihhi =>
    simp only [firstFreshList, NDetOracleTree.firstFreshQuery, tableLookup, decodeTable_encodeTable]
    cases T.lookup q with
    | none => rfl
    | some b => cases b <;> assumption

/-- `listTableOracle T` agrees pointwise with `tableOracle (encodeTable T)`. -/
theorem listTableOracle_eq_tableOracle (T : List (Word × Bool)) :
    listTableOracle T = tableOracle (encodeTable T) := by
  funext q
  simp [listTableOracle, tableOracle, tableLookup, decodeTable_encodeTable]

/-- Executable iterative query-pool discovery on any concrete `NDetOracleTree`:
performs up to `rounds` rounds of `firstFreshList` + oracle query, accumulating the discovered
partial table `T : List (Word × Bool)`. -/
def discoverQueryPool (t : NDetOracleTree) (A : Word → Bool) :
    Nat → List (Word × Bool) → List (Word × Bool)
  | 0, T => T
  | r + 1, T =>
    match firstFreshList T t with
    | none => T
    | some q => discoverQueryPool t A r ((q, A q) :: T)

/-- Concrete branching-factor-2 nondeterministic oracle tree with query pool
`{[false], [true], [false, true]}` (size `3`). -/
def sampleNDetTree : NDetOracleTree :=
  .choice
    (.query [false]
      (.query [false, true] (.leaf false) (.leaf true))
      (.leaf true))
    (.query [true]
      (.leaf false)
      (.query [false, true] (.leaf true) (.leaf false)))

/-- Truth-table oracle parameterized by 3 Boolean values for `[false]`, `[true]`, `[false, true]`. -/
def sampleOracle (b₀ b₁ b₂ : Bool) : Word → Bool
  | [false] => b₀
  | [true] => b₁
  | [false, true] => b₂
  | _ => false

/-- **Flagship Theorem 4a (Kernel-Checked `decide` Query-Pool Discovery Witness):**
Across ALL `8` (`2^3`) Boolean truth assignments `(b₀, b₁, b₂)` to the 3 strings in
`sampleNDetTree`, running `discoverQueryPool` for `3` rounds discovers every active query
(`firstFreshList = none`), records at most `3` entries, and yields table-evaluated acceptance
identical to `sampleNDetTree.eval`! -/
theorem sampleNDetTree_discovery_all_eight :
    ∀ b₀ b₁ b₂ : Bool,
      let A := sampleOracle b₀ b₁ b₂
      let T := discoverQueryPool sampleNDetTree A 3 []
      T.length ≤ 3 ∧
      firstFreshList T sampleNDetTree = none ∧
      sampleNDetTree.eval (listTableOracle T) = sampleNDetTree.eval A := by
  decide

/-- Encoded-table corollary of `sampleNDetTree_discovery_all_eight`: the encoded partial table
`encodeTable T` satisfies `firstFreshQuery = none` and exact `tableOracle` evaluation on all 8 assignments. -/
theorem sampleNDetTree_discovery_encoded_all_eight (b₀ b₁ b₂ : Bool) :
    let A := sampleOracle b₀ b₁ b₂
    let tab := encodeTable (discoverQueryPool sampleNDetTree A 3 [])
    sampleNDetTree.firstFreshQuery tab = none ∧
    sampleNDetTree.eval (tableOracle tab) = sampleNDetTree.eval A := by
  have h := sampleNDetTree_discovery_all_eight b₀ b₁ b₂
  refine ⟨?_, ?_⟩
  · rw [← firstFreshList_eq_firstFreshQuery]; exact h.2.1
  · rw [← listTableOracle_eq_tableOracle]; exact h.2.2

/-- Concrete `rfl` witness showing exact query-pool size `3` on `sampleOracle false true true`. -/
theorem sampleNDetTree_exact_pool_card_three :
    (sampleNDetTree.allTreeQueries (sampleOracle false true true)).dedup.length = 3 := by
  rfl

/-- Concrete depth-2 deterministic query tree on `n = 3` (queries at most 2 strings out of `8`). -/
def sampleDepth2Tree : DetOracleTree :=
  .query [false, false, false]
    (.query [false, false, true] (.leaf false) (.leaf true))
    (.query [false, true, false] (.leaf true) (.leaf true))

/-- Adversarial oracle `advOracle1` (`emptyOracle`) for `n = 3`. -/
def advOracle1 : Word → Bool := emptyOracle

/-- Adversarial oracle `advOracle2` accepting only `[true, true, true]` (unqueried by `sampleDepth2Tree`). -/
def advOracle2 : Word → Bool := singletonOracle [true, true, true]

/-- **Flagship Theorem 4b (Kernel-Checked `decide` Adversary Witness for `n = 3`):**
1. `sampleDepth2Tree` has exact depth `2`;
2. `advOracle1` and `advOracle2` agree on EVERY string queried by `sampleDepth2Tree`;
3. `sampleDepth2Tree.eval advOracle1 = sampleDepth2Tree.eval advOracle2` (both `false`);
4. Yet `bgsUnaryLang advOracle1 [true, true, true] = false ≠ true = bgsUnaryLang advOracle2 [true, true, true]`. -/
theorem sampleDepth2Tree_n3_adversary_witness :
    sampleDepth2Tree.depth = 2 ∧
    (sampleDepth2Tree.pathQueries advOracle1).all (fun q => advOracle2 q == advOracle1 q) = true ∧
    sampleDepth2Tree.eval advOracle1 = sampleDepth2Tree.eval advOracle2 ∧
    bgsUnaryLang advOracle1 [true, true, true] ≠ bgsUnaryLang advOracle2 [true, true, true] := by
  decide

/-- Universal `n = 3` adversary corollary: EVERY deterministic tree of depth `≤ 2` makes at most
`2 < 8` queries and fails to decide `bgsUnaryLang _ [true, true, true]` across all oracles. -/
theorem depth_le_2_fails_bgs_n3 (t : DetOracleTree) (hd : t.depth ≤ 2) :
    ∃ A : Word → Bool, t.eval A ≠ bgsUnaryLang A [true, true, true] :=
  bgs_depth_lower_bound 3 t (by omega)

end PNP.BLS84
