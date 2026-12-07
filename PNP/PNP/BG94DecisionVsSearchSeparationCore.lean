/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BG94SearchDecisionAndPrefixCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Pairing

/-!
# Bellare–Goldwasser (1994): Conditional and Relativized Decision-vs-Search Separations

This module proves the three flagship separation theorems of **Mihir Bellare & Shafi
Goldwasser (1994)**, *"The Complexity of Decision Versus Search"*, *SIAM Journal on Computing*
**23**(1):97–119 (`doi:10.1137/s0097539792228289`), cleanly separating conditional
unrelativized results from unconditional relativized oracle separations:

1. **Exponential & Doubly-Exponential Classes (`E`, `NE`, `EE`, `NEE`) and Padding (Section 1).**
   Defines clocked deterministic and nondeterministic exponential classes `InE`, `InNE`, `InEE`,
   and `InNEE` natively over `WordProg` via unary-padded languages `padLang (expBudget c) L` and
   `padLang (doubleExpBudget c) L`. Proves upward translations (`P = NP → E = NE → EE = NEE`) and
   `bg94_ne_neq_e_implies_tally_search_fails` (`E ≠ NE` implies an exponentially padded `NP`
   relation whose decision language lies in `NP \ P` and whose search problem is outside `FP`).

2. **Flagship Theorem 1 — Bellare–Goldwasser `EE ≠ NEE` Main Theorem (Section 2).**
   Proves `bg94_ne_neq_eee_implies_search_not_reducible_to_decision` and `bg94_bg_main_theorem`:
   - From ANY language `A ∈ NEE`, constructs the concrete Bellare–Goldwasser **census-witness
     `NP` relation** `bgCensusRel c R_A`: on input `u = pairWord pad (pairWord (unary n) (unary k))`,
     a witness `W` encodes `k` strictly increasing words `x₁ < ⋯ < xₖ` of length `n` together with
     `R_A`-witnesses verifying `padLang (doubleExpBudget c) A (pairWord xᵢ pad) = true`.
   - Proves `bgCensusRel_isNPRelation` (concrete `WordProg` verifier `bgCensusVerifierProg` +
     explicit polynomial witness bound) and characterizes its decision language exactly via the
     level census `langCensus A n`: `decisionLang (bgCensusRel c R_A)` depends ONLY on the single
     integer `langCensus A n ∈ {0, ..., 2^n}` at each length `n`.
   - Proves the exact **`EE` simulation**: if `Search(bgCensusRel c R_A) ≤_T^p L_{bgCensusRel c R_A}`
     via any adaptive polynomial-time `OracleWordProg` `M`, then a concrete `WordProg` decides
     `padLang (doubleExpBudget c') A` by iterating over all `≤ 2^{(n + r)^2} ≤ doubleExpBudget c' n`
     candidate census vectors `(v₀, ..., v_{n+r-1})`, simulating `M` via `OracleWordProg.inlineCtx`,
     verifying each candidate witness with `bgCensusVerifierProg`, keeping the largest verified
     witness set (which equals the full census set `A ∩ {0, 1}^n` at the true vector `v*`), and
     checking whether `x` appears in it — yielding `A ∈ EE`!
   - Contrapositively, **`EE ≠ NEE` implies `∃ R, NPRelation R ∧ ¬ FPReducesToDecision R`**!

3. **Flagship Theorem 2 — Unconditional Relativized Oracle Separation (Section 3).**
   Proves `bg94_oracle_search_strictly_harder_than_decision` **unconditionally**:
   - Gives an explicit surjective `Nat`-enumeration of all `OracleWordProg` machines
     (`decodeOracleProg` / `decodeOracleProg_surjective`), and constructs a stage-by-stage
     diagonalized oracle `bg94Oracle : Lang` planting a unique witness of length `n` on every
     length `n ≥ 1` while hiding the planted witness at stage length `L_k` outside the query
     transcript and output of the `k`-th machine `M_k`.
   - Proves that for the relativized `NP^{O*}` relation `oracleSearchRel bg94Oracle` (verified by a
     1-query `OracleWordProg`), its decision language is **total** (`L_{R_{O*}} = {0, 1}* ∈ P^{O*}`,
     and on the unary restriction `oracleUnarySearchRel bg94Oracle`, `L = {1^n | n ≥ 1} ∈ P^{O*}`),
     yet **NO adaptive polynomial-time oracle machine `M^{O*}` (even with adaptive access to
     `L_{R_{O*}}`) solves `Search(R_{O*})`**!

4. **Flagship Theorem 3 — Worst-Case One-Way Function & `P ≠ UP` Criterion (Section 4).**
   Proves `bg94_owf_implies_search_not_reducible_to_decision` and
   `bg94_p_neq_up_iff_exists_honest_1to1_owf`:
   - If `f` is an honest polynomial-time worst-case one-way function whose range lies in `P`
     (in particular, any surjective/bijective one-way function), then its preimage `NP` relation
     `preimageRel f hb` satisfies `InP (decisionLang (preimageRel f hb))` and
     `¬ FPReducesToDecision (preimageRel f hb)` (and `¬ SearchInFP`).
   - Proves the exact Ko–Grollmann–Selman–Bellare–Goldwasser equivalence: `P ≠ UP` holds if and
     only if there exists an honest injective (`1-1`) polynomial-time worst-case one-way function.
-/

set_option autoImplicit false

namespace PNP.BG94

/-! ## Section 1: Exponential (`E`, `NE`) and Doubly-Exponential (`EE`, `NEE`) Padding Classes -/

/-- Unary-padded word `pairWord x (unary N)`. -/
def padWord (N : Nat) (x : Word) : Word :=
  pairWord x (unary N)

/-- Exact length of `padWord N x`. -/
@[simp] theorem padWord_length (N : Nat) (x : Word) :
    (padWord N x).length = 2 * x.length + 1 + N := by
  simp [padWord]

/-- Single-exponential padding budget `2 ^ (c * (n + 1))`. -/
def expBudget (c n : Nat) : Nat :=
  2 ^ (c * (n + 1))

/-- Double-exponential padding budget `2 ^ (2 ^ (c * (n + 1)))`. -/
def doubleExpBudget (c n : Nat) : Nat :=
  2 ^ (2 ^ (c * (n + 1)))

/-- `expBudget` is monotone in `c` and `n`. -/
theorem expBudget_mono {c₁ c₂ n₁ n₂ : Nat} (hc : c₁ ≤ c₂) (hn : n₁ ≤ n₂) :
    expBudget c₁ n₁ ≤ expBudget c₂ n₂ := by
  unfold expBudget
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hc (Nat.add_le_add_right hn 1))

/-- `doubleExpBudget` is monotone in `c` and `n`. -/
theorem doubleExpBudget_mono {c₁ c₂ n₁ n₂ : Nat} (hc : c₁ ≤ c₂) (hn : n₁ ≤ n₂) :
    doubleExpBudget c₁ n₁ ≤ doubleExpBudget c₂ n₂ := by
  unfold doubleExpBudget
  exact Nat.pow_le_pow_right (by decide) (expBudget_mono hc hn)

/-- Padded decision language `padLang f L`: accepts `w = pairWord x (unary N)` iff `N ≥ f |x|`
and `L x = true`. -/
def padLang (f : Nat → Nat) (L : Lang) : Lang :=
  fun w =>
    let x := fstWord w
    let pad := sndWord w
    decide (w = pairWord x (unary pad.length)) && decide (f x.length ≤ pad.length) && L x

/-- Exact membership of `padLang f L` on `padWord N x` whenever `f |x| ≤ N`. -/
theorem padLang_padWord {f : Nat → Nat} {L : Lang} {N : Nat} {x : Word}
    (hN : f x.length ≤ N) :
    padLang f L (padWord N x) = L x := by
  simp [padLang, padWord, hN]

/-- `E = DTIME(2^{O(n)})` via exponential unary padding into `P`. -/
def InE (L : Lang) : Prop :=
  ∃ c : Nat, InP (padLang (expBudget c) L)

/-- `NE = NTIME(2^{O(n)})` via exponential unary padding into `NP`. -/
def InNE (L : Lang) : Prop :=
  ∃ c : Nat, InNP (padLang (expBudget c) L)

/-- `EE = DTIME(2^{2^{O(n)}})` via double-exponential unary padding into `P`. -/
def InEE (L : Lang) : Prop :=
  ∃ c : Nat, InP (padLang (doubleExpBudget c) L)

/-- `NEE = NTIME(2^{2^{O(n)}})` via double-exponential unary padding into `NP`. -/
def InNEE (L : Lang) : Prop :=
  ∃ c : Nat, InNP (padLang (doubleExpBudget c) L)

/-- `E ⊆ NE`. -/
theorem inE_subset_inNE {L : Lang} (hL : InE L) : InNE L :=
  let ⟨c, hc⟩ := hL; ⟨c, inP_subset_inNP hc⟩

/-- `EE ⊆ NEE`. -/
theorem inEE_subset_inNEE {L : Lang} (hL : InEE L) : InNEE L :=
  let ⟨c, hc⟩ := hL; ⟨c, inP_subset_inNP hc⟩

/-- Upward translation: `P = NP → E = NE`. -/
theorem inP_eq_inNP_implies_inE_eq_inNE
    (hPeqNP : ∀ L : Lang, InNP L → InP L) :
    ∀ L : Lang, InNE L → InE L := by
  intro L ⟨c, hc⟩
  exact ⟨c, hPeqNP _ hc⟩

/-- Upward translation: `P = NP → EE = NEE`. -/
theorem inP_eq_inNP_implies_inEE_eq_inNEE
    (hPeqNP : ∀ L : Lang, InNP L → InP L) :
    ∀ L : Lang, InNEE L → InEE L := by
  intro L ⟨c, hc⟩
  exact ⟨c, hPeqNP _ hc⟩

/-- **Exponential-Padding Separation (`bg94_ne_neq_e_implies_tally_search_fails`):**
If `E ≠ NE`, then there exists an `NP` relation `R_pad` (on exponentially padded inputs) whose
decision language lies in `NP \ P` and whose search problem is not in `FP`. -/
theorem bg94_ne_neq_e_implies_tally_search_fails
    (hSep : ∃ L : Lang, InNE L ∧ ¬ InE L) :
    ∃ R : SearchRel, NPRelation R ∧ ¬ InP (decisionLang R) ∧ ¬ SearchInFP R := by
  obtain ⟨L, ⟨c, hNP⟩, hNotE⟩ := hSep
  obtain ⟨R, hR, hEq⟩ := hNP
  refine ⟨R, hR, ?_, ?_⟩
  · intro hP
    apply hNotE
    refine ⟨c, ?_⟩
    obtain ⟨D, hD⟩ := hP
    exact ⟨D, fun w => (hD w).trans (hEq w).symm⟩
  · intro hS
    apply hNotE
    refine ⟨c, ?_⟩
    obtain ⟨pb, V, _, hV⟩ := hR
    obtain ⟨S, hS⟩ := hS
    refine ⟨.comp V (.pair .id S), fun w => ?_⟩
    have hacc : (WordProg.comp V (.pair .id S)).accepts w = R w (S.eval w) := by
      simpa [WordProg.accepts, WordProg.eval] using hV w (S.eval w)
    rw [hacc, hEq w]
    cases hDec : decisionLang R w with
    | true => exact hS w ((decisionLang_eq_true_iff R w).mp hDec)
    | false => exact (decisionLang_eq_false_iff R w).mp hDec (S.eval w)

/-! ## Section 2: Flagship Theorem 1 — Bellare–Goldwasser `EE ≠ NEE` Main Theorem -/

/-- Raw lexicographic strict comparison on words (from bit `0` upwards). -/
def lexLtRaw : Word → Word → Bool
  | [], [] => false
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | _ :: xs, _ :: ys => lexLtRaw xs ys
  | _, _ => false

/-- Lexicographic strict order on words of equal length (returns `false` on unequal lengths). -/
def lexLt (a b : Word) : Bool :=
  decide (a.length = b.length) && lexLtRaw a b

/-- `lexLt a b = true` implies `a.length = b.length`. -/
theorem lexLt_length_eq {a b : Word} (h : lexLt a b = true) : a.length = b.length := by
  simp only [lexLt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- `lexLtRaw` is irreflexive. -/
private theorem lexLtRaw_irrefl (w : Word) : lexLtRaw w w = false := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simpa [lexLtRaw] using ih

/-- `lexLt` is irreflexive. -/
theorem lexLt_irrefl (w : Word) : lexLt w w = false := by
  simp [lexLt, lexLtRaw_irrefl]

/-- `lexLtRaw` is transitive. -/
private theorem lexLtRaw_trans {a b c : Word} (hab : lexLtRaw a b = true)
    (hbc : lexLtRaw b c = true) : lexLtRaw a c = true := by
  induction a generalizing b c with
  | nil => cases b <;> simp [lexLtRaw] at hab
  | cons ba as ih =>
    cases b with
    | nil => simp [lexLtRaw] at hab
    | cons bb bs =>
      cases c with
      | nil => simp [lexLtRaw] at hbc
      | cons bc cs =>
        cases ba <;> cases bb <;> cases bc <;> simp [lexLtRaw] at hab hbc ⊢
        · exact ih hab hbc
        · exact ih hab hbc

/-- `lexLt` is transitive. -/
theorem lexLt_trans {a b c : Word} (hab : lexLt a b = true) (hbc : lexLt b c = true) :
    lexLt a c = true := by
  simp only [lexLt, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, lexLtRaw_trans hab.2 hbc.2⟩

/-- `lexLtRaw` is trichotomous on distinct words of equal length. -/
private theorem lexLtRaw_trichotomy {a b : Word} (hlen : a.length = b.length) (hne : a ≠ b) :
    lexLtRaw a b = true ∨ lexLtRaw b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons ba as ih =>
    cases b with
    | nil => simp at hlen
    | cons bb bs =>
      cases ba <;> cases bb
      · have hne' : as ≠ bs := fun h => hne (congrArg (false :: ·) h)
        simpa [lexLtRaw] using ih (by simpa using hlen) hne'
      · left; rfl
      · right; rfl
      · have hne' : as ≠ bs := fun h => hne (congrArg (true :: ·) h)
        simpa [lexLtRaw] using ih (by simpa using hlen) hne'

/-- `lexLt` is trichotomous on distinct words of equal length. -/
theorem lexLt_trichotomy {a b : Word} (hlen : a.length = b.length) (hne : a ≠ b) :
    lexLt a b = true ∨ lexLt b a = true := by
  rcases lexLtRaw_trichotomy hlen hne with h | h
  · left; simp [lexLt, hlen, h]
  · right; simp [lexLt, hlen.symm, h]

/-- Checks that a list of words is strictly `lexLt`-increasing. -/
def isStrictlyLexSorted : List Word → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lexLt a b && isStrictlyLexSorted (b :: rest)

/-- Every strictly `lexLt`-sorted list is pairwise strictly `lexLt`-ordered. -/
theorem pairwise_lexLt_of_sorted : ∀ {xs : List Word},
    isStrictlyLexSorted xs = true → xs.Pairwise (fun a b => lexLt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlyLexSorted, Bool.and_eq_true] at h
    have hp := pairwise_lexLt_of_sorted h.2
    refine List.pairwise_cons.mpr ⟨?_, hp⟩
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hrest
    · exact h.1
    · exact lexLt_trans h.1 ((List.pairwise_cons.mp hp).1 z hrest)

/-- Every strictly `lexLt`-sorted list has no duplicates (`Nodup`). -/
theorem nodup_of_isStrictlyLexSorted {xs : List Word} (h : isStrictlyLexSorted xs = true) :
    xs.Nodup :=
  (pairwise_lexLt_of_sorted h).imp (fun {a b} hab heq => by subst heq; simp [lexLt_irrefl] at hab)

/-- Inserts a word `x` into a strictly `lexLt`-sorted list of equal-length words. -/
def insertLex (x : Word) : List Word → List Word
  | [] => [x]
  | y :: ys => if lexLt x y then x :: y :: ys else y :: insertLex x ys

/-- Membership in `insertLex`. -/
@[simp] theorem mem_insertLex (x : Word) (xs : List Word) (z : Word) :
    z ∈ insertLex x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertLex]
  | cons y ys ih =>
    unfold insertLex
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

/-- Length of `insertLex x xs`. -/
@[simp] theorem insertLex_length (x : Word) (xs : List Word) :
    (insertLex x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertLex
    split_ifs <;> simp [ih]

/-- `insertLex` preserves strict `lexLt`-sortedness on distinct equal-length words. -/
theorem isStrictlyLexSorted_insertLex {n : Nat} {x : Word} {xs : List Word}
    (hxlen : x.length = n) (hxslen : ∀ y ∈ xs, y.length = n) (hnotmem : x ∉ xs)
    (hsort : isStrictlyLexSorted xs = true) :
    isStrictlyLexSorted (insertLex x xs) = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hxy_ne : x ≠ y := fun h => hnotmem (h ▸ List.mem_cons_self ..)
    have hylen : y.length = n := hxslen y (List.mem_cons_self ..)
    have hx_not_ys : x ∉ ys := fun h => hnotmem (List.mem_cons_of_mem y h)
    unfold insertLex
    split_ifs with hlt
    · simp [isStrictlyLexSorted, hlt, hsort]
    · have hyx : lexLt y x = true := by
        rcases lexLt_trichotomy (hxlen.trans hylen.symm) hxy_ne with h1 | h2
        · exact absurd h1 hlt
        · exact h2
      cases ys with
      | nil => simp [insertLex, isStrictlyLexSorted, hyx]
      | cons z zs =>
        simp only [isStrictlyLexSorted, Bool.and_eq_true] at hsort
        have hrec := ih (fun w hw => hxslen w (List.mem_cons_of_mem y hw)) hx_not_ys hsort.2
        unfold insertLex at hrec ⊢
        split_ifs with hxz
        · simp [isStrictlyLexSorted, hyx, hxz, hsort.2]
        · simp only [hxz, Bool.false_eq_true, ↓reduceIte] at hrec
          simp [isStrictlyLexSorted, hsort.1, hrec]

/-- Sorts a duplicate-free list of equal-length words into strictly `lexLt`-increasing order. -/
def sortLex : List Word → List Word
  | [] => []
  | x :: xs => insertLex x (sortLex xs)

/-- `sortLex` preserves membership. -/
@[simp] theorem mem_sortLex (xs : List Word) (z : Word) : z ∈ sortLex xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortLex]
  | cons x xs ih => simp [sortLex, ih]

/-- `sortLex` preserves list length. -/
@[simp] theorem sortLex_length (xs : List Word) : (sortLex xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortLex, ih]

/-- `sortLex` produces a strictly `lexLt`-sorted list from any `Nodup` list of length-`n` words. -/
theorem isStrictlyLexSorted_sortLex {n : Nat} {xs : List Word}
    (hlen : ∀ y ∈ xs, y.length = n) (hnodup : xs.Nodup) :
    isStrictlyLexSorted (sortLex xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    have hsort_xs := ih (fun y hy => hlen y (List.mem_cons_of_mem x hy)) hnodup.2
    refine isStrictlyLexSorted_insertLex (hlen x (List.mem_cons_self ..)) ?_ ?_ hsort_xs
    · intro y hy; exact hlen y (List.mem_cons_of_mem x ((mem_sortLex xs y).mp hy))
    · intro hmem; exact hnodup.1 ((mem_sortLex xs x).mp hmem)

/-- Syntactic `WordProg` computing `lexLt (fstWord w) (sndWord w)` for equal-length words. -/
def lexLtProg : WordProg :=
  -- Input: `pairWord a b`. State in `iterUp` over `k < |a|`:
  -- `[]` = equal so far, `[true]` = `a < b`, `[false]` = `a > b`.
  let aP : WordProg := .comp .fst .fst
  let bP : WordProg := .comp .snd .fst
  let kP : WordProg := .comp .fst .snd
  let accP : WordProg := .comp .snd .snd
  let bitA : WordProg := .getBit kP aP
  let bitB : WordProg := .getBit kP bP
  let cmpBit : WordProg :=
    .ite (.eqW bitA bitB) (.const [])
      (.ite bitB (.const [true]) (.const [false]))
  let stepP : WordProg :=
    .ite (.eqW accP (.const [])) cmpBit accP
  let raw : WordProg := .iterUp (.unaryLen .fst) (.const [true]) (.const []) stepP
  .ite (.eqW (.unaryLen .fst) (.unaryLen .snd)) (.eqW raw (.const [true])) (.const [false])

private theorem lexLt_from_prefix (a b : Word) (hlen : a.length = b.length) :
    ∀ k ≤ a.length,
      (∀ j < k, a.getD j false = b.getD j false) →
      (lexLt a b = true ↔ lexLt (a.drop k) (b.drop k) = true) := by
  intro k hk heq
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    cases a with
    | nil => simp at hk
    | cons ba as =>
      cases b with
      | nil => simp at hlen
      | cons bb bs =>
        have h0 : ba = bb := by simpa using heq 0 (Nat.succ_pos k)
        subst h0
        have htail : ∀ j < k, as.getD j false = bs.getD j false := fun j hj => by
          simpa using heq (j + 1) (Nat.succ_lt_succ hj)
        have hlen' : as.length = bs.length := by simpa using hlen
        have hrec := ih as bs hlen' (by simpa using hk) htail
        cases ba <;> simpa [lexLt, lexLtRaw, hlen, hlen'] using hrec

/-- Exact acceptance of `lexLtProg` on `pairWord a b`. -/
theorem lexLtProg_accepts (a b : Word) :
    lexLtProg.accepts (pairWord a b) = lexLt a b := by
  by_cases hlen : a.length = b.length
  · set orig := pairWord a b
    let aP : WordProg := .comp .fst .fst
    let bP : WordProg := .comp .snd .fst
    let kP : WordProg := .comp .fst .snd
    let accP : WordProg := .comp .snd .snd
    let bitA : WordProg := .getBit kP aP
    let bitB : WordProg := .getBit kP bP
    let cmpBit : WordProg := .ite (.eqW bitA bitB) (.const []) (.ite bitB (.const [true]) (.const [false]))
    let stepP : WordProg := .ite (.eqW accP (.const [])) cmpBit accP
    have hinv : ∀ k ≤ a.length,
        let acc := iterUpEval stepP.eval orig 1 k []
        (acc = [] ∧ ∀ j < k, a.getD j false = b.getD j false) ∨
        (acc = [true] ∧ lexLt a b = true) ∨
        (acc = [false] ∧ lexLt a b = false) := by
      intro k hk
      induction k with
      | zero => left; exact ⟨rfl, fun j hj => by omega⟩
      | succ k ih =>
        rcases ih (by omega) with ⟨hacc, heq⟩ | ⟨hacc, hlt⟩ | ⟨hacc, hgt⟩
        · have hstep : iterUpEval stepP.eval orig 1 (k + 1) [] =
              if a.getD k false = b.getD k false then []
              else if b.getD k false = true then [true] else [false] := by
            change (stepP.eval (pairWord orig (pairWord (unary k)
              (iterUpEval stepP.eval orig 1 k [])))).take 1 = _
            rw [hacc]
            simp only [stepP, cmpBit, bitA, bitB, accP, kP, aP, bP, orig, WordProg.eval,
              fstWord_pairWord, sndWord_pairWord, unary_length, wordToBool_singleton,
              decide_true, ↓reduceIte]
            cases ha : a.getD k false <;> cases hb : b.getD k false <;> rfl
          rw [hstep]
          have hka : k < a.length := by omega
          have hkb : k < b.length := by omega
          have hda : a.drop k = a[k]'hka :: a.drop (k + 1) := List.drop_eq_getElem_cons hka
          have hdb : b.drop k = b[k]'hkb :: b.drop (k + 1) := List.drop_eq_getElem_cons hkb
          have hga : a.getD k false = a[k]'hka := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka]; rfl
          have hgb : b.getD k false = b[k]'hkb := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb]; rfl
          have hdrop_len : (a.drop (k + 1)).length = (b.drop (k + 1)).length := by
            simp [hlen]
          have hiff := lexLt_from_prefix a b hlen k (by omega) heq
          rw [hda, hdb] at hiff
          cases ha : a.getD k false <;> cases hb : b.getD k false
          · left
            refine ⟨by simp, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
            · exact heq j hltj
            · rw [ha, hb]
          · right; left
            refine ⟨by simp, ?_⟩
            rw [hiff, ← hga, ← hgb, ha, hb]
            simp [lexLt, lexLtRaw, hdrop_len]
          · right; right
            refine ⟨by simp, ?_⟩
            exact Bool.eq_false_iff.mpr fun h => by
              rw [hiff, ← hga, ← hgb, ha, hb] at h
              simp [lexLt, lexLtRaw] at h
          · left
            refine ⟨by simp, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
            · exact heq j hltj
            · rw [ha, hb]
        · right; left
          have hstep : iterUpEval stepP.eval orig 1 (k + 1) [] = [true] := by
            change (stepP.eval (pairWord orig (pairWord (unary k)
              (iterUpEval stepP.eval orig 1 k [])))).take 1 = _
            rw [hacc]
            simp [stepP, accP, WordProg.eval]
          exact ⟨hstep, hlt⟩
        · right; right
          have hstep : iterUpEval stepP.eval orig 1 (k + 1) [] = [false] := by
            change (stepP.eval (pairWord orig (pairWord (unary k)
              (iterUpEval stepP.eval orig 1 k [])))).take 1 = _
            rw [hacc]
            simp [stepP, accP, WordProg.eval]
          exact ⟨hstep, hgt⟩
    have hfin := hinv a.length (le_refl _)
    have hprog : lexLtProg.accepts orig =
        decide (iterUpEval stepP.eval orig 1 a.length [] = [true]) := by
      change wordToBool (if wordToBool [decide (unary (fstWord orig).length = unary (sndWord orig).length)]
        then [decide (iterUpEval stepP.eval orig ([true]).length (unary (fstWord orig).length).length [] = [true])]
        else [false]) = _
      simp [orig, hlen]
    rw [hprog]
    rcases hfin with ⟨hacc, heq⟩ | ⟨hacc, hlt⟩ | ⟨hacc, hgt⟩
    · rw [hacc]
      have hab : a = b := List.ext_getElem hlen fun j hj1 hj2 => by
        have h := heq j hj1
        rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
          Option.getD_some, Option.getD_some] at h
      subst hab
      simp [lexLt_irrefl]
    · simp [hacc, hlt]
    · simp [hacc, hgt]
  · have hlex : lexLt a b = false := by simp [lexLt, hlen]
    have hneq_u : unary a.length ≠ unary b.length := fun h => hlen (unary_inj h)
    simp [lexLtProg, WordProg.accepts, WordProg.eval, hneq_u, hlex]

/-- Every `OracleWordProg` admits an oracle-independent `PolyBound` simultaneously dominating its
output length, its total query count, and the length of every individual query in its transcript. -/
theorem OracleWordProg.exists_full_poly_bound (p : OracleWordProg) :
    ∃ pb : PolyBound, ∀ (O : Lang) (w : Word),
      (p.eval O w).length ≤ pb.eval w.length ∧
      (p.queries O w).length ≤ pb.eval w.length ∧
      (∀ q ∈ p.queries O w, q.length ≤ pb.eval w.length) := by
  induction p with
  | pure f =>
    obtain ⟨Pf, hPf⟩ := f.exists_clock
    refine ⟨Pf, fun O w => ⟨(hPf w).1, by simp [OracleWordProg.queries], by simp [OracleWordProg.queries]⟩⟩
  | comp p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨Pq.add (Pp.comp Pq), fun O w => ?_⟩
    have hq := hPq O w
    have hp := hPp O (q.eval O w)
    have hcomp : Pp.eval (q.eval O w).length ≤ (Pp.comp Pq).eval w.length :=
      le_trans (Pp.mono hq.1) (Pp.eval_comp_le Pq w.length)
    have hadd := Pq.eval_add_le (Pp.comp Pq) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, List.length_append, List.mem_append]
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    rcases hu with huq | hup
    · have := hq.2.2 u huq; omega
    · have := hp.2.2 u hup; omega
  | pair p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add Pq).add (PolyBound.const 1), fun O w => ?_⟩
    have hp := hPp O w
    have hq := hPq O w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := (Pp.add Pp).eval_add_le Pq w.length
    have h3 := ((Pp.add Pp).add Pq).eval_add_le (PolyBound.const 1) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, pairWord_length, List.length_append,
      List.mem_append, PolyBound.eval_const] at *
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    rcases hu with hup | huq
    · have := hp.2.2 u hup; omega
    · have := hq.2.2 u huq; omega
  | ite c t e ihc iht ihe =>
    obtain ⟨Pc, hPc⟩ := ihc
    obtain ⟨Pt, hPt⟩ := iht
    obtain ⟨Pe, hPe⟩ := ihe
    refine ⟨Pc.add (Pt.add Pe), fun O w => ?_⟩
    have hc := hPc O w
    have ht := hPt O w
    have he := hPe O w
    have h1 := Pt.eval_add_le Pe w.length
    have h2 := Pc.eval_add_le (Pt.add Pe) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, List.length_append, List.mem_append]
    split_ifs
    · refine ⟨by omega, by omega, fun u hu => ?_⟩
      rcases hu with huc | hut
      · have := hc.2.2 u huc; omega
      · have := ht.2.2 u hut; omega
    · refine ⟨by omega, by omega, fun u hu => ?_⟩
      rcases hu with huc | hue
      · have := hc.2.2 u huc; omega
      · have := he.2.2 u hue; omega
  | query q ihq =>
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨Pq.add (PolyBound.const 1), fun O w => ?_⟩
    have hq := hPq O w
    have h1 := Pq.eval_add_le (PolyBound.const 1) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, List.length_singleton,
      List.length_append, List.mem_append, List.mem_singleton, PolyBound.eval_const] at *
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    rcases hu with huq | rfl
    · have := hq.2.2 u huq; omega
    · omega
  | iterUp b c i s ihi ihs =>
    obtain ⟨Pb, hPb⟩ := b.exists_clock
    obtain ⟨Pc, hPc⟩ := c.exists_clock
    obtain ⟨Pi, hPi⟩ := ihi
    obtain ⟨Ps, hPs⟩ := ihs
    let InB := ((PolyBound.lin.add PolyBound.lin).add (Pb.add Pb)).add (Pc.add (PolyBound.const 2))
    let StepQ := Ps.comp InB
    refine ⟨(Pc.add Pi).add (Pb.mul StepQ), fun O w => ?_⟩
    have hb := hPb w
    have hc := hPc w
    have hi := hPi O w
    have hIn : ∀ j < (b.eval w).length, ∀ acc : Word, acc.length ≤ (c.eval w).length →
        (pairWord w (pairWord (unary j) acc)).length ≤ InB.eval w.length := by
      intro j hj acc hacc
      have h1 := PolyBound.lin.eval_add_le PolyBound.lin w.length
      have h2 := Pb.eval_add_le Pb w.length
      have h3 := (PolyBound.lin.add PolyBound.lin).eval_add_le (Pb.add Pb) w.length
      have h4 := Pc.eval_add_le (PolyBound.const 2) w.length
      have h5 := ((PolyBound.lin.add PolyBound.lin).add (Pb.add Pb)).eval_add_le
        (Pc.add (PolyBound.const 2)) w.length
      simp only [InB, pairWord_length, unary_length, PolyBound.eval_lin, PolyBound.eval_const] at *
      omega
    have hIterQ : ∀ k ≤ (b.eval w).length,
        (oracleIterQueries O s.eval s.queries w (c.eval w).length k (i.eval O w)).length ≤
          k * StepQ.eval w.length ∧
        (∀ u ∈ oracleIterQueries O s.eval s.queries w (c.eval w).length k (i.eval O w),
          u.length ≤ StepQ.eval w.length) := by
      intro k hk
      induction k with
      | zero => simp [oracleIterQueries]
      | succ k ih =>
        rw [oracleIterQueries]
        obtain ⟨ih_len, ih_mem⟩ := ih (by omega)
        have hstep := hPs O (pairWord w (pairWord (unary k)
          (oracleIterEval O s.eval w (c.eval w).length k (i.eval O w))))
        have hin := hIn k (by omega)
          (oracleIterEval O s.eval w (c.eval w).length k (i.eval O w))
          (oracleIterEval_length_le O s.eval w (c.eval w).length k (i.eval O w))
        have hcomp : Ps.eval (pairWord w (pairWord (unary k)
            (oracleIterEval O s.eval w (c.eval w).length k (i.eval O w)))).length ≤
            StepQ.eval w.length :=
          le_trans (Ps.mono hin) (Ps.eval_comp_le InB w.length)
        refine ⟨?_, ?_⟩
        · rw [List.length_append]
          simp only [Nat.add_mul, Nat.one_mul]
          have := hstep.2.1; omega
        · intro u hu
          rw [List.mem_append] at hu
          rcases hu with hu1 | hu2
          · exact ih_mem u hu1
          · exact le_trans (hstep.2.2 u hu2) hcomp
    have hIterLen := oracleIterEval_length_le O s.eval w (c.eval w).length (b.eval w).length (i.eval O w)
    obtain ⟨hQlen, hQmem⟩ := hIterQ (b.eval w).length (le_refl _)
    have hMul : (b.eval w).length * StepQ.eval w.length ≤ (Pb.mul StepQ).eval w.length := by
      rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul_right _ hb.1
    have hStepLeMul : StepQ.eval w.length ≤ (Pb.mul StepQ).eval w.length := by
      rw [PolyBound.eval_mul]
      have hpos := Pb.eval_pos w.length
      exact Nat.le_mul_of_pos_left _ hpos
    have h1 := Pc.eval_add_le Pi w.length
    have h2 := (Pc.add Pi).eval_add_le (Pb.mul StepQ) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, List.length_append, List.mem_append]
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    rcases hu with hui | hus
    · have := hi.2.2 u hui; omega
    · have := hQmem u hus; omega

/-- Concatenating two unary words yields their unary sum. -/
theorem unary_append (a b : Nat) : unary a ++ unary b = unary (a + b) := by
  unfold unary
  exact (List.replicate_add ..).symm

/-- Taking `b` bits of `unary a` yields `unary (min b a)`. -/
theorem unary_take (a b : Nat) : (unary a).take b = unary (min b a) := by
  simp [unary, List.take_replicate]

/-- Doubling step for computing clamped powers of `2` in unary. -/
def clampedPow2StepProg : WordProg :=
  .app (.comp .snd .snd) (.comp .snd .snd)

/-- Syntactic `WordProg` computing `unary (min |capP w| (2 ^ |tP w|))`. -/
def clampedPow2Prog (tP capP : WordProg) : WordProg :=
  .iterUp tP capP (.const [true]) clampedPow2StepProg

/-- Exact evaluation of `clampedPow2Prog`. -/
theorem clampedPow2Prog_eval (tP capP : WordProg) (w : Word) :
    (clampedPow2Prog tP capP).eval w = unary (min (capP.eval w).length (2 ^ (tP.eval w).length)) := by
  unfold clampedPow2Prog
  simp only [WordProg.eval]
  set cap := (capP.eval w).length
  suffices ∀ k : Nat, iterUpEval clampedPow2StepProg.eval w cap k [true] = unary (min cap (2 ^ k)) by
    exact this (tP.eval w).length
  intro k
  induction k with
  | zero =>
    change ([true]).take cap = unary (min cap 1)
    simpa [unary] using unary_take 1 cap
  | succ k ih =>
    rw [iterUpEval, ih]
    simp only [clampedPow2StepProg, WordProg.eval, sndWord_pairWord, unary_append, unary_take]
    congr 1
    rw [pow_succ']
    omega

/-- Syntactic `WordProg` computing `doubleExpBudget c |nP w|` clamped to `|capP w|`. -/
def doubleExpUnaryProg (c : Nat) (nP capP : WordProg) : WordProg :=
  let e0 : WordProg := .mulLen (.const (unary c)) (.app (.unaryLen nP) (.const [true]))
  let e1 : WordProg := clampedPow2Prog e0 capP
  clampedPow2Prog e1 capP

/-- Exact evaluation of `doubleExpUnaryProg`. -/
theorem doubleExpUnaryProg_eval (c : Nat) (nP capP : WordProg) (w : Word) :
    (doubleExpUnaryProg c nP capP).eval w =
      unary (min (capP.eval w).length
        (2 ^ (min (capP.eval w).length (2 ^ (c * ((nP.eval w).length + 1)))))) := by
  unfold doubleExpUnaryProg
  rw [clampedPow2Prog_eval, clampedPow2Prog_eval]
  simp [WordProg.eval]

/-- Arithmetic equivalence certifying the clamped double-exponential budget check. -/
theorem doubleExpCheck_iff (c n N : Nat) :
    min (N + 1) (2 ^ (min (N + 1) (2 ^ (c * (n + 1))))) ≤ N ↔ doubleExpBudget c n ≤ N := by
  unfold doubleExpBudget
  constructor
  · intro h
    have h1 : 2 ^ (min (N + 1) (2 ^ (c * (n + 1)))) ≤ N := by
      by_contra hgt
      have : min (N + 1) (2 ^ (min (N + 1) (2 ^ (c * (n + 1))))) = N + 1 := Nat.min_eq_left (by omega)
      omega
    have hlt : min (N + 1) (2 ^ (c * (n + 1))) < 2 ^ (min (N + 1) (2 ^ (c * (n + 1)))) :=
      Nat.lt_two_pow_self
    have h2 : 2 ^ (c * (n + 1)) < N + 1 := by
      by_contra hge
      have : min (N + 1) (2 ^ (c * (n + 1))) = N + 1 := Nat.min_eq_left (by omega)
      omega
    rw [Nat.min_eq_right (le_of_lt h2)] at h1
    exact h1
  · intro h
    have hlt : 2 ^ (c * (n + 1)) < 2 ^ (2 ^ (c * (n + 1))) := Nat.lt_two_pow_self
    have hmin1 : min (N + 1) (2 ^ (c * (n + 1))) = 2 ^ (c * (n + 1)) := Nat.min_eq_right (by omega)
    rw [hmin1]
    omega

/-- Syntactic `WordProg` deciding `doubleExpBudget c |nP w| ≤ |NP w|`. -/
def doubleExpCheckProg (c : Nat) (nP NP : WordProg) : WordProg :=
  let capP : WordProg := .app (.unaryLen NP) (.const [true])
  (WordProg.lenLt NP (doubleExpUnaryProg c nP capP)).notB

/-- Exact acceptance of `doubleExpCheckProg`. -/
theorem doubleExpCheckProg_accepts (c : Nat) (nP NP : WordProg) (w : Word) :
    (doubleExpCheckProg c nP NP).accepts w =
      decide (doubleExpBudget c (nP.eval w).length ≤ (NP.eval w).length) := by
  unfold doubleExpCheckProg
  rw [WordProg.accepts_notB]
  simp only [WordProg.accepts, WordProg.eval, doubleExpUnaryProg_eval, unary_length,
    List.length_append, List.length_singleton, wordToBool_singleton]
  have hiff := doubleExpCheck_iff c (nP.eval w).length (NP.eval w).length
  by_cases h : doubleExpBudget c (nP.eval w).length ≤ (NP.eval w).length
  · have hle := hiff.mpr h
    have hnotlt : ¬ (NP.eval w).length <
        min ((NP.eval w).length + 1) (2 ^ min ((NP.eval w).length + 1)
          (2 ^ (c * ((nP.eval w).length + 1)))) := by omega
    simp [h, hnotlt]
  · have hgt : (NP.eval w).length <
        min ((NP.eval w).length + 1) (2 ^ min ((NP.eval w).length + 1)
          (2 ^ (c * ((nP.eval w).length + 1)))) := by
      by_contra hle
      exact h (hiff.mp (by omega))
    simp [h, hgt]

/-- Exact evaluation of `doubleExpUnaryProg` whenever the cap dominates `doubleExpBudget c n`. -/
theorem doubleExpUnaryProg_eq_exact (c : Nat) (nP capP : WordProg) (w : Word)
    (hcap : doubleExpBudget c (nP.eval w).length ≤ (capP.eval w).length) :
    (doubleExpUnaryProg c nP capP).eval w = unary (doubleExpBudget c (nP.eval w).length) := by
  rw [doubleExpUnaryProg_eval]
  unfold doubleExpBudget at hcap ⊢
  have hlt : 2 ^ (c * ((nP.eval w).length + 1)) < 2 ^ (2 ^ (c * ((nP.eval w).length + 1))) :=
    Nat.lt_two_pow_self
  have hmin1 : min (capP.eval w).length (2 ^ (c * ((nP.eval w).length + 1))) =
      2 ^ (c * ((nP.eval w).length + 1)) := Nat.min_eq_right (by omega)
  rw [hmin1, Nat.min_eq_right hcap]

/-- Bit-block extraction value `(code / 2 ^ (j * m)) % 2 ^ m`. -/
def extractBlockVal (code m j : Nat) : Nat :=
  (code / 2 ^ (j * m)) % 2 ^ m

/-- Step program for Horner-reconstructing `extractBlockVal code m j` in unary. -/
def extractBlockStepProg : WordProg :=
  -- Input: `pairWord (pairWord (pairWord codeU (pairWord mU jU)) capU) (pairWord kU acc)`.
  let outer : WordProg := .comp .fst .fst
  let codeU : WordProg := .comp .fst outer
  let mjU : WordProg := .comp .snd outer
  let mU : WordProg := .comp .fst mjU
  let jU : WordProg := .comp .snd mjU
  let kU : WordProg := .comp .fst .snd
  let acc : WordProg := .comp .snd .snd
  let revIdx : WordProg := .dropW (.app kU (.const [true])) (.unaryLen mU)
  let bitIdx : WordProg := .app (.mulLen jU mU) revIdx
  let b : WordProg := .testBitU bitIdx codeU
  .ite b (.app (.app acc acc) (.const [true])) (.app acc acc)

/-- Core syntactic `WordProg` computing `unary (extractBlockVal code m j)` given
`pairWord (pairWord (unary code) (pairWord (unary m) (unary j))) (unary cap)`. -/
def extractBlockCoreProg : WordProg :=
  let mU : WordProg := .comp .fst (.comp .snd .fst)
  .iterUp (.unaryLen mU) (.unaryLen .snd) (.const []) extractBlockStepProg

/-- Syntactic wrapper invoking `extractBlockCoreProg` on subprograms `codeP, mP, jP, capP`. -/
def extractBlockProg (codeP mP jP capP : WordProg) : WordProg :=
  .comp extractBlockCoreProg (.pair (.pair codeP (.pair mP jP)) capP)

/-- Exact evaluation of `extractBlockCoreProg` whenever `2 ^ m ≤ cap`. -/
theorem extractBlockCoreProg_eval (code m j cap : Nat) (hcap : 2 ^ m ≤ cap) :
    extractBlockCoreProg.eval
      (pairWord (pairWord (unary code) (pairWord (unary m) (unary j))) (unary cap)) =
      unary (extractBlockVal code m j) := by
  set orig := pairWord (pairWord (unary code) (pairWord (unary m) (unary j))) (unary cap)
  have heval : extractBlockCoreProg.eval orig =
      iterUpEval extractBlockStepProg.eval orig cap m [] := by
    change iterUpEval extractBlockStepProg.eval orig
      ((WordProg.unaryLen .snd).eval orig).length
      ((WordProg.unaryLen (.comp .fst (.comp .snd .fst))).eval orig).length [] = _
    simp [orig, WordProg.eval]
  rw [heval]
  have hinv : ∀ t ≤ m,
      iterUpEval extractBlockStepProg.eval orig cap t [] =
        unary ((code / 2 ^ (j * m + (m - t))) % 2 ^ t) := by
    intro t ht
    induction t with
    | zero => simp [iterUpEval, unary, Nat.mod_one]
    | succ t ih =>
      rw [iterUpEval, ih (by omega)]
      have hdrop : (unary m).drop (t + 1) = unary (m - (t + 1)) := by
        simp [unary, List.drop_replicate]
      have hstep : extractBlockStepProg.eval
          (pairWord orig (pairWord (unary t) (unary ((code / 2 ^ (j * m + (m - t))) % 2 ^ t)))) =
          unary (2 * ((code / 2 ^ (j * m + (m - t))) % 2 ^ t) +
            if code.testBit (j * m + (m - (t + 1))) then 1 else 0) := by
        simp only [extractBlockStepProg, WordProg.eval, orig, fstWord_pairWord, sndWord_pairWord,
          unary_length, List.length_append, List.length_singleton, hdrop, wordToBool_singleton]
        cases hbit : code.testBit (j * m + (m - (t + 1)))
        · simp only [Bool.false_eq_true, ↓reduceIte, unary_append, Nat.add_zero]
          congr 1; omega
        · simp only [↓reduceIte, unary_append]
          change unary _ ++ unary 1 = unary _
          rw [unary_append]; congr 1; omega
      rw [hstep, unary_take]
      set q := code / 2 ^ (j * m + (m - (t + 1)))
      have hqdiv : code / 2 ^ (j * m + (m - t)) = q / 2 := by
        have hidx : j * m + (m - t) = (j * m + (m - (t + 1))) + 1 := by omega
        rw [hidx, pow_succ, ← Nat.div_div_eq_div_mul]
      have hbit : (if code.testBit (j * m + (m - (t + 1))) then 1 else 0) = q % 2 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        change (if decide (q % 2 = 1) then 1 else 0) = q % 2
        rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]
      have hmod : 2 * ((q / 2) % 2 ^ t) + q % 2 = q % 2 ^ (t + 1) := by
        rw [pow_succ', Nat.mod_mul]
        omega
      have hle : q % 2 ^ (t + 1) ≤ cap := by
        have h1 : q % 2 ^ (t + 1) < 2 ^ (t + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have h2 : 2 ^ (t + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) ht
        omega
      rw [hqdiv, hbit, hmod, Nat.min_eq_right hle]
  simpa [extractBlockVal] using hinv m (le_refl m)

/-- Recursive bit-packing of the first `k` entries of `v : Nat → Nat` into `m`-bit blocks. -/
def packCensusVecAux (m : Nat) (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => packCensusVecAux m v k + (v k % 2 ^ m) * 2 ^ (k * m)

/-- Packs `m` values `(v 0, ..., v (m - 1))` into a single `m * m`-bit integer. -/
def packCensusVec (m : Nat) (v : Nat → Nat) : Nat :=
  packCensusVecAux m v m

/-- `packCensusVecAux m v k < 2 ^ (k * m)`. -/
theorem packCensusVecAux_lt (m : Nat) (v : Nat → Nat) (k : Nat) :
    packCensusVecAux m v k < 2 ^ (k * m) := by
  induction k with
  | zero => simp [packCensusVecAux]
  | succ k ih =>
    simp only [packCensusVecAux]
    have hrem : v k % 2 ^ m ≤ 2 ^ m - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos m))
    have hmul : (v k % 2 ^ m) * 2 ^ (k * m) ≤ (2 ^ m - 1) * 2 ^ (k * m) :=
      Nat.mul_le_mul_right _ hrem
    have hpow : 2 ^ ((k + 1) * m) = 2 ^ m * 2 ^ (k * m) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, pow_add]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hexpand : 2 ^ m * 2 ^ (k * m) = 2 ^ (k * m) + (2 ^ m - 1) * 2 ^ (k * m) := by
      calc 2 ^ m * 2 ^ (k * m)
          = (1 + (2 ^ m - 1)) * 2 ^ (k * m) := by congr 1; omega
        _ = 2 ^ (k * m) + (2 ^ m - 1) * 2 ^ (k * m) := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- `packCensusVec m v < 2 ^ (m * m)`. -/
theorem packCensusVec_lt (m : Nat) (v : Nat → Nat) : packCensusVec m v < 2 ^ (m * m) :=
  packCensusVecAux_lt m v m

/-- `extractBlockVal` recovers entry `j < k` from `packCensusVecAux m v k`. -/
theorem extractBlockVal_packCensusVecAux (m : Nat) (v : Nat → Nat) :
    ∀ k j, j < k → extractBlockVal (packCensusVecAux m v k) m j = v j % 2 ^ m
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    unfold extractBlockVal
    simp only [packCensusVecAux]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hkm : k * m = j * m + (m + (k - j - 1) * m) := by
        have h1 : k = j + 1 + (k - j - 1) := by omega
        calc k * m = (j + 1 + (k - j - 1)) * m := by rw [← h1]
          _ = j * m + (m + (k - j - 1) * m) := by ring
      rw [hkm, pow_add, pow_add]
      have hdiv : (packCensusVecAux m v k +
          (v k % 2 ^ m) * (2 ^ (j * m) * (2 ^ m * 2 ^ ((k - j - 1) * m)))) / 2 ^ (j * m) =
          packCensusVecAux m v k / 2 ^ (j * m) +
            (v k % 2 ^ m) * (2 ^ m * 2 ^ ((k - j - 1) * m)) := by
        rw [show (v k % 2 ^ m) * (2 ^ (j * m) * (2 ^ m * 2 ^ ((k - j - 1) * m))) =
            ((v k % 2 ^ m) * (2 ^ m * 2 ^ ((k - j - 1) * m))) * 2 ^ (j * m) by ring]
        exact Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)
      rw [hdiv, show (v k % 2 ^ m) * (2 ^ m * 2 ^ ((k - j - 1) * m)) =
          ((v k % 2 ^ m) * 2 ^ ((k - j - 1) * m)) * 2 ^ m by ring,
        Nat.add_mul_mod_self_right]
      exact extractBlockVal_packCensusVecAux m v k j hlt
    · have hlt := packCensusVecAux_lt m v j
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_mod]

/-- `extractBlockVal` recovers `v j` for every `j < m` when `v j < 2 ^ m`. -/
theorem extractBlockVal_packCensusVec {m j : Nat} {v : Nat → Nat} (hj : j < m)
    (hbound : v j < 2 ^ m) :
    extractBlockVal (packCensusVec m v) m j = v j := by
  rw [packCensusVec, extractBlockVal_packCensusVecAux m v m j hj, Nat.mod_eq_of_lt hbound]

/-- All `2 ^ n` binary words of exact length `n`. -/
def wordsOfLen (n : Nat) : List Word :=
  (List.range (2 ^ n)).map (fixedBits n)

/-- Length of `wordsOfLen n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  simp [wordsOfLen]

/-- `wordsOfLen n` contains no duplicates. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  unfold wordsOfLen
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hab
  simp only [List.mem_range] at ha hb
  have h1 := natOfBits_fixedBits_of_lt ha
  have h2 := natOfBits_fixedBits_of_lt hb
  rw [hab] at h1
  exact h1.symm.trans h2

/-- Membership in `wordsOfLen n` is exact equality `x.length = n`. -/
@[simp] theorem mem_wordsOfLen_iff (n : Nat) (x : Word) : x ∈ wordsOfLen n ↔ x.length = n := by
  unfold wordsOfLen
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact fixedBits_length n i
  · intro hlen
    refine ⟨natOfBits x, ?_, ?_⟩
    · simpa [hlen] using natOfBits_lt_two_pow x
    · rw [← hlen]; exact fixedBits_natOfBits x

/-- Exact list of all words of length `n` accepted by language `A`. -/
def levelWords (A : Lang) (n : Nat) : List Word :=
  (wordsOfLen n).filter (fun x => A x)

/-- Level census `|A ∩ {0, 1}^n|`. -/
def langCensus (A : Lang) (n : Nat) : Nat :=
  (levelWords A n).length

/-- `levelWords A n` has no duplicates. -/
theorem levelWords_nodup (A : Lang) (n : Nat) : (levelWords A n).Nodup :=
  (wordsOfLen_nodup n).filter _

/-- Exact membership in `levelWords A n`. -/
@[simp] theorem mem_levelWords_iff (A : Lang) (n : Nat) (x : Word) :
    x ∈ levelWords A n ↔ x.length = n ∧ A x = true := by
  simp [levelWords]

/-- `langCensus A n ≤ 2 ^ n`. -/
theorem langCensus_le_two_pow (A : Lang) (n : Nat) : langCensus A n ≤ 2 ^ n := by
  calc langCensus A n = ((wordsOfLen n).filter (fun x => A x)).length := rfl
    _ ≤ (wordsOfLen n).length := List.length_filter_le _ _
    _ = 2 ^ n := wordsOfLen_length n

/-- Every duplicate-free list of length-`n` words in `A` has length at most `langCensus A n`. -/
theorem card_le_langCensus {A : Lang} {n : Nat} {xs : List Word}
    (hnodup : xs.Nodup) (hmem : ∀ x ∈ xs, x.length = n ∧ A x = true) :
    xs.length ≤ langCensus A n := by
  have hsub : xs.toFinset ⊆ (levelWords A n).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact (mem_levelWords_iff A n x).mpr (hmem x hx)
  have hcard := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup (levelWords_nodup A n)] at hcard

/-- If a duplicate-free list of length-`n` words in `A` achieves the exact census `langCensus A n`,
then it contains EVERY word of length `n` in `A`. -/
theorem mem_iff_of_card_eq_langCensus {A : Lang} {n : Nat} {xs : List Word}
    (hnodup : xs.Nodup) (hmem : ∀ x ∈ xs, x.length = n ∧ A x = true)
    (hcard : xs.length = langCensus A n) :
    ∀ x : Word, x.length = n → (A x = true ↔ x ∈ xs) := by
  have hsub : xs.toFinset ⊆ (levelWords A n).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact (mem_levelWords_iff A n x).mpr (hmem x hx)
  have heq : xs.toFinset = (levelWords A n).toFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup (levelWords_nodup A n)]
    exact ge_of_eq hcard
  intro x hlen
  constructor
  · intro hA
    have h1 : x ∈ (levelWords A n).toFinset := by
      rw [List.mem_toFinset, mem_levelWords_iff]
      exact ⟨hlen, hA⟩
    rw [← heq, List.mem_toFinset] at h1
    exact h1
  · intro hx
    exact (hmem x hx).2

/-- Characterization of `isStrictlyLexSorted` via adjacent indices. -/
theorem isStrictlyLexSorted_iff_adj (xs : List Word) :
    isStrictlyLexSorted xs = true ↔
      ∀ i : Nat, i + 1 < xs.length → lexLt (xs.getD i []) (xs.getD (i + 1) []) = true := by
  induction xs with
  | nil => simp [isStrictlyLexSorted]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isStrictlyLexSorted]
    | cons b bs =>
      simp only [isStrictlyLexSorted, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => simpa using hab
        | succ i => exact hrest i (by simpa using hi)
      · intro hall
        refine ⟨by simpa using hall 0 (by simp), fun i hi => ?_⟩
        exact hall (i + 1) (by simpa using hi)

/-- Explicit polynomial witness bound for the Bellare–Goldwasser census relation `bgCensusRel`,
computed from the witness bound `pbA` of the underlying padded `NP` relation `R_A`. -/
def bgCensusWitnessBound (pbA : PolyBound) : PolyBound :=
  let padIn : PolyBound := ⟨3, 1, by decide⟩
  let itemLen : PolyBound := ((PolyBound.lin.add PolyBound.lin).add (pbA.comp padIn)).add (PolyBound.const 2)
  let perItem : PolyBound := (itemLen.add itemLen).add (PolyBound.const 2)
  (PolyBound.lin.mul perItem).add (PolyBound.const 2)

/-- Length bound for `encodeWordList` when every entry has length at most `M`. -/
private theorem encodeWordList_length_le (items : List Word) (M : Nat)
    (hM : ∀ w ∈ items, w.length ≤ M) :
    (encodeWordList items).length ≤ 1 + items.length * (2 * M + 2) := by
  induction items with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    rw [encodeWordList_cons_length]
    have hw := hM w (List.mem_cons_self ..)
    have hws := ih (fun z hz => hM z (List.mem_cons_of_mem w hz))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **Bellare–Goldwasser Census Search Relation (`bgCensusRel`):**
On instance `u = pairWord (unary N) (pairWord (unary n) (unary k))`, a witness `W` of length at
most `pbW.eval u.length` encodes a list of `k` pairs `(x_i, y_i)` with `|x_i| = n`, strictly
`lexLt`-increasing `x_i`, and `R_A (padWord N x_i) y_i = true`. -/
def bgCensusRel (R_A : SearchRel) (pbW : PolyBound) : SearchRel :=
  fun u W =>
    let pad := fstWord u
    let rest := sndWord u
    let nU := fstWord rest
    let kU := sndWord rest
    let items := decodeWordList W
    decide (u = pairWord (unary pad.length) (pairWord (unary nU.length) (unary kU.length))) &&
      decide (W.length ≤ pbW.eval u.length) &&
      decide (items.length = kU.length) &&
      items.all (fun it => decide ((fstWord it).length = nU.length) &&
        R_A (padWord pad.length (fstWord it)) (sndWord it)) &&
      isStrictlyLexSorted (items.map fstWord)

/-- Syntactic `WordProg` checking `isStrictlyLexSorted ((decodeWordList W).map fstWord)` given
`pairWord kU W` where `kU.length = (decodeWordList W).length`. -/
def checkSortedFstProg : WordProg :=
  -- Input: `pairWord kU W`.
  let kU : WordProg := .comp .fst .fst
  let wP : WordProg := .comp .snd .fst
  let iP : WordProg := .comp .fst .snd
  let accP : WordProg := .comp .snd .snd
  let i1P : WordProg := .app iP (.const [true])
  let xi : WordProg := .comp .fst (.nthList iP wP)
  let xi1 : WordProg := .comp .fst (.nthList i1P wP)
  let cmp : WordProg := .comp lexLtProg (.pair xi xi1)
  let stepP : WordProg := .ite (.lenLt i1P kU) (accP.andB cmp) accP
  .iterUp (.unaryLen .fst) (.const [true]) (.const [true]) stepP

/-- Exact acceptance of `checkSortedFstProg` when `k = (decodeWordList W).length`. -/
theorem checkSortedFstProg_accepts (W : Word) :
    checkSortedFstProg.accepts (pairWord (unary (decodeWordList W).length) W) =
      isStrictlyLexSorted ((decodeWordList W).map fstWord) := by
  set items := decodeWordList W
  set orig := pairWord (unary items.length) W
  let kU : WordProg := .comp .fst .fst
  let wP : WordProg := .comp .snd .fst
  let iP : WordProg := .comp .fst .snd
  let accP : WordProg := .comp .snd .snd
  let i1P : WordProg := .app iP (.const [true])
  let xi : WordProg := .comp .fst (.nthList iP wP)
  let xi1 : WordProg := .comp .fst (.nthList i1P wP)
  let cmp : WordProg := .comp lexLtProg (.pair xi xi1)
  let stepP : WordProg := .ite (.lenLt i1P kU) (accP.andB cmp) accP
  have hprog : checkSortedFstProg.accepts orig =
      wordToBool (iterUpEval stepP.eval orig 1 items.length [true]) := by
    unfold checkSortedFstProg WordProg.accepts
    change wordToBool (iterUpEval stepP.eval orig 1
      ((WordProg.unaryLen .fst).eval orig).length [true]) = _
    simp [orig, WordProg.eval]
  rw [hprog]
  have hinv : ∀ t ≤ items.length,
      iterUpEval stepP.eval orig 1 t [true] =
        [decide (∀ i < t, i + 1 < items.length →
          lexLt (fstWord (items.getD i [])) (fstWord (items.getD (i + 1) [])) = true)] := by
    intro t ht
    induction t with
    | zero => simp [iterUpEval]
    | succ t ih =>
      rw [iterUpEval, ih (by omega)]
      set prevB := decide (∀ i < t, i + 1 < items.length →
        lexLt (fstWord (items.getD i [])) (fstWord (items.getD (i + 1) [])) = true)
      have hstep : (stepP.eval (pairWord orig (pairWord (unary t) [prevB]))).take 1 =
          if t + 1 < items.length then
            [prevB && lexLt (fstWord (items.getD t [])) (fstWord (items.getD (t + 1) []))]
          else [prevB] := by
        have hlt_eval : wordToBool ((WordProg.lenLt i1P kU).eval
            (pairWord orig (pairWord (unary t) [prevB]))) = decide (t + 1 < items.length) := by
          simp [i1P, iP, kU, orig, WordProg.eval]
        have hcmp_eval : cmp.accepts (pairWord orig (pairWord (unary t) [prevB])) =
            lexLt (fstWord (items.getD t [])) (fstWord (items.getD (t + 1) [])) := by
          have := lexLtProg_accepts (fstWord (items.getD t [])) (fstWord (items.getD (t + 1) []))
          simpa [cmp, xi, xi1, i1P, iP, wP, orig, items, WordProg.accepts, WordProg.eval] using this
        by_cases hlt : t + 1 < items.length
        · have h1 : stepP.eval (pairWord orig (pairWord (unary t) [prevB])) =
              (accP.andB cmp).eval (pairWord orig (pairWord (unary t) [prevB])) := by
            show (if wordToBool ((WordProg.lenLt i1P kU).eval _) then _ else _) = _
            rw [hlt_eval]; simp [hlt]
          rw [h1]
          have h2 : (accP.andB cmp).eval (pairWord orig (pairWord (unary t) [prevB])) =
              [prevB && lexLt (fstWord (items.getD t [])) (fstWord (items.getD (t + 1) []))] := by
            have ha : accP.accepts (pairWord orig (pairWord (unary t) [prevB])) = prevB := by
              simp [accP, WordProg.accepts, WordProg.eval]
            unfold WordProg.andB
            simp only [WordProg.eval]
            have ha' : wordToBool (accP.eval (pairWord orig (pairWord (unary t) [prevB]))) = prevB := ha
            have hc' : wordToBool (cmp.eval (pairWord orig (pairWord (unary t) [prevB]))) =
                lexLt (fstWord (items.getD t [])) (fstWord (items.getD (t + 1) [])) := hcmp_eval
            rw [ha', hc']
            cases prevB <;> cases lexLt (fstWord (items.getD t [])) (fstWord (items.getD (t + 1) [])) <;> rfl
          rw [h2]; simp [hlt]
        · have h1 : stepP.eval (pairWord orig (pairWord (unary t) [prevB])) = [prevB] := by
            show (if wordToBool ((WordProg.lenLt i1P kU).eval _) then _ else _) = _
            rw [hlt_eval]; simp [hlt, accP, WordProg.eval]
          rw [h1]; simp [hlt]
      rw [hstep]
      split_ifs with hlt
      · congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, prevB]
        constructor
        · rintro ⟨hprev, hcur⟩ i hi _
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
          · exact hprev i h1 (by omega)
          · exact hcur
        · intro hall
          exact ⟨fun i hi h2 => hall i (Nat.lt_succ_of_lt hi) h2, hall t (Nat.lt_succ_self t) hlt⟩
      · congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, prevB]
        constructor
        · intro hprev i hi h2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
          · exact hprev i h1 h2
          · exact absurd h2 hlt
        · intro hall i hi h2
          exact hall i (Nat.lt_succ_of_lt hi) h2
  rw [hinv items.length (le_refl _), wordToBool_singleton]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, isStrictlyLexSorted_iff_adj]
  simp only [List.length_map]
  have hget : ∀ i < items.length, ((items.map fstWord).getD i []) = fstWord (items.getD i []) := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi]
    simp
  constructor
  · intro hall i hi
    rw [hget i (by omega), hget (i + 1) hi]
    exact hall i (by omega) hi
  · intro hall i _ hi
    rw [← hget i (by omega), ← hget (i + 1) hi]
    exact hall i hi

/-- Concrete `WordProg` verifier for `bgCensusRel R_A pbW` built from `V_A`. -/
def bgCensusVerifierProg (V_A : WordProg) (pbW : PolyBound) : WordProg :=
  -- Input: `pairWord u W`.
  let uP : WordProg := .fst
  let wP : WordProg := .snd
  let padP : WordProg := .comp .fst uP
  let restP : WordProg := .comp .snd uP
  let nUP : WordProg := .comp .fst restP
  let kUP : WordProg := .comp .snd restP
  let wfCheck : WordProg :=
    .eqW uP (.pair (.unaryLen padP) (.pair (.unaryLen nUP) (.unaryLen kUP)))
  let boundCheck : WordProg :=
    (WordProg.lenLt (.comp (polyUnaryProg pbW) uP) wP).notB
  let lenCheck : WordProg :=
    .eqW (.lenList wP) (.unaryLen kUP)
  -- For `allList`: ctx = `pairWord padP nUP`, element = `it = pairWord x_i y_i`.
  let itemPred : WordProg :=
    let ctxPad : WordProg := .comp .fst .fst
    let ctxN : WordProg := .comp .snd .fst
    let xi : WordProg := .comp .fst .snd
    let yi : WordProg := .comp .snd .snd
    let xLenOk : WordProg := .eqW (.unaryLen xi) (.unaryLen ctxN)
    let raOk : WordProg := .comp V_A (.pair (.pair xi (.unaryLen ctxPad)) yi)
    xLenOk.andB raOk
  let allCheck : WordProg :=
    .comp (.allList itemPred) (.pair (.pair padP nUP) wP)
  let sortCheck : WordProg :=
    .comp checkSortedFstProg (.pair (.lenList wP) wP)
  (((wfCheck.andB boundCheck).andB lenCheck).andB allCheck).andB sortCheck

/-- Exact acceptance of `bgCensusVerifierProg V_A pbW` on `pairWord u W`. -/
theorem bgCensusVerifierProg_accepts {R_A : SearchRel} {V_A : WordProg}
    (hV : ∀ x y, V_A.accepts (pairWord x y) = R_A x y) (pbW : PolyBound) (u W : Word) :
    (bgCensusVerifierProg V_A pbW).accepts (pairWord u W) = bgCensusRel R_A pbW u W := by
  unfold bgCensusVerifierProg bgCensusRel
  simp only [WordProg.accepts_andB, WordProg.accepts_notB]
  have h1 : (WordProg.eqW .fst (.pair (.unaryLen (.comp .fst .fst))
      (.pair (.unaryLen (.comp .fst (.comp .snd .fst)))
        (.unaryLen (.comp .snd (.comp .snd .fst)))))).accepts (pairWord u W) =
      decide (u = pairWord (unary (fstWord u).length)
        (pairWord (unary (fstWord (sndWord u)).length) (unary (sndWord (sndWord u)).length))) := by
    simp [WordProg.accepts, WordProg.eval]
  have h2 : (!((WordProg.lenLt (.comp (polyUnaryProg pbW) .fst) .snd).accepts (pairWord u W))) =
      decide (W.length ≤ pbW.eval u.length) := by
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      polyUnaryProg_eval, unary_length, wordToBool_singleton]
    by_cases h : W.length ≤ pbW.eval u.length
    · have hnot : ¬ pbW.eval u.length < W.length := by omega
      simp [h, hnot]
    · have hlt : pbW.eval u.length < W.length := by omega
      simp [h, hlt]
  have h3 : (WordProg.eqW (.lenList .snd) (.unaryLen (.comp .snd (.comp .snd .fst)))).accepts
      (pairWord u W) = decide ((decodeWordList W).length = (sndWord (sndWord u)).length) := by
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton]
    exact decide_eq_decide.mpr ⟨unary_inj, fun h => congrArg unary h⟩
  have h4 : (WordProg.comp (.allList ((WordProg.eqW (.unaryLen (.comp .fst .snd))
      (.unaryLen (.comp .snd .fst))).andB
      (.comp V_A (.pair (.pair (.comp .fst .snd) (.unaryLen (.comp .fst .fst))) (.comp .snd .snd)))))
      (.pair (.pair (.comp .fst .fst) (.comp .fst (.comp .snd .fst))) .snd)).accepts (pairWord u W) =
      (decodeWordList W).all (fun it => decide ((fstWord it).length = (fstWord (sndWord u)).length) &&
        R_A (padWord (fstWord u).length (fstWord it)) (sndWord it)) := by
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton]
    congr 1
    funext it
    have hstep := WordProg.accepts_andB
      (WordProg.eqW (.unaryLen (.comp .fst .snd)) (.unaryLen (.comp .snd .fst)))
      (.comp V_A (.pair (.pair (.comp .fst .snd) (.unaryLen (.comp .fst .fst))) (.comp .snd .snd)))
      (pairWord (pairWord (fstWord u) (fstWord (sndWord u))) it)
    unfold WordProg.accepts at hstep
    rw [hstep]
    have ha : wordToBool ((WordProg.eqW (.unaryLen (.comp .fst .snd))
        (.unaryLen (.comp .snd .fst))).eval
        (pairWord (pairWord (fstWord u) (fstWord (sndWord u))) it)) =
        decide ((fstWord it).length = (fstWord (sndWord u)).length) := by
      simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
      exact decide_eq_decide.mpr ⟨unary_inj, fun h => congrArg unary h⟩
    have hb : wordToBool ((WordProg.comp V_A (.pair (.pair (.comp .fst .snd)
        (.unaryLen (.comp .fst .fst))) (.comp .snd .snd))).eval
        (pairWord (pairWord (fstWord u) (fstWord (sndWord u))) it)) =
        R_A (padWord (fstWord u).length (fstWord it)) (sndWord it) := by
      simpa [WordProg.accepts, WordProg.eval, padWord] using
        hV (padWord (fstWord u).length (fstWord it)) (sndWord it)
    rw [ha, hb]
  have h5 : (WordProg.comp checkSortedFstProg (.pair (.lenList .snd) .snd)).accepts (pairWord u W) =
      isStrictlyLexSorted ((decodeWordList W).map fstWord) := by
    simpa [WordProg.accepts, WordProg.eval] using checkSortedFstProg_accepts W
  rw [h1, h2, h3, h4, h5]

/-- **`bgCensusRel` is an `NP` relation (`bgCensusRel_isNPRelation`).** -/
theorem bgCensusRel_isNPRelation {R_A : SearchRel} (hRA : NPRelation R_A) (pbW : PolyBound) :
    NPRelation (bgCensusRel R_A pbW) := by
  obtain ⟨_, V_A, _, hV⟩ := hRA
  refine ⟨pbW, bgCensusVerifierProg V_A pbW, ?_, bgCensusVerifierProg_accepts hV pbW⟩
  intro u W h
  simp only [bgCensusRel, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- Exact characterization of `decisionLang (bgCensusRel R_A (bgCensusWitnessBound pbA))` in terms
of `doubleExpBudget c` and `langCensus A`. -/
theorem bgCensusRel_decisionLang_char {A : Lang} {c : Nat} {R_A : SearchRel} {pbA : PolyBound}
    (hbal : ∀ x y, R_A x y = true → y.length ≤ pbA.eval x.length)
    (hEq : ∀ w, padLang (doubleExpBudget c) A w = decisionLang R_A w) (u : Word) :
    decisionLang (bgCensusRel R_A (bgCensusWitnessBound pbA)) u = true ↔
      let pad := fstWord u
      let rest := sndWord u
      let nU := fstWord rest
      let kU := sndWord rest
      u = pairWord (unary pad.length) (pairWord (unary nU.length) (unary kU.length)) ∧
      (kU.length = 0 ∨ (doubleExpBudget c nU.length ≤ pad.length ∧ kU.length ≤ langCensus A nU.length)) := by
  rw [decisionLang_eq_true_iff]
  dsimp only
  set pad := fstWord u
  set rest := sndWord u
  set nU := fstWord rest
  set kU := sndWord rest
  set N := pad.length
  set n := nU.length
  set k := kU.length
  constructor
  · rintro ⟨W, hW⟩
    simp only [bgCensusRel, Bool.and_eq_true, decide_eq_true_eq] at hW
    obtain ⟨⟨⟨⟨hwf, _⟩, hlen⟩, hall⟩, hsort⟩ := hW
    refine ⟨hwf, ?_⟩
    cases hk : k with
    | zero => left; rfl
    | succ k' =>
      right
      set items := decodeWordList W
      have hitems_len : items.length = k' + 1 := by
        simpa [items, k, kU, rest, hk] using hlen
      have hmem_items : ∀ it ∈ items, (fstWord it).length = n ∧
          doubleExpBudget c n ≤ N ∧ A (fstWord it) = true := by
        intro it hit
        have h1 := List.all_eq_true.mp hall it hit
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have hdec : decisionLang R_A (padWord N (fstWord it)) = true :=
          (decisionLang_eq_true_iff R_A _).mpr ⟨sndWord it, h1.2⟩
        have hpad := (hEq (padWord N (fstWord it))).trans hdec
        simp only [padLang, padWord, fstWord_pairWord, sndWord_pairWord, unary_length,
          decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hpad
        exact ⟨h1.1, by simpa [h1.1] using hpad.1, hpad.2⟩
      have hne : items ≠ [] := by
        intro hnil; simp [hnil] at hitems_len
      obtain ⟨it0, hit0⟩ := List.exists_mem_of_ne_nil items hne
      have hN : doubleExpBudget c n ≤ N := (hmem_items it0 hit0).2.1
      have hnodup : (items.map fstWord).Nodup := nodup_of_isStrictlyLexSorted hsort
      have hcard : (items.map fstWord).length ≤ langCensus A n := by
        apply card_le_langCensus hnodup
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨it, hit, rfl⟩ := hx
        have hm := hmem_items it hit
        exact ⟨hm.1, hm.2.2⟩
      simp only [List.length_map] at hcard
      have hk_eq : kU.length = k' + 1 := hk
      exact ⟨hN, by omega⟩
  · rintro ⟨hwf, hcond⟩
    rcases hcond with hk0 | ⟨hN, hkle⟩
    · refine ⟨[false], ?_⟩
      simp only [bgCensusRel, Bool.and_eq_true, decide_eq_true_eq, decodeWordList]
      have hpos := (bgCensusWitnessBound pbA).eval_pos u.length
      exact ⟨⟨⟨⟨hwf, by simpa using hpos⟩, by simpa [k] using hk0.symm⟩, rfl⟩, rfl⟩
    · set sorted := sortLex (levelWords A n)
      have hsorted_len : sorted.length = langCensus A n := sortLex_length _
      have hsorted_ok : isStrictlyLexSorted sorted = true :=
        isStrictlyLexSorted_sortLex (fun y hy => ((mem_levelWords_iff A n y).mp hy).1)
          (levelWords_nodup A n)
      set xs := sorted.take k
      have hxs_len : xs.length = k := by simp [xs, hsorted_len, Nat.min_eq_left hkle]
      have hxs_sub : ∀ x ∈ xs, x.length = n ∧ A x = true := by
        intro x hx
        have h1 : x ∈ sorted := List.mem_of_mem_take hx
        rw [mem_sortLex, mem_levelWords_iff] at h1
        exact h1
      have hxs_sorted : isStrictlyLexSorted xs = true := by
        rw [isStrictlyLexSorted_iff_adj] at hsorted_ok ⊢
        intro i hi
        have hi_lt : i + 1 < sorted.length := by omega
        have hget1 : xs.getD i [] = sorted.getD i [] := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : i < xs.length),
            List.getElem?_eq_getElem (by omega : i < sorted.length)]
          simp [xs]
        have hget2 : xs.getD (i + 1) [] = sorted.getD (i + 1) [] := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi_lt]
          simp [xs]
        rw [hget1, hget2]
        exact hsorted_ok i hi_lt
      have hwit : ∀ x : Word, x ∈ xs → ∃ y : Word, R_A (padWord N x) y = true := by
        intro x hx
        obtain ⟨hxlen, hAx⟩ := hxs_sub x hx
        have hpad : padLang (doubleExpBudget c) A (padWord N x) = true := by
          rw [padLang_padWord (by simpa [hxlen] using hN), hAx]
        exact (decisionLang_eq_true_iff R_A _).mp ((hEq _).symm.trans hpad)
      let pickY : Word → Word := fun x =>
        @dite _ (∃ y : Word, R_A (padWord N x) y = true) (Classical.propDecidable _)
          (fun h => Classical.choose h) (fun _ => [])
      let items : List Word := xs.map fun x => pairWord x (pickY x)
      let W : Word := encodeWordList items
      refine ⟨W, ?_⟩
      have hitems_fst : items.map fstWord = xs := by
        simp [items, List.map_map, Function.comp_def]
      have hN_le_u : N ≤ u.length := fstWord_length_le u
      have hrest_le_u : rest.length ≤ u.length := sndWord_length_le u
      have hn_le_u : n ≤ u.length := le_trans (fstWord_length_le rest) hrest_le_u
      have hk_le_u : k ≤ u.length := le_trans (sndWord_length_le rest) hrest_le_u
      have hitem_len : ∀ w ∈ items, w.length ≤
          (((PolyBound.lin.add PolyBound.lin).add (pbA.comp ⟨3, 1, by decide⟩)).add
            (PolyBound.const 2)).eval u.length := by
        intro w hw
        rw [List.mem_map] at hw
        obtain ⟨x, hx, rfl⟩ := hw
        have hex := hwit x hx
        have hy_ok : R_A (padWord N x) (pickY x) = true := by
          dsimp only [pickY]
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          exact Classical.choose_spec hex
        have hy_len : (pickY x).length ≤ pbA.eval (padWord N x).length := hbal _ _ hy_ok
        have hxlen : x.length = n := (hxs_sub x hx).1
        have hpad_len : (padWord N x).length ≤ (PolyBound.mk 3 1 (by decide)).eval u.length := by
          simp only [padWord_length, hxlen, PolyBound.eval, pow_one]; omega
        have hy_bound : (pickY x).length ≤ (pbA.comp ⟨3, 1, by decide⟩).eval u.length :=
          le_trans hy_len (le_trans (pbA.mono hpad_len) (pbA.eval_comp_le ⟨3, 1, by decide⟩ u.length))
        have h1 := PolyBound.lin.eval_add_le PolyBound.lin u.length
        have h2 := (PolyBound.lin.add PolyBound.lin).eval_add_le (pbA.comp ⟨3, 1, by decide⟩) u.length
        have h3 := ((PolyBound.lin.add PolyBound.lin).add (pbA.comp ⟨3, 1, by decide⟩)).eval_add_le
          (PolyBound.const 2) u.length
        simp only [pairWord_length, hxlen, PolyBound.eval_lin, PolyBound.eval_const] at *
        omega
      have hW_len : W.length ≤ (bgCensusWitnessBound pbA).eval u.length := by
        set itemB := ((PolyBound.lin.add PolyBound.lin).add (pbA.comp ⟨3, 1, by decide⟩)).add
          (PolyBound.const 2)
        set perB := (itemB.add itemB).add (PolyBound.const 2)
        have hraw : W.length ≤ 1 + items.length * (2 * itemB.eval u.length + 2) :=
          encodeWordList_length_le items (itemB.eval u.length) hitem_len
        have hp1 := itemB.eval_add_le itemB u.length
        have hp2 := (itemB.add itemB).eval_add_le (PolyBound.const 2) u.length
        have hper : 2 * itemB.eval u.length + 2 ≤ perB.eval u.length := by
          simp only [perB, PolyBound.eval_const] at *; omega
        have hmul : items.length * (2 * itemB.eval u.length + 2) ≤
            (PolyBound.lin.mul perB).eval u.length := by
          rw [PolyBound.eval_mul, PolyBound.eval_lin]
          have hil : items.length = k := by simp [items, hxs_len]
          exact Nat.mul_le_mul (by omega) hper
        have htot := (PolyBound.lin.mul perB).eval_add_le (PolyBound.const 2) u.length
        simp only [PolyBound.eval_const] at htot
        change W.length ≤ ((PolyBound.lin.mul perB).add (PolyBound.const 2)).eval u.length
        omega
      simp only [bgCensusRel, Bool.and_eq_true, decide_eq_true_eq, W, decodeWordList_encodeWordList,
        hitems_fst]
      refine ⟨⟨⟨⟨hwf, hW_len⟩, by simp [items, hxs_len, k, kU, rest]⟩, ?_⟩, hxs_sorted⟩
      rw [List.all_eq_true]
      intro it hit
      rw [List.mem_map] at hit
      obtain ⟨x, hx, rfl⟩ := hit
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
      have hex := hwit x hx
      refine ⟨(hxs_sub x hx).1, ?_⟩
      dsimp only [pickY]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact Classical.choose_spec hex

/-- Simulated census oracle `WordProg` for Bellare–Goldwasser's `EE` simulation.
Given `pairWord ctx q` where `ctx = pairWord (unary code) (pairWord (unary m) (unary cap))`,
decides whether `q` is a valid census query `pairWord (unary N') (pairWord (unary n') (unary k'))`
whose count `k'` is either `0` or satisfies `n' < m`, `doubleExpBudget c n' ≤ N'`, and
`k' ≤ extractBlockVal code m n'`. -/
def bgSimOracleProg (c : Nat) : WordProg :=
  let ctxP : WordProg := .fst
  let qP : WordProg := .snd
  let codeP : WordProg := .comp .fst ctxP
  let mCapP : WordProg := .comp .snd ctxP
  let mP : WordProg := .comp .fst mCapP
  let capP : WordProg := .comp .snd mCapP
  let padP : WordProg := .comp .fst qP
  let restP : WordProg := .comp .snd qP
  let nP : WordProg := .comp .fst restP
  let kP : WordProg := .comp .snd restP
  let wfQ : WordProg :=
    .eqW qP (.pair (.unaryLen padP) (.pair (.unaryLen nP) (.unaryLen kP)))
  let kZero : WordProg := .eqW kP (.const [])
  let nLtM : WordProg := .lenLt nP mP
  let budgetOk : WordProg := doubleExpCheckProg c nP padP
  let vJ : WordProg := extractBlockProg codeP mP (.unaryLen nP) capP
  let kLeV : WordProg := (WordProg.lenLt vJ kP).notB
  wfQ.andB (kZero.orB ((nLtM.andB budgetOk).andB kLeV))

/-- Exact acceptance of `bgSimOracleProg c` whenever `2 ^ m ≤ cap`. -/
theorem bgSimOracleProg_accepts (c code m cap : Nat) (hcap : 2 ^ m ≤ cap) (q : Word) :
    (bgSimOracleProg c).accepts
      (pairWord (pairWord (unary code) (pairWord (unary m) (unary cap))) q) =
      let pad := fstWord q
      let rest := sndWord q
      let nU := fstWord rest
      let kU := sndWord rest
      decide (q = pairWord (unary pad.length) (pairWord (unary nU.length) (unary kU.length))) &&
        (decide (kU.length = 0) ||
          (decide (nU.length < m) && decide (doubleExpBudget c nU.length ≤ pad.length) &&
            decide (kU.length ≤ extractBlockVal code m nU.length))) := by
  set ctx := pairWord (unary code) (pairWord (unary m) (unary cap))
  unfold bgSimOracleProg
  simp only [WordProg.accepts_andB, WordProg.accepts_orB, WordProg.accepts_notB]
  have hwf : (WordProg.eqW .snd (.pair (.unaryLen (.comp .fst .snd))
      (.pair (.unaryLen (.comp .fst (.comp .snd .snd)))
        (.unaryLen (.comp .snd (.comp .snd .snd)))))).accepts (pairWord ctx q) =
      decide (q = pairWord (unary (fstWord q).length)
        (pairWord (unary (fstWord (sndWord q)).length) (unary (sndWord (sndWord q)).length))) := by
    simp [WordProg.accepts, WordProg.eval]
  have hk0 : (WordProg.eqW (.comp .snd (.comp .snd .snd)) (.const [])).accepts (pairWord ctx q) =
      decide ((sndWord (sndWord q)).length = 0) := by
    simp only [WordProg.accepts, WordProg.eval, sndWord_pairWord, wordToBool_singleton]
    exact decide_eq_decide.mpr List.length_eq_zero_iff.symm
  have hnlt : (WordProg.lenLt (.comp .fst (.comp .snd .snd))
      (.comp .fst (.comp .snd .fst))).accepts (pairWord ctx q) =
      decide ((fstWord (sndWord q)).length < m) := by
    simp [WordProg.accepts, WordProg.eval, ctx]
  have hbud : (doubleExpCheckProg c (.comp .fst (.comp .snd .snd)) (.comp .fst .snd)).accepts
      (pairWord ctx q) = decide (doubleExpBudget c (fstWord (sndWord q)).length ≤ (fstWord q).length) := by
    simpa [WordProg.eval] using
      doubleExpCheckProg_accepts c (.comp .fst (.comp .snd .snd)) (.comp .fst .snd) (pairWord ctx q)
  have hkle : (!((WordProg.lenLt (extractBlockProg (.comp .fst .fst)
      (.comp .fst (.comp .snd .fst)) (.unaryLen (.comp .fst (.comp .snd .snd)))
      (.comp .snd (.comp .snd .fst))) (.comp .snd (.comp .snd .snd))).accepts (pairWord ctx q))) =
      decide ((sndWord (sndWord q)).length ≤ extractBlockVal code m (fstWord (sndWord q)).length) := by
    have hv : (extractBlockProg (.comp .fst .fst)
        (.comp .fst (.comp .snd .fst)) (.unaryLen (.comp .fst (.comp .snd .snd)))
        (.comp .snd (.comp .snd .fst))).eval (pairWord ctx q) =
        unary (extractBlockVal code m (fstWord (sndWord q)).length) := by
      unfold extractBlockProg
      simpa [WordProg.eval, ctx] using
        extractBlockCoreProg_eval code m (fstWord (sndWord q)).length cap hcap
    simp only [WordProg.accepts, WordProg.eval, hv, sndWord_pairWord,
      unary_length, wordToBool_singleton]
    by_cases h : (sndWord (sndWord q)).length ≤ extractBlockVal code m (fstWord (sndWord q)).length
    · have hnot : ¬ extractBlockVal code m (fstWord (sndWord q)).length < (sndWord (sndWord q)).length := by omega
      simp [h, hnot]
    · have hlt : extractBlockVal code m (fstWord (sndWord q)).length < (sndWord (sndWord q)).length := by omega
      simp [h, hlt]
  change _ = _
  rw [hwf, hk0, hnlt, hbud, hkle]

/-- Increasing the double-exponential padding constant preserves `InNP`. -/
theorem inNP_padLang_doubleExp_mono {A : Lang} {c₁ c₂ : Nat} (hle : c₁ ≤ c₂)
    (h : InNP (padLang (doubleExpBudget c₁) A)) :
    InNP (padLang (doubleExpBudget c₂) A) := by
  obtain ⟨R, ⟨pb, V, hbal, hV⟩, hEq⟩ := h
  let R' : SearchRel := fun w y =>
    decide (doubleExpBudget c₂ (fstWord w).length ≤ (sndWord w).length) && R w y
  let V' : WordProg := (doubleExpCheckProg c₂ (.comp .fst .fst) (.comp .snd .fst)).andB V
  refine ⟨R', ⟨pb, V', ?_, ?_⟩, ?_⟩
  · intro w y hy
    simp only [R', Bool.and_eq_true] at hy
    exact hbal w y hy.2
  · intro w y
    unfold V'
    rw [WordProg.accepts_andB, doubleExpCheckProg_accepts, hV w y]
    simp [R', WordProg.eval]
  · intro w
    have h1 := hEq w
    cases h2 : decide (doubleExpBudget c₂ (fstWord w).length ≤ (sndWord w).length) with
    | false =>
      have hnot : ¬ doubleExpBudget c₂ (fstWord w).length ≤ (sndWord w).length := by
        simpa using h2
      have hleft : padLang (doubleExpBudget c₂) A w = false := by
        simp [padLang, hnot]
      have hright : decisionLang R' w = false := by
        rw [decisionLang_eq_false_iff]
        intro y; simp [R', hnot]
      rw [hleft, hright]
    | true =>
      have hok : doubleExpBudget c₂ (fstWord w).length ≤ (sndWord w).length := by
        simpa using h2
      have hok1 : doubleExpBudget c₁ (fstWord w).length ≤ (sndWord w).length :=
        le_trans (doubleExpBudget_mono hle (le_refl _)) hok
      have hleft : padLang (doubleExpBudget c₂) A w = padLang (doubleExpBudget c₁) A w := by
        simp [padLang, hok, hok1]
      have hright : decisionLang R' w = decisionLang R w := by
        unfold decisionLang
        apply decide_eq_decide.mpr
        simp [R', hok]
      rw [hleft, hright, h1]

/-- Polynomial accumulator clamp for `bgEEDeciderProg`. -/
def bgEEAccBound (pbW : PolyBound) : PolyBound :=
  ((PolyBound.lin.add PolyBound.lin).add (pbW.comp ⟨5, 1, by decide⟩)).add (PolyBound.const 2)

/-- One search step of Bellare–Goldwasser's `EE` census simulation:
at candidate `code` (in unary), extracts `k = extractBlockVal code m n`, runs the inlined oracle
searcher `M` under `bgSimOracleProg c`, verifies the candidate witness with `V_census`, and
updates the best verified `(kU, W)` pair if `k > best_k`. -/
def bgEEStepProg (c r : Nat) (V_census : WordProg) (M : OracleWordProg) : WordProg :=
  -- Input: `pairWord w (pairWord codeU acc)`, where `w = pairWord x (unary M_pad)` and
  -- `acc = pairWord bestK bestW`.
  let wP : WordProg := .fst
  let xP : WordProg := .comp .fst wP
  let padP : WordProg := .comp .snd wP
  let codeP : WordProg := .comp .fst .snd
  let accP : WordProg := .comp .snd .snd
  let bestKP : WordProg := .comp .fst accP
  let nUP : WordProg := .unaryLen xP
  let mUP : WordProg := .app nUP (.const (unary r))
  let nnUP : WordProg := doubleExpUnaryProg c xP padP
  let ctxP : WordProg := .pair codeP (.pair mUP padP)
  let kUP : WordProg := extractBlockProg codeP mUP nUP padP
  let uP : WordProg := .pair nnUP (.pair nUP kUP)
  let candW : WordProg := .comp (M.inlineCtx (bgSimOracleProg c)) (.pair ctxP uP)
  let validW : WordProg := .comp V_census (.pair uP candW)
  let better : WordProg := .lenLt bestKP kUP
  .ite (validW.andB better) (.pair kUP candW) accP

/-- Concrete `WordProg` deciding `padLang (doubleExpBudget c') A` from any adaptive
polynomial-time searcher `M : OracleWordProg` solving `Search(bgCensusRel R_A pbW)`. -/
def bgEEDeciderProg (c c' r : Nat) (pbW : PolyBound) (V_census : WordProg)
    (M : OracleWordProg) : WordProg :=
  let xP : WordProg := .fst
  let padP : WordProg := .snd
  let wfW : WordProg := .eqW .id (.pair xP (.unaryLen padP))
  let padOk : WordProg := doubleExpCheckProg c' xP padP
  let bestAcc : WordProg :=
    .iterUp padP (polyUnaryProg (bgEEAccBound pbW)) (.pair (.const []) (.const [false]))
      (bgEEStepProg c r V_census M)
  let bestW : WordProg := .comp .snd bestAcc
  let hasX : WordProg := .comp (.anyList (.eqW .fst (.comp .fst .snd))) (.pair xP bestW)
  (wfW.andB padOk).andB hasX

private theorem two_add_le_two_pow_succ (n : Nat) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    omega

private theorem bg94_query_cutoff_bound (c : Nat) (hc : 1 ≤ c) (QM : PolyBound) (n k : Nat)
    (hk : k ≤ 2 ^ n) :
    let N := doubleExpBudget c n
    let D := QM.coeff + 3 * QM.deg + 1
    let u := pairWord (unary N) (pairWord (unary n) (unary k))
    QM.eval u.length < doubleExpBudget c (n + D) := by
  intro N D u
  have hcn : n + 1 ≤ c * (n + 1) := Nat.le_mul_of_pos_left _ hc
  have h2cn : 2 ^ (n + 1) ≤ 2 ^ (c * (n + 1)) := Nat.pow_le_pow_right (by decide) hcn
  have hN_ge_4 : 4 ≤ N := by
    have h2_le : 2 ≤ 2 ^ (n + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos n)
    have h1 : 2 ≤ 2 ^ (c * (n + 1)) := le_trans h2_le h2cn
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (2 ^ (c * (n + 1))) := Nat.pow_le_pow_right (by decide) h1
  have hu_le : u.length ≤ 3 * N := by
    have hsmall : 2 * n + 2 + 2 ^ n ≤ N := by
      cases n with
      | zero => omega
      | succ n' =>
        have hlt : n' + 1 < 2 ^ (n' + 1) := Nat.lt_two_pow_self
        have h1 : 2 * (n' + 1) + 2 + 2 ^ (n' + 1) ≤ 4 * 2 ^ (n' + 1) := by omega
        have h2 : 4 * 2 ^ (n' + 1) = 2 ^ (n' + 3) := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← pow_add, Nat.add_comm]
        have h3 : n' + 3 ≤ 2 ^ (c * (n' + 2)) :=
          le_trans (two_add_le_two_pow_succ (n' + 1)) h2cn
        have h4 : 2 ^ (n' + 3) ≤ N := Nat.pow_le_pow_right (by decide) h3
        omega
    simp only [u, pairWord_length, unary_length]
    omega
  have hqm1 : QM.eval u.length ≤ QM.eval (3 * N) := QM.mono hu_le
  have h3N : 3 * N + 1 ≤ N ^ 2 := by nlinarith
  have hcoeff : QM.coeff ≤ N ^ QM.coeff :=
    le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega : 2 ≤ N) _)
  have hqm2 : QM.eval (3 * N) ≤ N ^ (QM.coeff + 2 * QM.deg) := by
    calc QM.eval (3 * N) = QM.coeff * (3 * N + 1) ^ QM.deg := rfl
      _ ≤ N ^ QM.coeff * (N ^ 2) ^ QM.deg :=
        Nat.mul_le_mul hcoeff (Nat.pow_le_pow_left h3N QM.deg)
      _ = N ^ QM.coeff * N ^ (2 * QM.deg) := by rw [← pow_mul]
      _ = N ^ (QM.coeff + 2 * QM.deg) := by rw [← pow_add]
  have hltD : N ^ (QM.coeff + 2 * QM.deg) < N ^ D :=
    Nat.pow_lt_pow_right (by omega) (by dsimp only [D]; omega)
  have hND : N ^ D < doubleExpBudget c (n + D) := by
    dsimp only [N]
    unfold doubleExpBudget
    rw [← pow_mul]
    have hDlt : D < 2 ^ D := Nat.lt_two_pow_self
    have hexp1 : 2 ^ (c * (n + 1)) * D < 2 ^ (c * (n + 1)) * 2 ^ D :=
      Nat.mul_lt_mul_of_pos_left hDlt (Nat.two_pow_pos _)
    have hexp2 : 2 ^ (c * (n + 1)) * 2 ^ D = 2 ^ (c * (n + 1) + D) := (pow_add 2 _ _).symm
    have hle_cD : c * (n + 1) + D ≤ c * (n + D + 1) := by
      have : D ≤ c * D := Nat.le_mul_of_pos_left D hc
      nlinarith
    have hexp3 : 2 ^ (c * (n + 1) + D) ≤ 2 ^ (c * (n + D + 1)) :=
      Nat.pow_le_pow_right (by decide) hle_cD
    exact Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le (hexp2 ▸ hexp1) hexp3)
  exact lt_of_le_of_lt (le_trans hqm1 hqm2) (lt_trans hltD hND)

/-- Exact single-step evaluation of `bgEEStepProg` on a well-formed padded input. -/
private theorem bgEEStepProg_eval
    {c r : Nat} {R_c : SearchRel} {V_c : WordProg} {M : OracleWordProg}
    (hVc : ∀ u W, V_c.accepts (pairWord u W) = R_c u W)
    {w : Word} {N m M_pad bk : Nat} {bW : Word} {t : Nat}
    (hpad_eq : sndWord w = unary M_pad)
    (hN_def : N = doubleExpBudget c (fstWord w).length)
    (hm_def : m = (fstWord w).length + r)
    (hN_le : N ≤ M_pad) (h2m_le : 2 ^ m ≤ M_pad) :
    let n := (fstWord w).length
    let kVal := extractBlockVal t m n
    let ctx := pairWord (unary t) (pairWord (unary m) (unary M_pad))
    let u := pairWord (unary N) (pairWord (unary n) (unary kVal))
    let cand := M.eval (fun q => (bgSimOracleProg c).accepts (pairWord ctx q)) u
    (bgEEStepProg c r V_c M).eval (pairWord w (pairWord (unary t) (pairWord (unary bk) bW))) =
      if R_c u cand && decide (bk < kVal) then pairWord (unary kVal) cand
      else pairWord (unary bk) bW := by
  dsimp only
  set n := (fstWord w).length
  set kVal := extractBlockVal t m n
  set ctx := pairWord (unary t) (pairWord (unary m) (unary M_pad))
  set u := pairWord (unary N) (pairWord (unary n) (unary kVal))
  set cand := M.eval (fun q => (bgSimOracleProg c).accepts (pairWord ctx q)) u
  set inp := pairWord w (pairWord (unary t) (pairWord (unary bk) bW))
  let mUP : WordProg := .app (.unaryLen (.comp .fst .fst)) (.const (unary r))
  let nnUP : WordProg := doubleExpUnaryProg c (.comp .fst .fst) (.comp .snd .fst)
  let ctxP : WordProg := .pair (.comp .fst .snd) (.pair mUP (.comp .snd .fst))
  let kUP : WordProg := extractBlockProg (.comp .fst .snd) mUP (.unaryLen (.comp .fst .fst)) (.comp .snd .fst)
  let uP : WordProg := .pair nnUP (.pair (.unaryLen (.comp .fst .fst)) kUP)
  let candP : WordProg := .comp (M.inlineCtx (bgSimOracleProg c)) (.pair ctxP uP)
  let validP : WordProg := .comp V_c (.pair uP candP)
  let betterP : WordProg := .lenLt (.comp .fst (.comp .snd .snd)) kUP
  have hnn : nnUP.eval inp = unary N := by
    have h := doubleExpUnaryProg_eq_exact c (.comp .fst .fst) (.comp .snd .fst) inp
    have hcap : doubleExpBudget c ((WordProg.comp .fst .fst).eval inp).length ≤
        ((WordProg.comp .snd .fst).eval inp).length := by
      simp only [WordProg.eval, inp, fstWord_pairWord, hpad_eq, unary_length]
      rw [← hN_def]
      exact hN_le
    simpa [nnUP, WordProg.eval, inp, hN_def] using h hcap
  have hctx : ctxP.eval inp = ctx := by
    simp only [ctxP, mUP, WordProg.eval, inp, fstWord_pairWord, sndWord_pairWord, hpad_eq]
    rw [unary_append, ← hm_def]
  have hkU : kUP.eval inp = unary kVal := by
    unfold kUP mUP extractBlockProg
    simp only [WordProg.eval, inp, fstWord_pairWord, sndWord_pairWord, hpad_eq]
    rw [unary_append, ← hm_def]
    exact extractBlockCoreProg_eval t m n M_pad h2m_le
  have hu_eval : uP.eval inp = u := by
    simp only [uP, WordProg.eval]
    rw [hnn, hkU]
    simp [u, inp, n]
  have hcand : candP.eval inp = cand := by
    change (M.inlineCtx (bgSimOracleProg c)).eval (pairWord (ctxP.eval inp) (uP.eval inp)) = cand
    rw [hctx, hu_eval]
    exact M.inlineCtx_eval (bgSimOracleProg c) ctx u
  have hcond : (validP.andB betterP).accepts inp = (R_c u cand && decide (bk < kVal)) := by
    rw [WordProg.accepts_andB]
    have h1 : validP.accepts inp = R_c u cand := by
      change V_c.accepts (pairWord (uP.eval inp) (candP.eval inp)) = R_c u cand
      rw [hu_eval, hcand]
      exact hVc u cand
    have h2 : betterP.accepts inp = decide (bk < kVal) := by
      change wordToBool [decide (((WordProg.comp .fst (.comp .snd .snd)).eval inp).length < (kUP.eval inp).length)] = _
      rw [hkU]
      simp only [WordProg.eval, inp, fstWord_pairWord, sndWord_pairWord, unary_length,
        wordToBool_singleton]
    rw [h1, h2]
  have hstep_def : (bgEEStepProg c r V_c M).eval inp =
      if wordToBool ((validP.andB betterP).eval inp) then pairWord (kUP.eval inp) (candP.eval inp)
      else (WordProg.comp .snd .snd).eval inp := rfl
  rw [hstep_def]
  have hcond' : wordToBool ((validP.andB betterP).eval inp) = (R_c u cand && decide (bk < kVal)) := hcond
  rw [hcond']
  split_ifs
  · rw [hkU, hcand]
  · simp [WordProg.eval, inp]

/-- Exact oracle agreement between `decisionLang (bgCensusRel R_A pbW)` and `bgSimOracleProg c`
at the true packed census vector `codeStar = packCensusVec m (langCensus A)`. -/
private theorem bgEE_oracle_agree_at_star
    {A : Lang} {c : Nat} (hc : 1 ≤ c) {R_A : SearchRel} {pbA : PolyBound}
    (hbal : ∀ x y, R_A x y = true → y.length ≤ pbA.eval x.length)
    (hEq : ∀ w, padLang (doubleExpBudget c) A w = decisionLang R_A w)
    {M : OracleWordProg} {QM : PolyBound}
    (hQM : ∀ O w, (M.eval O w).length ≤ QM.eval w.length ∧
      (M.queries O w).length ≤ QM.eval w.length ∧
      ∀ q ∈ M.queries O w, q.length ≤ QM.eval w.length)
    {n M_pad : Nat}
    (h2m_le : 2 ^ (n + (QM.coeff + 3 * QM.deg + 1)) ≤ M_pad) :
    let m := n + (QM.coeff + 3 * QM.deg + 1)
    let codeStar := packCensusVec m (langCensus A)
    let ctx := pairWord (unary codeStar) (pairWord (unary m) (unary M_pad))
    let u := pairWord (unary (doubleExpBudget c n)) (pairWord (unary n) (unary (langCensus A n)))
    ∀ q ∈ M.queries (decisionLang (bgCensusRel R_A (bgCensusWitnessBound pbA))) u,
      decisionLang (bgCensusRel R_A (bgCensusWitnessBound pbA)) q =
        (bgSimOracleProg c).accepts (pairWord ctx q) := by
  intro m codeStar ctx u q hq
  have hqlen : q.length ≤ QM.eval u.length := (hQM _ u).2.2 q hq
  have hcutoff : QM.eval u.length < doubleExpBudget c m :=
    bg94_query_cutoff_bound c hc QM n (langCensus A n) (langCensus_le_two_pow A n)
  rw [bgSimOracleProg_accepts c codeStar m M_pad h2m_le q]
  apply Bool.eq_iff_iff.mpr
  rw [bgCensusRel_decisionLang_char hbal hEq q]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hwfq, hcase⟩
    refine ⟨hwfq, ?_⟩
    rcases hcase with hk0 | ⟨hbud, hcen⟩
    · left; exact hk0
    · right
      have hpad_le_q : (fstWord q).length ≤ q.length := fstWord_length_le q
      have hn'_lt_m : (fstWord (sndWord q)).length < m := by
        by_contra hge
        have hge' : m ≤ (fstWord (sndWord q)).length := by omega
        have hbig : doubleExpBudget c m ≤ doubleExpBudget c (fstWord (sndWord q)).length :=
          doubleExpBudget_mono (le_refl c) hge'
        omega
      have hcen_lt : langCensus A (fstWord (sndWord q)).length < 2 ^ m :=
        lt_of_le_of_lt (langCensus_le_two_pow A _)
          (Nat.pow_lt_pow_right (by decide) hn'_lt_m)
      have hextr : extractBlockVal codeStar m (fstWord (sndWord q)).length =
          langCensus A (fstWord (sndWord q)).length :=
        extractBlockVal_packCensusVec hn'_lt_m hcen_lt
      exact ⟨⟨hn'_lt_m, hbud⟩, hextr ▸ hcen⟩
  · rintro ⟨hwfq, hcase⟩
    refine ⟨hwfq, ?_⟩
    rcases hcase with hk0 | ⟨⟨hn'_lt_m, hbud⟩, hkle⟩
    · left; exact hk0
    · right
      have hcen_lt : langCensus A (fstWord (sndWord q)).length < 2 ^ m :=
        lt_of_le_of_lt (langCensus_le_two_pow A _)
          (Nat.pow_lt_pow_right (by decide) hn'_lt_m)
      have hextr : extractBlockVal codeStar m (fstWord (sndWord q)).length =
          langCensus A (fstWord (sndWord q)).length :=
        extractBlockVal_packCensusVec hn'_lt_m hcen_lt
      exact ⟨hbud, hextr ▸ hkle⟩

/-- **Bellare–Goldwasser `EE` Census Simulation (`bg94_search_reduces_to_decision_implies_inEE`):**
If `A ∈ NEE` (via padded `NP` relation `R_A` with `c ≥ 1`) and the census relation
`bgCensusRel R_A (bgCensusWitnessBound pbA)` admits a polynomial-time search-to-decision reduction,
then `A ∈ EE`. -/
theorem bg94_search_reduces_to_decision_implies_inEE
    {A : Lang} {c : Nat} (hc : 1 ≤ c) {R_A : SearchRel} {pbA : PolyBound} {V_A : WordProg}
    (hbal : ∀ x y, R_A x y = true → y.length ≤ pbA.eval x.length)
    (hV : ∀ x y, V_A.accepts (pairWord x y) = R_A x y)
    (hEq : ∀ w, padLang (doubleExpBudget c) A w = decisionLang R_A w)
    (hRed : FPReducesToDecision (bgCensusRel R_A (bgCensusWitnessBound pbA))) :
    InEE A := by
  set pbW := bgCensusWitnessBound pbA
  set R_c := bgCensusRel R_A pbW
  set V_c := bgCensusVerifierProg V_A pbW
  have hVc : ∀ u W, V_c.accepts (pairWord u W) = R_c u W := bgCensusVerifierProg_accepts hV pbW
  obtain ⟨M, hM⟩ := hRed
  obtain ⟨QM, hQM⟩ := M.exists_full_poly_bound
  let r : Nat := QM.coeff + 3 * QM.deg + 1
  let c' : Nat := max c (2 * r + 4)
  refine ⟨c', bgEEDeciderProg c c' r pbW V_c M, fun w => ?_⟩
  set x := fstWord w
  set pad := sndWord w
  set n := x.length
  set M_pad := pad.length
  have hprog_and : (bgEEDeciderProg c c' r pbW V_c M).accepts w =
      ((decide (w = pairWord x (unary M_pad)) &&
        decide (doubleExpBudget c' n ≤ M_pad)) &&
      ((WordProg.comp (.anyList (.eqW .fst (.comp .fst .snd)))
        (.pair .fst (.comp .snd (.iterUp .snd (polyUnaryProg (bgEEAccBound pbW))
          (.pair (.const []) (.const [false])) (bgEEStepProg c r V_c M))))).accepts w)) := by
    unfold bgEEDeciderProg
    simp only [WordProg.accepts_andB]
    have hwf1 : (WordProg.eqW .id (.pair .fst (.unaryLen .snd))).accepts w =
        decide (w = pairWord x (unary M_pad)) := by
      simp only [WordProg.accepts, WordProg.eval, wordToBool_singleton]
      exact decide_eq_decide.mpr Iff.rfl
    have hpad1 : (doubleExpCheckProg c' .fst .snd).accepts w =
        decide (doubleExpBudget c' n ≤ M_pad) := by
      rw [doubleExpCheckProg_accepts c' .fst .snd w]
      exact decide_eq_decide.mpr Iff.rfl
    rw [hwf1, hpad1]
  rw [hprog_and]
  by_cases hwf : w = pairWord x (unary M_pad) ∧ doubleExpBudget c' n ≤ M_pad
  · obtain ⟨hw_eq, hMpad⟩ := hwf
    have hpad_eq : pad = unary M_pad := by
      have := congrArg sndWord hw_eq
      simpa [pad] using this
    have hpad_lhs : padLang (doubleExpBudget c') A w = A x := by
      unfold padLang
      dsimp only
      rw [decide_eq_true hw_eq, decide_eq_true hMpad]
      rfl
    rw [hpad_lhs]
    have hcond_true : (decide (w = pairWord x (unary M_pad)) &&
        decide (doubleExpBudget c' n ≤ M_pad)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hw_eq, hMpad⟩
    rw [hcond_true, Bool.true_and]
    set N := doubleExpBudget c n
    set m := n + r
    set clamp := (bgEEAccBound pbW).eval w.length
    have hN_le_Mpad : N ≤ M_pad := le_trans (doubleExpBudget_mono (le_max_left _ _) (le_refl n)) hMpad
    have h2mm_le_Mpad : 2 ^ (m * m) ≤ M_pad := by
      have hm_le_pow : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
      have hmm : m * m ≤ 2 ^ (2 * m) := by
        calc m * m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm_le_pow hm_le_pow
          _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
      have h2m_le : 2 * m ≤ c' * (n + 1) := by
        have h1 : 2 * r + 4 ≤ c' := le_max_right _ _
        have h2 : 2 * (n + r) ≤ (2 * r + 4) * (n + 1) := by nlinarith
        exact le_trans h2 (Nat.mul_le_mul_right (n + 1) h1)
      have hexp : m * m ≤ 2 ^ (c' * (n + 1)) :=
        le_trans hmm (Nat.pow_le_pow_right (by decide) h2m_le)
      exact le_trans (Nat.pow_le_pow_right (by decide) hexp) hMpad
    have h2m_le_Mpad : 2 ^ m ≤ M_pad := by
      have hm_pos : 1 ≤ m := by dsimp only [m, r]; omega
      exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left m hm_pos)) h2mm_le_Mpad
    have hMpad_le_w : M_pad ≤ w.length := sndWord_length_le w
    have hn_le_w : n ≤ w.length := fstWord_length_le w
    have hclamp_ok : ∀ (k : Nat) (W : Word), k < 2 ^ m →
        R_c (pairWord (unary N) (pairWord (unary n) (unary k))) W = true →
        (pairWord (unary k) W).length ≤ clamp := by
      intro k W hk hW
      set u := pairWord (unary N) (pairWord (unary n) (unary k))
      have hW_le : W.length ≤ pbW.eval u.length := by
        simp only [R_c, bgCensusRel, Bool.and_eq_true, decide_eq_true_eq] at hW
        exact hW.1.1.1.2
      have hu_le : u.length ≤ (PolyBound.mk 5 1 (by decide)).eval w.length := by
        simp only [u, pairWord_length, unary_length, PolyBound.eval, pow_one]; omega
      have hW_bound : W.length ≤ (pbW.comp ⟨5, 1, by decide⟩).eval w.length :=
        le_trans hW_le (le_trans (pbW.mono hu_le) (pbW.eval_comp_le ⟨5, 1, by decide⟩ w.length))
      have h1 := PolyBound.lin.eval_add_le PolyBound.lin w.length
      have h2 := (PolyBound.lin.add PolyBound.lin).eval_add_le (pbW.comp ⟨5, 1, by decide⟩) w.length
      have h3 := ((PolyBound.lin.add PolyBound.lin).add (pbW.comp ⟨5, 1, by decide⟩)).eval_add_le
        (PolyBound.const 2) w.length
      simp only [pairWord_length, unary_length, clamp, bgEEAccBound, PolyBound.eval_lin,
        PolyBound.eval_const] at *
      omega
    set stepP := bgEEStepProg c r V_c M
    set initAcc := pairWord [] [false]
    have hinit_len : initAcc.length ≤ clamp := by
      have h1 := PolyBound.lin.eval_add_le PolyBound.lin w.length
      have h2 := (PolyBound.lin.add PolyBound.lin).eval_add_le (pbW.comp ⟨5, 1, by decide⟩) w.length
      have h3 := ((PolyBound.lin.add PolyBound.lin).add (pbW.comp ⟨5, 1, by decide⟩)).eval_add_le
        (PolyBound.const 2) w.length
      simp only [initAcc, pairWord_length, List.length_nil, List.length_singleton, clamp,
        bgEEAccBound, PolyBound.eval_const] at *
      omega
    set codeStar := packCensusVec m (langCensus A)
    have hcodeStar_lt : codeStar < M_pad := lt_of_lt_of_le (packCensusVec_lt m _) h2mm_le_Mpad
    have hinv : ∀ t ≤ M_pad,
        let acc := iterUpEval stepP.eval w clamp t initAcc
        ∃ (bk : Nat) (bW : Word),
          acc = pairWord (unary bk) bW ∧
          bk ≤ langCensus A n ∧
          R_c (pairWord (unary N) (pairWord (unary n) (unary bk))) bW = true ∧
          (codeStar < t → bk = langCensus A n) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨0, [false], ?_, Nat.zero_le _, ?_, fun h => absurd h (Nat.not_lt_zero _)⟩
        · simp [iterUpEval, List.take_of_length_le hinit_len, initAcc, unary]
        · have hpos := pbW.eval_pos (pairWord (unary N) (pairWord (unary n) (unary 0))).length
          simp only [R_c, bgCensusRel, Bool.and_eq_true, decide_eq_true_eq, fstWord_pairWord,
            sndWord_pairWord, unary_length, decodeWordList, List.length_nil, List.all_nil,
            List.map_nil]
          exact ⟨⟨⟨⟨trivial, by simpa using hpos⟩, trivial⟩, trivial⟩, rfl⟩
      | succ t ih =>
        obtain ⟨bk, bW, hacc_eq, hbk_le, hbW_ok, hstar_prev⟩ := ih (by omega)
        set kVal := extractBlockVal t m n
        have hkVal_lt : kVal < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
        set ctx := pairWord (unary t) (pairWord (unary m) (unary M_pad))
        set u := pairWord (unary N) (pairWord (unary n) (unary kVal))
        set cand := M.eval (fun q => (bgSimOracleProg c).accepts (pairWord ctx q)) u
        have hstep_eval : stepP.eval (pairWord w (pairWord (unary t) (pairWord (unary bk) bW))) =
            if R_c u cand && decide (bk < kVal) then pairWord (unary kVal) cand
            else pairWord (unary bk) bW :=
          bgEEStepProg_eval hVc hpad_eq rfl rfl hN_le_Mpad h2m_le_Mpad
        have hiter_next : iterUpEval stepP.eval w clamp (t + 1) initAcc =
            (if R_c u cand && decide (bk < kVal) then pairWord (unary kVal) cand
              else pairWord (unary bk) bW).take clamp := by
          rw [iterUpEval, hacc_eq, hstep_eval]
        rw [hiter_next]
        by_cases hupd : R_c u cand = true ∧ bk < kVal
        · have hupdB : (R_c u cand && decide (bk < kVal)) = true := by simp [hupd]
          simp only [hupdB, ↓reduceIte,
            List.take_of_length_le (hclamp_ok kVal cand hkVal_lt hupd.1)]
          have hkVal_le : kVal ≤ langCensus A n := by
            have hdec : decisionLang R_c u = true := (decisionLang_eq_true_iff R_c u).mpr ⟨cand, hupd.1⟩
            have hchar := (bgCensusRel_decisionLang_char hbal hEq u).mp hdec
            simp only [u, fstWord_pairWord, sndWord_pairWord, unary_length] at hchar
            rcases hchar.2 with h0 | ⟨_, hle⟩
            · omega
            · exact hle
          refine ⟨kVal, cand, rfl, hkVal_le, hupd.1, fun hlt_star => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt_star with hprev | rfl
          · have hbk_eq := hstar_prev hprev; omega
          · have hn_lt_m : n < m := by dsimp only [m, r]; omega
            have hcen_lt : langCensus A n < 2 ^ m :=
              lt_of_le_of_lt (langCensus_le_two_pow A n) (Nat.pow_lt_pow_right (by decide) hn_lt_m)
            exact extractBlockVal_packCensusVec hn_lt_m hcen_lt
        · have hupdB : (R_c u cand && decide (bk < kVal)) = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact hupd h
          have hacc_len : (pairWord (unary bk) bW).length ≤ clamp :=
            hacc_eq ▸ iterUpEval_length_le stepP.eval w clamp t initAcc
          simp only [hupdB, Bool.false_eq_true, ↓reduceIte, List.take_of_length_le hacc_len]
          refine ⟨bk, bW, rfl, hbk_le, hbW_ok, fun hlt_star => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt_star with hprev | rfl
          · exact hstar_prev hprev
          · have hn_lt_m : n < m := by dsimp only [m, r]; omega
            have hcen_lt : langCensus A n < 2 ^ m :=
              lt_of_le_of_lt (langCensus_le_two_pow A n) (Nat.pow_lt_pow_right (by decide) hn_lt_m)
            have hkstar : kVal = langCensus A n := extractBlockVal_packCensusVec hn_lt_m hcen_lt
            by_cases hbk_lt : bk < kVal
            · exfalso
              have hdec_u : decisionLang R_c u = true := by
                rw [bgCensusRel_decisionLang_char hbal hEq u]
                simp only [u, fstWord_pairWord, sndWord_pairWord, unary_length, true_and]
                right; exact ⟨le_refl N, le_of_eq hkstar⟩
              have hreal_ok : R_c u (M.eval (decisionLang R_c) u) = true :=
                hM u ((decisionLang_eq_true_iff R_c u).mp hdec_u)
              have hu_star : u = pairWord (unary (doubleExpBudget c n))
                  (pairWord (unary n) (unary (langCensus A n))) := by simp [u, N, hkstar]
              have hagree : ∀ q ∈ M.queries (decisionLang R_c) u,
                  decisionLang R_c q = (bgSimOracleProg c).accepts (pairWord ctx q) := by
                intro q hq
                rw [hu_star] at hq
                exact bgEE_oracle_agree_at_star hc hbal hEq hQM h2m_le_Mpad q hq
              have hcand_eq : M.eval (decisionLang R_c) u = cand :=
                (M.eval_and_queries_eq_of_agree (decisionLang R_c)
                  (fun q => (bgSimOracleProg c).accepts (pairWord ctx q)) u hagree).1
              exact hupd ⟨hcand_eq ▸ hreal_ok, hbk_lt⟩
            · omega
    obtain ⟨bk, bW, hacc_eq, _, hbW_ok, hbk_star⟩ := hinv M_pad (le_refl M_pad)
    have hbk_eq : bk = langCensus A n := hbk_star hcodeStar_lt
    have hfin_eval : (WordProg.comp (.anyList (.eqW .fst (.comp .fst .snd)))
        (.pair .fst (.comp .snd (.iterUp .snd (polyUnaryProg (bgEEAccBound pbW))
          (.pair (.const []) (.const [false])) stepP)))).accepts w =
        (decodeWordList bW).any (fun it => decide (x = fstWord it)) := by
      simp only [WordProg.accepts, WordProg.eval, polyUnaryProg_eval, unary_length,
        fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
      have hiter_eq : iterUpEval stepP.eval w ((bgEEAccBound pbW).eval w.length)
          (sndWord w).length (pairWord [] [false]) = pairWord (unary bk) bW := hacc_eq
      rw [hiter_eq, sndWord_pairWord]
    rw [hfin_eval]
    simp only [R_c, bgCensusRel, Bool.and_eq_true, decide_eq_true_eq, fstWord_pairWord,
      sndWord_pairWord, unary_length] at hbW_ok
    obtain ⟨⟨⟨⟨_, _⟩, hlenW⟩, hallW⟩, hsortW⟩ := hbW_ok
    set xs := (decodeWordList bW).map fstWord
    have hnodup : xs.Nodup := nodup_of_isStrictlyLexSorted hsortW
    have hxs_mem : ∀ z ∈ xs, z.length = n ∧ A z = true := by
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨it, hit, rfl⟩ := hz
      have h1 := List.all_eq_true.mp hallW it hit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hdec : decisionLang R_A (padWord N (fstWord it)) = true :=
        (decisionLang_eq_true_iff R_A _).mpr ⟨sndWord it, h1.2⟩
      have hpad := (hEq (padWord N (fstWord it))).trans hdec
      rw [padLang_padWord (by rw [h1.1])] at hpad
      exact ⟨h1.1, hpad⟩
    have hxs_card : xs.length = langCensus A n := by
      simp [xs, hlenW, hbk_eq]
    have hiff := mem_iff_of_card_eq_langCensus hnodup hxs_mem hxs_card x rfl
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨it, hit, hdec⟩
      rw [decide_eq_true_eq] at hdec
      exact hiff.mpr (hdec ▸ List.mem_map_of_mem hit)
    · intro hAx
      have hx_in := hiff.mp hAx
      rw [List.mem_map] at hx_in
      obtain ⟨it, hit, heq⟩ := hx_in
      exact ⟨it, hit, by simp [heq]⟩
  · have hfalse : (decide (w = pairWord x (unary M_pad)) &&
        decide (doubleExpBudget c' n ≤ M_pad)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hwf h
    have hpad_false : padLang (doubleExpBudget c') A w = false := by
      unfold padLang
      dsimp only
      have hfalse' : (decide (w = pairWord (fstWord w) (unary (sndWord w).length)) &&
          decide (doubleExpBudget c' (fstWord w).length ≤ (sndWord w).length)) = false := hfalse
      rw [hfalse']; rfl
    rw [hfalse, hpad_false]; rfl

/-- **Flagship Theorem 1 (Bellare–Goldwasser 1994 Main Structural Theorem —
`bg94_ne_neq_eee_implies_search_not_reducible_to_decision`):**
Under `EE ≠ NEE`, there exists an explicit `NP` relation `R` (the Bellare–Goldwasser census
relation) whose search problem does NOT reduce in deterministic polynomial time to its own
decision language `L_R` (`¬ FPReducesToDecision R`). -/
theorem bg94_ne_neq_eee_implies_search_not_reducible_to_decision
    (hSep : ∃ A : Lang, InNEE A ∧ ¬ InEE A) :
    ∃ R : SearchRel, NPRelation R ∧ ¬ FPReducesToDecision R := by
  obtain ⟨A, ⟨c0, hNP0⟩, hNotEE⟩ := hSep
  have hNP1 : InNP (padLang (doubleExpBudget (max c0 1)) A) :=
    inNP_padLang_doubleExp_mono (le_max_left c0 1) hNP0
  obtain ⟨R_A, ⟨pbA, V_A, hbal, hV⟩, hEq⟩ := hNP1
  refine ⟨bgCensusRel R_A (bgCensusWitnessBound pbA),
    bgCensusRel_isNPRelation ⟨pbA, V_A, hbal, hV⟩ _, ?_⟩
  intro hRed
  exact hNotEE (bg94_search_reduces_to_decision_implies_inEE (le_max_right c0 1) hbal hV hEq hRed)

/-- Alias for Flagship Theorem 1 (`bg94_bg_main_theorem`): `EE ≠ NEE → ∃ R ∈ NP, Search(R) ≰_T^p L_R`. -/
theorem bg94_bg_main_theorem
    (hSep : ∃ A : Lang, InNEE A ∧ ¬ InEE A) :
    ∃ R : SearchRel, NPRelation R ∧ ¬ FPReducesToDecision R :=
  bg94_ne_neq_eee_implies_search_not_reducible_to_decision hSep

/-! ## Section 3: Flagship Theorem 2 — Unconditional Relativized Oracle Separation -/

/-- Relativized `NP^O` search relation: polynomially balanced and verified by an `OracleWordProg`
with oracle `O`. -/
def RelNPRelation (O : Lang) (R : SearchRel) : Prop :=
  ∃ (pb : PolyBound) (V : OracleWordProg),
    (∀ x y : Word, R x y = true → y.length ≤ pb.eval x.length) ∧
    (∀ x y : Word, V.accepts O (pairWord x y) = R x y)

/-- Relativized `P^O`: language decided by an `OracleWordProg` with oracle `O`. -/
def InPO (O : Lang) (L : Lang) : Prop :=
  ∃ M : OracleWordProg, ∀ x : Word, M.accepts O x = L x

/-- Every `P` language lies in `P^O` for any oracle `O`. -/
theorem inP_subset_inPO {O L : Lang} (hL : InP L) : InPO O L := by
  obtain ⟨D, hD⟩ := hL
  exact ⟨.pure D, hD⟩

/-- Disjoint union `O₁ ⊕ O₂` of two Boolean oracles (`false :: q ↦ O₁ q`, `true :: q ↦ O₂ q`). -/
def pairOracle (O₁ O₂ : Lang) : Lang
  | false :: q => O₁ q
  | true :: q => O₂ q
  | [] => false

/-- Inlines a `WordProg` decider `D` for the second component of `pairOracle O D.accepts`,
reducing any `OracleWordProg` querying `O ⊕ L` (with `L ∈ P`) to one querying only `O`. -/
def OracleWordProg.inlineSecond (D : WordProg) : OracleWordProg → OracleWordProg
  | .pure p => .pure p
  | .comp p q => .comp (p.inlineSecond D) (q.inlineSecond D)
  | .pair p q => .pair (p.inlineSecond D) (q.inlineSecond D)
  | .ite c t e => .ite (c.inlineSecond D) (t.inlineSecond D) (e.inlineSecond D)
  | .query q =>
    let q' := q.inlineSecond D
    let tailP : WordProg := .dropW (.const [true]) .id
    let dispatch : OracleWordProg :=
      .ite (.pure (.eqW .id (.const []))) (.pure (.const [false]))
        (.ite (.pure (.getBit (.const []) .id))
          (.pure (.ite (.comp D tailP) (.const [true]) (.const [false])))
          (.query (.pure tailP)))
    .comp dispatch q'
  | .iterUp b c i s => .iterUp b c (i.inlineSecond D) (s.inlineSecond D)

private theorem inlineSecond_iter_eq (D : WordProg) (O L : Lang) (hD : ∀ x, D.accepts x = L x)
    (s : OracleWordProg) (ihs : ∀ w, (s.inlineSecond D).eval O w = s.eval (pairOracle O L) w)
    (orig : Word) (clampLen : Nat) :
    ∀ (k : Nat) (init : Word),
      oracleIterEval O (s.inlineSecond D).eval orig clampLen k init =
        oracleIterEval (pairOracle O L) s.eval orig clampLen k init
  | 0, _ => rfl
  | k + 1, init => by
    simp only [oracleIterEval, inlineSecond_iter_eq D O L hD s ihs orig clampLen k init, ihs]

/-- Exact semantics of `OracleWordProg.inlineSecond`. -/
theorem OracleWordProg.inlineSecond_eval (D : WordProg) (O L : Lang) (hD : ∀ x, D.accepts x = L x)
    (p : OracleWordProg) :
    ∀ w : Word, (p.inlineSecond D).eval O w = p.eval (pairOracle O L) w := by
  induction p with
  | pure f => intro w; rfl
  | comp p q ihp ihq =>
    intro w; simp [OracleWordProg.inlineSecond, OracleWordProg.eval, ihp, ihq]
  | pair p q ihp ihq =>
    intro w; simp [OracleWordProg.inlineSecond, OracleWordProg.eval, ihp, ihq]
  | ite c t e ihc iht ihe =>
    intro w; simp [OracleWordProg.inlineSecond, OracleWordProg.eval, ihc, iht, ihe]
  | query q ihq =>
    intro w
    simp only [OracleWordProg.inlineSecond, OracleWordProg.eval, ihq]
    cases hq : q.eval (pairOracle O L) w with
    | nil => simp [WordProg.eval, pairOracle]
    | cons b bs =>
      cases b with
      | false =>
        simp [WordProg.eval, pairOracle]
      | true =>
        simp only [WordProg.eval, List.cons_ne_nil, decide_false, wordToBool_singleton,
          Bool.false_eq_true, ↓reduceIte, List.length_nil, List.getD_cons_zero,
          List.length_singleton, List.drop_succ_cons, List.drop_zero, pairOracle]
        have h := hD bs
        unfold WordProg.accepts at h
        rw [h]
        cases L bs <;> rfl
  | iterUp b c i s ihi ihs =>
    intro w
    simp only [OracleWordProg.inlineSecond, OracleWordProg.eval, ihi]
    exact inlineSecond_iter_eq D O L hD s ihs w (c.eval w).length (b.eval w).length
      (i.eval (pairOracle O L) w)

/-- Bijective encoding of a binary word as a natural number. -/
def encodeWord (w : Word) : Nat :=
  Nat.pair w.length (natOfBits w)

/-- Left inverse to `encodeWord`. -/
def decodeWord (n : Nat) : Word :=
  fixedBits n.unpair.1 n.unpair.2

/-- `decodeWord` inverts `encodeWord`. -/
@[simp] theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  simp [decodeWord, encodeWord, fixedBits_natOfBits]

/-- Syntax depth of a `WordProg` for fuel-indexed structural decoding. -/
def wordProgDepth : WordProg → Nat
  | .id => 1
  | .const _ => 1
  | .comp p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .pair p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .fst => 1
  | .snd => 1
  | .ite c t e => max (wordProgDepth c) (max (wordProgDepth t) (wordProgDepth e)) + 1
  | .app p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .eqW p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .lenLt p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .unaryLen p => wordProgDepth p + 1
  | .mulLen p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .takeW p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .dropW p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .getBit p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .testBitU p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .lenList p => wordProgDepth p + 1
  | .nthList p q => max (wordProgDepth p) (wordProgDepth q) + 1
  | .allList p => wordProgDepth p + 1
  | .anyList p => wordProgDepth p + 1
  | .iterUp b c i s =>
    max (max (wordProgDepth b) (wordProgDepth c)) (max (wordProgDepth i) (wordProgDepth s)) + 1

/-- Explicit raw `Nat` payload encoding of `WordProg`. -/
def encodeWordProgRaw : WordProg → Nat
  | .id => Nat.pair 0 0
  | .const w => Nat.pair 1 (encodeWord w)
  | .comp p q => Nat.pair 2 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .pair p q => Nat.pair 3 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .fst => Nat.pair 4 0
  | .snd => Nat.pair 5 0
  | .ite c t e =>
    Nat.pair 6 (Nat.pair (encodeWordProgRaw c) (Nat.pair (encodeWordProgRaw t) (encodeWordProgRaw e)))
  | .app p q => Nat.pair 7 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .eqW p q => Nat.pair 8 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .lenLt p q => Nat.pair 9 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .unaryLen p => Nat.pair 10 (encodeWordProgRaw p)
  | .mulLen p q => Nat.pair 11 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .takeW p q => Nat.pair 12 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .dropW p q => Nat.pair 13 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .getBit p q => Nat.pair 14 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .testBitU p q => Nat.pair 15 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .lenList p => Nat.pair 16 (encodeWordProgRaw p)
  | .nthList p q => Nat.pair 17 (Nat.pair (encodeWordProgRaw p) (encodeWordProgRaw q))
  | .allList p => Nat.pair 18 (encodeWordProgRaw p)
  | .anyList p => Nat.pair 19 (encodeWordProgRaw p)
  | .iterUp b c i s =>
    Nat.pair 20 (Nat.pair (Nat.pair (encodeWordProgRaw b) (encodeWordProgRaw c))
      (Nat.pair (encodeWordProgRaw i) (encodeWordProgRaw s)))

/-- Structurally recursive fuel-bounded decoder for `WordProg`. -/
def decodeWordProgFuel : Nat → Nat → WordProg
  | 0, _ => .id
  | fuel + 1, n =>
    let tag := n.unpair.1
    let pay := n.unpair.2
    match tag with
    | 0 => .id
    | 1 => .const (decodeWord pay)
    | 2 => .comp (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 3 => .pair (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 4 => .fst
    | 5 => .snd
    | 6 => .ite (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2.unpair.1)
             (decodeWordProgFuel fuel pay.unpair.2.unpair.2)
    | 7 => .app (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 8 => .eqW (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 9 => .lenLt (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 10 => .unaryLen (decodeWordProgFuel fuel pay)
    | 11 => .mulLen (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 12 => .takeW (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 13 => .dropW (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 14 => .getBit (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 15 => .testBitU (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 16 => .lenList (decodeWordProgFuel fuel pay)
    | 17 => .nthList (decodeWordProgFuel fuel pay.unpair.1) (decodeWordProgFuel fuel pay.unpair.2)
    | 18 => .allList (decodeWordProgFuel fuel pay)
    | 19 => .anyList (decodeWordProgFuel fuel pay)
    | 20 => .iterUp (decodeWordProgFuel fuel pay.unpair.1.unpair.1)
              (decodeWordProgFuel fuel pay.unpair.1.unpair.2)
              (decodeWordProgFuel fuel pay.unpair.2.unpair.1)
              (decodeWordProgFuel fuel pay.unpair.2.unpair.2)
    | _ => .id

/-- `decodeWordProgFuel` inverts `encodeWordProgRaw` whenever `fuel ≥ wordProgDepth p`. -/
theorem decodeWordProgFuel_encode (p : WordProg) :
    ∀ fuel : Nat, wordProgDepth p ≤ fuel → decodeWordProgFuel fuel (encodeWordProgRaw p) = p := by
  induction p with
  | id => intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f => rfl
  | const w =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp [encodeWordProgRaw, decodeWordProgFuel]
  | comp p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | pair p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | fst => intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp [encodeWordProgRaw, decodeWordProgFuel]
  | snd => intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp [encodeWordProgRaw, decodeWordProgFuel]
  | ite c t e ihc iht ihe =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihc f (by omega), iht f (by omega),
        ihe f (by omega)]
  | app p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | eqW p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | lenLt p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | unaryLen p ihp =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega)]
  | mulLen p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | takeW p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | dropW p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | getBit p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | testBitU p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | lenList p ihp =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega)]
  | nthList p q ihp ihq =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega), ihq f (by omega)]
  | allList p ihp =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega)]
  | anyList p ihp =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihp f (by omega)]
  | iterUp b c i s ihb ihc ihi ihs =>
    intro f hf; cases f with | zero => simp [wordProgDepth] at hf | succ f =>
      simp only [wordProgDepth] at hf
      simp [encodeWordProgRaw, decodeWordProgFuel, ihb f (by omega), ihc f (by omega),
        ihi f (by omega), ihs f (by omega)]

/-- Explicit `Nat` encoding of `WordProg` pairing depth and payload. -/
def encodeWordProg (p : WordProg) : Nat :=
  Nat.pair (wordProgDepth p) (encodeWordProgRaw p)

/-- Explicit surjective `Nat` decoding for `WordProg`. -/
def decodeWordProg (n : Nat) : WordProg :=
  decodeWordProgFuel n.unpair.1 n.unpair.2

/-- `decodeWordProg` is a left inverse to `encodeWordProg`. -/
@[simp] theorem decodeWordProg_encodeWordProg (p : WordProg) :
    decodeWordProg (encodeWordProg p) = p := by
  simp [decodeWordProg, encodeWordProg, decodeWordProgFuel_encode p (wordProgDepth p) (le_refl _)]

/-- Syntax depth of an `OracleWordProg`. -/
def oracleProgDepth : OracleWordProg → Nat
  | .pure _ => 1
  | .comp p q => max (oracleProgDepth p) (oracleProgDepth q) + 1
  | .pair p q => max (oracleProgDepth p) (oracleProgDepth q) + 1
  | .ite c t e => max (oracleProgDepth c) (max (oracleProgDepth t) (oracleProgDepth e)) + 1
  | .query q => oracleProgDepth q + 1
  | .iterUp _ _ i s => max (oracleProgDepth i) (oracleProgDepth s) + 1

/-- Explicit raw `Nat` payload encoding of `OracleWordProg`. -/
def encodeOracleProgRaw : OracleWordProg → Nat
  | .pure p => Nat.pair 0 (encodeWordProg p)
  | .comp p q => Nat.pair 1 (Nat.pair (encodeOracleProgRaw p) (encodeOracleProgRaw q))
  | .pair p q => Nat.pair 2 (Nat.pair (encodeOracleProgRaw p) (encodeOracleProgRaw q))
  | .ite c t e =>
    Nat.pair 3 (Nat.pair (encodeOracleProgRaw c)
      (Nat.pair (encodeOracleProgRaw t) (encodeOracleProgRaw e)))
  | .query q => Nat.pair 4 (encodeOracleProgRaw q)
  | .iterUp b c i s =>
    Nat.pair 5 (Nat.pair (Nat.pair (encodeWordProg b) (encodeWordProg c))
      (Nat.pair (encodeOracleProgRaw i) (encodeOracleProgRaw s)))

/-- Structurally recursive fuel-bounded decoder for `OracleWordProg`. -/
def decodeOracleProgFuel : Nat → Nat → OracleWordProg
  | 0, _ => .pure .id
  | fuel + 1, n =>
    let tag := n.unpair.1
    let pay := n.unpair.2
    match tag with
    | 0 => .pure (decodeWordProg pay)
    | 1 => .comp (decodeOracleProgFuel fuel pay.unpair.1) (decodeOracleProgFuel fuel pay.unpair.2)
    | 2 => .pair (decodeOracleProgFuel fuel pay.unpair.1) (decodeOracleProgFuel fuel pay.unpair.2)
    | 3 => .ite (decodeOracleProgFuel fuel pay.unpair.1)
             (decodeOracleProgFuel fuel pay.unpair.2.unpair.1)
             (decodeOracleProgFuel fuel pay.unpair.2.unpair.2)
    | 4 => .query (decodeOracleProgFuel fuel pay)
    | 5 => .iterUp (decodeWordProg pay.unpair.1.unpair.1) (decodeWordProg pay.unpair.1.unpair.2)
             (decodeOracleProgFuel fuel pay.unpair.2.unpair.1)
             (decodeOracleProgFuel fuel pay.unpair.2.unpair.2)
    | _ => .pure .id

/-- `decodeOracleProgFuel` inverts `encodeOracleProgRaw` whenever `fuel ≥ oracleProgDepth p`. -/
theorem decodeOracleProgFuel_encode (p : OracleWordProg) :
    ∀ fuel : Nat, oracleProgDepth p ≤ fuel →
      decodeOracleProgFuel fuel (encodeOracleProgRaw p) = p := by
  induction p with
  | pure f =>
    intro fuel hf; cases fuel with | zero => simp [oracleProgDepth] at hf | succ fuel =>
      simp [encodeOracleProgRaw, decodeOracleProgFuel]
  | comp p q ihp ihq =>
    intro fuel hf; cases fuel with | zero => simp [oracleProgDepth] at hf | succ fuel =>
      simp only [oracleProgDepth] at hf
      simp [encodeOracleProgRaw, decodeOracleProgFuel, ihp fuel (by omega), ihq fuel (by omega)]
  | pair p q ihp ihq =>
    intro fuel hf; cases fuel with | zero => simp [oracleProgDepth] at hf | succ fuel =>
      simp only [oracleProgDepth] at hf
      simp [encodeOracleProgRaw, decodeOracleProgFuel, ihp fuel (by omega), ihq fuel (by omega)]
  | ite c t e ihc iht ihe =>
    intro fuel hf; cases fuel with | zero => simp [oracleProgDepth] at hf | succ fuel =>
      simp only [oracleProgDepth] at hf
      simp [encodeOracleProgRaw, decodeOracleProgFuel, ihc fuel (by omega), iht fuel (by omega),
        ihe fuel (by omega)]
  | query q ihq =>
    intro fuel hf; cases fuel with | zero => simp [oracleProgDepth] at hf | succ fuel =>
      simp only [oracleProgDepth] at hf
      simp [encodeOracleProgRaw, decodeOracleProgFuel, ihq fuel (by omega)]
  | iterUp b c i s ihi ihs =>
    intro fuel hf; cases fuel with | zero => simp [oracleProgDepth] at hf | succ fuel =>
      simp only [oracleProgDepth] at hf
      simp [encodeOracleProgRaw, decodeOracleProgFuel, ihi fuel (by omega), ihs fuel (by omega)]

/-- Explicit `Nat` encoding of `OracleWordProg`. -/
def encodeOracleProg (p : OracleWordProg) : Nat :=
  Nat.pair (oracleProgDepth p) (encodeOracleProgRaw p)

/-- Explicit surjective `Nat` enumeration of all `OracleWordProg` machines. -/
def decodeOracleProg (n : Nat) : OracleWordProg :=
  decodeOracleProgFuel n.unpair.1 n.unpair.2

/-- `decodeOracleProg` is a left inverse to `encodeOracleProg`. -/
@[simp] theorem decodeOracleProg_encodeOracleProg (p : OracleWordProg) :
    decodeOracleProg (encodeOracleProg p) = p := by
  simp [decodeOracleProg, encodeOracleProg,
    decodeOracleProgFuel_encode p (oracleProgDepth p) (le_refl _)]

/-- `decodeOracleProg` surjects onto all `OracleWordProg` machines. -/
theorem decodeOracleProg_surjective : Function.Surjective decodeOracleProg :=
  fun p => ⟨encodeOracleProg p, decodeOracleProg_encodeOracleProg p⟩

private theorem sq_lt_two_pow (k : Nat) (hk : 5 ≤ k) : k * k < 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h5 : k = 4
    · subst h5; decide
    · have hk5 : 5 ≤ k := by omega
      have hih := ih hk5
      rw [pow_succ']
      nlinarith

/-- For every polynomial bound `pb` and lower bound `M`, there exists `L > M` such that
`pb.eval L + 1 < 2 ^ L`. -/
theorem exists_gt_poly_lt_two_pow (pb : PolyBound) (M : Nat) :
    ∃ L : Nat, M < L ∧ pb.eval L + 1 < 2 ^ L := by
  let t : Nat := M + pb.coeff + pb.deg + 5
  let L : Nat := 2 ^ (t + 3)
  refine ⟨L, ?_, ?_⟩
  · have hlt : t + 3 < 2 ^ (t + 3) := Nat.lt_two_pow_self
    dsimp only [L, t] at *; omega
  · have hc_le : pb.coeff ≤ 2 ^ pb.coeff := le_of_lt Nat.lt_two_pow_self
    have hL1 : L + 1 ≤ 2 ^ (t + 4) := by
      have hpos : 1 ≤ L := Nat.one_le_two_pow
      have hpow : 2 ^ (t + 4) = 2 * 2 ^ (t + 3) := by
        rw [show t + 4 = (t + 3) + 1 by omega, pow_succ']
      dsimp only [L] at *
      omega
    have hmul : pb.eval L ≤ 2 ^ (pb.coeff + pb.deg * (t + 4)) := by
      calc pb.eval L = pb.coeff * (L + 1) ^ pb.deg := rfl
        _ ≤ 2 ^ pb.coeff * (2 ^ (t + 4)) ^ pb.deg :=
          Nat.mul_le_mul hc_le (Nat.pow_le_pow_left hL1 pb.deg)
        _ = 2 ^ pb.coeff * 2 ^ (pb.deg * (t + 4)) := by rw [← pow_mul, Nat.mul_comm (t + 4)]
        _ = 2 ^ (pb.coeff + pb.deg * (t + 4)) := (pow_add 2 _ _).symm
    have hsum : pb.coeff + pb.deg * (t + 4) + 1 < L := by
      have hsq : (t + 3) * (t + 3) < 2 ^ (t + 3) := sq_lt_two_pow (t + 3) (by omega)
      have hle_sq : pb.coeff + pb.deg * (t + 4) + 1 ≤ (t + 3) * (t + 3) := by
        have hc : pb.coeff ≤ t := by omega
        have hd : pb.deg ≤ t := by omega
        nlinarith
      exact lt_of_le_of_lt hle_sq hsq
    have hpow_strict : 2 ^ (pb.coeff + pb.deg * (t + 4)) + 1 < 2 ^ (pb.coeff + pb.deg * (t + 4) + 1) := by
      rw [pow_succ']
      have h1 : 1 ≤ 2 ^ (pb.coeff + pb.deg * (t + 4)) := Nat.one_le_two_pow
      have h2 : 2 ≤ 2 ^ (pb.coeff + pb.deg * (t + 4)) := by
        have hpos : 1 ≤ pb.coeff + pb.deg * (t + 4) := by
          have := pb.coeff_pos; omega
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hpos
      omega
    have hpow_le : 2 ^ (pb.coeff + pb.deg * (t + 4) + 1) ≤ 2 ^ L :=
      Nat.pow_le_pow_right (by decide) (le_of_lt hsum)
    omega

/-- Pigeonhole witness avoidance: whenever `avoid.length < 2 ^ n`, there exists a binary word of
exact length `n` outside `avoid`. -/
theorem exists_word_not_mem (n : Nat) (avoid : List Word) (h : avoid.length < 2 ^ n) :
    ∃ w : Word, w.length = n ∧ w ∉ avoid := by
  by_contra hall
  push Not at hall
  have hsub : (wordsOfLen n).toFinset ⊆ avoid.toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    exact hall w ((mem_wordsOfLen_iff n w).mp hw)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (wordsOfLen_nodup n), wordsOfLen_length] at hcard
  have hav : avoid.toFinset.card ≤ avoid.length := List.toFinset_card_le avoid
  omega

/-- Chosen polynomial query-count and query-length bound for the `k`-th `OracleWordProg`. -/
noncomputable def stageBound (k : Nat) : PolyBound :=
  Classical.choose (decodeOracleProg k).exists_full_poly_bound

/-- Specification of `stageBound k`. -/
theorem stageBound_spec (k : Nat) (O : Lang) (w : Word) :
    ((decodeOracleProg k).eval O w).length ≤ (stageBound k).eval w.length ∧
    ((decodeOracleProg k).queries O w).length ≤ (stageBound k).eval w.length ∧
    (∀ q ∈ (decodeOracleProg k).queries O w, q.length ≤ (stageBound k).eval w.length) :=
  Classical.choose_spec (decodeOracleProg k).exists_full_poly_bound O w

/-- Strictly increasing diagonalization stage lengths `stageLen k` separating each machine
`decodeOracleProg k` from all future stages. -/
noncomputable def stageLen : Nat → Nat
  | 0 => Classical.choose (exists_gt_poly_lt_two_pow (stageBound 0) 0)
  | k + 1 =>
    let prevMax := max (stageLen k) ((stageBound k).eval (stageLen k))
    Classical.choose (exists_gt_poly_lt_two_pow (stageBound (k + 1)) prevMax)

/-- Every stage length satisfies `stageLen k ≥ 1` and `(stageBound k).eval (stageLen k) + 1 < 2 ^ stageLen k`. -/
theorem stageLen_spec (k : Nat) :
    1 ≤ stageLen k ∧ (stageBound k).eval (stageLen k) + 1 < 2 ^ stageLen k := by
  cases k with
  | zero =>
    have h := Classical.choose_spec (exists_gt_poly_lt_two_pow (stageBound 0) 0)
    change 1 ≤ Classical.choose _ ∧ _
    exact ⟨by omega, h.2⟩
  | succ k =>
    have h := Classical.choose_spec
      (exists_gt_poly_lt_two_pow (stageBound (k + 1))
        (max (stageLen k) ((stageBound k).eval (stageLen k))))
    change 1 ≤ Classical.choose _ ∧ _
    exact ⟨by omega, h.2⟩

/-- `stageLen (k + 1)` strictly exceeds both `stageLen k` and `(stageBound k).eval (stageLen k)`. -/
theorem stageLen_succ_gt (k : Nat) :
    stageLen k < stageLen (k + 1) ∧ (stageBound k).eval (stageLen k) < stageLen (k + 1) := by
  have h := Classical.choose_spec
    (exists_gt_poly_lt_two_pow (stageBound (k + 1))
      (max (stageLen k) ((stageBound k).eval (stageLen k))))
  have hgt : max (stageLen k) ((stageBound k).eval (stageLen k)) < stageLen (k + 1) := h.1
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hgt, lt_of_le_of_lt (le_max_right _ _) hgt⟩

/-- `stageLen` is strictly monotone. -/
theorem stageLen_strictMono : StrictMono stageLen :=
  strictMono_nat_of_lt_succ fun k => (stageLen_succ_gt k).1

/-- Stage-`k` provisional oracle built from previously planted `(stageLen j, witness_j)` pairs
(`j < k`), answering `false` on length `curLen` and `q = 0^|q|` on all other non-table lengths. -/
def oracleFromPrev (prev : List (Nat × Word)) (curLen : Nat) : Lang :=
  fun q =>
    if q.length = 0 ∨ q.length = curLen then false
    else if prev.any (fun p => decide (p.1 = q.length)) then
      decide ((q.length, q) ∈ prev)
    else
      decide (q = List.replicate q.length false)

/-- Finite table of the first `k` diagonalized `(stageLen j, plantedWitness_j)` entries. -/
noncomputable def stageTable : Nat → List (Nat × Word)
  | 0 => []
  | k + 1 =>
    let prev := stageTable k
    let n := stageLen k
    let O := oracleFromPrev prev n
    let avoid := (decodeOracleProg k).queries O (unary n) ++ [(decodeOracleProg k).eval O (unary n)]
    let w :=
      if h : avoid.length < 2 ^ n then
        Classical.choose (exists_word_not_mem n avoid h)
      else List.replicate n false
    (n, w) :: prev

/-- Planted witness at diagonalization stage `k`. -/
noncomputable def stageWitness (k : Nat) : Word :=
  let prev := stageTable k
  let n := stageLen k
  let O := oracleFromPrev prev n
  let avoid := (decodeOracleProg k).queries O (unary n) ++ [(decodeOracleProg k).eval O (unary n)]
  if h : avoid.length < 2 ^ n then
    Classical.choose (exists_word_not_mem n avoid h)
  else List.replicate n false

/-- Exact properties of `stageWitness k`: length `stageLen k`, unqueried by `decodeOracleProg k`
under `oracleFromPrev (stageTable k) (stageLen k)`, and distinct from its output. -/
theorem stageWitness_spec (k : Nat) :
    let n := stageLen k
    let O := oracleFromPrev (stageTable k) n
    (stageWitness k).length = n ∧
    stageWitness k ∉ (decodeOracleProg k).queries O (unary n) ∧
    stageWitness k ≠ (decodeOracleProg k).eval O (unary n) := by
  dsimp only
  set n := stageLen k
  set O := oracleFromPrev (stageTable k) n
  set avoid := (decodeOracleProg k).queries O (unary n) ++ [(decodeOracleProg k).eval O (unary n)]
  have hav_lt : avoid.length < 2 ^ n := by
    have hq := (stageBound_spec k O (unary n)).2.1
    have h2 := (stageLen_spec k).2
    simp only [avoid, List.length_append, List.length_singleton, unary_length] at hq ⊢
    dsimp only [n] at hq ⊢
    omega
  have hspec := Classical.choose_spec (exists_word_not_mem n avoid hav_lt)
  have heq : stageWitness k = Classical.choose (exists_word_not_mem n avoid hav_lt) := by
    unfold stageWitness
    exact dite_eq_left_of_eq_true (eq_true hav_lt)
  rw [heq]
  refine ⟨hspec.1, ?_, ?_⟩
  · intro hmem; exact hspec.2 (List.mem_append_left _ hmem)
  · intro hEq; exact hspec.2 (List.mem_append_right _ (by simp [hEq]))

/-- Exact membership characterization of `stageTable k`. -/
theorem mem_stageTable_iff (k : Nat) (p : Nat × Word) :
    p ∈ stageTable k ↔ ∃ j < k, p = (stageLen j, stageWitness j) := by
  induction k with
  | zero => simp [stageTable]
  | succ k ih =>
    simp only [stageTable, List.mem_cons, ih]
    change (p = (stageLen k, stageWitness k) ∨ ∃ j < k, p = (stageLen j, stageWitness j)) ↔ _
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · right; exact ⟨j, hlt, rfl⟩
      · left; rfl

/-- The diagonalized Bellare–Goldwasser oracle `bg94Oracle : Lang`, planting a unique word of
length `n` on every length `n ≥ 1` (`stageWitness k` on stage lengths `n = stageLen k`, and
`0^n` on all non-stage lengths). -/
noncomputable def bg94Oracle : Lang :=
  fun w =>
    if w.length = 0 then false
    else
      @dite _ (∃ k : Nat, stageLen k = w.length) (Classical.propDecidable _)
        (fun h => decide (w = stageWitness (Classical.choose h)))
        (fun _ => decide (w = List.replicate w.length false))

/-- On every length `n ≥ 1`, `bg94Oracle` accepts a unique witness of length `n`. -/
theorem bg94Oracle_unique_witness (n : Nat) (hn : 1 ≤ n) :
    ∃ w : Word, w.length = n ∧ bg94Oracle w = true ∧
      ∀ w' : Word, w'.length = n → bg94Oracle w' = true → w' = w := by
  by_cases hex : ∃ k : Nat, stageLen k = n
  · let k := Classical.choose hex
    have hk : stageLen k = n := Classical.choose_spec hex
    refine ⟨stageWitness k, hk ▸ (stageWitness_spec k).1, ?_, ?_⟩
    · unfold bg94Oracle
      have hlen : (stageWitness k).length = n := hk ▸ (stageWitness_spec k).1
      have hne0 : (stageWitness k).length ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      have hex' : ∃ j : Nat, stageLen j = (stageWitness k).length := ⟨k, hk.trans hlen.symm⟩
      rw [dite_eq_left_of_eq_true (eq_true hex')]
      have hch : Classical.choose hex' = k :=
        stageLen_strictMono.injective ((Classical.choose_spec hex').trans (hlen.trans hk.symm))
      simp [hch]
    · intro w' hw' hO
      unfold bg94Oracle at hO
      have hne0 : w'.length ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hO
      have hex' : ∃ j : Nat, stageLen j = w'.length := ⟨k, hk.trans hw'.symm⟩
      rw [dite_eq_left_of_eq_true (eq_true hex')] at hO
      have hch : Classical.choose hex' = k :=
        stageLen_strictMono.injective ((Classical.choose_spec hex').trans (hw'.trans hk.symm))
      simpa [hch] using hO
  · refine ⟨List.replicate n false, List.length_replicate, ?_, ?_⟩
    · unfold bg94Oracle
      have hne0 : (List.replicate n false).length ≠ 0 := by simp; omega
      simp only [hne0, ↓reduceIte]
      have hno : ¬ ∃ k : Nat, stageLen k = (List.replicate n false).length := by simpa using hex
      rw [dite_eq_right_of_eq_false (eq_false hno)]
      simp
    · intro w' hw' hO
      unfold bg94Oracle at hO
      have hne0 : w'.length ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hO
      have hno : ¬ ∃ k : Nat, stageLen k = w'.length := by simpa [hw'] using hex
      rw [dite_eq_right_of_eq_false (eq_false hno)] at hO
      simpa [hw'] using hO

/-- Unary relativized search relation `oracleUnarySearchRel O`: on input `1^n` (`n ≥ 1`), accepts
any witness `y` of length `n` accepted by `O`. -/
def oracleUnarySearchRel (O : Lang) : SearchRel :=
  fun x y => decide (1 ≤ x.length ∧ x = unary x.length ∧ y.length = x.length) && O y

/-- 1-query `OracleWordProg` verifying `oracleUnarySearchRel O` on `pairWord x y`. -/
def oracleUnaryVerifierProg : OracleWordProg :=
  let xP : WordProg := .fst
  let yP : WordProg := .snd
  let nonEmpty : WordProg := .lenLt (.const []) xP
  let isUnary : WordProg := .eqW xP (.unaryLen xP)
  let sameLen : WordProg := .eqW (.unaryLen yP) (.unaryLen xP)
  let checkPure : WordProg := (nonEmpty.andB isUnary).andB sameLen
  .ite (.pure checkPure) (.query (.pure yP)) (.pure (.const [false]))

/-- For EVERY oracle `O`, `oracleUnarySearchRel O` is an `NP^O` relation. -/
theorem oracleUnarySearchRel_isRelNP (O : Lang) :
    RelNPRelation O (oracleUnarySearchRel O) := by
  refine ⟨PolyBound.lin, oracleUnaryVerifierProg, ?_, ?_⟩
  · intro x y hy
    simp only [oracleUnarySearchRel, Bool.and_eq_true, decide_eq_true_eq] at hy
    simp only [PolyBound.eval_lin]; omega
  · intro x y
    unfold oracleUnaryVerifierProg OracleWordProg.accepts oracleUnarySearchRel
    have hpure : (((WordProg.lenLt (.const []) .fst).andB (.eqW .fst (.unaryLen .fst))).andB
        (.eqW (.unaryLen .snd) (.unaryLen .fst))).accepts (pairWord x y) =
        decide (1 ≤ x.length ∧ x = unary x.length ∧ y.length = x.length) := by
      simp only [WordProg.accepts_andB]
      have h1 : (WordProg.lenLt (.const []) .fst).accepts (pairWord x y) = decide (1 ≤ x.length) := by
        simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, List.length_nil,
          wordToBool_singleton]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      have h2 : (WordProg.eqW .fst (.unaryLen .fst)).accepts (pairWord x y) =
          decide (x = unary x.length) := by
        simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, wordToBool_singleton]
      have h3 : (WordProg.eqW (.unaryLen .snd) (.unaryLen .fst)).accepts (pairWord x y) =
          decide (y.length = x.length) := by
        simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          wordToBool_singleton]
        exact decide_eq_decide.mpr ⟨unary_inj, fun h => congrArg unary h⟩
      rw [h1, h2, h3]
      by_cases a : 1 ≤ x.length <;> by_cases b : x = unary x.length <;>
        by_cases c : y.length = x.length
      · rw [decide_eq_true a, decide_eq_true b, decide_eq_true c, decide_eq_true ⟨a, b, c⟩]; rfl
      · rw [decide_eq_true a, decide_eq_true b, decide_eq_false c, decide_eq_false (by tauto)]; rfl
      · rw [decide_eq_true a, decide_eq_false b, decide_eq_true c, decide_eq_false (by tauto)]; rfl
      · rw [decide_eq_true a, decide_eq_false b, decide_eq_false c, decide_eq_false (by tauto)]; rfl
      · rw [decide_eq_false a, decide_eq_true b, decide_eq_true c, decide_eq_false (by tauto)]; rfl
      · rw [decide_eq_false a, decide_eq_true b, decide_eq_false c, decide_eq_false (by tauto)]; rfl
      · rw [decide_eq_false a, decide_eq_false b, decide_eq_true c, decide_eq_false (by tauto)]; rfl
      · rw [decide_eq_false a, decide_eq_false b, decide_eq_false c, decide_eq_false (by tauto)]; rfl
    simp only [OracleWordProg.eval]
    have hpure' : wordToBool ((((WordProg.lenLt (.const []) .fst).andB
        (.eqW .fst (.unaryLen .fst))).andB (.eqW (.unaryLen .snd) (.unaryLen .fst))).eval
        (pairWord x y)) = decide (1 ≤ x.length ∧ x = unary x.length ∧ y.length = x.length) := hpure
    by_cases hcond : 1 ≤ x.length ∧ x = unary x.length ∧ y.length = x.length
    · have htrue : wordToBool ((((WordProg.lenLt (.const []) .fst).andB
          (.eqW .fst (.unaryLen .fst))).andB (.eqW (.unaryLen .snd) (.unaryLen .fst))).eval
          (pairWord x y)) = true := hpure'.trans (decide_eq_true hcond)
      simp only [htrue, ↓reduceIte, WordProg.eval, sndWord_pairWord, wordToBool_singleton,
        decide_eq_true hcond, Bool.true_and]
    · have hfalse : wordToBool ((((WordProg.lenLt (.const []) .fst).andB
          (.eqW .fst (.unaryLen .fst))).andB (.eqW (.unaryLen .snd) (.unaryLen .fst))).eval
          (pairWord x y)) = false := hpure'.trans (decide_eq_false hcond)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, WordProg.eval, wordToBool_singleton,
        decide_eq_false hcond, Bool.false_and]

/-- The decision language of `oracleUnarySearchRel bg94Oracle` is exactly `{1^n | n ≥ 1}`,
which lies in `P` (and hence in `P^{bg94Oracle}`). -/
theorem decisionLang_oracleUnarySearchRel_bg94Oracle :
    (∀ x : Word, decisionLang (oracleUnarySearchRel bg94Oracle) x =
      decide (1 ≤ x.length ∧ x = unary x.length)) ∧
    InP (decisionLang (oracleUnarySearchRel bg94Oracle)) := by
  have hchar : ∀ x : Word, decisionLang (oracleUnarySearchRel bg94Oracle) x =
      decide (1 ≤ x.length ∧ x = unary x.length) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [decisionLang_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy⟩
      simp only [oracleUnarySearchRel, Bool.and_eq_true, decide_eq_true_eq] at hy
      exact ⟨hy.1.1, hy.1.2.1⟩
    · rintro ⟨h1, hun⟩
      obtain ⟨w, hwlen, hwO, _⟩ := bg94Oracle_unique_witness x.length h1
      refine ⟨w, ?_⟩
      unfold oracleUnarySearchRel
      rw [decide_eq_true ⟨h1, hun, hwlen⟩, hwO]
      rfl
  refine ⟨hchar, (WordProg.lenLt (.const []) .id).andB (.eqW .id (.unaryLen .id)), fun x => ?_⟩
  rw [hchar x, WordProg.accepts_andB]
  have h1 : (WordProg.lenLt (.const []) .id).accepts x = decide (1 ≤ x.length) := by
    simp only [WordProg.accepts, WordProg.eval, List.length_nil, wordToBool_singleton]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have h2 : (WordProg.eqW .id (.unaryLen .id)).accepts x = decide (x = unary x.length) := by
    simp only [WordProg.accepts, WordProg.eval, wordToBool_singleton]
    exact decide_eq_decide.mpr Iff.rfl
  rw [h1, h2]
  by_cases a : 1 ≤ x.length <;> by_cases b : x = unary x.length
  · rw [decide_eq_true a, decide_eq_true b, decide_eq_true ⟨a, b⟩]; rfl
  · rw [decide_eq_true a, decide_eq_false b, decide_eq_false (by tauto)]; rfl
  · rw [decide_eq_false a, decide_eq_true b, decide_eq_false (by tauto)]; rfl
  · rw [decide_eq_false a, decide_eq_false b, decide_eq_false (by tauto)]; rfl

/-- **Flagship Theorem 2 (Unconditional Relativized Separation —
`bg94_oracle_search_strictly_harder_than_decision`):**
Unconditionally, there exists an oracle `O* := bg94Oracle` and an `NP^{O*}` search relation
`R := oracleUnarySearchRel O*` whose decision language is total on all unary lengths
`L_R = {1^n | n ≥ 1} ∈ P ⊆ P^{O*}`, yet NO adaptive polynomial-time oracle machine `M^{O*}` — even
with adaptive access to `L_R` via `pairOracle O* L_R` — solves `Search(R)`. -/
theorem bg94_oracle_search_strictly_harder_than_decision :
    ∃ (O : Lang) (R : SearchRel),
      RelNPRelation O R ∧
      InP (decisionLang R) ∧
      InPO O (decisionLang R) ∧
      (∀ x : Word, decisionLang R x = decide (1 ≤ x.length ∧ x = unary x.length)) ∧
      (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval O)) ∧
      (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval (pairOracle O (decisionLang R)))) := by
  obtain ⟨hchar, hP⟩ := decisionLang_oracleUnarySearchRel_bg94Oracle
  have hNoO : ∀ M : OracleWordProg,
      ¬ SolvesSearch (oracleUnarySearchRel bg94Oracle) (M.eval bg94Oracle) := by
    intro M hSolves
    obtain ⟨k, rfl⟩ := decodeOracleProg_surjective M
    set n := stageLen k
    set O_k := oracleFromPrev (stageTable k) n
    obtain ⟨hw_len, hw_unq, hw_ne⟩ := stageWitness_spec k
    have hagree : ∀ q ∈ (decodeOracleProg k).queries O_k (unary n), O_k q = bg94Oracle q := by
      intro q hq
      have hq_lt_next : q.length < stageLen (k + 1) := by
        have h1 := (stageBound_spec k O_k (unary n)).2.2 q hq
        have h2 := (stageLen_succ_gt k).2
        simp only [unary_length] at h1
        dsimp only [n] at h1
        omega
      by_cases h0 : q.length = 0
      · simp [O_k, oracleFromPrev, bg94Oracle, h0]
      · by_cases hcur : q.length = n
        · have hleft : O_k q = false := by simp [O_k, oracleFromPrev, hcur]
          have hright : bg94Oracle q = false := by
            unfold bg94Oracle
            simp only [h0, ↓reduceIte]
            have hex : ∃ j : Nat, stageLen j = q.length := ⟨k, hcur.symm⟩
            rw [dite_eq_left_of_eq_true (eq_true hex)]
            have hch : Classical.choose hex = k :=
              stageLen_strictMono.injective ((Classical.choose_spec hex).trans hcur)
            have hq_ne : q ≠ stageWitness k := fun heq => hw_unq (heq ▸ hq)
            simp [hch, hq_ne]
          rw [hleft, hright]
        · by_cases hex : ∃ j : Nat, stageLen j = q.length
          · obtain ⟨j, hj⟩ := hex
            have hj_lt : j < k := by
              by_contra hge
              have hge' : k ≤ j := by omega
              rcases lt_or_eq_of_le hge' with hgt | rfl
              · have hk1_le : k + 1 ≤ j := hgt
                have hle : stageLen (k + 1) ≤ stageLen j := stageLen_strictMono.monotone hk1_le
                omega
              · exact hcur hj.symm
            have hmem_any : (stageTable k).any (fun p => decide (p.1 = q.length)) = true := by
              rw [List.any_eq_true]
              refine ⟨(stageLen j, stageWitness j), ?_, by simp [hj]⟩
              exact (mem_stageTable_iff k _).mpr ⟨j, hj_lt, rfl⟩
            have hleft : O_k q = decide (q = stageWitness j) := by
              unfold O_k oracleFromPrev
              simp only [h0, hcur, or_self, ↓reduceIte, hmem_any]
              apply decide_eq_decide.mpr
              rw [mem_stageTable_iff]
              constructor
              · rintro ⟨j', _, hp⟩
                have hlen_eq : stageLen j' = stageLen j := (congrArg Prod.fst hp).symm.trans hj.symm
                have hj'_eq : j' = j := stageLen_strictMono.injective hlen_eq
                subst hj'_eq
                exact congrArg Prod.snd hp
              · rintro rfl
                exact ⟨j, hj_lt, by simp [hj]⟩
            have hright : bg94Oracle q = decide (q = stageWitness j) := by
              unfold bg94Oracle
              simp only [h0, ↓reduceIte]
              have hex' : ∃ i : Nat, stageLen i = q.length := ⟨j, hj⟩
              rw [dite_eq_left_of_eq_true (eq_true hex')]
              have hch : Classical.choose hex' = j :=
                stageLen_strictMono.injective ((Classical.choose_spec hex').trans hj.symm)
              simp [hch]
            rw [hleft, hright]
          · have hnot_any : (stageTable k).any (fun p => decide (p.1 = q.length)) = false := by
              apply Bool.eq_false_iff.mpr
              intro h
              rw [List.any_eq_true] at h
              rcases h with ⟨p, hp, hpeq⟩
              obtain ⟨j, _, rfl⟩ := (mem_stageTable_iff k p).mp hp
              exact hex ⟨j, by simpa using hpeq⟩
            have hleft : O_k q = decide (q = List.replicate q.length false) := by
              unfold O_k oracleFromPrev
              simp only [h0, hcur, or_self, ↓reduceIte, hnot_any, Bool.false_eq_true]
            have hright : bg94Oracle q = decide (q = List.replicate q.length false) := by
              unfold bg94Oracle
              simp only [h0, ↓reduceIte]
              rw [dite_eq_right_of_eq_false (eq_false hex)]
            rw [hleft, hright]
    have heval_eq : (decodeOracleProg k).eval O_k (unary n) =
        (decodeOracleProg k).eval bg94Oracle (unary n) :=
      ((decodeOracleProg k).eval_and_queries_eq_of_agree O_k bg94Oracle (unary n) hagree).1
    have hdec_un : ∃ y : Word, oracleUnarySearchRel bg94Oracle (unary n) y = true := by
      have h1 : 1 ≤ n := (stageLen_spec k).1
      rw [← decisionLang_eq_true_iff, hchar (unary n)]
      simp [h1]
    have hvalid := hSolves (unary n) hdec_un
    simp only [oracleUnarySearchRel, Bool.and_eq_true, decide_eq_true_eq, unary_length] at hvalid
    set out := (decodeOracleProg k).eval bg94Oracle (unary n)
    have hout_eq_sw : out = stageWitness k := by
      obtain ⟨w0, hw0len, hw0O, hw0uniq⟩ := bg94Oracle_unique_witness n (stageLen_spec k).1
      have hsw_O : bg94Oracle (stageWitness k) = true := by
        unfold bg94Oracle
        have h1 : 1 ≤ n := (stageLen_spec k).1
        have hne0 : (stageWitness k).length ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        have hex : ∃ j : Nat, stageLen j = (stageWitness k).length := ⟨k, hw_len.symm⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hch : Classical.choose hex = k :=
          stageLen_strictMono.injective ((Classical.choose_spec hex).trans hw_len)
        simp [hch]
      exact (hw0uniq out hvalid.1.2.2 hvalid.2).trans (hw0uniq (stageWitness k) hw_len hsw_O).symm
    exact hw_ne (hout_eq_sw.symm.trans heval_eq.symm)
  refine ⟨bg94Oracle, oracleUnarySearchRel bg94Oracle, oracleUnarySearchRel_isRelNP bg94Oracle,
    hP, inP_subset_inPO hP, hchar, hNoO, ?_⟩
  intro M hSolves
  obtain ⟨D, hD⟩ := hP
  apply hNoO (M.inlineSecond D)
  intro x hx
  rw [M.inlineSecond_eval D bg94Oracle (decisionLang (oracleUnarySearchRel bg94Oracle)) hD x]
  exact hSolves x hx

/-! ## Section 4: Flagship Theorem 3 — Worst-Case One-Way Functions and `P ≠ UP` Criterion -/

/-- A function `f : Word → Word` is **honest polynomial-time** (`IsHonestPolyFn f`) if it lies in
`FP` (`InFP f`) and is polynomially honest (`|x| ≤ pb.eval |f x|` for all `x`). -/
def IsHonestPolyFn (f : Word → Word) : Prop :=
  InFP f ∧ ∃ pb : PolyBound, ∀ x : Word, x.length ≤ pb.eval (f x).length

/-- The preimage search relation `R_f(y, x) :↔ f(x) = y` associated to a function `f`. -/
def preimageRel (f : Word → Word) : SearchRel :=
  fun y x => decide (f x = y)

/-- The range decision language `Range(f) := {y | ∃ x, f x = y}` of `f`. -/
noncomputable def rangeLang (f : Word → Word) : Lang :=
  decisionLang (preimageRel f)

/-- A function `f : Word → Word` is a **worst-case one-way function** (`IsWorstCaseOWF f`) if it
is honest polynomial-time and its preimage search problem is NOT solvable in `FP`. -/
def IsWorstCaseOWF (f : Word → Word) : Prop :=
  IsHonestPolyFn f ∧ ¬ SearchInFP (preimageRel f)

/-- For every honest polynomial-time function `f`, its preimage relation `preimageRel f` is an
`NP` relation. -/
theorem preimageRel_isNPRelation {f : Word → Word} (hf : IsHonestPolyFn f) :
    NPRelation (preimageRel f) := by
  obtain ⟨⟨F, hF⟩, ⟨pb, hhon⟩⟩ := hf
  refine ⟨pb, WordProg.eqW (.comp F .snd) .fst, ?_, ?_⟩
  · intro y x hxy
    simp only [preimageRel, decide_eq_true_eq] at hxy
    rw [← hxy]
    exact hhon x
  · intro y x
    simp [WordProg.accepts, WordProg.eval, hF, preimageRel]

/-- **Flagship Theorem 3A (One-Way Function Criterion —
`bg94_owf_implies_search_not_reducible_to_decision`):**
If `f` is a worst-case honest polynomial-time one-way function whose range `Range(f)` lies in `P`,
then its preimage relation `R_f(y, x) ↔ f(x) = y` is an `NP` relation satisfying `L_{R_f} ∈ P`
(so `FP^{L_{R_f}} = FP`) yet `Search(R_f) ≰_T^p L_{R_f}` (and `Search(R_f) ∉ FP`). -/
theorem bg94_owf_implies_search_not_reducible_to_decision {f : Word → Word}
    (howf : IsWorstCaseOWF f) (hrange : InP (rangeLang f)) :
    NPRelation (preimageRel f) ∧
    InP (decisionLang (preimageRel f)) ∧
    ¬ FPReducesToDecision (preimageRel f) ∧
    ¬ SearchInFP (preimageRel f) := by
  refine ⟨preimageRel_isNPRelation howf.1, hrange, ?_, howf.2⟩
  intro hRed
  exact howf.2 ((fpReducesToDecision_iff_searchInFP_of_decisionInP hrange).mp hRed)

/-- Direct corollary for surjective (or bijective) worst-case one-way functions: the decision
language is trivial (`L_{R_f} = {0, 1}* ∈ P`), yet `Search(R_f) ≰_T^p L_{R_f}`. -/
theorem bg94_surjective_owf_implies_total_search_not_reducible {f : Word → Word}
    (howf : IsWorstCaseOWF f) (hsurj : Function.Surjective f) :
    NPRelation (preimageRel f) ∧
    (∀ y : Word, decisionLang (preimageRel f) y = true) ∧
    InP (decisionLang (preimageRel f)) ∧
    ¬ FPReducesToDecision (preimageRel f) := by
  have htot : ∀ y : Word, decisionLang (preimageRel f) y = true := fun y => by
    rw [decisionLang_eq_true_iff]
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, by simp [preimageRel, hx]⟩
  have hP : InP (rangeLang f) := ⟨.const [true], fun y => (htot y).symm⟩
  obtain ⟨hNP, hInP, hNotRed, _⟩ := bg94_owf_implies_search_not_reducible_to_decision howf hP
  exact ⟨hNP, htot, hInP, hNotRed⟩

/-- **Flagship Theorem 3B (Ko–Grollmann–Selman–Bellare–Goldwasser `P ≠ UP` Equivalence —
`bg94_p_neq_up_iff_exists_honest_1to1_owf`):**
`P ≠ UP` holds if and only if there exists an honest injective (`1-1`) polynomial-time
worst-case one-way function `f`. -/
theorem bg94_p_neq_up_iff_exists_honest_1to1_owf :
    (∃ L : Lang, InUP L ∧ ¬ InP L) ↔
      (∃ f : Word → Word, Function.Injective f ∧ IsWorstCaseOWF f) := by
  constructor
  · rintro ⟨L, ⟨R, ⟨pb, V, hbal, hV⟩, huniq, hEq⟩, hNotP⟩
    let isValidPair : Word → Bool := fun w =>
      decide (w = pairWord (fstWord w) (sndWord w)) && R (fstWord w) (sndWord w)
    let f : Word → Word := fun w =>
      if isValidPair w then true :: fstWord w else false :: w
    refine ⟨f, ?_, ⟨?_, ?_⟩, ?_⟩
    · -- Injectivity via `UniqueWitness R`:
      intro w₁ w₂ hf
      dsimp only [f] at hf
      by_cases h1 : isValidPair w₁ = true <;> by_cases h2 : isValidPair w₂ = true
      · simp only [h1, h2, ↓reduceIte, List.cons.injEq, true_and] at hf
        simp only [isValidPair, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        have hy : sndWord w₁ = sndWord w₂ :=
          huniq (fstWord w₁) (sndWord w₁) (sndWord w₂) h1.2 (hf ▸ h2.2)
        rw [h1.1, h2.1, hf, hy]
      · simp [h1, h2] at hf
      · simp [h1, h2] at hf
      · simp [h1, h2] at hf
        exact hf
    · -- `InFP f`:
      let wfCheck : WordProg := .eqW .id (.pair .fst .snd)
      let condP : WordProg := wfCheck.andB V
      let F : WordProg :=
        .ite condP (.app (.const [true]) .fst) (.app (.const [false]) .id)
      refine ⟨F, fun w => ?_⟩
      have hcond : condP.accepts w = isValidPair w := by
        unfold condP wfCheck isValidPair
        rw [WordProg.accepts_andB]
        have h1 : (WordProg.eqW .id (.pair .fst .snd)).accepts w =
            decide (w = pairWord (fstWord w) (sndWord w)) := by
          simp only [WordProg.accepts, WordProg.eval, wordToBool_singleton]
          exact decide_eq_decide.mpr Iff.rfl
        have h2 : (decide (w = pairWord (fstWord w) (sndWord w)) && V.accepts w) =
            (decide (w = pairWord (fstWord w) (sndWord w)) && R (fstWord w) (sndWord w)) := by
          by_cases hw : w = pairWord (fstWord w) (sndWord w)
          · have hdt : decide (w = pairWord (fstWord w) (sndWord w)) = true :=
              decide_eq_true hw
            rw [hdt, Bool.true_and, Bool.true_and]
            conv_lhs => rw [hw]
            exact hV (fstWord w) (sndWord w)
          · have hdf : decide (w = pairWord (fstWord w) (sndWord w)) = false :=
              decide_eq_false hw
            rw [hdf, Bool.false_and, Bool.false_and]
        rw [h1, h2]
      unfold F
      simp only [WordProg.eval]
      have hcond' : wordToBool (condP.eval w) = isValidPair w := hcond
      rw [hcond']
      cases hv : isValidPair w <;> simp [f, hv]
    · -- Polynomial honesty of `f`:
      refine ⟨((PolyBound.lin.add PolyBound.lin).add pb).add (PolyBound.const 2), fun w => ?_⟩
      by_cases h : isValidPair w = true
      · have hfw : (f w).length = (fstWord w).length + 1 := by
          simp [f, h]
        rw [hfw]
        have h1 := PolyBound.lin.eval_add_le PolyBound.lin ((fstWord w).length + 1)
        have h2 := (PolyBound.lin.add PolyBound.lin).eval_add_le pb ((fstWord w).length + 1)
        have h3 := ((PolyBound.lin.add PolyBound.lin).add pb).eval_add_le (PolyBound.const 2)
          ((fstWord w).length + 1)
        simp only [isValidPair, Bool.and_eq_true, decide_eq_true_eq] at h
        have hy := hbal (fstWord w) (sndWord w) h.2
        have hpb_mono : pb.eval (fstWord w).length ≤ pb.eval ((fstWord w).length + 1) :=
          pb.mono (Nat.le_succ _)
        have hwlen : w.length = 2 * (fstWord w).length + 1 + (sndWord w).length := by
          conv_lhs => rw [h.1]
          exact pairWord_length (fstWord w) (sndWord w)
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at *
        omega
      · have hfw : (f w).length = w.length + 1 := by
          simp [f, h]
        rw [hfw]
        have h1 := PolyBound.lin.eval_add_le PolyBound.lin (w.length + 1)
        have h2 := (PolyBound.lin.add PolyBound.lin).eval_add_le pb (w.length + 1)
        have h3 := ((PolyBound.lin.add PolyBound.lin).add pb).eval_add_le (PolyBound.const 2)
          (w.length + 1)
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at *
        omega
    · -- `¬ SearchInFP (preimageRel f)`:
      rintro ⟨S, hS⟩
      apply hNotP
      -- Compute `F` again via `InFP f`? Even simpler: check `R x (sndWord (S.eval (true :: x)))`!
      let decP : WordProg :=
        .comp V (.pair .id (.comp .snd (.comp S (.app (.const [true]) .id))))
      refine ⟨decP, fun x => ?_⟩
      have hacc : decP.accepts x = R x (sndWord (S.eval (true :: x))) := by
        simpa [decP, WordProg.accepts, WordProg.eval] using hV x (sndWord (S.eval (true :: x)))
      rw [hacc, hEq x]
      cases hDec : decisionLang R x with
      | true =>
        obtain ⟨y, hy⟩ := (decisionLang_eq_true_iff R x).mp hDec
        have hpre : ∃ w : Word, preimageRel f (true :: x) w = true := by
          refine ⟨pairWord x y, ?_⟩
          simp [preimageRel, f, isValidPair, hy]
        have hSw := hS (true :: x) hpre
        simp only [preimageRel, decide_eq_true_eq] at hSw
        set w := S.eval (true :: x)
        dsimp only [f] at hSw
        by_cases hv : isValidPair w = true
        · simp only [hv, ↓reduceIte, List.cons.injEq, true_and] at hSw
          simp only [isValidPair, Bool.and_eq_true, decide_eq_true_eq] at hv
          exact hSw ▸ hv.2
        · simp [hv] at hSw
      | false =>
        exact (decisionLang_eq_false_iff R x).mp hDec (sndWord (S.eval (true :: x)))
  · rintro ⟨f, hinj, howf⟩
    refine ⟨prefixExtLang (preimageRel f), ?_, ?_⟩
    · refine ⟨prefixExtRel (preimageRel f),
        prefixExtRel_isNPRelation (preimageRel_isNPRelation howf.1), ?_, fun w => ?_⟩
      · intro w x₁ x₂ h1 h2
        simp only [prefixExtRel, preimageRel, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        exact hinj (h1.1.1.trans h2.1.1.symm)
      · unfold prefixExtLang decisionLang
        apply decide_eq_decide.mpr
        simp [prefixExtRel, and_assoc]
    · intro hP
      exact howf.2 (searchInFP_of_reduces_to_inP
        (bg94_prefix_search_reduces_to_prefixExt (preimageRel_isNPRelation howf.1)) hP)

end PNP.BG94
