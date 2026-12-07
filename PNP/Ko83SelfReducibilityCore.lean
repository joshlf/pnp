/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FiniteSearch
import PNP.SATCertificate
import PNP.SelfReduciblePSPACE
import Mathlib.Data.List.Basic
import Mathlib.Order.WellFounded

/-!
# Self-Reducibility Taxonomy & Bounded-Depth Evaluation (Ko 1983 Core)

This module formalizes the self-reducibility taxonomy and recursive evaluation core of
Ker-I Ko, *"On self-reducibility and weak P-selectivity"*, *Journal of Computer and System
Sciences* **26**(2):209–221 (April 1983), `doi:10.1016/0022-0000(83)90013-2` (building on
Meyer and Paterson, 1979):

1. **Polynomial-Depth Reduction Orders & Length-Lexicographic Order (`PolyDepthOrder`, `wordLt`):**
   - Concrete polynomial bounds (`PolyBound`) and well-founded polynomial-depth reduction orders
     (`PolyDepthOrder`) equipped with an explicit rank function bounding descending chain lengths
     (`PolyDepthOrder.wf`, `PolyDepthOrder.chain_length_le_poly`), instantiated by the canonical
     strictly length-decreasing order `lengthOrder`.
   - The length-lexicographic word order `wordLt` on binary strings `Word := List Bool`, proved
     equivalent to comparison of the bijective big-endian index `wordIndex`
     (`wordLt_iff_wordIndex_lt`), yielding well-foundedness (`wordLt_wf`), totality, and an
     explicit length-`2^n` descending chain (`wordLt_exp_chain`) demonstrating why general
     word-decreasing (`w-d`) orders admit exponential-depth chains without a polynomial depth bound.
2. **Concrete Adaptive Oracle Query Trees (`QueryTree`):**
   - Executable finite query trees (`QueryTree.leaf`, `QueryTree.query`) with exact evaluation
     `QueryTree.eval`, depth, query-set extraction, extensionality (`QueryTree.eval_congr`),
     disjunctive and conjunctive combinators (`disjTree`, `conjTree`), and oracle/output
     dualization (`QueryTree.dual`).
3. **Meyer–Paterson / Ko Self-Reducibility Hierarchy:**
   - Disjunctive (`IsDisjSelfRed`), conjunctive (`IsConjSelfRed`), general Turing
     (`IsTuringSelfRed`), and word-decreasing (`IsWordDecSelfRed`) self-reducibility witnesses.
   - Complete inclusion and complement-duality hierarchy: `disj_compl_iff_conj`,
     `conj_compl_iff_disj`, `disj_to_turing`, `conj_to_turing`, `turingSelfRed_compl`, and
     `lengthTuring_to_wordDec`.
4. **Concrete Benchmark Instantiations (`SAT`, `UNSAT`, `TAUT`, `QBF`):**
   - `sat_isDisjSelfRed` (on `PNP.SATCertificate.satWord`), `unsat_isConjSelfRed` (valid
     unsatisfiable formulas), `taut_isConjSelfRed` (valid tautologies), and `qbf_isTuringSelfRed`
     (on `PNP.SelfReduciblePSPACE.qbfWord`).
5. **Bounded-Depth Recursive Evaluation (`PSPACE`) & Unique Fixed-Point Self-Checking:**
   - Explicit stack-bounded recursive tree evaluator `evalTuringSelfRed` proving membership in
     polynomial-depth evaluation (`turingSelfRed_in_boundedDepthEval`) with tracked call-stack
     depth and word-length invariants (`TSREvalCalls_bounds`).
   - Universal and length-bounded downward self-checking equivalences
     (`turingSelfRed_localCheck_iff_correct`, `turingSelfRed_localCheck_le_iff_correct`,
     `wordDec_localCheck_iff_correct`).

## Scope Notes

- Self-reduction steps are modeled directly as concrete query trees and finite child lists with
  explicit polynomial depth, fan-out, and length bounds rather than Turing-machine transition
  tables; uniform polynomial-time compilation of the step maps (`children`, `base`, `tree`) is
  standard and not formalized here.
-/

namespace PNP.Ko83SelfReducibilityCore

open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.SelfReduciblePSPACE

/-- Binary strings over `{false, true}` matching `PNP.SATCertificate.Word`. -/
abbrev Word := List Bool

/-! ## Section 1: Polynomial Bounds, `PolyDepthOrder`, and Length-Lexicographic Order -/

/-- Concrete polynomial bound `n ↦ n ^ deg + const` used for chain depths, fan-out, and sizes. -/
structure PolyBound where
  -- Degree exponent of the polynomial bound.
  deg : ℕ
  -- Additive constant of the polynomial bound.
  const : ℕ
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input size `n`. -/
def PolyBound.eval (p : PolyBound) (n : ℕ) : ℕ :=
  n ^ p.deg + p.const

/-- `PolyBound.eval` is monotone in its argument. -/
theorem PolyBound.eval_mono (p : PolyBound) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  unfold PolyBound.eval
  exact Nat.add_le_add_right (Nat.pow_le_pow_left h p.deg) p.const

/-- Concrete Meyer–Paterson / Ko polynomial-depth well-founded reduction order on `Word`:
every strict step `lt y x` strictly lowers `rank`, `rank x` is polynomially bounded in `|x|`,
and single-step smaller instances have polynomially bounded bit length. -/
structure PolyDepthOrder where
  -- Strict reduction relation `y ≺ x`.
  lt : Word → Word → Prop
  -- Chain-height rank function on words.
  rank : Word → ℕ
  -- Polynomial bound on descending chain depth.
  depthBound : PolyBound
  -- Polynomial bound on queried instance length.
  sizeBound : PolyBound
  -- Every strict step strictly decreases rank.
  rank_lt : ∀ {y x : Word}, lt y x → rank y < rank x
  -- Rank is bounded by `depthBound(|x|)`.
  rank_le : ∀ x : Word, rank x ≤ depthBound.eval x.length
  -- Every smaller instance has length bounded by `sizeBound(|x|)`.
  length_le : ∀ {y x : Word}, lt y x → y.length ≤ sizeBound.eval x.length

/-- Every `PolyDepthOrder` is well-founded via the inverse image of `<` along `rank`. -/
theorem PolyDepthOrder.wf (ord : PolyDepthOrder) : WellFounded ord.lt := by
  refine Subrelation.wf (r := InvImage (· < ·) ord.rank) ?_ (InvImage.wf ord.rank Nat.lt_wfRel.wf)
  intro y x h
  exact ord.rank_lt h

/-- Every `PolyDepthOrder` is irreflexive. -/
theorem PolyDepthOrder.irrefl (ord : PolyDepthOrder) (x : Word) : ¬ ord.lt x x := by
  intro h
  exact Nat.lt_irrefl _ (ord.rank_lt h)

/-- A list `[x₀, x₁, ..., xₖ]` is a strictly descending chain under `R` when `R x_{i+1} x_i` holds
at every adjacent pair. -/
def IsDescendingChain (R : Word → Word → Prop) : List Word → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => R y x ∧ IsDescendingChain R (y :: rest)

/-- Every strictly descending chain from `x` in `ord` has at most `ord.rank x` steps. -/
theorem PolyDepthOrder.chain_length_le_rank (ord : PolyDepthOrder) :
    ∀ (xs : List Word) (x : Word), IsDescendingChain ord.lt (x :: xs) → xs.length ≤ ord.rank x
  | [], _, _ => Nat.zero_le _
  | y :: rest, x, ⟨hyx, hrest⟩ => by
    have hsub := ord.chain_length_le_rank rest y hrest
    have hlt := ord.rank_lt hyx
    simp only [List.length_cons]
    omega

/-- Every strictly descending chain from `x` in `ord` has polynomially bounded length
`≤ ord.depthBound.eval x.length`. -/
theorem PolyDepthOrder.chain_length_le_poly (ord : PolyDepthOrder) (x : Word) (xs : List Word)
    (h : IsDescendingChain ord.lt (x :: xs)) :
    xs.length ≤ ord.depthBound.eval x.length :=
  Nat.le_trans (ord.chain_length_le_rank xs x h) (ord.rank_le x)

/-- Canonical strictly length-decreasing polynomial-depth reduction order (`y ≺ x ↔ |y| < |x|`). -/
def lengthOrder : PolyDepthOrder where
  lt y x := y.length < x.length
  rank x := x.length
  depthBound := ⟨1, 0⟩
  sizeBound := ⟨1, 0⟩
  rank_lt h := h
  rank_le x := by simp [PolyBound.eval]
  length_le h := by simp [PolyBound.eval]; omega

/-- Same-length lexicographic order on binary strings with `false < true`. -/
def lexLt : Word → Word → Bool
  | [], [] => false
  | b₁ :: r₁, b₂ :: r₂ => if b₁ != b₂ then !b₁ else lexLt r₁ r₂
  | _, _ => false

/-- Big-endian unsigned integer value of a binary word (`false = 0`, `true = 1`). -/
def bitsToNatBE : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + bitsToNatBE bs

/-- Every `n`-bit word has big-endian value strictly below `2 ^ n`. -/
theorem bitsToNatBE_lt_two_pow : ∀ (w : Word), bitsToNatBE w < 2 ^ w.length
  | [] => by decide
  | b :: bs => by
    have ih := bitsToNatBE_lt_two_pow bs
    cases b <;> simp only [bitsToNatBE, List.length_cons, Nat.pow_succ, Bool.false_eq_true,
      ↓reduceIte] <;> omega

/-- On words of equal length, `lexLt` agrees strictly with big-endian numerical order. -/
theorem lexLt_iff_bitsToNatBE_lt :
    ∀ {w₁ w₂ : Word}, w₁.length = w₂.length →
      (lexLt w₁ w₂ = true ↔ bitsToNatBE w₁ < bitsToNatBE w₂)
  | [], [], _ => by simp [lexLt, bitsToNatBE]
  | b₁ :: r₁, b₂ :: r₂, hlen => by
    have hr : r₁.length = r₂.length := by simpa using hlen
    have h₁ := bitsToNatBE_lt_two_pow r₁
    have h₂ := bitsToNatBE_lt_two_pow r₂
    cases b₁ <;> cases b₂
    · simp only [lexLt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bitsToNatBE,
        Nat.zero_add]
      exact lexLt_iff_bitsToNatBE_lt hr
    · rw [hr] at h₁
      simp [lexLt, bitsToNatBE]
      omega
    · rw [hr] at h₁
      simp [lexLt, bitsToNatBE, hr]
      omega
    · simp only [lexLt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bitsToNatBE, hr]
      rw [lexLt_iff_bitsToNatBE_lt hr]
      omega

/-- Bijective natural-number index of a binary word in the length-lexicographic enumeration
(`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, `[false, false] ↦ 3`, ...). -/
def wordIndex (w : Word) : ℕ :=
  (2 ^ w.length - 1) + bitsToNatBE w

/-- Exact length-lexicographic order on binary strings: shorter words precede longer words,
and equal-length words are ordered lexicographically with `false < true`. -/
def wordLt (y x : Word) : Bool :=
  decide (y.length < x.length) || (decide (y.length = x.length) && lexLt y x)

/-- Length-lexicographic order `wordLt` agrees strictly with `wordIndex` comparison. -/
theorem wordLt_iff_wordIndex_lt (y x : Word) :
    wordLt y x = true ↔ wordIndex y < wordIndex x := by
  unfold wordLt wordIndex
  have hy := bitsToNatBE_lt_two_pow y
  have hx := bitsToNatBE_lt_two_pow x
  have hpowY : 1 ≤ 2 ^ y.length := Nat.one_le_two_pow
  have hpowX : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  by_cases hlt : y.length < x.length
  · have hstep : 2 ^ (y.length + 1) ≤ 2 ^ x.length := Nat.pow_le_pow_right (by decide) hlt
    have h2 : 2 ^ (y.length + 1) = 2 ^ y.length * 2 := Nat.pow_succ 2 y.length
    simp only [hlt, decide_true, Bool.true_or, true_iff]
    omega
  · by_cases heq : y.length = x.length
    · simp only [heq, Nat.lt_irrefl, decide_false, Bool.false_or, decide_true, Bool.true_and]
      rw [lexLt_iff_bitsToNatBE_lt heq]
      omega
    · have hgt : x.length < y.length := by omega
      have hstep : 2 ^ (x.length + 1) ≤ 2 ^ y.length := Nat.pow_le_pow_right (by decide) hgt
      have h2 : 2 ^ (x.length + 1) = 2 ^ x.length * 2 := Nat.pow_succ 2 x.length
      simp only [hlt, heq, decide_false, Bool.false_and, Bool.or_self, Bool.false_eq_true,
        false_iff, not_lt]
      omega

/-- `wordLt` is well-founded. -/
theorem wordLt_wf : WellFounded (fun y x : Word => wordLt y x = true) := by
  refine Subrelation.wf (r := InvImage (· < ·) wordIndex) ?_
    (InvImage.wf wordIndex Nat.lt_wfRel.wf)
  intro y x h
  exact (wordLt_iff_wordIndex_lt y x).mp h

/-- `wordLt` is irreflexive. -/
theorem wordLt_irrefl (x : Word) : wordLt x x = false := by
  cases h : wordLt x x with
  | false => rfl
  | true => exact False.elim (Nat.lt_irrefl _ ((wordLt_iff_wordIndex_lt x x).mp h))

/-- `wordLt` is transitive. -/
theorem wordLt_trans {x y z : Word} (hxy : wordLt x y = true) (hyz : wordLt y z = true) :
    wordLt x z = true :=
  (wordLt_iff_wordIndex_lt x z).mpr
    (Nat.lt_trans ((wordLt_iff_wordIndex_lt x y).mp hxy) ((wordLt_iff_wordIndex_lt y z).mp hyz))

/-- `wordLt` is asymmetric. -/
theorem wordLt_asym {x y : Word} (h : wordLt x y = true) : wordLt y x = false := by
  cases hyx : wordLt y x with
  | false => rfl
  | true =>
    exact False.elim (Nat.lt_asymm ((wordLt_iff_wordIndex_lt x y).mp h)
      ((wordLt_iff_wordIndex_lt y x).mp hyx))

/-- `bitsToNatBE` is injective on words of equal length. -/
theorem bitsToNatBE_injective :
    ∀ {w₁ w₂ : Word}, w₁.length = w₂.length → bitsToNatBE w₁ = bitsToNatBE w₂ → w₁ = w₂
  | [], [], _, _ => rfl
  | b₁ :: r₁, b₂ :: r₂, hlen, hval => by
    have hr : r₁.length = r₂.length := by simpa using hlen
    have h₁ := bitsToNatBE_lt_two_pow r₁
    have h₂ := bitsToNatBE_lt_two_pow r₂
    cases b₁ <;> cases b₂ <;> simp only [bitsToNatBE, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, hr] at hval
    · exact congrArg (List.cons false) (bitsToNatBE_injective hr hval)
    · rw [hr] at h₁; omega
    · rw [hr] at h₁; omega
    · exact congrArg (List.cons true) (bitsToNatBE_injective hr (by omega))

/-- `wordIndex` is injective on all binary words. -/
theorem wordIndex_injective {w₁ w₂ : Word} (h : wordIndex w₁ = wordIndex w₂) : w₁ = w₂ := by
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (wordLt_iff_wordIndex_lt w₁ w₂).mp (by simp [wordLt, hlt])
      omega
    · have h2 := (wordLt_iff_wordIndex_lt w₂ w₁).mp (by simp [wordLt, hgt])
      omega
  unfold wordIndex at h
  rw [hlen] at h
  exact bitsToNatBE_injective hlen (by omega)

/-- `wordLt` is trichotomous on distinct binary words. -/
theorem wordLt_total {x y : Word} (h : x ≠ y) : wordLt x y = true ∨ wordLt y x = true := by
  have hne : wordIndex x ≠ wordIndex y := fun heq => h (wordIndex_injective heq)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ((wordLt_iff_wordIndex_lt x y).mpr hlt)
  · exact Or.inr ((wordLt_iff_wordIndex_lt y x).mpr hgt)

/-- Strict length decrease implies `wordLt`. -/
theorem length_lt_imp_wordLt {y x : Word} (h : y.length < x.length) : wordLt y x = true := by
  simp [wordLt, h]

/-- Converts a natural number `k` to its `n`-bit big-endian binary word (`k mod 2^n`). -/
def natToWordBE : ℕ → ℕ → Word
  | 0, _ => []
  | n + 1, k => decide (k / 2 ^ n % 2 = 1) :: natToWordBE n k

/-- `natToWordBE n k` always has length `n`. -/
@[simp] theorem natToWordBE_length : ∀ (n k : ℕ), (natToWordBE n k).length = n
  | 0, _ => rfl
  | n + 1, k => by simp [natToWordBE, natToWordBE_length n k]

/-- `bitsToNatBE (natToWordBE n k)` equals `k % 2 ^ n`. -/
theorem bitsToNatBE_natToWordBE : ∀ (n k : ℕ), bitsToNatBE (natToWordBE n k) = k % 2 ^ n
  | 0, k => by simp [natToWordBE, bitsToNatBE, Nat.mod_one]
  | n + 1, k => by
    simp only [natToWordBE, bitsToNatBE, natToWordBE_length, bitsToNatBE_natToWordBE n k]
    have hdiv : k % 2 ^ (n + 1) = (k / 2 ^ n % 2) * 2 ^ n + k % 2 ^ n := by
      set q := k / 2 ^ n
      set r := k % 2 ^ n
      have h1 : k = q * 2 ^ n + r := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod k (2 ^ n)).symm
      have h2 : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
      have hmodlt : (q % 2) * 2 ^ n + r < 2 ^ (n + 1) := by
        have hm1 : q % 2 < 2 := Nat.mod_lt _ (by decide)
        have hm2 : r < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
        rw [Nat.pow_succ]
        have hmul1 : (q % 2) * 2 ^ n ≤ 2 ^ n := by
          rcases Nat.mod_two_eq_zero_or_one q with hz | ho
          · simp [hz]
          · simp [ho]
        omega
      have hmul : k = (q / 2) * 2 ^ (n + 1) + ((q % 2) * 2 ^ n + r) := by
        calc
          k = q * 2 ^ n + r := h1
          _ = (2 * (q / 2) + q % 2) * 2 ^ n + r := by rw [← h2]
          _ = (q / 2) * (2 ^ n * 2) + ((q % 2) * 2 ^ n + r) := by
            rw [Nat.add_mul, Nat.add_assoc]
            congr 1
            rw [Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (2 ^ n) 2]
          _ = (q / 2) * 2 ^ (n + 1) + ((q % 2) * 2 ^ n + r) := by rw [← Nat.pow_succ]
      conv_lhs => rw [hmul]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmodlt]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ n) with hz | ho
    · simp [hz]
    · simp [ho]

/-- Explicit length-`m` descending chain inside `{0,1}^n` starting at `natToWordBE n k`. -/
def wordDescChain (n : ℕ) : ℕ → ℕ → List Word
  | 0, k => [natToWordBE n k]
  | m + 1, k => natToWordBE n k :: wordDescChain n m (k - 1)

/-- `wordDescChain n m k` has length `m + 1`. -/
theorem wordDescChain_length (n : ℕ) : ∀ (m k : ℕ), (wordDescChain n m k).length = m + 1
  | 0, _ => rfl
  | m + 1, k => by simp [wordDescChain, wordDescChain_length n m (k - 1)]

/-- `wordDescChain n m k` is strictly `wordLt`-descending whenever `m ≤ k < 2 ^ n`. -/
theorem wordDescChain_isDescending (n : ℕ) :
    ∀ (m k : ℕ), m ≤ k → k < 2 ^ n →
      IsDescendingChain (fun y x => wordLt y x = true) (wordDescChain n m k)
  | 0, _, _, _ => trivial
  | m + 1, k, hmk, hk => by
    have hlt : wordLt (natToWordBE n (k - 1)) (natToWordBE n k) = true := by
      rw [wordLt_iff_wordIndex_lt]
      unfold wordIndex
      rw [natToWordBE_length, natToWordBE_length,
        bitsToNatBE_natToWordBE, bitsToNatBE_natToWordBE,
        Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ n), Nat.mod_eq_of_lt hk]
      omega
    cases m with
    | zero =>
      exact ⟨hlt, trivial⟩
    | succ m' =>
      exact ⟨hlt, wordDescChain_isDescending n (m' + 1) (k - 1) (by omega) (by omega)⟩

/-- Exponential descending chain sharpness for unrestricted `wordLt`: for every `n : ℕ`, there is
a strictly `wordLt`-descending chain of `2^n` words in `{0,1}^n` (`2^n - 1` strict steps). -/
theorem wordLt_exp_chain (n : ℕ) :
    ∃ chain : List Word,
      chain.length = 2 ^ n ∧
      (∀ w ∈ chain, w.length = n) ∧
      IsDescendingChain (fun y x => wordLt y x = true) chain := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine ⟨wordDescChain n (2 ^ n - 1) (2 ^ n - 1), ?_, ?_, ?_⟩
  · rw [wordDescChain_length]; omega
  · have hmem : ∀ m k w, w ∈ wordDescChain n m k → w.length = n := by
      intro m
      induction m with
      | zero =>
        intro k w hw
        simp only [wordDescChain, List.mem_singleton] at hw
        subst hw; exact natToWordBE_length n k
      | succ m ih =>
        intro k w hw
        simp only [wordDescChain, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact natToWordBE_length n k
        · exact ih (k - 1) w hw
    exact hmem _ _
  · exact wordDescChain_isDescending n (2 ^ n - 1) (2 ^ n - 1) (Nat.le_refl _) (by omega)

/-! ## Section 2: Concrete Adaptive Oracle Query Trees (`QueryTree`) -/

/-- Concrete adaptive oracle query tree for one self-reduction step: either halts with answer
`ans`, or queries an oracle on word `q` and branches on the Boolean reply. -/
inductive QueryTree where
  -- Leaf returning a direct Boolean decision without further queries.
  | leaf (ans : Bool) : QueryTree
  -- Adaptive oracle query on `q`, continuing with `onFalse` or `onTrue`.
  | query (q : Word) (onFalse onTrue : QueryTree) : QueryTree
  deriving DecidableEq, Repr

namespace QueryTree

/-- Evaluates a `QueryTree` with respect to an oracle `o : Word → Bool`. -/
def eval (o : Word → Bool) : QueryTree → Bool
  | .leaf ans => ans
  | .query q onFalse onTrue => if o q then onTrue.eval o else onFalse.eval o

/-- Maximum number of oracle queries along any root-to-leaf branch of the tree. -/
def depth : QueryTree → ℕ
  | .leaf _ => 0
  | .query _ onFalse onTrue => 1 + max onFalse.depth onTrue.depth

/-- Total number of query nodes in the tree. -/
def size : QueryTree → ℕ
  | .leaf _ => 0
  | .query _ onFalse onTrue => 1 + onFalse.size + onTrue.size

/-- List of all words queried anywhere in the tree. -/
def queries : QueryTree → List Word
  | .leaf _ => []
  | .query q onFalse onTrue => q :: (onFalse.queries ++ onTrue.queries)

/-- Extensionality: two oracles agreeing on all queries in `t.queries` produce the same output. -/
theorem eval_congr {o₁ o₂ : Word → Bool} :
    ∀ (t : QueryTree), (∀ q ∈ t.queries, o₁ q = o₂ q) → t.eval o₁ = t.eval o₂
  | .leaf _, _ => rfl
  | .query q t0 t1, h => by
    have hq : o₁ q = o₂ q := h q (List.mem_cons_self ..)
    have h0 : t0.eval o₁ = t0.eval o₂ :=
      eval_congr t0 (fun r hr => h r (List.mem_cons_of_mem q (List.mem_append_left _ hr)))
    have h1 : t1.eval o₁ = t1.eval o₂ :=
      eval_congr t1 (fun r hr => h r (List.mem_cons_of_mem q (List.mem_append_right _ hr)))
    simp only [eval, hq, h0, h1]

/-- A query-free tree evaluates identically under every oracle. -/
theorem eval_of_queries_nil (t : QueryTree) (h : t.queries = []) (o₁ o₂ : Word → Bool) :
    t.eval o₁ = t.eval o₂ :=
  eval_congr t (fun q hq => by rw [h] at hq; cases hq)

/-- Short-circuiting disjunctive query tree: returns `true` if any word in `qs` is accepted by
the oracle, else returns `base`. -/
def disjTree (base : Bool) : List Word → QueryTree
  | [] => .leaf base
  | q :: qs => .query q (disjTree base qs) (.leaf true)

/-- Evaluating `disjTree base qs` computes `qs.any o || base`. -/
theorem eval_disjTree (base : Bool) (o : Word → Bool) :
    ∀ qs : List Word, (disjTree base qs).eval o = (qs.any o || base)
  | [] => by simp [disjTree, eval]
  | q :: qs => by
    simp only [disjTree, eval, List.any_cons]
    cases ho : o q <;> simp [eval_disjTree base o qs]

/-- Exact query set of `disjTree base qs`. -/
theorem queries_disjTree (base : Bool) : ∀ qs : List Word, (disjTree base qs).queries = qs
  | [] => rfl
  | q :: qs => by simp [disjTree, queries, queries_disjTree base qs]

/-- Depth of `disjTree base qs` equals `qs.length`. -/
theorem depth_disjTree (base : Bool) : ∀ qs : List Word, (disjTree base qs).depth = qs.length
  | [] => rfl
  | q :: qs => by simp [disjTree, depth, depth_disjTree base qs, Nat.add_comm]

/-- Short-circuiting conjunctive query tree: returns `false` if any word in `qs` is rejected by
the oracle, else returns `base`. -/
def conjTree (base : Bool) : List Word → QueryTree
  | [] => .leaf base
  | q :: qs => .query q (.leaf false) (conjTree base qs)

/-- Evaluating `conjTree base qs` computes `qs.all o && base`. -/
theorem eval_conjTree (base : Bool) (o : Word → Bool) :
    ∀ qs : List Word, (conjTree base qs).eval o = (qs.all o && base)
  | [] => by simp [conjTree, eval]
  | q :: qs => by
    simp only [conjTree, eval, List.all_cons]
    cases ho : o q <;> simp [eval_conjTree base o qs]

/-- Exact query set of `conjTree base qs`. -/
theorem queries_conjTree (base : Bool) : ∀ qs : List Word, (conjTree base qs).queries = qs
  | [] => rfl
  | q :: qs => by simp [conjTree, queries, queries_conjTree base qs]

/-- Depth of `conjTree base qs` equals `qs.length`. -/
theorem depth_conjTree (base : Bool) : ∀ qs : List Word, (conjTree base qs).depth = qs.length
  | [] => rfl
  | q :: qs => by simp [conjTree, depth, depth_conjTree base qs, Nat.add_comm]

/-- Dualizes a `QueryTree` by negating leaf answers and swapping oracle branches. -/
def dual : QueryTree → QueryTree
  | .leaf ans => .leaf (!ans)
  | .query q onFalse onTrue => .query q onTrue.dual onFalse.dual

/-- Evaluating `t.dual` against the complemented oracle `!o` equals `!(t.eval o)`. -/
theorem eval_dual (o : Word → Bool) :
    ∀ t : QueryTree, t.dual.eval (fun w => !o w) = !(t.eval o)
  | .leaf _ => rfl
  | .query q t0 t1 => by
    simp only [dual, eval]
    cases h : o q <;> simp [eval_dual o t0, eval_dual o t1]

/-- Dualizing preserves the set of queried words. -/
theorem mem_queries_dual (q : Word) :
    ∀ t : QueryTree, q ∈ t.dual.queries ↔ q ∈ t.queries
  | .leaf _ => Iff.rfl
  | .query r t0 t1 => by
    simp only [dual, queries, List.mem_cons, List.mem_append, mem_queries_dual q t0,
      mem_queries_dual q t1]
    tauto

/-- Dualizing preserves tree depth. -/
theorem depth_dual : ∀ t : QueryTree, t.dual.depth = t.depth
  | .leaf _ => rfl
  | .query _ t0 t1 => by
    simp only [dual, depth, depth_dual t0, depth_dual t1, Nat.max_comm]

end QueryTree

/-! ## Section 3: Meyer–Paterson / Ko Self-Reducibility Taxonomy -/

/-- Concrete witness that language `L : Word → Bool` is **disjunctively self-reducible**
(`x ∈ L ↔ ∃ y ∈ children x, y ∈ L` on internal instances, with direct base test on leaves). -/
structure DisjSelfRedWitness (L : Word → Bool) where
  -- Well-founded polynomial-depth reduction order.
  ord : PolyDepthOrder
  -- Direct base-case decision on minimal/leaf instances (`children x = []`).
  base : Word → Bool
  -- Finite list of strictly smaller disjunctive children.
  children : Word → List Word
  -- Polynomial bound on branching fan-out.
  fanoutBound : PolyBound
  -- Every child is strictly smaller in `ord`.
  children_lt : ∀ x y, y ∈ children x → ord.lt y x
  -- Fan-out is polynomially bounded in `|x|`.
  children_length_le : ∀ x, (children x).length ≤ fanoutBound.eval x.length
  -- At leaves (`children x = []`), `base x` equals `L x`.
  base_correct : ∀ x, children x = [] → L x = base x
  -- At internal nodes (`children x ≠ []`), `L x` is the disjunction over `children x`.
  disj_correct : ∀ x, children x ≠ [] → (L x = true ↔ ∃ y ∈ children x, L y = true)

/-- Disjunctive self-reducibility predicate (`IsDisjSelfRed L`). -/
def IsDisjSelfRed (L : Word → Bool) : Prop :=
  Nonempty (DisjSelfRedWitness L)

/-- Concrete witness that language `L : Word → Bool` is **conjunctively self-reducible**
(`x ∈ L ↔ ∀ y ∈ children x, y ∈ L` on internal instances, with direct base test on leaves). -/
structure ConjSelfRedWitness (L : Word → Bool) where
  -- Well-founded polynomial-depth reduction order.
  ord : PolyDepthOrder
  -- Direct base-case decision on minimal/leaf instances (`children x = []`).
  base : Word → Bool
  -- Finite list of strictly smaller conjunctive children.
  children : Word → List Word
  -- Polynomial bound on branching fan-out.
  fanoutBound : PolyBound
  -- Every child is strictly smaller in `ord`.
  children_lt : ∀ x y, y ∈ children x → ord.lt y x
  -- Fan-out is polynomially bounded in `|x|`.
  children_length_le : ∀ x, (children x).length ≤ fanoutBound.eval x.length
  -- At leaves (`children x = []`), `base x` equals `L x`.
  base_correct : ∀ x, children x = [] → L x = base x
  -- At internal nodes (`children x ≠ []`), `L x` is the conjunction over `children x`.
  conj_correct : ∀ x, children x ≠ [] → (L x = true ↔ ∀ y ∈ children x, L y = true)

/-- Conjunctive self-reducibility predicate (`IsConjSelfRed L`). -/
def IsConjSelfRed (L : Word → Bool) : Prop :=
  Nonempty (ConjSelfRedWitness L)

/-- Concrete witness that language `L : Word → Bool` is **Turing self-reducible** over a
polynomial-depth well-founded order: each input `x` maps to a polynomial-depth adaptive
`QueryTree` querying only strictly smaller words `q ≺ x`. -/
structure TuringSelfRedWitness (L : Word → Bool) where
  -- Well-founded polynomial-depth reduction order.
  ord : PolyDepthOrder
  -- Per-instance adaptive oracle query tree.
  tree : Word → QueryTree
  -- Polynomial bound on query-tree depth at each step.
  queryDepthBound : PolyBound
  -- Every oracle query is strictly smaller in `ord`.
  queries_lt : ∀ x q, q ∈ (tree x).queries → ord.lt q x
  -- Query depth is polynomially bounded in `|x|`.
  depth_le : ∀ x, (tree x).depth ≤ queryDepthBound.eval x.length
  -- Evaluating `tree x` with oracle `L` computes `L x`.
  correct : ∀ x, (tree x).eval L = L x

/-- General Turing self-reducibility predicate (`IsTuringSelfRed L`). -/
def IsTuringSelfRed (L : Word → Bool) : Prop :=
  Nonempty (TuringSelfRedWitness L)

/-- Concrete witness that language `L : Word → Bool` is **word-decreasing (`w-d`)
self-reducible**: each query strictly decreases the input in the length-lexicographic order
`wordLt`. -/
structure WordDecSelfRedWitness (L : Word → Bool) where
  -- Per-instance adaptive oracle query tree.
  tree : Word → QueryTree
  -- Polynomial bound on query-tree depth at each step.
  queryDepthBound : PolyBound
  -- Every oracle query strictly precedes `x` in `wordLt`.
  queries_wordLt : ∀ x q, q ∈ (tree x).queries → wordLt q x = true
  -- Query depth is polynomially bounded in `|x|`.
  depth_le : ∀ x, (tree x).depth ≤ queryDepthBound.eval x.length
  -- Evaluating `tree x` with oracle `L` computes `L x`.
  correct : ∀ x, (tree x).eval L = L x

/-- Word-decreasing (`w-d`) self-reducibility predicate (`IsWordDecSelfRed L`). -/
def IsWordDecSelfRed (L : Word → Bool) : Prop :=
  Nonempty (WordDecSelfRedWitness L)

/-- Complementing a disjunctive self-reduction yields a conjunctive self-reduction for `!L`. -/
def DisjSelfRedWitness.toConjCompl {L : Word → Bool} (w : DisjSelfRedWitness L) :
    ConjSelfRedWitness (fun x => !L x) where
  ord := w.ord
  base x := !w.base x
  children := w.children
  fanoutBound := w.fanoutBound
  children_lt := w.children_lt
  children_length_le := w.children_length_le
  base_correct x hx := by simp [w.base_correct x hx]
  conj_correct x hx := by
    have hd := w.disj_correct x hx
    constructor
    · intro hnot y hy
      by_contra hLy
      have hLyt : L y = true := by cases h : L y <;> simp_all
      have hLxt : L x = true := hd.mpr ⟨y, hy, hLyt⟩
      simp [hLxt] at hnot
    · intro hall
      cases hLx : L x with
      | false => rfl
      | true =>
        rcases hd.mp hLx with ⟨y, hy, hLy⟩
        have hyf := hall y hy
        simp [hLy] at hyf

/-- Complementing a conjunctive self-reduction yields a disjunctive self-reduction for `!L`. -/
def ConjSelfRedWitness.toDisjCompl {L : Word → Bool} (w : ConjSelfRedWitness L) :
    DisjSelfRedWitness (fun x => !L x) where
  ord := w.ord
  base x := !w.base x
  children := w.children
  fanoutBound := w.fanoutBound
  children_lt := w.children_lt
  children_length_le := w.children_length_le
  base_correct x hx := by simp [w.base_correct x hx]
  disj_correct x hx := by
    have hc := w.conj_correct x hx
    constructor
    · intro hnot
      by_contra hno
      have hall : ∀ y ∈ w.children x, L y = true := by
        intro y hy
        cases hLy : L y with
        | true => rfl
        | false => exact False.elim (hno ⟨y, hy, by simp [hLy]⟩)
      have hLxt := hc.mpr hall
      simp [hLxt] at hnot
    · rintro ⟨y, hy, hny⟩
      cases hLx : L x with
      | false => rfl
      | true =>
        have hLy := hc.mp hLx y hy
        simp [hLy] at hny

/-- Exact duality: `L` is disjunctively self-reducible iff its complement `!L` is conjunctively
self-reducible. -/
theorem disj_compl_iff_conj (L : Word → Bool) :
    IsDisjSelfRed L ↔ IsConjSelfRed (fun x => !L x) := by
  constructor
  · rintro ⟨w⟩; exact ⟨w.toConjCompl⟩
  · rintro ⟨w⟩
    have heq : (fun x => !(!L x)) = L := funext (fun x => Bool.not_not (L x))
    exact ⟨heq ▸ w.toDisjCompl⟩

/-- Exact dual form: `L` is conjunctively self-reducible iff `!L` is disjunctively
self-reducible. -/
theorem conj_compl_iff_disj (L : Word → Bool) :
    IsConjSelfRed L ↔ IsDisjSelfRed (fun x => !L x) := by
  have h := disj_compl_iff_conj (fun x => !L x)
  have heq : (fun x => !(!L x)) = L := funext (fun x => Bool.not_not (L x))
  rw [heq] at h
  exact h.symm

/-- Every disjunctive self-reduction compiles to a Turing self-reduction with the same order and
query depth bounded by fan-out. -/
def DisjSelfRedWitness.toTuring {L : Word → Bool} (w : DisjSelfRedWitness L) :
    TuringSelfRedWitness L where
  ord := w.ord
  tree x :=
    if (w.children x).isEmpty then .leaf (w.base x)
    else QueryTree.disjTree false (w.children x)
  queryDepthBound := w.fanoutBound
  queries_lt x q hq := by
    by_cases he : (w.children x).isEmpty
    · simp [he, QueryTree.queries] at hq
    · simp only [he, Bool.false_eq_true, ↓reduceIte, QueryTree.queries_disjTree] at hq
      exact w.children_lt x q hq
  depth_le x := by
    by_cases he : (w.children x).isEmpty
    · simp [he, QueryTree.depth]
    · simp only [he, Bool.false_eq_true, ↓reduceIte, QueryTree.depth_disjTree]
      exact w.children_length_le x
  correct x := by
    by_cases he : w.children x = []
    · simp [he, QueryTree.eval, w.base_correct x he]
    · have his : (w.children x).isEmpty = false := List.isEmpty_eq_false_iff.mpr he
      simp only [his, Bool.false_eq_true, ↓reduceIte, QueryTree.eval_disjTree, Bool.or_false]
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true, ← w.disj_correct x he]

/-- Disjunctive self-reducibility implies general Turing self-reducibility. -/
theorem disj_to_turing {L : Word → Bool} : IsDisjSelfRed L → IsTuringSelfRed L
  | ⟨w⟩ => ⟨w.toTuring⟩

/-- Every conjunctive self-reduction compiles to a Turing self-reduction with the same order and
query depth bounded by fan-out. -/
def ConjSelfRedWitness.toTuring {L : Word → Bool} (w : ConjSelfRedWitness L) :
    TuringSelfRedWitness L where
  ord := w.ord
  tree x :=
    if (w.children x).isEmpty then .leaf (w.base x)
    else QueryTree.conjTree true (w.children x)
  queryDepthBound := w.fanoutBound
  queries_lt x q hq := by
    by_cases he : (w.children x).isEmpty
    · simp [he, QueryTree.queries] at hq
    · simp only [he, Bool.false_eq_true, ↓reduceIte, QueryTree.queries_conjTree] at hq
      exact w.children_lt x q hq
  depth_le x := by
    by_cases he : (w.children x).isEmpty
    · simp [he, QueryTree.depth]
    · simp only [he, Bool.false_eq_true, ↓reduceIte, QueryTree.depth_conjTree]
      exact w.children_length_le x
  correct x := by
    by_cases he : w.children x = []
    · simp [he, QueryTree.eval, w.base_correct x he]
    · have his : (w.children x).isEmpty = false := List.isEmpty_eq_false_iff.mpr he
      simp only [his, Bool.false_eq_true, ↓reduceIte, QueryTree.eval_conjTree, Bool.and_true]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, ← w.conj_correct x he]

/-- Conjunctive self-reducibility implies general Turing self-reducibility. -/
theorem conj_to_turing {L : Word → Bool} : IsConjSelfRed L → IsTuringSelfRed L
  | ⟨w⟩ => ⟨w.toTuring⟩

/-- Turing self-reducibility is closed under complement via `QueryTree.dual`. -/
def TuringSelfRedWitness.compl {L : Word → Bool} (w : TuringSelfRedWitness L) :
    TuringSelfRedWitness (fun x => !L x) where
  ord := w.ord
  tree x := (w.tree x).dual
  queryDepthBound := w.queryDepthBound
  queries_lt x q hq := w.queries_lt x q ((QueryTree.mem_queries_dual q (w.tree x)).mp hq)
  depth_le x := by rw [QueryTree.depth_dual]; exact w.depth_le x
  correct x := by rw [QueryTree.eval_dual, w.correct x]

/-- Complement closure of general Turing self-reducibility. -/
theorem turingSelfRed_compl {L : Word → Bool} :
    IsTuringSelfRed L → IsTuringSelfRed (fun x => !L x)
  | ⟨w⟩ => ⟨w.compl⟩

/-- Any Turing self-reduction whose order refines `wordLt` (in particular any length-decreasing
self-reduction) is word-decreasing (`w-d`) self-reducible. -/
def TuringSelfRedWitness.toWordDec {L : Word → Bool} (w : TuringSelfRedWitness L)
    (href : ∀ {y x : Word}, w.ord.lt y x → wordLt y x = true) :
    WordDecSelfRedWitness L where
  tree := w.tree
  queryDepthBound := w.queryDepthBound
  queries_wordLt x q hq := href (w.queries_lt x q hq)
  depth_le := w.depth_le
  correct := w.correct

/-- Every strictly length-decreasing Turing self-reducible language is `w-d` self-reducible. -/
theorem lengthTuring_to_wordDec {L : Word → Bool} (w : TuringSelfRedWitness L)
    (hord : w.ord = lengthOrder) : IsWordDecSelfRed L := by
  refine ⟨w.toWordDec ?_⟩
  intro y x hlt
  rw [hord] at hlt
  exact length_lt_imp_wordLt hlt

/-- Any directly evaluated language `L` admits a trivial depth-0 disjunctive self-reduction
(with empty child lists and `base := L`), useful for regular/base languages. -/
def trivialDisjSelfRed (L : Word → Bool) : DisjSelfRedWitness L where
  ord := lengthOrder
  base := L
  children _ := []
  fanoutBound := ⟨0, 0⟩
  children_lt _ _ h := by cases h
  children_length_le _ := Nat.zero_le _
  base_correct _ _ := rfl
  disj_correct _ h := False.elim (h rfl)

/-! ## Section 4: Concrete Instantiations — `SAT`, `UNSAT`, `TAUT`, and `QBF` -/

/-- Disjunctive children of a binary word under the `SAT` self-reduction: valid formulas with
`n + 1` variables branch to their two variable-0 restrictions; 0-variable and malformed words are
leaves. -/
def satChildren (x : Word) : List Word :=
  match decodeFormula x with
  | some ⟨_ + 1, f⟩ => [encodeFormula (f.restrict false), encodeFormula (f.restrict true)]
  | _ => []

/-- Direct leaf evaluator for `SAT`: evaluates closed (`0`-variable) formulas and rejects
non-leaf or malformed words. -/
def satBase (x : Word) : Bool :=
  match decodeFormula x with
  | some ⟨0, f⟩ => f.eval Fin.elim0
  | _ => false

/-- Concrete length-decreasing disjunctive self-reduction witness for `SAT`
(`PNP.SATCertificate.satWord`). -/
def satDisjSelfRed : DisjSelfRedWitness satWord where
  ord := lengthOrder
  base := satBase
  children := satChildren
  fanoutBound := ⟨0, 2⟩
  children_lt x y hy := by
    unfold satChildren at hy
    rcases hd : decodeFormula x with _ | ⟨n, f⟩
    · simp [hd] at hy
    · cases n with
      | zero => simp [hd] at hy
      | succ k =>
        have hx := decodeFormula_sound hd
        simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hx]
        rcases hy with rfl | rfl
        · exact encodeFormula_restrict_length_lt f false
        · exact encodeFormula_restrict_length_lt f true
  children_length_le x := by
    unfold satChildren PolyBound.eval
    rcases decodeFormula x with _ | ⟨_ | _, _⟩ <;> simp
  base_correct x hx := by
    unfold satChildren at hx
    unfold satWord satBase
    rcases hd : decodeFormula x with _ | ⟨n, f⟩
    · simp
    · cases n with
      | zero => simp [FiniteSearch.sat]
      | succ k => simp [hd] at hx
  disj_correct x hx := by
    unfold satChildren at hx ⊢
    rcases hd : decodeFormula x with _ | ⟨n, f⟩
    · simp [hd] at hx
    · cases n with
      | zero => simp [hd] at hx
      | succ k =>
        have hx' : satWord x = FiniteSearch.sat f := by simp [satWord, hd]
        rw [hx']
        simp only [FiniteSearch.sat, Bool.or_eq_true, List.mem_cons, List.not_mem_nil,
          or_false, exists_eq_or_imp, exists_eq_left, satWord_encodeFormula]

/-- **`SAT` is disjunctively self-reducible (`IsDisjSelfRed satWord`).** -/
theorem sat_isDisjSelfRed : IsDisjSelfRed satWord :=
  ⟨satDisjSelfRed⟩

/-- **`SAT` is Turing self-reducible.** -/
theorem sat_isTuringSelfRed : IsTuringSelfRed satWord :=
  disj_to_turing sat_isDisjSelfRed

/-- **`SAT` is word-decreasing (`w-d`) self-reducible.** -/
theorem sat_isWordDecSelfRed : IsWordDecSelfRed satWord :=
  lengthTuring_to_wordDec satDisjSelfRed.toTuring rfl

/-- Raw-word `UNSAT`: accepts strictly well-formed binary formula encodings that are unsatisfiable
(malformed words are rejected). -/
def unsatWord (x : Word) : Bool :=
  match decodeFormula x with
  | none => false
  | some ⟨_, f⟩ => !FiniteSearch.sat f

/-- `unsatWord` evaluated on `encodeFormula f` equals `!sat f`. -/
@[simp] theorem unsatWord_encodeFormula {n : ℕ} (f : Formula n) :
    unsatWord (encodeFormula f) = !FiniteSearch.sat f := by
  simp [unsatWord]

/-- Direct leaf evaluator for `UNSAT`. -/
def unsatBase (x : Word) : Bool :=
  match decodeFormula x with
  | some ⟨0, f⟩ => !(f.eval Fin.elim0)
  | _ => false

/-- Concrete length-decreasing conjunctive self-reduction witness for `UNSAT` (`unsatWord`). -/
def unsatConjSelfRed : ConjSelfRedWitness unsatWord where
  ord := lengthOrder
  base := unsatBase
  children := satChildren
  fanoutBound := ⟨0, 2⟩
  children_lt := satDisjSelfRed.children_lt
  children_length_le := satDisjSelfRed.children_length_le
  base_correct x hx := by
    unfold satChildren at hx
    unfold unsatWord unsatBase
    rcases hd : decodeFormula x with _ | ⟨n, f⟩
    · simp
    · cases n with
      | zero => simp [FiniteSearch.sat]
      | succ k => simp [hd] at hx
  conj_correct x hx := by
    unfold satChildren at hx ⊢
    rcases hd : decodeFormula x with _ | ⟨n, f⟩
    · simp [hd] at hx
    · cases n with
      | zero => simp [hd] at hx
      | succ k =>
        have hx' : unsatWord x = !FiniteSearch.sat f := by simp [unsatWord, hd]
        rw [hx']
        simp only [FiniteSearch.sat, Bool.not_or, Bool.and_eq_true, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, unsatWord_encodeFormula]

/-- **`UNSAT` (valid unsatisfiable formulas) is conjunctively self-reducible.** -/
theorem unsat_isConjSelfRed : IsConjSelfRed unsatWord :=
  ⟨unsatConjSelfRed⟩

/-- Exhaustive propositional tautology decider (`true` iff `f` holds under all assignments). -/
def taut : {n : ℕ} → Formula n → Bool
  | 0, f => f.eval Fin.elim0
  | _ + 1, f => taut (f.restrict false) && taut (f.restrict true)

/-- `taut f = true` iff `f` evaluates to `true` under every truth assignment. -/
theorem taut_iff_forall_eval {n : ℕ} (f : Formula n) :
    taut f = true ↔ ∀ a : Assignment n, f.eval a = true := by
  induction n with
  | zero =>
    constructor
    · intro h a
      have ha : a = Fin.elim0 := funext (fun i => Fin.elim0 i)
      simpa [taut, ha] using h
    · intro h
      exact h Fin.elim0
  | succ n ih =>
    simp only [taut, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h1⟩ a
      have hext : extend (a 0) (fun i => a i.succ) = a :=
        funext (fun i => Fin.cases rfl (fun _ => rfl) i)
      rw [← hext, ← Formula.eval_restrict]
      cases a 0
      · exact h0 _
      · exact h1 _
    · intro hall
      exact ⟨fun a => by rw [Formula.eval_restrict]; exact hall _,
             fun a => by rw [Formula.eval_restrict]; exact hall _⟩

/-- Raw-word `TAUT`: accepts strictly well-formed binary encodings of tautologies. -/
def tautWord (x : Word) : Bool :=
  match decodeFormula x with
  | none => false
  | some ⟨_, f⟩ => taut f

/-- `tautWord` evaluated on `encodeFormula f` equals `taut f`. -/
@[simp] theorem tautWord_encodeFormula {n : ℕ} (f : Formula n) :
    tautWord (encodeFormula f) = taut f := by
  simp [tautWord]

/-- Concrete length-decreasing conjunctive self-reduction witness for `TAUT` (`tautWord`). -/
def tautConjSelfRed : ConjSelfRedWitness tautWord where
  ord := lengthOrder
  base := satBase
  children := satChildren
  fanoutBound := ⟨0, 2⟩
  children_lt := satDisjSelfRed.children_lt
  children_length_le := satDisjSelfRed.children_length_le
  base_correct x hx := by
    unfold satChildren at hx
    unfold tautWord satBase
    rcases hd : decodeFormula x with _ | ⟨n, f⟩
    · simp
    · cases n with
      | zero => simp [taut]
      | succ k => simp [hd] at hx
  conj_correct x hx := by
    unfold satChildren at hx ⊢
    rcases hd : decodeFormula x with _ | ⟨n, f⟩
    · simp [hd] at hx
    · cases n with
      | zero => simp [hd] at hx
      | succ k =>
        have hx' : tautWord x = taut f := by simp [tautWord, hd]
        rw [hx']
        simp only [taut, Bool.and_eq_true, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, tautWord_encodeFormula]

/-- **`TAUT` (valid propositional tautologies) is conjunctively self-reducible.** -/
theorem taut_isConjSelfRed : IsConjSelfRed tautWord :=
  ⟨tautConjSelfRed⟩

/-- The raw complement `!satWord` is conjunctively self-reducible via `disj_compl_iff_conj`. -/
theorem coSat_isConjSelfRed : IsConjSelfRed (fun x => !satWord x) :=
  (disj_compl_iff_conj satWord).mp sat_isDisjSelfRed

/-- Concrete 2-query adaptive tree for prenex `QBF` (`PNP.SelfReduciblePSPACE.qbfWord`):
existential quantifiers form a 2-child disjunctive tree, universal quantifiers form a 2-child
conjunctive tree, and closed/malformed instances return directly at a leaf. -/
def qbfTree (x : Word) : QueryTree :=
  match decodeQBF x with
  | none => .leaf false
  | some ⟨[], f⟩ => .leaf (f.eval Fin.elim0)
  | some ⟨true :: qs, f⟩ =>
      QueryTree.disjTree false [encodeQBF qs (f.restrict false), encodeQBF qs (f.restrict true)]
  | some ⟨false :: qs, f⟩ =>
      QueryTree.conjTree true [encodeQBF qs (f.restrict false), encodeQBF qs (f.restrict true)]

/-- Concrete length-decreasing Turing self-reduction witness for `TQBF`
(`PNP.SelfReduciblePSPACE.qbfWord`). -/
def qbfTuringSelfRed : TuringSelfRedWitness qbfWord where
  ord := lengthOrder
  tree := qbfTree
  queryDepthBound := ⟨0, 2⟩
  queries_lt x q hq := by
    unfold qbfTree at hq
    rcases hd : decodeQBF x with _ | ⟨qs, f⟩
    · simp [hd, QueryTree.queries] at hq
    · cases qs with
      | nil => simp [hd, QueryTree.queries] at hq
      | cons b qs' =>
        have hx := decodeQBF_sound hd
        rw [hx]
        cases b
        · simp only [hd, QueryTree.queries_conjTree, List.mem_cons, List.not_mem_nil,
            or_false] at hq
          rcases hq with rfl | rfl
          · exact encodeQBF_restrict_length_lt false qs' f false
          · exact encodeQBF_restrict_length_lt false qs' f true
        · simp only [hd, QueryTree.queries_disjTree, List.mem_cons, List.not_mem_nil,
            or_false] at hq
          rcases hq with rfl | rfl
          · exact encodeQBF_restrict_length_lt true qs' f false
          · exact encodeQBF_restrict_length_lt true qs' f true
  depth_le x := by
    unfold qbfTree PolyBound.eval
    rcases decodeQBF x with _ | ⟨qs, f⟩
    · simp [QueryTree.depth]
    · cases qs with
      | nil => simp [QueryTree.depth]
      | cons b _ =>
        cases b <;> simp [QueryTree.depth_conjTree, QueryTree.depth_disjTree]
  correct x := by
    unfold qbfTree
    rcases hd : decodeQBF x with _ | ⟨qs, f⟩
    · simp [qbfWord, hd, QueryTree.eval]
    · cases qs with
      | nil => simp [qbfWord, hd, QueryTree.eval, evalQBF]
      | cons b qs' =>
        have hx' : qbfWord x = evalQBF (b :: qs') f := by simp [qbfWord, hd]
        rw [hx']
        cases b
        · simp [QueryTree.eval_conjTree, evalQBF, qbfWord_encode_eq_evalQBF]
        · simp [QueryTree.eval_disjTree, evalQBF, qbfWord_encode_eq_evalQBF]

/-- **`TQBF` (`PNP.SelfReduciblePSPACE.qbfWord`) is Turing self-reducible.** -/
theorem qbf_isTuringSelfRed : IsTuringSelfRed qbfWord :=
  ⟨qbfTuringSelfRed⟩

/-- **`TQBF` is word-decreasing (`w-d`) self-reducible.** -/
theorem qbf_isWordDecSelfRed : IsWordDecSelfRed qbfWord :=
  lengthTuring_to_wordDec qbfTuringSelfRed rfl

/-! ## Section 5: Bounded-Depth Recursive Evaluation (`PSPACE`) & Unique Fixed-Point Self-Checking -/

/-- Explicit depth-bounded recursive evaluator for any Turing self-reduction witness `w`:
at recursion budget `d + 1`, evaluates `w.tree x` by recursively evaluating each queried
sub-instance at budget `d`; at budget `0`, answers without recursion. -/
def evalTuringSelfRed {L : Word → Bool} (w : TuringSelfRedWitness L) : ℕ → Word → Bool
  | 0, x => (w.tree x).eval (fun _ => false)
  | d + 1, x => (w.tree x).eval (evalTuringSelfRed w d)

/-- Soundness of `evalTuringSelfRed`: whenever the recursion budget `d` is at least `w.ord.rank x`,
`evalTuringSelfRed w d x` computes `L x` exactly. -/
theorem evalTuringSelfRed_eq_of_rank_le {L : Word → Bool} (w : TuringSelfRedWitness L) :
    ∀ (d : ℕ) (x : Word), w.ord.rank x ≤ d → evalTuringSelfRed w d x = L x
  | 0, x, hrank => by
    have hnil : (w.tree x).queries = [] := by
      cases hq : (w.tree x).queries with
      | nil => rfl
      | cons q qs =>
        have hlt := w.ord.rank_lt (w.queries_lt x q (by rw [hq]; exact List.mem_cons_self ..))
        omega
    calc
      evalTuringSelfRed w 0 x = (w.tree x).eval (fun _ => false) := rfl
      _ = (w.tree x).eval L := QueryTree.eval_of_queries_nil (w.tree x) hnil _ _
      _ = L x := w.correct x
  | d + 1, x, hrank => by
    calc
      evalTuringSelfRed w (d + 1) x = (w.tree x).eval (evalTuringSelfRed w d) := rfl
      _ = (w.tree x).eval L := by
        refine QueryTree.eval_congr (w.tree x) fun q hq => ?_
        have hlt := w.ord.rank_lt (w.queries_lt x q hq)
        exact evalTuringSelfRed_eq_of_rank_le w d q (by omega)
      _ = L x := w.correct x

/-- **Self-Reducible Membership in Polynomial-Depth Evaluation (`PSPACE`):**
Every Turing self-reducible language `L` is decided on every input `x` by `evalTuringSelfRed`
at explicit polynomial recursion depth `w.ord.depthBound.eval x.length`. -/
theorem turingSelfRed_in_boundedDepthEval {L : Word → Bool} (w : TuringSelfRedWitness L)
    (x : Word) :
    evalTuringSelfRed w (w.ord.depthBound.eval x.length) x = L x :=
  evalTuringSelfRed_eq_of_rank_le w (w.ord.depthBound.eval x.length) x (w.ord.rank_le x)

/-- Inductive trace of all recursive call frames `(stackDepth, currentWord)` visited by
`evalTuringSelfRed w d root`. -/
inductive TSREvalCalls {L : Word → Bool} (w : TuringSelfRedWitness L) :
    ℕ → Word → ℕ → Word → Prop where
  -- Initial root call at stack depth `0`.
  | root (d : ℕ) (x : Word) : TSREvalCalls w d x 0 x
  -- Recursive call from `y` at stack depth `s` to a queried sub-instance `q ∈ (w.tree y).queries`
  -- at stack depth `s + 1`, within budget `d`.
  | step {d : ℕ} {x y q : Word} {s : ℕ}
      (hprev : TSREvalCalls w d x s y)
      (hdepth : s < d)
      (hq : q ∈ (w.tree y).queries) :
      TSREvalCalls w d x (s + 1) q

/-- Every recursive call frame of `evalTuringSelfRed w d root` has stack depth `s ≤ d` and rank
strictly decreasing by `s` (`w.ord.rank cur + s ≤ w.ord.rank root`). -/
theorem TSREvalCalls_bounds {L : Word → Bool} (w : TuringSelfRedWitness L)
    {d s : ℕ} {root cur : Word} (h : TSREvalCalls w d root s cur) :
    s ≤ d ∧ w.ord.rank cur + s ≤ w.ord.rank root := by
  induction h with
  | root => exact ⟨Nat.zero_le _, by omega⟩
  | step _ hdepth hq ih =>
    have hlt := w.ord.rank_lt (w.queries_lt _ _ hq)
    exact ⟨by omega, by omega⟩

/-- For any length-nonincreasing Turing self-reduction (including `SAT`, `UNSAT`, `TAUT`, and
`QBF`), every recursive call frame holds a word of length at most `root.length` at stack depth
at most `w.ord.depthBound.eval root.length` (giving explicit polynomial working space). -/
theorem TSREvalCalls_length_le {L : Word → Bool} (w : TuringSelfRedWitness L)
    (hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length)
    {d s : ℕ} {root cur : Word} (h : TSREvalCalls w d root s cur) :
    cur.length ≤ root.length := by
  induction h with
  | root => exact Nat.le_refl _
  | step _ _ hq ih => exact Nat.le_trans (hlen _ _ hq) ih

/-- **Unique Fixed-Point Local Self-Checking for Turing Self-Reducible Languages:**
A candidate oracle `cand` satisfies the local query-tree consistency equation at every word `x`
if and only if `cand` equals `L` everywhere. -/
theorem turingSelfRed_localCheck_iff_correct {L : Word → Bool} (w : TuringSelfRedWitness L)
    (cand : Word → Bool) :
    (∀ x : Word, (w.tree x).eval cand = cand x) ↔ (∀ x : Word, cand x = L x) := by
  constructor
  · intro hcheck x
    refine WellFounded.induction w.ord.wf (C := fun y => cand y = L y) x (fun y ih => ?_)
    have heq : (w.tree y).eval cand = (w.tree y).eval L :=
      QueryTree.eval_congr (w.tree y) (fun q hq => ih q (w.queries_lt y q hq))
    rw [← hcheck y, heq, w.correct y]
  · intro hcorr x
    have heq : (w.tree x).eval cand = (w.tree x).eval L :=
      QueryTree.eval_congr (w.tree x) (fun q _ => hcorr q)
    rw [heq, w.correct x, hcorr x]

/-- **Length-Bounded Downward Self-Checking (`|x| ≤ N`):**
For any length-nonincreasing Turing self-reduction witness `w`, passing the local query-tree check
on all words of length `≤ N` is equivalent to computing `L` exactly on all words of length `≤ N`. -/
theorem turingSelfRed_localCheck_le_iff_correct {L : Word → Bool} (w : TuringSelfRedWitness L)
    (hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length) (N : ℕ) (cand : Word → Bool) :
    (∀ x : Word, x.length ≤ N → (w.tree x).eval cand = cand x) ↔
      (∀ x : Word, x.length ≤ N → cand x = L x) := by
  constructor
  · intro hcheck x
    refine WellFounded.induction w.ord.wf (C := fun y => y.length ≤ N → cand y = L y) x
      (fun y ih hyN => ?_)
    have heq : (w.tree y).eval cand = (w.tree y).eval L :=
      QueryTree.eval_congr (w.tree y) fun q hq =>
        ih q (w.queries_lt y q hq) (Nat.le_trans (hlen y q hq) hyN)
    rw [← hcheck y hyN, heq, w.correct y]
  · intro hcorr x hxN
    have heq : (w.tree x).eval cand = (w.tree x).eval L :=
      QueryTree.eval_congr (w.tree x) fun q hq =>
        hcorr q (Nat.le_trans (hlen x q hq) hxN)
    rw [heq, w.correct x, hcorr x hxN]

/-- **Unique Fixed-Point Local Self-Checking for Word-Decreasing (`w-d`) Self-Reducible Languages:**
Well-foundedness of `wordLt` guarantees that local consistency fixes `cand = L` uniquely. -/
theorem wordDec_localCheck_iff_correct {L : Word → Bool} (w : WordDecSelfRedWitness L)
    (cand : Word → Bool) :
    (∀ x : Word, (w.tree x).eval cand = cand x) ↔ (∀ x : Word, cand x = L x) := by
  constructor
  · intro hcheck x
    refine WellFounded.induction wordLt_wf (C := fun y => cand y = L y) x (fun y ih => ?_)
    have heq : (w.tree y).eval cand = (w.tree y).eval L :=
      QueryTree.eval_congr (w.tree y) (fun q hq => ih q (w.queries_wordLt y q hq))
    rw [← hcheck y, heq, w.correct y]
  · intro hcorr x
    have heq : (w.tree x).eval cand = (w.tree x).eval L :=
      QueryTree.eval_congr (w.tree x) (fun q _ => hcorr q)
    rw [heq, w.correct x, hcorr x]

end PNP.Ko83SelfReducibilityCore
