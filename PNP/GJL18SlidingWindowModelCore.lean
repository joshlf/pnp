/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import PNP.CS63DyckAndCFGCore
import PNP.Greib65CFGAndLeftRecCore
import PNP.Greib65GreibachTransformCore
import PNP.Moore56SequentialMachineCore
import PNP.Parikh66CFGSemilinearCore
import PNP.RS59FiniteAutomataCore

/-!
# Sliding-Window Streaming Models, Suffix Testability, Grammar Bridges, and Arrangements

This module lays the formal-language and streaming-complexity foundations for our formalization of:

- Moses Ganardi, Artur Jeż, and Markus Lohrey, *"Sliding Windows over Context-Free Languages"*,
  in *43rd International Symposium on Mathematical Foundations of Computer Science (MFCS 2018)*,
  *LIPIcs* Vol. 117, Art. 15, pp. 15:1–15:15 (2018), `doi:10.4230/LIPIcs.MFCS.2018.15`.

## Main Definitions and Results

1. **Streaming Algorithms and Shortlex Bit-String Encodings (`Section 1`):** Deterministic
   (possibly infinite-state) streaming algorithms `StreamAlg`, injective shortlex bit-string
   encoding `shortlexEncode` / `ofPosBits` proving exact capacity `a ≤ 2^(B+1) - 1 ↔ Nat.log 2 a ≤ B`,
   and pure-`ℕ` asymptotic predicates `IsLittleO`, `Log2MinusOmega1`, `IsBigO`, `IsBigOmega`,
   `IsTheta`.
2. **Fixed-Size Sliding Windows (`Section 2`):** Active window `lastN`, padded language
   `fixedLang`, Myhill–Nerode minimal DFA `fixedMinDFA`, optimal space complexity
   `FL a₀ L n = Nat.log 2 (fixedMinStates a₀ L n)`, exact optimality (`fixedWindow_optimal`),
   complement invariance (`FL_compl`), trivial linear upper bound, and the non-monotonicity
   witness `L = { a u | u ∈ {a, b}^*, |u| odd }`.
3. **Variable-Size Sliding Windows and `Lemma 1` (`Section 3`):** Extended alphabet `Option Σ`
   (`none = ↓`), active window `wnd`, `BoundedStream`, Myhill–Nerode shell enumeration proving
   **Lemma 1** (`gjl18_lemma1_optimal_var_alg`: existence of a single space-optimal variable-size
   algorithm achieving `VL L n`), monotonicity of `VL`, complement invariance (`VL_compl`), and
   `FL a₀ L n ≤ VL L n` (`FL_le_VL`).
4. **Suffix Testability, `Lemma 5`, and `Theorem 3` (`Section 4`):** Definitions of
   `IsSuffixTestable`, `IsSuffixDefinable`, `IsPrefixTestable`, `IsPrefixDefinable`, and
   `IsLengthLang`; exact Boolean-combination equivalence for `IsSuffixTestable`; inline proof of
   **Lemma 5** via Perles–Rabin–Shamir ascending coarsening (`card_relClasses_lt_of_strict_refines`),
   sharpening `|Q|` to `|Q| - 1`; and **Theorem 3** (`gjl18_theorem3_suffix_definable`).
5. **Grammar and Automaton Bridges (`Section 5`):** Exact conversions between `CS63CFG`,
   `GreibCFG`, and `ParikhCFG`, closure of `IsCFL` under reversal (`isCFL_rev`) and left
   quotients (`isCFL_leftQuot` via `toGNF2`), and the `RS59DFA ↔ DFA` bridge.
6. **Section 5 Language `L5`, `3^k`-Arrangements, and `Lemma 12` (`Section 6`):** Explicit
   language `L5 = { a b^k a v | |v| ≤ k } ∪ a b^*`, inductive arrangement family `Arr k` of size
   `3^(k(k-1)/2)`, pairwise `↓`-distinguishability (`arr_distinguish`), and **Lemma 12**
   (`gjl18_lemma12_VL_lower_bound`: `VL L5 n ∈ Ω((log n)^2)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.GJL18SlidingWindowModelCore

open PNP.CS63DyckAndCFGCore
open PNP.Greib65CFGAndLeftRecCore
open PNP.Greib65GreibachTransformCore
open PNP.Moore56SequentialMachineCore
open PNP.Parikh66CFGSemilinearCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Streaming Algorithms, Shortlex Encoding, and Pure-`ℕ` Asymptotics -/

/-- A deterministic (possibly infinite-state) Boolean streaming algorithm over alphabet `Σ`
equipped with an injective bit-string state encoding `enc`. -/
structure StreamAlg (α : Type) where
  -- Possibly infinite state set.
  State : Type
  -- Initial state.
  start : State
  -- Deterministic state transition function.
  step : State → α → State
  -- Acceptance predicate on states.
  accept : State → Prop
  -- Bit-string encoding of states.
  enc : State → List Bool
  -- Injectivity of state encoding.
  enc_injective : Function.Injective enc

namespace StreamAlg

variable {α : Type}

/-- Runs streaming algorithm `A` starting from state `q` along word `w`. -/
def evalFrom (A : StreamAlg α) : A.State → List α → A.State
  | q, [] => q
  | q, a :: w => A.evalFrom (A.step q a) w

/-- Runs streaming algorithm `A` from its start state on word `w`. -/
def eval (A : StreamAlg α) (w : List α) : A.State :=
  A.evalFrom A.start w

/-- Language accepted by streaming algorithm `A`. -/
def lang (A : StreamAlg α) : Set (List α) :=
  { w | A.accept (A.eval w) }

/-- Evaluating on the empty word leaves the state unchanged. -/
@[simp] theorem evalFrom_nil (A : StreamAlg α) (q : A.State) :
    A.evalFrom q [] = q := rfl

/-- Evaluating on `a :: w` steps once on `a` and continues on `w`. -/
@[simp] theorem evalFrom_cons (A : StreamAlg α) (q : A.State) (a : α) (w : List α) :
    A.evalFrom q (a :: w) = A.evalFrom (A.step q a) w := rfl

/-- Evaluating on a concatenation `u ++ v` composes `evalFrom`. -/
@[simp] theorem evalFrom_append (A : StreamAlg α) (q : A.State) (u v : List α) :
    A.evalFrom q (u ++ v) = A.evalFrom (A.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (A.step q a)

/-- Evaluating from start on `u ++ v` continues from `A.eval u`. -/
@[simp] theorem eval_append (A : StreamAlg α) (u v : List α) :
    A.eval (u ++ v) = A.evalFrom (A.eval u) v :=
  A.evalFrom_append A.start u v

/-- All prefixes of a list `w`, in increasing order. -/
def listPrefixes {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: w => [] :: (listPrefixes w).map (a :: ·)

/-- `u ∈ listPrefixes w ↔ u <+: w`. -/
theorem mem_listPrefixes_iff {α : Type} :
    ∀ (w u : List α), u ∈ listPrefixes w ↔ u <+: w
  | [], u => by
      simp [listPrefixes]
  | a :: w, u => by
      simp only [listPrefixes, List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨v, hv, rfl⟩)
        · exact List.nil_prefix
        · exact List.cons_prefix_cons.mpr ⟨rfl, (mem_listPrefixes_iff w v).mp hv⟩
      · intro hu
        cases u with
        | nil => exact Or.inl rfl
        | cons b u' =>
            obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
            exact Or.inr ⟨u', (mem_listPrefixes_iff w u').mpr hu', rfl⟩

/-- Maximum bit-string encoding length visited while processing prefixes of `w`. -/
def space (A : StreamAlg α) (w : List α) : ℕ :=
  ((listPrefixes w).map (fun u => (A.enc (A.eval u)).length)).foldr max 0

/-- Every prefix `u` of `w` has encoding length bounded by `A.space w`. -/
theorem enc_length_le_space (A : StreamAlg α) {u w : List α} (hu : u <+: w) :
    (A.enc (A.eval u)).length ≤ A.space w := by
  have hmem : (A.enc (A.eval u)).length ∈
      (listPrefixes w).map (fun v => (A.enc (A.eval v)).length) :=
    List.mem_map.mpr ⟨u, (mem_listPrefixes_iff w u).mpr hu, rfl⟩
  have hfold : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 := by
    intro xs
    induction xs with
    | nil => intro _ hx; cases hx
    | cons y ys ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact le_trans (ih x hx') (le_max_right _ _)
  exact hfold _ _ hmem

/-- If every prefix `u` of `w` has encoding length `≤ B`, then `A.space w ≤ B`. -/
theorem space_le_of_prefixes (A : StreamAlg α) (w : List α) (B : ℕ)
    (h : ∀ u, u <+: w → (A.enc (A.eval u)).length ≤ B) :
    A.space w ≤ B := by
  have hfold : ∀ (xs : List ℕ), (∀ x ∈ xs, x ≤ B) → xs.foldr max 0 ≤ B := by
    intro xs
    induction xs with
    | nil => intro _; exact Nat.zero_le B
    | cons y ys ih =>
        intro hxs
        exact max_le (hxs y (List.mem_cons_self ..))
          (ih fun x hx => hxs x (List.mem_cons_of_mem _ hx))
  apply hfold
  intro x hx
  rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
  exact h u ((mem_listPrefixes_iff w u).mp hu)

end StreamAlg

/-- Binary bits below the leading `1` bit of a positive integer `n ≥ 1` (LSB-first). -/
def posBits (n : ℕ) : List Bool :=
  if h : 2 ≤ n then
    (decide (n % 2 = 1)) :: posBits (n / 2)
  else
    []
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

/-- Inverse of `posBits`: reconstructs the positive integer with leading `1` bit above `bs`. -/
def ofPosBits : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * ofPosBits bs + if b then 1 else 0

/-- `ofPosBits` is always at least `1`. -/
theorem one_le_ofPosBits (bs : List Bool) : 1 ≤ ofPosBits bs := by
  induction bs with
  | nil => simp [ofPosBits]
  | cons b bs ih => simp [ofPosBits]; omega

/-- Upper bound `ofPosBits bs < 2 ^ (bs.length + 1)`. -/
theorem ofPosBits_lt_two_pow (bs : List Bool) : ofPosBits bs < 2 ^ (bs.length + 1) := by
  induction bs with
  | nil => simp [ofPosBits]
  | cons b bs ih =>
      simp only [ofPosBits, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

/-- `ofPosBits` is a left inverse to `posBits` on positive naturals. -/
theorem ofPosBits_posBits : ∀ n : ℕ, 1 ≤ n → ofPosBits (posBits n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      rw [posBits]
      split_ifs with h2
      · have hdiv_pos : 1 ≤ n / 2 := by omega
        have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
        simp only [ofPosBits, ih (n / 2) hdiv_lt hdiv_pos]
        by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega
      · have h1 : n = 1 := by omega
        subst h1
        rfl

/-- `posBits` is a left inverse to `ofPosBits` on all bit strings. -/
theorem posBits_ofPosBits (bs : List Bool) : posBits (ofPosBits bs) = bs := by
  induction bs with
  | nil =>
      rw [ofPosBits, posBits]
      simp
  | cons b bs ih =>
      have hpos : 1 ≤ ofPosBits bs := one_le_ofPosBits bs
      have h2 : 2 ≤ ofPosBits (b :: bs) := by
        simp only [ofPosBits]
        cases b <;> simp <;> omega
      rw [posBits, dite_eq_left_iff.mpr (fun h => absurd h2 h)]
      have hdiv : ofPosBits (b :: bs) / 2 = ofPosBits bs := by
        simp only [ofPosBits]
        cases b
        · simp
        · simp; omega
      have hmod : decide (ofPosBits (b :: bs) % 2 = 1) = b := by
        simp only [ofPosBits]
        cases b <;> simp
      rw [hmod, hdiv, ih]

/-- The length of `posBits n` is exact `Nat.log 2 n` for `n ≥ 1`. -/
theorem posBits_length : ∀ n : ℕ, 1 ≤ n → (posBits n).length = Nat.log 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      rw [posBits]
      split_ifs with h2
      · have hdiv_pos : 1 ≤ n / 2 := by omega
        have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
        simp only [List.length_cons, ih (n / 2) hdiv_lt hdiv_pos]
        rw [Nat.log_of_one_lt_of_le (by omega) h2]
      · have h1 : n = 1 := by omega
        subst h1
        simp

/-- Shortlex encoding of natural numbers as variable-length bit strings: `0 ↦ []`, `1 ↦ [0]`,
`2 ↦ [1]`, `3 ↦ [0, 0]`, etc. -/
def shortlexEncode (m : ℕ) : List Bool :=
  posBits (m + 1)

/-- `shortlexEncode` is injective. -/
theorem shortlexEncode_injective : Function.Injective shortlexEncode := by
  intro m₁ m₂ h
  have h1 := congrArg ofPosBits h
  rw [shortlexEncode, shortlexEncode, ofPosBits_posBits _ (by omega),
    ofPosBits_posBits _ (by omega)] at h1
  omega

/-- Exact length of `shortlexEncode m` is `Nat.log 2 (m + 1)`. -/
theorem shortlexEncode_length (m : ℕ) : (shortlexEncode m).length = Nat.log 2 (m + 1) :=
  posBits_length (m + 1) (by omega)

/-- Exact capacity equivalence: `a ≤ 2^(B+1) - 1 ↔ Nat.log 2 a ≤ B` for every `a ≥ 1`. -/
theorem le_two_pow_succ_sub_one_iff_log_le {a B : ℕ} (ha : 1 ≤ a) :
    a ≤ 2 ^ (B + 1) - 1 ↔ Nat.log 2 a ≤ B := by
  have hpow : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by omega)
  constructor
  · intro h
    have hlt : a < 2 ^ (B + 1) := by omega
    have hlog := (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (by omega : a ≠ 0)).mpr hlt
    omega
  · intro h
    have hlt : Nat.log 2 a < B + 1 := by omega
    have hpowlt := (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (by omega : a ≠ 0)).mp hlt
    omega

/-- In particular, every `a ≥ 1` satisfies `a ≤ 2 ^ (Nat.log 2 a + 1) - 1`. -/
theorem le_two_pow_log_succ_sub_one {a : ℕ} (ha : 1 ≤ a) :
    a ≤ 2 ^ (Nat.log 2 a + 1) - 1 :=
  (le_two_pow_succ_sub_one_iff_log_le ha).mpr le_rfl

/-- Any type injecting into `{ bs : List Bool // bs.length ≤ B }` has cardinality
at most `2 ^ (B + 1) - 1`. -/
theorem card_le_of_inj_bitstrings {α : Type} [Fintype α] (B : ℕ)
    (f : α → List Bool) (hinj : Function.Injective f) (hlen : ∀ x, (f x).length ≤ B) :
    Fintype.card α ≤ 2 ^ (B + 1) - 1 := by
  have hpow : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by omega)
  let g : α → Fin (2 ^ (B + 1) - 1) := fun x =>
    ⟨ofPosBits (f x) - 1, by
      have h1 := one_le_ofPosBits (f x)
      have h2 := ofPosBits_lt_two_pow (f x)
      have h3 : 2 ^ ((f x).length + 1) ≤ 2 ^ (B + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hlen x) 1)
      omega⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    have hval : ofPosBits (f x) - 1 = ofPosBits (f y) - 1 := congrArg Fin.val hxy
    have h1x := one_le_ofPosBits (f x)
    have h1y := one_le_ofPosBits (f y)
    have heq : ofPosBits (f x) = ofPosBits (f y) := by omega
    have hpb := congrArg posBits heq
    rw [posBits_ofPosBits, posBits_ofPosBits] at hpb
    exact hinj hpb
  simpa using Fintype.card_le_of_injective g hginj

/-- Pure-`ℕ` `o(n)` predicate: `f(n) ∈ o(n)` iff `∀ c > 0, ∃ N, ∀ n ≥ N, c * f n ≤ n`. -/
def IsLittleO (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ N : ℕ, ∀ n ≥ N, c * f n ≤ n

/-- Pure-`ℕ` `f(n) ∈ o(g(n))` predicate: `∀ c > 0, ∃ N, ∀ n ≥ N, c * f n ≤ g n`. -/
def IsLittleOOf (f g : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ N : ℕ, ∀ n ≥ N, c * f n ≤ g n

/-- Pure-`ℕ` `f(n) ∈ log₂(n) - ω(1)` predicate: `∀ c, ∃ N, ∀ n ≥ N, f n + c ≤ Nat.log 2 n`. -/
def Log2MinusOmega1 (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, f n + c ≤ Nat.log 2 n

/-- Pure-`ℕ` `O(g)` predicate with additive constant: `∃ C N, ∀ n ≥ N, f n ≤ C * g n + C`. -/
def IsBigO (f g : ℕ → ℕ) : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, f n ≤ C * g n + C

/-- Pure-`ℕ` multiplicative `Ω(g)` predicate: `∃ C > 0, ∃ N, ∀ n ≥ N, g n ≤ C * f n`. -/
def IsBigOmega (f g : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, g n ≤ C * f n

/-- Pure-`ℕ` `Θ(g)` predicate: both `IsBigO f g` and `IsBigOmega f g`. -/
def IsTheta (f g : ℕ → ℕ) : Prop :=
  IsBigO f g ∧ IsBigOmega f g

/-- `Log2MinusOmega1 f` implies `2 ^ (f n + 1) - 1 ∈ o(n)`. -/
theorem isLittleO_two_pow_of_log2MinusOmega1 {f : ℕ → ℕ} (hf : Log2MinusOmega1 f) :
    IsLittleO (fun n => 2 ^ (f n + 1) - 1) := by
  intro c hc
  obtain ⟨N, hN⟩ := hf (Nat.log 2 c + 2)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hlog : f n + (Nat.log 2 c + 2) ≤ Nat.log 2 n := hN n hnN
  have hc_lt : c < 2 ^ (Nat.log 2 c + 1) :=
    Nat.lt_pow_succ_log_self (by omega) c
  have hpow_le : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  calc
    c * (2 ^ (f n + 1) - 1)
        ≤ 2 ^ (Nat.log 2 c + 1) * 2 ^ (f n + 1) :=
          Nat.mul_le_mul (Nat.le_of_lt hc_lt) (Nat.sub_le _ _)
    _ = 2 ^ ((Nat.log 2 c + 1) + (f n + 1)) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ (f n + (Nat.log 2 c + 2)) := by congr 1; omega
    _ ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by omega) hlog
    _ ≤ n := hpow_le

/-! ## Section 2: Fixed-Size Sliding Windows (`lastN`, `fixedLang`, `FL`) -/

section FixedWindow

variable {α : Type}

/-- Active window of fixed size `n` at the right end of `w`, left-padded with `a₀` if `|w| < n`. -/
def lastN (a₀ : α) (n : ℕ) (w : List α) : List α :=
  if n ≤ w.length then
    w.drop (w.length - n)
  else
    List.replicate (n - w.length) a₀ ++ w

/-- `lastN a₀ n w` always has length `n`. -/
@[simp] theorem lastN_length (a₀ : α) (n : ℕ) (w : List α) :
    (lastN a₀ n w).length = n := by
  unfold lastN
  split_ifs with h
  · simp [List.length_drop]; omega
  · simp [List.length_append, List.length_replicate]; omega

/-- For a word `w` of exact length `n`, `lastN a₀ n w = w`. -/
theorem lastN_eq_self {a₀ : α} {n : ℕ} {w : List α} (hw : w.length = n) :
    lastN a₀ n w = w := by
  unfold lastN
  rw [ite_eq_left_iff.mpr (fun h => absurd (le_of_eq hw.symm) h), hw, Nat.sub_self, List.drop_zero]

/-- For a suffix `z` of length `n`, `lastN a₀ n (x ++ z) = z`. -/
theorem lastN_append_right_eq {a₀ : α} {n : ℕ} (x : List α) {z : List α} (hz : z.length = n) :
    lastN a₀ n (x ++ z) = z := by
  unfold lastN
  have hle : n ≤ (x ++ z).length := by simp [List.length_append, hz]
  rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
  have hsub : (x ++ z).length - n = x.length := by simp [List.length_append, hz]
  rw [hsub, List.drop_left]

/-- Fundamental window-composition identity: `lastN a₀ n (w ++ z) = lastN a₀ n (lastN a₀ n w ++ z)`. -/
theorem lastN_append_left (a₀ : α) (n : ℕ) (w z : List α) :
    lastN a₀ n (w ++ z) = lastN a₀ n (lastN a₀ n w ++ z) := by
  have hlen : (lastN a₀ n w ++ z).length = n + z.length := by
    simp [List.length_append]
  have hge : n ≤ (lastN a₀ n w ++ z).length := by omega
  have hrhs : lastN a₀ n (lastN a₀ n w ++ z) = (lastN a₀ n w ++ z).drop z.length := by
    let u := lastN a₀ n w
    have hu : u.length = n := lastN_length a₀ n w
    change lastN a₀ n (u ++ z) = (u ++ z).drop z.length
    unfold lastN
    have hge' : n ≤ (u ++ z).length := by simp [hu]
    rw [ite_eq_left_iff.mpr (fun h => absurd hge' h)]
    have hsub : (u ++ z).length - n = z.length := by simp [hu]
    rw [hsub]
  rw [hrhs]
  by_cases hzn : n ≤ z.length
  · have h1 : n ≤ (w ++ z).length := by simp [List.length_append]; omega
    have h2 : (lastN a₀ n w ++ z).drop z.length = z.drop (z.length - n) := by
      rw [List.drop_append, lastN_length]
      have hdrop : (lastN a₀ n w).drop z.length = [] :=
        List.drop_eq_nil_of_le (by rw [lastN_length]; exact hzn)
      rw [hdrop, List.nil_append]
    rw [h2]
    unfold lastN
    rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), List.drop_append]
    have hsub1 : w.length ≤ (w ++ z).length - n := by simp [List.length_append]; omega
    rw [List.drop_eq_nil_of_le hsub1, List.nil_append]
    congr 1
    simp [List.length_append]
    omega
  · push Not at hzn
    by_cases hwn : n ≤ w.length
    · have h1 : n ≤ (w ++ z).length := by simp [List.length_append]; omega
      unfold lastN
      rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd hwn h)]
      rw [List.drop_append, List.drop_append, List.drop_drop]
      have hlen1 : (w.drop (w.length - n)).length = n := by simp; omega
      have hsub0 : z.length - (w.drop (w.length - n)).length = 0 := by omega
      have hsub1 : (w ++ z).length - n - w.length = 0 := by simp; omega
      have heq : w.length - n + z.length = (w ++ z).length - n := by simp; omega
      rw [hsub0, hsub1, heq, List.drop_zero]
    · push Not at hwn
      unfold lastN
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hwn))]
      by_cases htot : n ≤ (w ++ z).length
      · rw [ite_eq_left_iff.mpr (fun h => absurd htot h)]
        have hlen_rep : (List.replicate (n - w.length) a₀).length = n - w.length :=
          List.length_replicate
        conv_rhs => rw [List.append_assoc, List.drop_append, hlen_rep]
        have hdrop_rep : (List.replicate (n - w.length) a₀).drop z.length = [] := by
          apply List.drop_eq_nil_of_le
          rw [List.length_replicate]
          simp [List.length_append] at htot
          omega
        rw [hdrop_rep, List.nil_append]
        have heq : z.length - (n - w.length) = (w ++ z).length - n := by
          simp [List.length_append]; omega
        rw [heq]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h htot)]
        have hlen_rep : (List.replicate (n - w.length) a₀).length = n - w.length :=
          List.length_replicate
        conv_rhs => rw [List.append_assoc, List.drop_append, hlen_rep]
        have hsub0 : z.length - (n - w.length) = 0 := by
          simp [List.length_append] at htot; omega
        rw [hsub0, List.drop_zero, List.drop_replicate]
        have heq : n - w.length - z.length = n - (w ++ z).length := by
          simp [List.length_append]; omega
        rw [heq]

/-- Fixed-size sliding-window language `L_n = { w ∈ Σ^* | lastN a₀ n w ∈ L }`. -/
def fixedLang (a₀ : α) (L : Set (List α)) (n : ℕ) : Set (List α) :=
  { w | lastN a₀ n w ∈ L }

/-- Myhill–Nerode right-congruence relation for `fixedLang a₀ L n`. -/
def FixedMN (a₀ : α) (L : Set (List α)) (n : ℕ) (x y : List α) : Prop :=
  ∀ z : List α, x ++ z ∈ fixedLang a₀ L n ↔ y ++ z ∈ fixedLang a₀ L n

/-- `FixedMN` is an equivalence relation. -/
theorem fixedMN_equiv (a₀ : α) (L : Set (List α)) (n : ℕ) :
    Equivalence (FixedMN a₀ L n) where
  refl _ _ := Iff.rfl
  symm h z := (h z).symm
  trans h₁ h₂ z := (h₁ z).trans (h₂ z)

/-- Setoid induced by `FixedMN a₀ L n`. -/
def fixedMNSetoid (a₀ : α) (L : Set (List α)) (n : ℕ) : Setoid (List α) where
  r := FixedMN a₀ L n
  iseqv := fixedMN_equiv a₀ L n

/-- State set of the canonical minimal DFA for `fixedLang a₀ L n`. -/
abbrev FixedMNQuot (a₀ : α) (L : Set (List α)) (n : ℕ) : Type :=
  Quotient (fixedMNSetoid a₀ L n)

/-- Every word `w` is `FixedMN`-equivalent to `lastN a₀ n w`. -/
theorem fixedMN_lastN (a₀ : α) (L : Set (List α)) (n : ℕ) (w : List α) :
    FixedMN a₀ L n w (lastN a₀ n w) := by
  intro z
  change lastN a₀ n (w ++ z) ∈ L ↔ lastN a₀ n (lastN a₀ n w ++ z) ∈ L
  rw [lastN_append_left]

/-- `FixedMNQuot a₀ L n` is nonempty (contains the class of `[]`). -/
instance fixedMNQuot_nonempty (a₀ : α) (L : Set (List α)) (n : ℕ) :
    Nonempty (FixedMNQuot a₀ L n) :=
  ⟨Quotient.mk (fixedMNSetoid a₀ L n) []⟩

/-- Surjection from fixed-length words `Fin n → Σ` onto `FixedMNQuot a₀ L n`. -/
def vecToFixedMNQuot (a₀ : α) (L : Set (List α)) (n : ℕ) (v : Fin n → α) :
    FixedMNQuot a₀ L n :=
  Quotient.mk (fixedMNSetoid a₀ L n) (List.ofFn v)

/-- `vecToFixedMNQuot` is surjective. -/
theorem vecToFixedMNQuot_surjective (a₀ : α) (L : Set (List α)) (n : ℕ) :
    Function.Surjective (vecToFixedMNQuot a₀ L n) := by
  intro q
  induction q using Quotient.inductionOn with
  | h w =>
      let u := lastN a₀ n w
      have hu : u.length = n := lastN_length a₀ n w
      refine ⟨fun i => u.get (Fin.cast hu.symm i), ?_⟩
      change Quotient.mk (fixedMNSetoid a₀ L n) _ = Quotient.mk (fixedMNSetoid a₀ L n) w
      have hofFn : List.ofFn (fun i : Fin n => u.get (Fin.cast hu.symm i)) = u := by
        apply List.ext_getElem
        · simp [hu]
        · intro i h1 h2
          simp [List.getElem_ofFn]
      rw [hofFn]
      exact Quotient.sound (fun z => (fixedMN_lastN a₀ L n w z).symm)

-- Finiteness of `FixedMNQuot a₀ L n` for any finite alphabet `Σ`.
noncomputable instance fixedMNQuot_fintype [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) :
    Fintype (FixedMNQuot a₀ L n) := by
  letI := Classical.decEq (FixedMNQuot a₀ L n)
  exact @Fintype.ofSurjective (Fin n → α) (FixedMNQuot a₀ L n) _ _
    (vecToFixedMNQuot a₀ L n) (vecToFixedMNQuot_surjective a₀ L n)

/-- Number of states `a_n` of the minimal DFA for `fixedLang a₀ L n`. -/
noncomputable def fixedMinStates [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) : ℕ :=
  Fintype.card (FixedMNQuot a₀ L n)

/-- `fixedMinStates a₀ L n` is always at least `1`. -/
theorem one_le_fixedMinStates [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) :
    1 ≤ fixedMinStates a₀ L n :=
  Fintype.card_pos

/-- Trivial upper bound `fixedMinStates a₀ L n ≤ |Σ|^n`. -/
theorem fixedMinStates_le_card_pow [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) :
    fixedMinStates a₀ L n ≤ Fintype.card α ^ n := by
  have h := Fintype.card_le_of_surjective (vecToFixedMNQuot a₀ L n)
    (vecToFixedMNQuot_surjective a₀ L n)
  simpa [fixedMinStates] using h

/-- Optimal fixed-size sliding-window space complexity `FL(n) = ⌊log₂(a_n)⌋`. -/
noncomputable def FL [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) : ℕ :=
  Nat.log 2 (fixedMinStates a₀ L n)

/-- Canonical minimal DFA `A_n` for `fixedLang a₀ L n`. -/
noncomputable def fixedMinDFA (a₀ : α) (L : Set (List α)) (n : ℕ) :
    RS59DFA (FixedMNQuot a₀ L n) α where
  start := Quotient.mk (fixedMNSetoid a₀ L n) []
  step := fun q a =>
    Quotient.liftOn q (fun x => Quotient.mk (fixedMNSetoid a₀ L n) (x ++ [a])) fun x y hxy => by
      apply Quotient.sound
      intro z
      simpa [List.append_assoc] using hxy (a :: z)
  accept := fun q =>
    Quotient.liftOn q (fun x => @decide (x ∈ fixedLang a₀ L n) (Classical.propDecidable _))
      fun x y hxy => by
        have h0 := hxy []
        simp only [List.append_nil] at h0
        exact propext h0 ▸ rfl

/-- Evaluating `fixedMinDFA` from `⟦u⟧` on `v` yields `⟦u ++ v⟧`. -/
theorem fixedMinDFA_evalFrom (a₀ : α) (L : Set (List α)) (n : ℕ) (u v : List α) :
    (fixedMinDFA a₀ L n).evalFrom (Quotient.mk (fixedMNSetoid a₀ L n) u) v =
      Quotient.mk (fixedMNSetoid a₀ L n) (u ++ v) := by
  induction v generalizing u with
  | nil => simp [fixedMinDFA]
  | cons a v ih =>
      simp only [RS59DFA.evalFrom_cons]
      have hstep : (fixedMinDFA a₀ L n).step (Quotient.mk (fixedMNSetoid a₀ L n) u) a =
          Quotient.mk (fixedMNSetoid a₀ L n) (u ++ [a]) := rfl
      rw [hstep, ih (u ++ [a]), List.append_assoc]
      rfl

/-- Evaluating `fixedMinDFA` from start on `w` yields `⟦w⟧`. -/
theorem fixedMinDFA_eval (a₀ : α) (L : Set (List α)) (n : ℕ) (w : List α) :
    (fixedMinDFA a₀ L n).eval w = Quotient.mk (fixedMNSetoid a₀ L n) w := by
  simpa [RS59DFA.eval, fixedMinDFA] using fixedMinDFA_evalFrom a₀ L n [] w

/-- `fixedMinDFA a₀ L n` accepts exact language `fixedLang a₀ L n`. -/
theorem fixedMinDFA_accepts (a₀ : α) (L : Set (List α)) (n : ℕ) (w : List α) :
    (fixedMinDFA a₀ L n).accepts w ↔ w ∈ fixedLang a₀ L n := by
  unfold RS59DFA.accepts
  rw [fixedMinDFA_eval]
  change (@decide (w ∈ fixedLang a₀ L n) (Classical.propDecidable _)) = true ↔ _
  simp

/-- Every state of `fixedMinDFA` is reachable from its start state. -/
theorem fixedMinDFA_reachable (a₀ : α) (L : Set (List α)) (n : ℕ)
    (q : FixedMNQuot a₀ L n) : ∃ w : List α, (fixedMinDFA a₀ L n).eval w = q := by
  induction q using Quotient.inductionOn with
  | h w => exact ⟨w, fixedMinDFA_eval a₀ L n w⟩

/-- Minimality of `fixedMinDFA`: states with identical residual languages are equal. -/
theorem fixedMinDFA_minimal (a₀ : α) (L : Set (List α)) (n : ℕ)
    {p q : FixedMNQuot a₀ L n}
    (h : ∀ z : List α,
      (fixedMinDFA a₀ L n).accept ((fixedMinDFA a₀ L n).evalFrom p z) =
        (fixedMinDFA a₀ L n).accept ((fixedMinDFA a₀ L n).evalFrom q z)) :
    p = q := by
  induction p using Quotient.inductionOn with
  | h u =>
      induction q using Quotient.inductionOn with
      | h v =>
          apply Quotient.sound
          intro z
          have hz := h z
          rw [fixedMinDFA_evalFrom, fixedMinDFA_evalFrom] at hz
          have h1 : (fixedMinDFA a₀ L n).accept
              (Quotient.mk (fixedMNSetoid a₀ L n) (u ++ z)) = true ↔
              u ++ z ∈ fixedLang a₀ L n := by
            change (@decide (u ++ z ∈ fixedLang a₀ L n) (Classical.propDecidable _)) = true ↔ _
            simp
          have h2 : (fixedMinDFA a₀ L n).accept
              (Quotient.mk (fixedMNSetoid a₀ L n) (v ++ z)) = true ↔
              v ++ z ∈ fixedLang a₀ L n := by
            change (@decide (v ++ z ∈ fixedLang a₀ L n) (Classical.propDecidable _)) = true ↔ _
            simp
          rw [← h1, ← h2, hz]

/-- Optimal fixed-size streaming algorithm at window size `n` achieving exact bit bound `FL a₀ L n`. -/
noncomputable def fixedOptAlg [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) : StreamAlg α where
  State := FixedMNQuot a₀ L n
  start := (fixedMinDFA a₀ L n).start
  step := (fixedMinDFA a₀ L n).step
  accept := fun q => (fixedMinDFA a₀ L n).accept q = true
  enc := fun q => shortlexEncode (Fintype.equivFin (FixedMNQuot a₀ L n) q).val
  enc_injective := fun _ _ h =>
    (Fintype.equivFin _).injective (Fin.ext (shortlexEncode_injective h))

/-- `fixedOptAlg` recognizes exact language `fixedLang a₀ L n`. -/
theorem fixedOptAlg_lang [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) :
    (fixedOptAlg a₀ L n).lang = fixedLang a₀ L n := by
  ext w
  change (fixedMinDFA a₀ L n).accept ((fixedOptAlg a₀ L n).eval w) = true ↔ _
  have hev : ∀ q (u : List α),
      (fixedOptAlg a₀ L n).evalFrom q u = (fixedMinDFA a₀ L n).evalFrom q u := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih _
  change (fixedMinDFA a₀ L n).accept ((fixedOptAlg a₀ L n).evalFrom _ w) = true ↔ _
  rw [hev]
  exact fixedMinDFA_accepts a₀ L n w

/-- Every state of `fixedOptAlg` has encoding length at most `FL a₀ L n`. -/
theorem fixedOptAlg_enc_le [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ)
    (q : (fixedOptAlg a₀ L n).State) :
    ((fixedOptAlg a₀ L n).enc q).length ≤ FL a₀ L n := by
  change (shortlexEncode (Fintype.equivFin (FixedMNQuot a₀ L n) q).val).length ≤ _
  rw [shortlexEncode_length]
  exact Nat.log_mono_right (Fintype.equivFin (FixedMNQuot a₀ L n) q).isLt

/-- **Exact Optimality of `FL`:** for any streaming algorithm `A` recognizing `fixedLang a₀ L n`
with state encoding lengths bounded by `B`, we have `FL a₀ L n ≤ B`. -/
theorem fixedWindow_optimal [Fintype α] (a₀ : α) (L : Set (List α)) (n B : ℕ)
    (A : StreamAlg α) (hL : A.lang = fixedLang a₀ L n)
    (hB : ∀ w : List α, (A.enc (A.eval w)).length ≤ B) :
    FL a₀ L n ≤ B := by
  let rep : FixedMNQuot a₀ L n → List α := fun q => Classical.choose (Quotient.exists_rep q)
  have hrep : ∀ q, Quotient.mk (fixedMNSetoid a₀ L n) (rep q) = q :=
    fun q => Classical.choose_spec (Quotient.exists_rep q)
  let f : FixedMNQuot a₀ L n → List Bool := fun q => A.enc (A.eval (rep q))
  have hinj : Function.Injective f := by
    intro q₁ q₂ hEq
    have hst : A.eval (rep q₁) = A.eval (rep q₂) := A.enc_injective hEq
    rw [← hrep q₁, ← hrep q₂]
    apply Quotient.sound
    intro z
    have hm1 : rep q₁ ++ z ∈ fixedLang a₀ L n ↔ A.accept (A.evalFrom (A.eval (rep q₁)) z) := by
      rw [← hL]; simp [StreamAlg.lang]
    have hm2 : rep q₂ ++ z ∈ fixedLang a₀ L n ↔ A.accept (A.evalFrom (A.eval (rep q₂)) z) := by
      rw [← hL]; simp [StreamAlg.lang]
    rw [hm1, hm2, hst]
  have hcard : fixedMinStates a₀ L n ≤ 2 ^ (B + 1) - 1 :=
    card_le_of_inj_bitstrings B f hinj (fun q => hB (rep q))
  exact (le_two_pow_succ_sub_one_iff_log_le (one_le_fixedMinStates a₀ L n)).mp hcard

/-- Any DFA `D` recognizing `fixedLang a₀ L n` bounds `fixedMinStates a₀ L n ≤ Fintype.card Q`. -/
theorem fixedMinStates_le_of_dfa [Fintype α] {Q : Type} [Fintype Q]
    (a₀ : α) (L : Set (List α)) (n : ℕ) (D : RS59DFA Q α)
    (hD : ∀ w : List α, D.accepts w ↔ w ∈ fixedLang a₀ L n) :
    fixedMinStates a₀ L n ≤ Fintype.card Q := by
  let rep : FixedMNQuot a₀ L n → List α := fun q => Classical.choose (Quotient.exists_rep q)
  have hrep : ∀ q, Quotient.mk (fixedMNSetoid a₀ L n) (rep q) = q :=
    fun q => Classical.choose_spec (Quotient.exists_rep q)
  let f : FixedMNQuot a₀ L n → Q := fun q => D.eval (rep q)
  have hinj : Function.Injective f := by
    intro q₁ q₂ hEq
    rw [← hrep q₁, ← hrep q₂]
    apply Quotient.sound
    intro z
    rw [← hD (rep q₁ ++ z), ← hD (rep q₂ ++ z)]
    unfold RS59DFA.accepts
    rw [RS59DFA.eval_append, RS59DFA.eval_append]
    change D.accept (D.evalFrom (f q₁) z) = true ↔ D.accept (D.evalFrom (f q₂) z) = true
    rw [hEq]
  exact Fintype.card_le_of_injective f hinj

/-- Any family of `m` words pairwise distinguishable for `fixedLang a₀ L n` forces
`m ≤ fixedMinStates a₀ L n`. -/
theorem card_le_fixedMinStates_of_dist [Fintype α] {ι : Type} [Fintype ι]
    (a₀ : α) (L : Set (List α)) (n : ℕ) (w : ι → List α)
    (hdist : ∀ i j, i ≠ j → ∃ z : List α,
      (w i ++ z ∈ fixedLang a₀ L n) ≠ (w j ++ z ∈ fixedLang a₀ L n)) :
    Fintype.card ι ≤ fixedMinStates a₀ L n := by
  let f : ι → FixedMNQuot a₀ L n := fun i => Quotient.mk (fixedMNSetoid a₀ L n) (w i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨z, hz⟩ := hdist i j hne
    have hmn : FixedMN a₀ L n (w i) (w j) := Quotient.exact hij
    exact hz (propext (hmn z))
  exact Fintype.card_le_of_injective f hinj

/-- Complement invariance of fixed-size minimal states: `fixedMinStates a₀ Lᶜ n = fixedMinStates a₀ L n`. -/
theorem fixedMinStates_compl [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) :
    fixedMinStates a₀ Lᶜ n = fixedMinStates a₀ L n := by
  apply le_antisymm
  · exact fixedMinStates_le_of_dfa a₀ Lᶜ n (fixedMinDFA a₀ L n).complementDFA fun w => by
      rw [RS59DFA.complementDFA_accepts, fixedMinDFA_accepts]; rfl
  · exact fixedMinStates_le_of_dfa a₀ L n (fixedMinDFA a₀ Lᶜ n).complementDFA fun w => by
      rw [RS59DFA.complementDFA_accepts, fixedMinDFA_accepts]
      simp [fixedLang]

/-- Complement invariance of fixed-size space complexity: `FL a₀ Lᶜ n = FL a₀ L n`. -/
theorem FL_compl [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) :
    FL a₀ Lᶜ n = FL a₀ L n := by
  unfold FL
  rw [fixedMinStates_compl]

/-- Non-monotonicity witness from GJL18 Section 2.2: `L = { a u | u ∈ {a, b}^*, |u| odd }`. -/
def nonMonoLang : Set (List Bool) :=
  { w | ∃ u : List Bool, w = true :: u ∧ u.length % 2 = 1 }

/-- On odd window sizes `2m + 1`, `nonMonoLang` contains no words of length `2m + 1`, so
`FL false nonMonoLang (2 * m + 1) = 0`. -/
theorem nonMonoLang_FL_odd (m : ℕ) :
    FL false nonMonoLang (2 * m + 1) = 0 := by
  have hle : fixedMinStates false nonMonoLang (2 * m + 1) ≤ 1 := by
    let D : RS59DFA Unit Bool := ⟨(), fun _ _ => (), fun _ => false⟩
    have hD : ∀ w : List Bool, D.accepts w ↔ w ∈ fixedLang false nonMonoLang (2 * m + 1) := by
      intro w
      simp only [RS59DFA.accepts, D, Bool.false_eq_true, false_iff, fixedLang, Set.mem_ofPred_eq,
        nonMonoLang]
      rintro ⟨u, hu, hodd⟩
      have hlen := congrArg List.length hu
      rw [lastN_length, List.length_cons] at hlen
      omega
    simpa using fixedMinStates_le_of_dfa false nonMonoLang (2 * m + 1) D hD
  have h1 := one_le_fixedMinStates false nonMonoLang (2 * m + 1)
  have heq : fixedMinStates false nonMonoLang (2 * m + 1) = 1 := by omega
  simp [FL, heq]

/-- On even window sizes `2m`, `FL false nonMonoLang (2 * m) ≥ 2 * m` (linear!). -/
theorem nonMonoLang_FL_even_ge (m : ℕ) :
    2 * m ≤ FL false nonMonoLang (2 * m) := by
  let w : (Fin (2 * m) → Bool) → List Bool := fun f => List.ofFn f
  have hdist : ∀ f g : Fin (2 * m) → Bool, f ≠ g →
      ∃ z : List Bool,
        (w f ++ z ∈ fixedLang false nonMonoLang (2 * m)) ≠
          (w g ++ z ∈ fixedLang false nonMonoLang (2 * m)) := by
    intro f g hne
    have hex : ∃ i : Fin (2 * m), f i ≠ g i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨List.replicate i.val false, ?_⟩
    have hlast : ∀ h : Fin (2 * m) → Bool,
        lastN false (2 * m) (w h ++ List.replicate i.val false) =
          (List.ofFn h).drop i.val ++ List.replicate i.val false := by
      intro h
      unfold lastN
      have hlen : (w h ++ List.replicate i.val false).length = 2 * m + i.val := by
        simp [w]
      rw [ite_eq_left_iff.mpr (fun hc => absurd (by omega : 2 * m ≤ (w h ++ List.replicate i.val false).length) hc)]
      have hsub : (w h ++ List.replicate i.val false).length - 2 * m = i.val := by omega
      rw [hsub, List.drop_append]
      have hsub2 : i.val - (w h).length = 0 := by
        simp only [w, List.length_ofFn]
        omega
      rw [hsub2, List.drop_zero]
    have hmem : ∀ h : Fin (2 * m) → Bool,
        (w h ++ List.replicate i.val false ∈ fixedLang false nonMonoLang (2 * m)) ↔ h i = true := by
      intro h
      change lastN false (2 * m) (w h ++ List.replicate i.val false) ∈ nonMonoLang ↔ _
      rw [hlast h]
      have hdrop_ne : ((List.ofFn h).drop i.val).length = 2 * m - i.val := by simp
      have hhead : ((List.ofFn h).drop i.val ++ List.replicate i.val false) =
          h i :: (((List.ofFn h).drop (i.val + 1)) ++ List.replicate i.val false) := by
        have hcons : (List.ofFn h).drop i.val = h i :: (List.ofFn h).drop (i.val + 1) := by
          have hi_lt : i.val < (List.ofFn h).length := by simp
          rw [List.drop_eq_getElem_cons hi_lt]
          simp
        rw [hcons, List.cons_append]
      rw [hhead]
      constructor
      · rintro ⟨u, hu, _⟩
        exact (List.cons.inj hu).1
      · intro htrue
        refine ⟨(List.ofFn h).drop (i.val + 1) ++ List.replicate i.val false,
          by rw [htrue], ?_⟩
        simp only [List.length_append, List.length_drop, List.length_ofFn, List.length_replicate]
        omega
    rw [hmem f, hmem g]
    intro heq
    apply hi
    cases hf : f i <;> cases hg : g i <;> simp_all
  have hcard := card_le_fixedMinStates_of_dist false nonMonoLang (2 * m) w hdist
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hlog := Nat.log_mono_right (b := 2) hcard
  rw [Nat.log_pow (by omega : 1 < 2)] at hlog
  exact hlog

end FixedWindow

/-! ## Section 3: Variable-Size Sliding Windows and `Lemma 1` -/

section VariableWindow

variable {α : Type}

/-- Single step of the variable-size active window: `some a` appends `a`, `none` (`↓`) drops the
oldest symbol if nonempty. -/
def wndStep (w : List α) : Option α → List α
  | some a => w ++ [a]
  | none => w.tail

/-- Active window `wnd(u)` produced by an extended stream `u : List (Option Σ)`. -/
def wnd (u : List (Option α)) : List α :=
  u.foldl wndStep []

/-- `wnd [] = []`. -/
@[simp] theorem wnd_nil : wnd ([] : List (Option α)) = [] := rfl

/-- `wnd (u ++ [some a]) = wnd u ++ [a]`. -/
@[simp] theorem wnd_snoc_some (u : List (Option α)) (a : α) :
    wnd (u ++ [some a]) = wnd u ++ [a] := by
  simp [wnd, List.foldl_append, wndStep]

/-- `wnd (u ++ [none]) = (wnd u).tail`. -/
@[simp] theorem wnd_snoc_none (u : List (Option α)) :
    wnd (u ++ [none]) = (wnd u).tail := by
  simp [wnd, List.foldl_append, wndStep]

/-- `wnd (u ++ v)` depends on `u` only through `wnd u`. -/
theorem wnd_append (u v : List (Option α)) :
    wnd (u ++ v) = v.foldl wndStep (wnd u) := by
  simp [wnd, List.foldl_append]

/-- Feeding `w.map some` produces exact active window `w`. -/
@[simp] theorem wnd_map_some (w : List α) : wnd (w.map some) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [List.map_append, List.map_singleton, wnd_snoc_some, ih]

/-- Appending `r` expirations `none` drops the first `r` symbols of the active window. -/
theorem wnd_append_replicate_none (u : List (Option α)) (r : ℕ) :
    wnd (u ++ List.replicate r none) = (wnd u).drop r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [List.replicate_succ', ← List.append_assoc, wnd_snoc_none, ih]
      exact List.drop_add_one_eq_tail_drop.symm

/-- Variable-size language `{ u ∈ (Σ ∪ {↓})^* | wnd u ∈ L }`. -/
def varLang (L : Set (List α)) : Set (List (Option α)) :=
  { u | wnd u ∈ L }

/-- A stream `u` is `n`-bounded if every prefix of `u` has active window length at most `n`. -/
def BoundedStream (n : ℕ) (u : List (Option α)) : Prop :=
  ∀ p : List (Option α), p <+: u → (wnd p).length ≤ n

/-- `BoundedStream` is monotone in the window bound `n`. -/
theorem BoundedStream.mono {n m : ℕ} {u : List (Option α)} (hnm : n ≤ m)
    (hu : BoundedStream n u) : BoundedStream m u :=
  fun p hp => le_trans (hu p hp) hnm

/-- Pure arrival stream `w.map some` is `n`-bounded whenever `w.length ≤ n`. -/
theorem boundedStream_map_some {w : List α} {n : ℕ} (hw : w.length ≤ n) :
    BoundedStream n (w.map some) := by
  intro p hp
  obtain ⟨q, hq⟩ := hp
  have hpref : ∃ w₁ : List α, p = w₁.map some ∧ w₁.length ≤ w.length := by
    have hlen : p.length ≤ w.length := by
      have := congrArg List.length hq
      simp only [List.length_append, List.length_map] at this
      omega
    refine ⟨w.take p.length, ?_, by simp⟩
    have htake := congrArg (List.take p.length) hq
    rw [List.take_left, ← List.map_take] at htake
    exact htake
  obtain ⟨w₁, rfl, hw₁⟩ := hpref
  rw [wnd_map_some]
  exact le_trans hw₁ hw

/-- Prefix of an appended list `u ++ v` is either a prefix of `u` or `u ++ q` with `q <+: v`. -/
theorem prefix_append_or {β : Type} {p u v : List β} (h : p <+: u ++ v) :
    p <+: u ∨ ∃ q, p = u ++ q ∧ q <+: v := by
  obtain ⟨t, ht⟩ := h
  by_cases hlen : p.length ≤ u.length
  · left
    have htake := congrArg (List.take p.length) ht
    rw [List.take_left, List.take_append_of_le_length hlen] at htake
    exact ⟨u.drop p.length,
      (congrArg (· ++ u.drop p.length) htake).trans (List.take_append_drop p.length u)⟩
  · right
    push Not at hlen
    have hdrop := congrArg (List.drop u.length) ht
    rw [List.drop_left, List.drop_append] at hdrop
    have htake := congrArg (List.take u.length) ht
    rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlen)] at htake
    refine ⟨p.drop u.length, ?_, ⟨t, by simpa [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlen)] using hdrop⟩⟩
    conv_lhs => rw [← List.take_append_drop u.length p]
    rw [htake]

/-- Appending `r` expirations `none` preserves `BoundedStream n`. -/
theorem boundedStream_append_replicate_none {u : List (Option α)} {n : ℕ}
    (hu : BoundedStream n u) (r : ℕ) :
    BoundedStream n (u ++ List.replicate r none) := by
  intro p hp
  rcases prefix_append_or hp with hp_u | ⟨q, rfl, hq⟩
  · exact hu p hp_u
  · obtain ⟨r', _, rfl⟩ : ∃ r' ≤ r, q = List.replicate r' none := by
      refine ⟨q.length, ?_, ?_⟩
      · have := hq.length_le; simpa using this
      · obtain ⟨t, ht⟩ := hq
        have htake := congrArg (List.take q.length) ht
        rw [List.take_left, List.take_replicate] at htake
        have hmin : min q.length r = q.length := Nat.min_eq_left (by
          have := congrArg List.length ht; simp at this; omega)
        rwa [hmin] at htake
    rw [wnd_append_replicate_none, List.length_drop]
    exact le_trans (Nat.sub_le _ _) (hu u (List.prefix_refl u))

/-- Myhill–Nerode equivalence for `varLang L`. -/
def VarMN (L : Set (List α)) (u₁ u₂ : List (Option α)) : Prop :=
  ∀ v : List (Option α), u₁ ++ v ∈ varLang L ↔ u₂ ++ v ∈ varLang L

/-- `VarMN` is an equivalence relation. -/
theorem varMN_equiv (L : Set (List α)) : Equivalence (VarMN L) where
  refl _ _ := Iff.rfl
  symm h v := (h v).symm
  trans h₁ h₂ v := (h₁ v).trans (h₂ v)

/-- Setoid induced by `VarMN L`. -/
def varMNSetoid (L : Set (List α)) : Setoid (List (Option α)) where
  r := VarMN L
  iseqv := varMN_equiv L

/-- State space of the minimal (possibly infinite) automaton for `varLang L`. -/
abbrev VarQuot (L : Set (List α)) : Type :=
  Quotient (varMNSetoid L)

/-- Every stream `u` is `VarMN`-equivalent to `(wnd u).map some`. -/
theorem varMN_wnd_map_some (L : Set (List α)) (u : List (Option α)) :
    VarMN L u ((wnd u).map some) := by
  intro v
  change wnd (u ++ v) ∈ L ↔ wnd ((wnd u).map some ++ v) ∈ L
  rw [wnd_append, wnd_append, wnd_map_some]

/-- Finite enumeration of all words over `Σ` of length at most `n`. -/
abbrev BoundedWord (α : Type) (n : ℕ) : Type :=
  Sigma (fun k : Fin (n + 1) => Fin k.val → α)

/-- Converts a `BoundedWord Σ n` into its `List Σ`. -/
def BoundedWord.toList {n : ℕ} (bw : BoundedWord α n) : List α :=
  List.ofFn bw.2

/-- Length of `bw.toList` is at most `n`. -/
theorem BoundedWord.toList_length_le {n : ℕ} (bw : BoundedWord α n) :
    bw.toList.length ≤ n := by
  simp [BoundedWord.toList]
  omega

/-- Finite set of Myhill–Nerode classes of `varLang L` reachable within window bound `n`. -/
noncomputable def varReachFinset [Fintype α] (L : Set (List α)) (n : ℕ) :
    Finset (VarQuot L) :=
  letI := Classical.decEq (VarQuot L)
  Finset.univ.image (fun bw : BoundedWord α n =>
    Quotient.mk (varMNSetoid L) (bw.toList.map some))

/-- Characterization of membership in `varReachFinset L n`. -/
theorem mem_varReachFinset_iff [Fintype α] (L : Set (List α)) (n : ℕ) (q : VarQuot L) :
    q ∈ varReachFinset L n ↔ ∃ u : List (Option α), BoundedStream n u ∧
      Quotient.mk (varMNSetoid L) u = q := by
  classical
  simp only [varReachFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨bw, rfl⟩
    exact ⟨bw.toList.map some, boundedStream_map_some bw.toList_length_le, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hlen : (wnd u).length ≤ n := hu u (List.prefix_refl u)
    refine ⟨⟨⟨(wnd u).length, Nat.lt_succ_of_le hlen⟩, fun i => (wnd u).get i⟩, ?_⟩
    have hofFn : List.ofFn (fun i : Fin (wnd u).length => (wnd u).get i) = wnd u := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    change Quotient.mk (varMNSetoid L) ((List.ofFn _).map some) = _
    rw [hofFn]
    exact Quotient.sound (fun v => (varMN_wnd_map_some L u v).symm)

/-- `varReachFinset L` is monotone in `n`. -/
theorem varReachFinset_mono [Fintype α] (L : Set (List α)) {n m : ℕ} (hnm : n ≤ m) :
    varReachFinset L n ⊆ varReachFinset L m := by
  intro q hq
  rw [mem_varReachFinset_iff] at hq ⊢
  obtain ⟨u, hu, rfl⟩ := hq
  exact ⟨u, hu.mono hnm, rfl⟩

/-- Every class `q : VarQuot L` appears in `varReachFinset L n` for some `n`. -/
theorem exists_mem_varReachFinset [Fintype α] (L : Set (List α)) (q : VarQuot L) :
    ∃ n : ℕ, q ∈ varReachFinset L n := by
  induction q using Quotient.inductionOn with
  | h u =>
      refine ⟨(wnd u).length, (mem_varReachFinset_iff L _ _).mpr ?_⟩
      refine ⟨(wnd u).map some, boundedStream_map_some le_rfl, ?_⟩
      exact Quotient.sound (fun v => (varMN_wnd_map_some L u v).symm)

/-- Number of reachable Myhill–Nerode classes of `varLang L` within window bound `n`. -/
noncomputable def varReachCard [Fintype α] (L : Set (List α)) (n : ℕ) : ℕ :=
  (varReachFinset L n).card

/-- `varReachCard L n` is always at least `1`. -/
theorem one_le_varReachCard [Fintype α] (L : Set (List α)) (n : ℕ) :
    1 ≤ varReachCard L n := by
  have hmem : Quotient.mk (varMNSetoid L) ([] : List (Option α)) ∈ varReachFinset L n :=
    (mem_varReachFinset_iff L n _).mpr ⟨[], fun p hp => by
      rcases List.prefix_nil.mp hp with rfl; simp, rfl⟩
  exact Finset.one_le_card.mpr ⟨_, hmem⟩

/-- Optimal variable-size sliding-window space complexity `VL(n) = ⌊log₂(|R_n|)⌋`. -/
noncomputable def VL [Fintype α] (L : Set (List α)) (n : ℕ) : ℕ :=
  Nat.log 2 (varReachCard L n)

/-- `VL L` is monotonically non-decreasing. -/
theorem VL_mono [Fintype α] (L : Set (List α)) : Monotone (VL L) :=
  fun _ _ h => Nat.log_mono_right (Finset.card_le_card (varReachFinset_mono L h))

/-- First window bound at which a Myhill–Nerode class `q` becomes reachable. -/
noncomputable def varRank [Fintype α] (L : Set (List α)) (q : VarQuot L) : ℕ :=
  letI := Classical.decPred (fun n => q ∈ varReachFinset L n)
  Nat.find (exists_mem_varReachFinset L q)

/-- `q` belongs to `varReachFinset L (varRank L q)`. -/
theorem mem_varReachFinset_varRank [Fintype α] (L : Set (List α)) (q : VarQuot L) :
    q ∈ varReachFinset L (varRank L q) := by
  unfold varRank
  exact @Nat.find_spec (fun n => q ∈ varReachFinset L n) (Classical.decPred _)
    (exists_mem_varReachFinset L q)

/-- `varRank L q ≤ n` iff `q ∈ varReachFinset L n`. -/
theorem varRank_le_iff [Fintype α] (L : Set (List α)) (q : VarQuot L) (n : ℕ) :
    varRank L q ≤ n ↔ q ∈ varReachFinset L n := by
  refine ⟨fun h => varReachFinset_mono L h (mem_varReachFinset_varRank L q), fun h => ?_⟩
  unfold varRank
  exact @Nat.find_min' (fun n => q ∈ varReachFinset L n) (Classical.decPred _)
    (exists_mem_varReachFinset L q) n h

/-- Shell of classes whose minimum reachability window bound is exact `r`. -/
noncomputable def varShell [Fintype α] (L : Set (List α)) (r : ℕ) : Finset (VarQuot L) :=
  letI := Classical.decEq (VarQuot L)
  (varReachFinset L r).filter (fun q => varRank L q = r)

/-- `q ∈ varShell L r ↔ varRank L q = r`. -/
theorem mem_varShell_iff [Fintype α] (L : Set (List α)) (r : ℕ) (q : VarQuot L) :
    q ∈ varShell L r ↔ varRank L q = r := by
  classical
  simp only [varShell, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_varReachFinset_varRank L q, h⟩⟩

/-- Monotonicity of `Finset.range` sums of natural numbers. -/
theorem sum_range_mono {f : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.range a, f j ≤ ∑ j ∈ Finset.range b, f j := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
      rw [Finset.sum_range_succ]
      exact le_trans ih (Nat.le_add_right _ _)

/-- The sum of shell cardinalities up to `n` equals `varReachCard L n`. -/
theorem sum_varShell_card [Fintype α] (L : Set (List α)) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (varShell L r).card = varReachCard L n := by
  classical
  have hunion : varReachFinset L n =
      (Finset.range (n + 1)).biUnion (fun r => varShell L r) := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_varShell_iff, ← varRank_le_iff]
    constructor
    · intro h; exact ⟨varRank L q, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨r, hr, hreq⟩; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) (varShell L) := by
    intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun q h1 h2 => by
      rw [mem_varShell_iff] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [varReachCard, hunion, Finset.card_biUnion hdisj]

/-- Global shell-ordered index of a Myhill–Nerode class `q : VarQuot L`. -/
noncomputable def varGlobalIdx [Fintype α] (L : Set (List α)) (q : VarQuot L) : ℕ :=
  let r := varRank L q
  (∑ j ∈ Finset.range r, (varShell L j).card) +
    ((varShell L r).equivFin ⟨q, (mem_varShell_iff L r q).mpr rfl⟩).val

/-- `varGlobalIdx L` is injective on `VarQuot L`. -/
theorem varGlobalIdx_injective [Fintype α] (L : Set (List α)) :
    Function.Injective (varGlobalIdx L) := by
  intro q₁ q₂ hEq
  unfold varGlobalIdx at hEq
  dsimp only at hEq
  have hlt : ∀ q,
      ((varShell L (varRank L q)).equivFin ⟨q, (mem_varShell_iff L _ q).mpr rfl⟩).val <
        (varShell L (varRank L q)).card := fun q =>
    ((varShell L (varRank L q)).equivFin ⟨q, (mem_varShell_iff L _ q).mpr rfl⟩).isLt
  have hsum_le : ∀ {a b : ℕ}, a < b →
      (∑ j ∈ Finset.range a, (varShell L j).card) + (varShell L a).card ≤
        ∑ j ∈ Finset.range b, (varShell L j).card := by
    intro a b hab
    rw [← Finset.sum_range_succ]
    exact sum_range_mono (Nat.succ_le_of_lt hab)
  have hrank : varRank L q₁ = varRank L q₂ := by
    rcases lt_trichotomy (varRank L q₁) (varRank L q₂) with hlt12 | heq12 | hgt12
    · have h1 := hlt q₁
      have h2 := hsum_le hlt12
      omega
    · exact heq12
    · have h1 := hlt q₂
      have h2 := hsum_le hgt12
      omega
  have hsub_eq : ∀ (r₁ r₂ : ℕ) (h1 : varRank L q₁ = r₁) (h2 : varRank L q₂ = r₂),
      r₁ = r₂ →
      (∑ j ∈ Finset.range r₁, (varShell L j).card) +
        ((varShell L r₁).equivFin ⟨q₁, (mem_varShell_iff L r₁ q₁).mpr h1⟩).val =
      (∑ j ∈ Finset.range r₂, (varShell L j).card) +
        ((varShell L r₂).equivFin ⟨q₂, (mem_varShell_iff L r₂ q₂).mpr h2⟩).val →
      q₁ = q₂ := by
    rintro r _ h1 h2 rfl hval
    have hlocal :
        ((varShell L r).equivFin ⟨q₁, (mem_varShell_iff L r q₁).mpr h1⟩).val =
          ((varShell L r).equivFin ⟨q₂, (mem_varShell_iff L r q₂).mpr h2⟩).val := by omega
    have hsub : (⟨q₁, (mem_varShell_iff L r q₁).mpr h1⟩ : { x // x ∈ varShell L r }) =
        ⟨q₂, (mem_varShell_iff L r q₂).mpr h2⟩ :=
      ((varShell L r).equivFin).injective (Fin.ext hlocal)
    exact congrArg Subtype.val hsub
  exact hsub_eq (varRank L q₁) (varRank L q₂) rfl rfl hrank hEq

/-- Every class `q ∈ varReachFinset L n` receives index strictly below `varReachCard L n`. -/
theorem varGlobalIdx_lt_varReachCard [Fintype α] (L : Set (List α)) {n : ℕ} {q : VarQuot L}
    (hq : q ∈ varReachFinset L n) :
    varGlobalIdx L q < varReachCard L n := by
  have hr : varRank L q ≤ n := (varRank_le_iff L q n).mpr hq
  have hlt := ((varShell L (varRank L q)).equivFin ⟨q, (mem_varShell_iff L _ q).mpr rfl⟩).isLt
  have hsum : (∑ j ∈ Finset.range (varRank L q), (varShell L j).card) +
      (varShell L (varRank L q)).card ≤ varReachCard L n := by
    rw [← Finset.sum_range_succ, ← sum_varShell_card L n]
    exact sum_range_mono (Nat.add_le_add_right hr 1)
  unfold varGlobalIdx
  dsimp only
  omega

/-- Single universal optimal variable-size sliding-window algorithm for `L` (`Lemma 1`). -/
noncomputable def varOptAlg [Fintype α] (L : Set (List α)) : StreamAlg (Option α) where
  State := VarQuot L
  start := Quotient.mk (varMNSetoid L) []
  step := fun q x =>
    Quotient.liftOn q (fun u => Quotient.mk (varMNSetoid L) (u ++ [x])) fun u₁ u₂ hu => by
      apply Quotient.sound
      intro v
      simpa [List.append_assoc] using hu (x :: v)
  accept := fun q =>
    Quotient.liftOn q (fun u => u ∈ varLang L) fun u₁ u₂ hu => by
      have h0 := hu []
      simp only [List.append_nil] at h0
      exact propext h0
  enc := fun q => shortlexEncode (varGlobalIdx L q)
  enc_injective := fun _ _ h => varGlobalIdx_injective L (shortlexEncode_injective h)

/-- Evaluating `varOptAlg L` on `u` yields `⟦u⟧`. -/
theorem varOptAlg_eval [Fintype α] (L : Set (List α)) (u : List (Option α)) :
    (varOptAlg L).eval u = Quotient.mk (varMNSetoid L) u := by
  have hfrom : ∀ (p q : List (Option α)),
      (varOptAlg L).evalFrom (Quotient.mk (varMNSetoid L) p) q =
        Quotient.mk (varMNSetoid L) (p ++ q) := by
    intro p q
    induction q generalizing p with
    | nil =>
        change Quotient.mk (varMNSetoid L) p = Quotient.mk (varMNSetoid L) (p ++ [])
        rw [List.append_nil]
    | cons x q ih =>
        change (varOptAlg L).evalFrom ((varOptAlg L).step (Quotient.mk (varMNSetoid L) p) x) q = _
        have hstep : (varOptAlg L).step (Quotient.mk (varMNSetoid L) p) x =
            Quotient.mk (varMNSetoid L) (p ++ [x]) := rfl
        rw [hstep, ih (p ++ [x]), List.append_assoc]
        rfl
  exact hfrom [] u

/-- `varOptAlg L` recognizes exact language `varLang L`. -/
theorem varOptAlg_lang [Fintype α] (L : Set (List α)) :
    (varOptAlg L).lang = varLang L := by
  ext u
  change (varOptAlg L).accept ((varOptAlg L).eval u) ↔ u ∈ varLang L
  rw [varOptAlg_eval]
  rfl

/-- **Lemma 1 (GJL18, inline):** `varOptAlg L` is a single variable-size sliding-window algorithm
whose space on every `n`-bounded stream is at most `VL L n`, and no variable-size algorithm for `L`
can achieve strictly smaller space bound at any `n`. -/
theorem gjl18_lemma1_optimal_var_alg [Fintype α] (L : Set (List α)) :
    (varOptAlg L).lang = varLang L ∧
    (∀ n u, BoundedStream n u → (varOptAlg L).space u ≤ VL L n) ∧
    (∀ (B : StreamAlg (Option α)), B.lang = varLang L →
      ∀ n b, (∀ u, BoundedStream n u → B.space u ≤ b) → VL L n ≤ b) := by
  refine ⟨varOptAlg_lang L, ?_, ?_⟩
  · intro n u hu
    apply StreamAlg.space_le_of_prefixes
    intro p hp
    rw [varOptAlg_eval]
    change (shortlexEncode (varGlobalIdx L (Quotient.mk (varMNSetoid L) p))).length ≤ VL L n
    rw [shortlexEncode_length]
    have hp_bnd : BoundedStream n p := fun r hr => hu r (hr.trans hp)
    have hmem : Quotient.mk (varMNSetoid L) p ∈ varReachFinset L n :=
      (mem_varReachFinset_iff L n _).mpr ⟨p, hp_bnd, rfl⟩
    have hlt := varGlobalIdx_lt_varReachCard L hmem
    exact Nat.log_mono_right hlt
  · intro B hBL n b hb
    let S := varReachFinset L n
    let rep : { q // q ∈ S } → List (Option α) := fun x =>
      Classical.choose ((mem_varReachFinset_iff L n x.1).mp x.2)
    have hrep : ∀ x : { q // q ∈ S },
        BoundedStream n (rep x) ∧ Quotient.mk (varMNSetoid L) (rep x) = x.1 := fun x =>
      Classical.choose_spec ((mem_varReachFinset_iff L n x.1).mp x.2)
    let f : { q // q ∈ S } → List Bool := fun x => B.enc (B.eval (rep x))
    have hinj : Function.Injective f := by
      intro x y hxy
      have hst : B.eval (rep x) = B.eval (rep y) := B.enc_injective hxy
      apply Subtype.ext
      rw [← (hrep x).2, ← (hrep y).2]
      apply Quotient.sound
      intro v
      have hm1 : rep x ++ v ∈ varLang L ↔ B.accept (B.evalFrom (B.eval (rep x)) v) := by
        rw [← hBL]; simp [StreamAlg.lang]
      have hm2 : rep y ++ v ∈ varLang L ↔ B.accept (B.evalFrom (B.eval (rep y)) v) := by
        rw [← hBL]; simp [StreamAlg.lang]
      rw [hm1, hm2, hst]
    have hlen : ∀ x : { q // q ∈ S }, (f x).length ≤ b := fun x =>
      le_trans (B.enc_length_le_space (List.prefix_refl (rep x))) (hb (rep x) (hrep x).1)
    have hcard : Fintype.card { q // q ∈ S } ≤ 2 ^ (b + 1) - 1 :=
      card_le_of_inj_bitstrings b f hinj hlen
    rw [Fintype.card_coe] at hcard
    exact (le_two_pow_succ_sub_one_iff_log_le (one_le_varReachCard L n)).mp hcard

/-- Any deterministic state machine for `varLang L` bounds `varReachCard L n` by the cardinality
of its image on `n`-bounded streams. -/
theorem varReachCard_le_of_state_map [Fintype α] {S : Type} {T : Finset S}
    (L : Set (List α)) (n : ℕ) (step : S → Option α → S) (start : S) (acc : S → Prop)
    (hacc : ∀ u : List (Option α), acc (u.foldl step start) ↔ u ∈ varLang L)
    (hmem : ∀ u : List (Option α), BoundedStream n u → u.foldl step start ∈ T) :
    varReachCard L n ≤ T.card := by
  let R := varReachFinset L n
  let rep : { q // q ∈ R } → List (Option α) := fun x =>
    Classical.choose ((mem_varReachFinset_iff L n x.1).mp x.2)
  have hrep : ∀ x : { q // q ∈ R },
      BoundedStream n (rep x) ∧ Quotient.mk (varMNSetoid L) (rep x) = x.1 := fun x =>
    Classical.choose_spec ((mem_varReachFinset_iff L n x.1).mp x.2)
  let f : { q // q ∈ R } → { s // s ∈ T } := fun x =>
    ⟨(rep x).foldl step start, hmem (rep x) (hrep x).1⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hst : (rep x).foldl step start = (rep y).foldl step start := congrArg Subtype.val hxy
    apply Subtype.ext
    rw [← (hrep x).2, ← (hrep y).2]
    apply Quotient.sound
    intro v
    rw [← hacc (rep x ++ v), ← hacc (rep y ++ v), List.foldl_append, List.foldl_append, hst]
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [varReachCard, R] using hcard

/-- Any family of `m` `n`-bounded streams pairwise distinguishable for `varLang L` forces
`m ≤ varReachCard L n`. -/
theorem card_le_varReachCard_of_dist [Fintype α] {ι : Type} [Fintype ι]
    (L : Set (List α)) (n : ℕ) (u : ι → List (Option α))
    (hbnd : ∀ i, BoundedStream n (u i))
    (hdist : ∀ i j, i ≠ j → ∃ v : List (Option α),
      (u i ++ v ∈ varLang L) ≠ (u j ++ v ∈ varLang L)) :
    Fintype.card ι ≤ varReachCard L n := by
  let f : ι → { q // q ∈ varReachFinset L n } := fun i =>
    ⟨Quotient.mk (varMNSetoid L) (u i),
      (mem_varReachFinset_iff L n _).mpr ⟨u i, hbnd i, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨v, hv⟩ := hdist i j hne
    have hq : Quotient.mk (varMNSetoid L) (u i) = Quotient.mk (varMNSetoid L) (u j) :=
      congrArg Subtype.val hij
    exact hv (propext (Quotient.exact hq v))
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [varReachCard] using hcard

/-- Complement invariance of variable-size reachable classes: `varReachCard Lᶜ n = varReachCard L n`. -/
theorem varReachCard_compl [Fintype α] (L : Set (List α)) (n : ℕ) :
    varReachCard Lᶜ n = varReachCard L n := by
  have hle : ∀ M : Set (List α), varReachCard Mᶜ n ≤ varReachCard M n := fun M => by
    let R := varReachFinset Mᶜ n
    let rep : { q // q ∈ R } → List (Option α) := fun x =>
      Classical.choose ((mem_varReachFinset_iff Mᶜ n x.1).mp x.2)
    have hrep : ∀ x : { q // q ∈ R },
        BoundedStream n (rep x) ∧ Quotient.mk (varMNSetoid Mᶜ) (rep x) = x.1 := fun x =>
      Classical.choose_spec ((mem_varReachFinset_iff Mᶜ n x.1).mp x.2)
    let f : { q // q ∈ R } → { q // q ∈ varReachFinset M n } := fun x =>
      ⟨Quotient.mk (varMNSetoid M) (rep x),
        (mem_varReachFinset_iff M n _).mpr ⟨rep x, (hrep x).1, rfl⟩⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      have hmn : VarMN M (rep x) (rep y) := Quotient.exact (congrArg Subtype.val hxy)
      apply Subtype.ext
      rw [← (hrep x).2, ← (hrep y).2]
      apply Quotient.sound
      intro v
      change ¬ (wnd (rep x ++ v) ∈ M) ↔ ¬ (wnd (rep y ++ v) ∈ M)
      exact not_congr (hmn v)
    have hcard := Fintype.card_le_of_injective f hinj
    simpa [varReachCard, R] using hcard
  exact le_antisymm (hle L) (by simpa using hle Lᶜ)

/-- Complement invariance of variable-size space complexity: `VL Lᶜ n = VL L n`. -/
theorem VL_compl [Fintype α] (L : Set (List α)) (n : ℕ) :
    VL Lᶜ n = VL L n := by
  unfold VL
  rw [varReachCard_compl]

/-- Interleaved expiration-arrival stream simulating fixed-size sliding for a nonempty window. -/
def slideStream : List α → List (Option α)
  | [] => []
  | b :: z => none :: some b :: slideStream z

/-- Starting from a window `w` of length `n ≥ 1`, `slideStream z` maintains exact window `lastN`. -/
theorem wnd_append_slideStream (a₀ : α) {n : ℕ} (hn : 1 ≤ n) (w : List α) (hw : w.length = n)
    (z : List α) :
    wnd (w.map some ++ slideStream z) = lastN a₀ n (w ++ z) := by
  induction z generalizing w with
  | nil =>
      simp [slideStream, lastN_eq_self hw]
  | cons b z ih =>
      have hstep : wnd (w.map some ++ [none, some b]) = w.tail ++ [b] := by
        rw [show w.map some ++ [none, some b] = (w.map some ++ [none]) ++ [some b] by simp]
        rw [wnd_snoc_some, wnd_snoc_none, wnd_map_some]
      have htail_len : (w.tail ++ [b]).length = n := by
        cases w with
        | nil => simp at hw; omega
        | cons _ _ => simp at hw ⊢; omega
      have hrec : wnd (w.map some ++ slideStream (b :: z)) =
          wnd ((w.tail ++ [b]).map some ++ slideStream z) := by
        rw [slideStream, show w.map some ++ (none :: some b :: slideStream z) =
            (w.map some ++ [none, some b]) ++ slideStream z by simp]
        conv_lhs => rw [wnd_append]
        conv_rhs => rw [wnd_append]
        rw [hstep, wnd_map_some]
      rw [hrec, ih (w.tail ++ [b]) htail_len]
      have hlast_step : lastN a₀ n (w ++ [b]) = w.tail ++ [b] := by
        cases w with
        | nil => simp at hw; omega
        | cons c w' =>
            unfold lastN
            have hlen : (c :: w' ++ [b]).length = n + 1 := by simp at hw ⊢; omega
            rw [ite_eq_left_iff.mpr (fun hc => absurd (by omega : n ≤ (c :: w' ++ [b]).length) hc)]
            have hsub : (c :: w' ++ [b]).length - n = 1 := by omega
            rw [hsub]
            simp
      rw [show w ++ b :: z = (w ++ [b]) ++ z by simp]
      rw [lastN_append_left a₀ n (w ++ [b]) z, hlast_step]

/-- **Variable-size dominates fixed-size (`FL a₀ L n ≤ VL L n`, GJL18 Section 2.2).** -/
theorem FL_le_VL [Fintype α] (a₀ : α) (L : Set (List α)) (n : ℕ) :
    FL a₀ L n ≤ VL L n := by
  cases n with
  | zero =>
      have hle : fixedMinStates a₀ L 0 ≤ 1 := by
        have h := fixedMinStates_le_card_pow a₀ L 0
        simpa using h
      have h1 := one_le_fixedMinStates a₀ L 0
      have heq : fixedMinStates a₀ L 0 = 1 := by omega
      simp [FL, heq]
  | succ m =>
      have hcard : fixedMinStates a₀ L (m + 1) ≤ varReachCard L (m + 1) := by
        let rep : FixedMNQuot a₀ L (m + 1) → List α :=
          fun q => lastN a₀ (m + 1) (Classical.choose (Quotient.exists_rep q))
        have hrep_len : ∀ q, (rep q).length = m + 1 := fun q => lastN_length a₀ (m + 1) _
        have hrep_q : ∀ q, Quotient.mk (fixedMNSetoid a₀ L (m + 1)) (rep q) = q := fun q => by
          have h0 : Quotient.mk (fixedMNSetoid a₀ L (m + 1))
              (Classical.choose (Quotient.exists_rep q)) = q :=
            Classical.choose_spec (Quotient.exists_rep q)
          exact (Quotient.sound (fun z =>
            (fixedMN_lastN a₀ L (m + 1) (Classical.choose (Quotient.exists_rep q)) z).symm)).trans h0
        let f : FixedMNQuot a₀ L (m + 1) → { q // q ∈ varReachFinset L (m + 1) } := fun q =>
          ⟨Quotient.mk (varMNSetoid L) ((rep q).map some),
            (mem_varReachFinset_iff L (m + 1) _).mpr
              ⟨(rep q).map some, boundedStream_map_some (le_of_eq (hrep_len q)), rfl⟩⟩
        have hinj : Function.Injective f := by
          intro q₁ q₂ hEq
          have hmn : VarMN L ((rep q₁).map some) ((rep q₂).map some) :=
            Quotient.exact (congrArg Subtype.val hEq)
          rw [← hrep_q q₁, ← hrep_q q₂]
          apply Quotient.sound
          intro z
          have hz := hmn (slideStream z)
          change wnd ((rep q₁).map some ++ slideStream z) ∈ L ↔
            wnd ((rep q₂).map some ++ slideStream z) ∈ L at hz
          rw [wnd_append_slideStream a₀ (by omega) (rep q₁) (hrep_len q₁) z,
            wnd_append_slideStream a₀ (by omega) (rep q₂) (hrep_len q₂) z] at hz
          exact hz
        have h := Fintype.card_le_of_injective f hinj
        simpa [fixedMinStates, varReachCard] using h
      exact Nat.log_mono_right hcard

end VariableWindow

/-! ## Section 4: Suffix/Prefix Testability, `Lemma 5`, and `Theorem 3` -/

section SuffixTestability

variable {α : Type}

/-- A language `L` is `k`-suffix testable if membership of `x ++ z` depends only on `z`
whenever `|z| = k`. -/
def IsSuffixTestable (k : ℕ) (L : Set (List α)) : Prop :=
  ∀ x y z : List α, z.length = k → (x ++ z ∈ L ↔ y ++ z ∈ L)

/-- A language `L` is suffix testable if it is `k`-suffix testable for some `k`. -/
def SuffixTestable (L : Set (List α)) : Prop :=
  ∃ k : ℕ, IsSuffixTestable k L

/-- A language `L` is `k`-prefix testable if membership of `z ++ x` depends only on `z`
whenever `|z| = k`. -/
def IsPrefixTestable (k : ℕ) (L : Set (List α)) : Prop :=
  ∀ x y z : List α, z.length = k → (z ++ x ∈ L ↔ z ++ y ∈ L)

/-- A language `L` is prefix testable if it is `k`-prefix testable for some `k`. -/
def PrefixTestable (L : Set (List α)) : Prop :=
  ∃ k : ℕ, IsPrefixTestable k L

/-- A language `L` is `f`-suffix definable if for all `n` and `|u ++ w| = |v ++ w| = n` with
`|w| = f n`, `u ++ w ∈ L ↔ v ++ w ∈ L`. -/
def IsSuffixDefinable (f : ℕ → ℕ) (L : Set (List α)) : Prop :=
  ∀ n : ℕ, ∀ u v w : List α,
    (u ++ w).length = n → (v ++ w).length = n → w.length = f n → (u ++ w ∈ L ↔ v ++ w ∈ L)

/-- A language `L` is `f`-prefix definable if for all `n` and `|u ++ v| = |u ++ w| = n` with
`|u| = f n`, `u ++ v ∈ L ↔ u ++ w ∈ L`. -/
def IsPrefixDefinable (f : ℕ → ℕ) (L : Set (List α)) : Prop :=
  ∀ n : ℕ, ∀ u v w : List α,
    (u ++ v).length = n → (u ++ w).length = n → u.length = f n → (u ++ v ∈ L ↔ u ++ w ∈ L)

/-- A language `L` is a length language if membership depends only on word length. -/
def IsLengthLang (L : Set (List α)) : Prop :=
  ∀ u v : List α, u.length = v.length → (u ∈ L ↔ v ∈ L)

/-- Reversal of a language: `revLang L = { w | w.reverse ∈ L }`. -/
def revLang (L : Set (List α)) : Set (List α) :=
  { w | w.reverse ∈ L }

/-- `revLang (revLang L) = L`. -/
@[simp] theorem revLang_revLang (L : Set (List α)) : revLang (revLang L) = L := by
  ext w; simp [revLang]

/-- `IsSuffixDefinable f L ↔ IsPrefixDefinable f (revLang L)`. -/
theorem isSuffixDefinable_iff_prefix_rev (f : ℕ → ℕ) (L : Set (List α)) :
    IsSuffixDefinable f L ↔ IsPrefixDefinable f (revLang L) := by
  constructor
  · intro h n u v w huv huw hulen
    change (u ++ v).reverse ∈ L ↔ (u ++ w).reverse ∈ L
    rw [List.reverse_append, List.reverse_append]
    exact h n v.reverse w.reverse u.reverse
      (by simpa [List.length_append, Nat.add_comm] using huv)
      (by simpa [List.length_append, Nat.add_comm] using huw)
      (by simpa using hulen)
  · intro h n u v w huw hvw hwlen
    have hr := h n w.reverse u.reverse v.reverse
      (by simpa [List.length_append, Nat.add_comm] using huw)
      (by simpa [List.length_append, Nat.add_comm] using hvw)
      (by simpa using hwlen)
    change (w.reverse ++ u.reverse).reverse ∈ L ↔ (w.reverse ++ v.reverse).reverse ∈ L at hr
    simpa [List.reverse_append] using hr

/-- `IsSuffixTestable k L ↔ IsPrefixTestable k (revLang L)`. -/
theorem isSuffixTestable_iff_prefix_rev (k : ℕ) (L : Set (List α)) :
    IsSuffixTestable k L ↔ IsPrefixTestable k (revLang L) := by
  constructor
  · intro h x y z hz
    change (z ++ x).reverse ∈ L ↔ (z ++ y).reverse ∈ L
    rw [List.reverse_append, List.reverse_append]
    exact h x.reverse y.reverse z.reverse (by simpa using hz)
  · intro h x y z hz
    have hr := h x.reverse y.reverse z.reverse (by simpa using hz)
    change (z.reverse ++ x.reverse).reverse ∈ L ↔ (z.reverse ++ y.reverse).reverse ∈ L at hr
    simpa [List.reverse_append] using hr

/-- Reversal preserves length languages. -/
theorem isLengthLang_rev {L : Set (List α)} (h : IsLengthLang L) : IsLengthLang (revLang L) :=
  fun u v huv => h u.reverse v.reverse (by simpa using huv)

/-- Monotonicity of suffix testability: `k`-suffix testable implies `k'`-suffix testable
for all `k ≤ k'`. -/
theorem IsSuffixTestable.mono {k k' : ℕ} {L : Set (List α)} (hkk' : k ≤ k')
    (h : IsSuffixTestable k L) : IsSuffixTestable k' L := by
  intro x y z hz
  have hsplit : z = z.take (k' - k) ++ z.drop (k' - k) := (List.take_append_drop _ _).symm
  have hlen : (z.drop (k' - k)).length = k := by simp [hz]; omega
  rw [hsplit, ← List.append_assoc, ← List.append_assoc]
  exact h (x ++ z.take (k' - k)) (y ++ z.take (k' - k)) (z.drop (k' - k)) hlen

/-- Monotonicity of prefix definability: `f ≤ g` implies `f`-prefix definable → `g`-prefix definable. -/
theorem IsPrefixDefinable.mono {f g : ℕ → ℕ} {L : Set (List α)} (hfg : ∀ n, f n ≤ g n)
    (h : IsPrefixDefinable f L) : IsPrefixDefinable g L := by
  intro n u v w huv huw hug
  have hle : f n ≤ u.length := hug ▸ hfg n
  have hsplit : u = u.take (f n) ++ u.drop (f n) := (List.take_append_drop _ _).symm
  rw [hsplit, List.append_assoc, List.append_assoc]
  exact h n (u.take (f n)) (u.drop (f n) ++ v) (u.drop (f n) ++ w)
    (by simpa [← List.append_assoc, ← hsplit] using huv)
    (by simpa [← List.append_assoc, ← hsplit] using huw)
    (by simp [hle])

/-- Finite Boolean algebra generated by a family of base languages `B`. -/
inductive BoolComb (B : Set (List α) → Prop) : Set (List α) → Prop where
  -- Every generator in `B` is in `BoolComb B`.
  | base {L : Set (List α)} (h : B L) : BoolComb B L
  -- Closure under complement.
  | compl {L : Set (List α)} (h : BoolComb B L) : BoolComb B Lᶜ
  -- Closure under union.
  | union {L₁ L₂ : Set (List α)} (h₁ : BoolComb B L₁) (h₂ : BoolComb B L₂) :
      BoolComb B (L₁ ∪ L₂)

/-- `BoolComb B` is closed under intersection. -/
theorem BoolComb.inter {B : Set (List α) → Prop} {L₁ L₂ : Set (List α)}
    (h₁ : BoolComb B L₁) (h₂ : BoolComb B L₂) : BoolComb B (L₁ ∩ L₂) := by
  have heq : L₁ ∩ L₂ = (L₁ᶜ ∪ L₂ᶜ)ᶜ := by ext w; simp
  rw [heq]
  exact .compl (.union (.compl h₁) (.compl h₂))

/-- `BoolComb B` is closed under finite indexed unions over a `Finset`. -/
theorem BoolComb.biUnion {B : Set (List α) → Prop} {ι : Type} (s : Finset ι)
    (f : ι → Set (List α)) (hEmpty : BoolComb B ∅)
    (hf : ∀ i ∈ s, BoolComb B (f i)) :
    BoolComb B (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hEmpty
  | insert a s ha ih =>
      have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
        ext w; simp
      rw [heq]
      exact .union (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `BoolComb` is monotone in its generator predicate. -/
theorem BoolComb.mono {B₁ B₂ : Set (List α) → Prop} (hsub : ∀ L, B₁ L → B₂ L)
    {L : Set (List α)} (h : BoolComb B₁ L) : BoolComb B₂ L := by
  induction h with
  | base hb => exact .base (hsub _ hb)
  | compl _ ih => exact .compl ih
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂

/-- `BoolComb` is idempotent (`BoolComb (BoolComb B) L → BoolComb B L`). -/
theorem BoolComb.flatten {B : Set (List α) → Prop} {L : Set (List α)}
    (h : BoolComb (BoolComb B) L) : BoolComb B L := by
  induction h with
  | base hb => exact hb
  | compl _ ih => exact .compl ih
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂

/-- Suffix ideal `Σ^* w = { x ++ w | x ∈ Σ^* }`. -/
def suffixIdeal (w : List α) : Set (List α) :=
  { u | ∃ x : List α, u = x ++ w }

/-- Exact Boolean-combination characterization of `k`-suffix testability over a finite alphabet
(GJL18 Section 3, p. 15:5): `L` is `k`-suffix testable iff `L` is a finite Boolean combination
of ideals `Σ^* w` with `|w| ≤ k`. -/
theorem isSuffixTestable_iff_boolComb_ideals [Fintype α] (k : ℕ) (L : Set (List α)) :
    IsSuffixTestable k L ↔ BoolComb (fun M => ∃ w : List α, w.length ≤ k ∧ M = suffixIdeal w) L := by
  classical
  let Gen : Set (List α) → Prop := fun M => ∃ w : List α, w.length ≤ k ∧ M = suffixIdeal w
  have hUniv : BoolComb Gen Set.univ := by
    refine .base ⟨[], Nat.zero_le k, ?_⟩
    ext u; simp [suffixIdeal]
  have hEmpty : BoolComb Gen ∅ := by
    have : (∅ : Set (List α)) = Set.univᶜ := by ext u; simp
    rw [this]; exact .compl hUniv
  constructor
  · intro hst
    -- Every single word `w` of length `< k` is `Σ^* w \ ⋃_{a ∈ Σ} Σ^* (a :: w)`.
    have hSingle : ∀ w : List α, w.length < k → BoolComb Gen ({w} : Set (List α)) := by
      intro w hw
      have hExt : ({w} : Set (List α)) =
          suffixIdeal w ∩ (⋃ a ∈ (Finset.univ : Finset α), suffixIdeal (a :: w))ᶜ := by
        ext u
        simp only [Set.mem_singleton_iff, Set.mem_inter_iff, suffixIdeal, Set.mem_ofPred_eq,
          Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ]
        constructor
        · rintro rfl
          refine ⟨⟨[], by simp⟩, ?_⟩
          rintro ⟨a, _, x, hEq⟩
          have hlen := congrArg List.length hEq
          simp at hlen
          omega
        · rintro ⟨⟨x, rfl⟩, hno⟩
          cases x using List.reverseRecOn with
          | nil => simp
          | append_singleton x' a =>
              exfalso
              exact hno ⟨a, trivial, x', by simp [List.append_assoc]⟩
      rw [hExt]
      apply BoolComb.inter (.base ⟨w, Nat.le_of_lt hw, rfl⟩)
      apply BoolComb.compl
      apply BoolComb.biUnion Finset.univ (fun a => suffixIdeal (a :: w)) hEmpty
      intro a _
      exact .base ⟨a :: w, by simpa using Nat.succ_le_of_lt hw, rfl⟩
    -- Decompose `L` into short words (`|w| < k`) and long words (`|w| ≥ k`).
    let shortSet : Finset (BoundedWord α k) :=
      Finset.univ.filter (fun bw => bw.toList.length < k ∧ bw.toList ∈ L)
    let longSet : Finset (Fin k → α) :=
      Finset.univ.filter (fun v => List.ofFn v ∈ L)
    have hDecomp : L =
        (⋃ bw ∈ shortSet, ({bw.toList} : Set (List α))) ∪
          (⋃ v ∈ longSet, suffixIdeal (List.ofFn v)) := by
      ext u
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, shortSet, longSet]
      constructor
      · intro hu
        by_cases hlt : u.length < k
        · left
          refine ⟨⟨⟨u.length, by omega⟩, fun i => u.get i⟩, ⟨?_, ?_⟩, ?_⟩
          · have hof : List.ofFn (fun i : Fin u.length => u.get i) = u := by
              apply List.ext_getElem <;> simp
            simpa [BoundedWord.toList, hof] using hlt
          · have hof : List.ofFn (fun i : Fin u.length => u.get i) = u := by
              apply List.ext_getElem <;> simp
            simpa [BoundedWord.toList, hof] using hu
          · apply List.ext_getElem <;> simp [BoundedWord.toList]
        · right
          push Not at hlt
          let z := u.drop (u.length - k)
          have hzlen : z.length = k := by simp [z]; omega
          refine ⟨fun i => z.get (Fin.cast hzlen.symm i), ?_, ?_⟩
          · have hof : List.ofFn (fun i : Fin k => z.get (Fin.cast hzlen.symm i)) = z := by
              apply List.ext_getElem
              · simp [hzlen]
              · intro i h1 h2; simp
            rw [hof]
            have hsplit : u = u.take (u.length - k) ++ z := (List.take_append_drop _ _).symm
            rw [hsplit] at hu
            exact (hst (u.take (u.length - k)) [] z hzlen).mp hu
          · have hof : List.ofFn (fun i : Fin k => z.get (Fin.cast hzlen.symm i)) = z := by
              apply List.ext_getElem
              · simp [hzlen]
              · intro i h1 h2; simp
            rw [hof]
            exact ⟨u.take (u.length - k), (List.take_append_drop _ _).symm⟩
      · rintro (⟨bw, ⟨_, hbwL⟩, rfl⟩ | ⟨v, hvL, ⟨x, rfl⟩⟩)
        · exact hbwL
        · exact (hst [] x (List.ofFn v) (by simp)).mp hvL
    rw [hDecomp]
    apply BoolComb.union
    · apply BoolComb.biUnion shortSet _ hEmpty
      intro bw hbw
      exact hSingle bw.toList (Finset.mem_filter.mp hbw).2.1
    · apply BoolComb.biUnion longSet _ hEmpty
      intro v _
      exact .base ⟨List.ofFn v, by simp, rfl⟩
  · intro hbc
    induction hbc with
    | base hb =>
        obtain ⟨w, hw, rfl⟩ := hb
        intro x y z hz
        simp only [suffixIdeal, Set.mem_ofPred_eq]
        have hiff : ∀ p : List α, (∃ t, p ++ z = t ++ w) ↔ ∃ t, z = t ++ w := fun p => by
          constructor
          · rintro ⟨t, ht⟩
            have hlen : w.length ≤ z.length := by omega
            have hdrop := congrArg (List.drop (p.length + (z.length - w.length))) ht
            have h1 : (p ++ z).drop (p.length + (z.length - w.length)) =
                z.drop (z.length - w.length) := by
              rw [← List.drop_drop, List.drop_left]
            have hlen_t : t.length = p.length + (z.length - w.length) := by
              have := congrArg List.length ht; simp at this; omega
            rw [h1, ← hlen_t, List.drop_left] at hdrop
            refine ⟨z.take (z.length - w.length), ?_⟩
            calc
              z = z.take (z.length - w.length) ++ z.drop (z.length - w.length) :=
                (List.take_append_drop _ _).symm
              _ = z.take (z.length - w.length) ++ w := by rw [hdrop]
          · rintro ⟨t, rfl⟩
            exact ⟨p ++ t, by simp [List.append_assoc]⟩
        rw [hiff x, hiff y]
    | compl _ ih =>
        intro x y z hz
        exact not_congr (ih x y z hz)
    | union _ _ ih₁ ih₂ =>
        intro x y z hz
        exact or_congr (ih₁ x y z hz) (ih₂ x y z hz)

/-- State-distance predicate `d(p, q) ≤ k` for a DFA `A` (GJL18 Section 3.1): `p` and `q`
agree on all words of length `≥ k`. -/
def stateDistLe {Q : Type} (A : RS59DFA Q α) (p q : Q) (k : ℕ) : Prop :=
  ∀ z : List α, k ≤ z.length → A.accept (A.evalFrom p z) = A.accept (A.evalFrom q z)

/-- `k`-step state-convergence relation on a DFA `A`: `∀ z, |z| = k → evalFrom p z = evalFrom q z`. -/
def stateConvAt {Q : Type} (A : RS59DFA Q α) (k : ℕ) (p q : Q) : Prop :=
  ∀ z : List α, z.length = k → A.evalFrom p z = A.evalFrom q z

/-- `stateConvAt A k` is an equivalence relation on `Q`. -/
theorem stateConvAt_equiv {Q : Type} (A : RS59DFA Q α) (k : ℕ) :
    Equivalence (stateConvAt A k) where
  refl _ _ _ := rfl
  symm h z hz := (h z hz).symm
  trans h₁ h₂ z hz := (h₁ z hz).trans (h₂ z hz)

/-- `stateConvAt A k` refines `stateConvAt A (k + 1)`. -/
theorem stateConvAt_step {Q : Type} (A : RS59DFA Q α) (k : ℕ) {p q : Q}
    (h : stateConvAt A k p q) : stateConvAt A (k + 1) p q := by
  intro z hz
  cases hz' : z using List.reverseRecOn with
  | nil => simp [hz'] at hz
  | append_singleton z' a =>
      have hlen : z'.length = k := by
        rw [hz'] at hz; simp at hz; omega
      rw [RS59DFA.evalFrom_append, RS59DFA.evalFrom_append, h z' hlen]

/-- Stabilization lemma: if `stateConvAt A m` equals `stateConvAt A (m + 1)`, then
`stateConvAt A m = stateConvAt A (m + t)` for all `t`. -/
theorem stateConvAt_stable {Q : Type} (A : RS59DFA Q α) (m : ℕ)
    (hstab : ∀ p q, stateConvAt A (m + 1) p q → stateConvAt A m p q) :
    ∀ t p q, stateConvAt A (m + t) p q → stateConvAt A m p q := by
  intro t
  induction t with
  | zero => intro p q h; exact h
  | succ t ih =>
      intro p q h
      apply hstab
      intro z hz
      cases z with
      | nil => simp at hz
      | cons a z' =>
          have hlen : z'.length = m := by simp at hz; omega
          have hmt : stateConvAt A (m + t) (A.step p a) (A.step q a) := by
            intro w hw
            exact h (a :: w) (by simp [hw]; omega)
          exact ih (A.step p a) (A.step q a) hmt z' hlen

/-- **Lemma 5 (GJL18, inline `0`-BB with sharpened `|Q| - 1` bound):**
For any finite minimal DFA `A` (all states reachable, distinct states have distinct residual
languages):
- `(i)` `stateDistLe A p q k ↔ stateConvAt A k p q`;
- `(ii)` `A.accepts` is `k`-suffix testable iff `∀ p q, stateDistLe A p q k`;
- `(iii)` if `A.accepts` is `k`-suffix testable for some `k`, then `A.accepts` is
  `(|Q| - 1)`-suffix testable (and hence `|Q|`-suffix testable). -/
theorem gjl18_lemma5 {Q : Type} [Fintype Q] (A : RS59DFA Q α)
    (hreach : ∀ q : Q, ∃ w : List α, A.eval w = q)
    (hmin : ∀ p q : Q, (∀ z : List α, A.accept (A.evalFrom p z) = A.accept (A.evalFrom q z)) →
      p = q) :
    (∀ p q k, stateDistLe A p q k ↔ stateConvAt A k p q) ∧
    (∀ k, IsSuffixTestable k { w | A.accepts w } ↔ ∀ p q, stateDistLe A p q k) ∧
    (∀ k, IsSuffixTestable k { w | A.accepts w } →
      IsSuffixTestable (Fintype.card Q - 1) { w | A.accepts w } ∧
      IsSuffixTestable (Fintype.card Q) { w | A.accepts w }) := by
  have h1 : ∀ k p q, stateDistLe A p q k ↔ stateConvAt A k p q := by
    intro k
    induction k with
    | zero =>
        intro p q
        constructor
        · intro h z hz
          have hnil : z = [] := List.eq_nil_of_length_eq_zero hz
          subst hnil
          exact hmin p q (fun w => h w (Nat.zero_le _))
        · intro h z _
          have hpq : p = q := h [] rfl
          rw [hpq]
    | succ k ih =>
        intro p q
        constructor
        · intro h z hz
          cases z with
          | nil => simp at hz
          | cons a z' =>
              have hdist_step : stateDistLe A (A.step p a) (A.step q a) k := by
                intro w hw
                exact h (a :: w) (by simp; omega)
              exact (ih (A.step p a) (A.step q a)).mp hdist_step z' (by simp at hz; omega)
        · intro h z hz
          have hsplit : z = z.take (k + 1) ++ z.drop (k + 1) := (List.take_append_drop _ _).symm
          rw [hsplit, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
          rw [h (z.take (k + 1)) (by simp [hz])]
  have h2 : ∀ k, IsSuffixTestable k { w | A.accepts w } ↔ ∀ p q, stateDistLe A p q k := by
    intro k
    constructor
    · intro hst p q z hz
      obtain ⟨x, rfl⟩ := hreach p
      obtain ⟨y, rfl⟩ := hreach q
      have hsplit : z = z.take (z.length - k) ++ z.drop (z.length - k) :=
        (List.take_append_drop _ _).symm
      have hlen : (z.drop (z.length - k)).length = k := by simp; omega
      have hiff := hst (x ++ z.take (z.length - k)) (y ++ z.take (z.length - k))
        (z.drop (z.length - k)) hlen
      simp only [Set.mem_ofPred_eq, RS59DFA.accepts, List.append_assoc, ← hsplit,
        RS59DFA.eval_append] at hiff
      cases hx : A.accept (A.evalFrom (A.eval x) z) <;>
        cases hy : A.accept (A.evalFrom (A.eval y) z) <;> simp [hx, hy] at hiff ⊢
    · intro hall x y z hz
      have hconv := (h1 k (A.eval x) (A.eval y)).mp (hall (A.eval x) (A.eval y)) z hz
      simp only [Set.mem_ofPred_eq, RS59DFA.accepts, RS59DFA.eval_append, hconv]
  refine ⟨fun p q k => h1 k p q, h2, ?_⟩
  intro k hst
  -- Ascending coarsening chain `R_m := stateConvAt A m` on finite `Q` (`|Q| ≥ 1` via `A.start`).
  have hQpos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  -- Number of classes of `stateConvAt A m` is `≤ |Q| - m` until stabilization.
  have hex_stab : ∃ m ≤ Fintype.card Q - 1,
      ∀ p q, stateConvAt A (m + 1) p q → stateConvAt A m p q := by
    by_contra hno
    push Not at hno
    have hdec : ∀ m ≤ Fintype.card Q,
        (relClasses (stateConvAt A m)).card + m ≤ Fintype.card Q := by
      intro m
      induction m with
      | zero =>
          intro _
          have hle : (relClasses (stateConvAt A 0)).card ≤ Fintype.card Q := by
            classical
            calc
              (relClasses (stateConvAt A 0)).card
                  ≤ (Finset.univ : Finset Q).card := Finset.card_image_le
              _ = Fintype.card Q := Finset.card_univ
          omega
      | succ m ih =>
          intro hm
          obtain ⟨p, q, hpq1, hpq0⟩ := hno m (by omega)
          have hlt := card_relClasses_lt_of_strict_refines
            (stateConvAt_equiv A (m + 1)) (stateConvAt_equiv A m)
            (fun _ _ h => stateConvAt_step A m h) hpq1 hpq0
          have ihm := ih (by omega)
          omega
    have hpos_cls : 1 ≤ (relClasses (stateConvAt A (Fintype.card Q))).card :=
      Finset.one_le_card.mpr ⟨relClass (stateConvAt A (Fintype.card Q)) A.start,
        relClass_mem_relClasses _ A.start⟩
    have htop := hdec (Fintype.card Q) le_rfl
    omega
  obtain ⟨m, hmle, hstab⟩ := hex_stab
  have htotal_k : ∀ p q, stateConvAt A k p q :=
    fun p q => (h1 k p q).mp ((h2 k).mp hst p q)
  have htotal_max : ∀ p q, stateConvAt A (m + k) p q := by
    intro p q
    have hmono : ∀ d, stateConvAt A k p q → stateConvAt A (k + d) p q := by
      intro d
      induction d with
      | zero => intro h; exact h
      | succ d ih => intro h; exact stateConvAt_step A (k + d) (ih h)
    simpa [Nat.add_comm] using hmono m (htotal_k p q)
  have htotal_m : ∀ p q, stateConvAt A m p q :=
    fun p q => stateConvAt_stable A m hstab k p q (htotal_max p q)
  have hst_m : IsSuffixTestable m { w | A.accepts w } :=
    (h2 m).mpr fun p q => (h1 m p q).mpr (htotal_m p q)
  exact ⟨hst_m.mono hmle, hst_m.mono (by omega)⟩

/-- **Theorem 3 (GJL18):** Every language `L ⊆ Σ^*` is `(2 ^ (FL(n) + 1) - 1)`-suffix definable. -/
theorem gjl18_theorem3_suffix_definable [Fintype α] (a₀ : α) (L : Set (List α)) :
    IsSuffixDefinable (fun n => 2 ^ (FL a₀ L n + 1) - 1) L := by
  intro n u v w huw hvw hwlen
  have hLn_st : IsSuffixTestable n (fixedLang a₀ L n) := by
    intro x y z hz
    change lastN a₀ n (x ++ z) ∈ L ↔ lastN a₀ n (y ++ z) ∈ L
    rw [lastN_append_right_eq x hz, lastN_append_right_eq y hz]
  have hAccEq : { x | (fixedMinDFA a₀ L n).accepts x } = fixedLang a₀ L n := by
    ext x; exact fixedMinDFA_accepts a₀ L n x
  have hst_card : IsSuffixTestable (fixedMinStates a₀ L n) (fixedLang a₀ L n) := by
    rw [← hAccEq] at hLn_st ⊢
    exact ((gjl18_lemma5 (fixedMinDFA a₀ L n) (fixedMinDFA_reachable a₀ L n)
      (fun _ _ h => fixedMinDFA_minimal a₀ L n h)).2.2 n hLn_st).2
  have hle : fixedMinStates a₀ L n ≤ 2 ^ (FL a₀ L n + 1) - 1 :=
    le_two_pow_log_succ_sub_one (one_le_fixedMinStates a₀ L n)
  have hst_f : IsSuffixTestable (2 ^ (FL a₀ L n + 1) - 1) (fixedLang a₀ L n) :=
    hst_card.mono hle
  have h1 : u ++ w ∈ fixedLang a₀ L n ↔ u ++ w ∈ L := by
    change lastN a₀ n (u ++ w) ∈ L ↔ u ++ w ∈ L
    rw [lastN_eq_self huw]
  have h2 : v ++ w ∈ fixedLang a₀ L n ↔ v ++ w ∈ L := by
    change lastN a₀ n (v ++ w) ∈ L ↔ v ++ w ∈ L
    rw [lastN_eq_self hvw]
  rw [← h1, ← h2]
  exact hst_f u v w hwlen

end SuffixTestability

/-! ## Section 5: Grammar Bridges (`CS63CFG ↔ GreibCFG ↔ ParikhCFG`), Reversal, and Left Quotients -/

section GrammarBridges

/-- Converts a `CS63CFG` symbol `Sum T N` to a `GreibCFG` symbol `Sym N T`. -/
def cs63SymToGreib {T N : Type} : CS63DyckAndCFGCore.Symbol T N → Sym N T
  | Sum.inl a => Sym.tm a
  | Sum.inr A => Sym.nt A

/-- Converts a `GreibCFG` symbol `Sym N T` to a `CS63CFG` symbol `Sum T N`. -/
def greibSymToCS63 {N T : Type} : Sym N T → CS63DyckAndCFGCore.Symbol T N
  | Sym.tm a => Sum.inl a
  | Sym.nt A => Sum.inr A

/-- Converts a `CS63CFG T N` into an equivalent `GreibCFG N T`. -/
def cs63ToGreib {T N : Type} (G : CS63CFG T N) : GreibCFG N T where
  start := G.start
  rules := G.rules.map fun r => Rule.mk r.1 (r.2.map cs63SymToGreib)

/-- Converts a `GreibCFG N T` into an equivalent `CS63CFG T N`. -/
def greibToCS63 {N T : Type} (G : GreibCFG N T) : CS63CFG T N where
  start := G.start
  rules := G.rules.map fun r => (r.lhs, r.rhs.map greibSymToCS63)

/-- `cs63ToGreib` preserves exact generated language. -/
theorem cs63ToGreib_lang {T N : Type} (G : CS63CFG T N) :
    lang (cs63ToGreib G) = G.lang := by
  have hfwd : ∀ {k : ℕ} {γ : List (Sym N T)} {w : List T},
      YieldsN (cs63ToGreib G) k γ w →
      ∀ α : List (CS63DyckAndCFGCore.Symbol T N), γ = α.map cs63SymToGreib → Gen G α w := by
    intro k γ w h
    induction h with
    | nil =>
        intro α hα
        cases α with
        | nil => exact Gen.nil
        | cons _ _ => simp at hα
    | cons_tm a _ ih =>
        intro α hα
        cases α with
        | nil => simp at hα
        | cons s α' =>
            cases s with
            | inl a' =>
                simp only [List.map_cons, cs63SymToGreib, List.cons.injEq, Sym.tm.injEq] at hα
                rcases hα with ⟨rfl, hrest⟩
                exact Gen.cons_term (ih α' hrest)
            | inr _ => simp [cs63SymToGreib] at hα
    | @cons_nt r hr _ _ _ _ _ _ _ ih₁ ih₂ =>
        intro α hα
        cases α with
        | nil => simp at hα
        | cons s α' =>
            cases s with
            | inl _ => simp [cs63SymToGreib] at hα
            | inr A =>
                simp only [List.map_cons, cs63SymToGreib, List.cons.injEq, Sym.nt.injEq] at hα
                rcases hα with ⟨hA, hrest⟩
                simp only [cs63ToGreib, List.mem_map] at hr
                obtain ⟨⟨B, rhs⟩, hrule, rfl⟩ := hr
                dsimp at hA
                subst hA
                exact Gen.cons_nonterm hrule (ih₁ rhs rfl) (ih₂ α' hrest)
  have hbwd : ∀ {α : List (CS63DyckAndCFGCore.Symbol T N)} {w : List T},
      Gen G α w → Yields (cs63ToGreib G) (α.map cs63SymToGreib) w := by
    intro α w h
    induction h with
    | nil => exact ⟨0, .nil⟩
    | cons_term _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k, .cons_tm _ hk⟩
    | @cons_nonterm A rhs α w₁ w₂ hr _ _ ih₁ ih₂ =>
        obtain ⟨k₁, h₁⟩ := ih₁
        obtain ⟨k₂, h₂⟩ := ih₂
        have hr' : Rule.mk A (rhs.map cs63SymToGreib) ∈ (cs63ToGreib G).rules :=
          List.mem_map.mpr ⟨(A, rhs), hr, rfl⟩
        exact ⟨k₁ + k₂ + 1, .cons_nt hr' h₁ h₂⟩
  ext w
  change w ∈ lang (cs63ToGreib G) ↔ w ∈ CS63CFG.lang G
  rw [mem_lang_iff_yields, CS63DyckAndCFGCore.mem_lang_iff_generates]
  constructor
  · rintro ⟨k, hk⟩
    exact hfwd hk [Sum.inr G.start] rfl
  · intro hg
    exact hbwd hg

/-- `greibToCS63` preserves exact generated language. -/
theorem greibToCS63_lang {N T : Type} (G : GreibCFG N T) :
    (greibToCS63 G).lang = lang G := by
  have hfwd : ∀ {α : List (CS63DyckAndCFGCore.Symbol T N)} {w : List T},
      Gen (greibToCS63 G) α w →
      ∀ γ : List (Sym N T), α = γ.map greibSymToCS63 → Yields G γ w := by
    intro α w h
    induction h with
    | nil =>
        intro γ hγ
        cases γ with
        | nil => exact ⟨0, .nil⟩
        | cons _ _ => simp at hγ
    | cons_term _ ih =>
        intro γ hγ
        cases γ with
        | nil => simp at hγ
        | cons s γ' =>
            cases s with
            | tm a' =>
                simp only [List.map_cons, greibSymToCS63, List.cons.injEq, Sum.inl.injEq] at hγ
                rcases hγ with ⟨rfl, hrest⟩
                obtain ⟨k, hk⟩ := ih γ' hrest
                exact ⟨k, .cons_tm _ hk⟩
            | nt _ => simp [greibSymToCS63] at hγ
    | @cons_nonterm A rhs α w₁ w₂ hr _ _ ih₁ ih₂ =>
        intro γ hγ
        cases γ with
        | nil => simp at hγ
        | cons s γ' =>
            cases s with
            | tm _ => simp [greibSymToCS63] at hγ
            | nt B =>
                simp only [List.map_cons, greibSymToCS63, List.cons.injEq, Sum.inr.injEq] at hγ
                rcases hγ with ⟨hAB, hrest⟩
                simp only [greibToCS63, List.mem_map] at hr
                obtain ⟨r, hrG, hEq⟩ := hr
                simp only [Prod.mk.injEq] at hEq
                rcases hEq with ⟨hrA, rfl⟩
                subst hAB; subst hrA
                obtain ⟨k₁, h₁⟩ := ih₁ r.rhs rfl
                obtain ⟨k₂, h₂⟩ := ih₂ γ' hrest
                exact ⟨k₁ + k₂ + 1, .cons_nt hrG h₁ h₂⟩
  have hbwd : ∀ {k : ℕ} {γ : List (Sym N T)} {w : List T},
      YieldsN G k γ w → Gen (greibToCS63 G) (γ.map greibSymToCS63) w := by
    intro k γ w h
    induction h with
    | nil => exact Gen.nil
    | cons_tm _ _ ih => exact Gen.cons_term ih
    | @cons_nt r hr _ _ _ _ _ _ _ ih₁ ih₂ =>
        have hr' : (r.lhs, r.rhs.map greibSymToCS63) ∈ (greibToCS63 G).rules :=
          List.mem_map.mpr ⟨r, hr, rfl⟩
        exact Gen.cons_nonterm hr' ih₁ ih₂
  ext w
  change w ∈ CS63CFG.lang (greibToCS63 G) ↔ w ∈ lang G
  rw [CS63DyckAndCFGCore.mem_lang_iff_generates, mem_lang_iff_yields]
  constructor
  · intro hg; exact hfwd hg [Sym.nt G.start] rfl
  · rintro ⟨k, hk⟩; exact hbwd hk

/-- Converts a `CS63CFG (Fin k) V` to an equivalent `ParikhCFG k V`. -/
def cs63ToParikh {k : ℕ} {V : Type} (G : CS63CFG (Fin k) V) : ParikhCFG k V where
  start := G.start
  prods := G.rules.map fun r =>
    CFGProd.mk r.1 (r.2.map fun s =>
      match s with
      | Sum.inl a => GrammarSymbol.term a
      | Sum.inr B => GrammarSymbol.nonterm B)

/-- Symbol conversion from `CS63CFG` to `ParikhCFG`. -/
def cs63SymToParikh {k : ℕ} {V : Type} :
    CS63DyckAndCFGCore.Symbol (Fin k) V → GrammarSymbol k V
  | Sum.inl a => GrammarSymbol.term a
  | Sum.inr B => GrammarSymbol.nonterm B

/-- `cs63ToParikh` preserves exact generated language. -/
theorem cs63ToParikh_lang {k : ℕ} {V : Type} (G : CS63CFG (Fin k) V) :
    cfgLanguage (cs63ToParikh G) = G.lang := by
  have hTree : ∀ {A : V} (t : ParseTree (cs63ToParikh G) A), Generates G A t.yield := by
    intro A t
    let motiveT := fun (A : V) (t : ParseTree (cs63ToParikh G) A) => Generates G A t.yield
    let motiveF := fun (rhs' : List (GrammarSymbol k V)) (f : ParseForest (cs63ToParikh G) rhs') =>
      ∀ rhs : List (CS63DyckAndCFGCore.Symbol (Fin k) V),
        rhs' = rhs.map cs63SymToParikh → Gen G rhs f.yield
    have hall := @ParseTree.rec k V (cs63ToParikh G) motiveT motiveF
      (fun {A rhs'} hr ch ih => by
        simp only [cs63ToParikh, List.mem_map] at hr
        obtain ⟨⟨B, rhs⟩, hrule, hEq⟩ := hr
        injection hEq with hBA hrhs
        subst hBA
        exact Generates.rule hrule (ih rhs hrhs.symm))
      (fun rhs h => by
        cases rhs with
        | nil => exact Gen.nil
        | cons _ _ => simp at h)
      (fun {a rest} tl ih rhs h => by
        cases rhs with
        | nil => simp at h
        | cons s rhs' =>
            cases s with
            | inl a' =>
                simp only [List.map_cons, cs63SymToParikh, List.cons.injEq,
                  GrammarSymbol.term.injEq] at h
                rcases h with ⟨rfl, hrest⟩
                exact Gen.cons_term (ih rhs' hrest)
            | inr _ => simp [cs63SymToParikh] at h)
      (fun {B rest} hd tl ih1 ih2 rhs h => by
        cases rhs with
        | nil => simp at h
        | cons s rhs' =>
            cases s with
            | inl _ => simp [cs63SymToParikh] at h
            | inr B' =>
                simp only [List.map_cons, cs63SymToParikh, List.cons.injEq,
                  GrammarSymbol.nonterm.injEq] at h
                rcases h with ⟨rfl, hrest⟩
                obtain ⟨rhsB, hrB, hgenB⟩ := generates_iff_exists_rule.mp ih1
                exact Gen.cons_nonterm hrB hgenB (ih2 rhs' hrest))
    exact hall t
  have hGen : ∀ {α : List (CS63DyckAndCFGCore.Symbol (Fin k) V)} {w : List (Fin k)},
      Gen G α w → ∃ f : ParseForest (cs63ToParikh G) (α.map cs63SymToParikh), f.yield = w := by
    intro α w h
    induction h with
    | nil => exact ⟨.nil, rfl⟩
    | cons_term _ ih =>
        obtain ⟨f, hf⟩ := ih
        exact ⟨.consTerm f, by simp [ParseForest.yield, hf]⟩
    | @cons_nonterm A rhs α w₁ w₂ hr _ _ ih₁ ih₂ =>
        obtain ⟨f₁, hf₁⟩ := ih₁
        obtain ⟨f₂, hf₂⟩ := ih₂
        have hr' : CFGProd.mk A (rhs.map cs63SymToParikh) ∈ (cs63ToParikh G).prods :=
          List.mem_map.mpr ⟨(A, rhs), hr, rfl⟩
        exact ⟨.consNonterm (.node hr' f₁) f₂,
          by simp [ParseForest.yield, ParseTree.yield, hf₁, hf₂]⟩
  ext w
  change w ∈ cfgLanguage (cs63ToParikh G) ↔ w ∈ CS63CFG.lang G
  rw [CS63DyckAndCFGCore.mem_lang_iff_generates]
  constructor
  · rintro ⟨t, rfl⟩; exact hTree t
  · intro hg
    obtain ⟨rhs, hr, hgen⟩ := generates_iff_exists_rule.mp hg
    obtain ⟨f, hf⟩ := hGen hgen
    have hr' : CFGProd.mk G.start (rhs.map cs63SymToParikh) ∈ (cs63ToParikh G).prods :=
      List.mem_map.mpr ⟨(G.start, rhs), hr, rfl⟩
    exact ⟨.node hr' f, hf⟩

/-- Reversed context-free grammar obtained by reversing every rule RHS. -/
def revCS63CFG {T N : Type} (G : CS63CFG T N) : CS63CFG T N where
  start := G.start
  rules := G.rules.map fun r => (r.1, r.2.reverse)

/-- `Gen` over an appended sentential form splits into two subderivations. -/
theorem gen_append_iff {T N : Type} {G : CS63CFG T N}
    {α β : List (CS63DyckAndCFGCore.Symbol T N)} {w : List T} :
    Gen G (α ++ β) w ↔ ∃ w₁ w₂, w = w₁ ++ w₂ ∧ Gen G α w₁ ∧ Gen G β w₂ := by
  induction α generalizing w with
  | nil =>
      constructor
      · intro h; exact ⟨[], w, rfl, Gen.nil, h⟩
      · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
        cases h₁; exact h₂
  | cons s α ih =>
      cases s with
      | inl a =>
          constructor
          · intro h
            cases h with
            | cons_term h' =>
                obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih.mp h'
                exact ⟨a :: w₁, w₂, rfl, Gen.cons_term h₁, h₂⟩
          · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
            cases h₁ with
            | cons_term h₁' =>
                exact Gen.cons_term (ih.mpr ⟨_, w₂, rfl, h₁', h₂⟩)
      | inr A =>
          constructor
          · intro h
            cases h with
            | cons_nonterm hr h₁ h₂ =>
                obtain ⟨w₂a, w₂b, rfl, h₂a, h₂b⟩ := ih.mp h₂
                exact ⟨_ ++ w₂a, w₂b, by simp [List.append_assoc],
                  Gen.cons_nonterm hr h₁ h₂a, h₂b⟩
          · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
            cases h₁ with
            | cons_nonterm hr h₁a h₁b =>
                rw [List.append_assoc]
                exact Gen.cons_nonterm hr h₁a (ih.mpr ⟨_, w₂, rfl, h₁b, h₂⟩)

/-- `revCS63CFG G` generates the exact reversed language `revLang G.lang`. -/
theorem revCS63CFG_lang {T N : Type} (G : CS63CFG T N) :
    (revCS63CFG G).lang = revLang G.lang := by
  have hrev : ∀ (H : CS63CFG T N) {α : List (CS63DyckAndCFGCore.Symbol T N)} {w : List T},
      Gen H α w → Gen (revCS63CFG H) α.reverse w.reverse := by
    intro H α w h
    induction h with
    | nil => exact Gen.nil
    | cons_term _ ih =>
        rw [List.reverse_cons, List.reverse_cons]
        exact gen_append_iff.mpr ⟨_, [_], rfl, ih, Gen.cons_term Gen.nil⟩
    | @cons_nonterm A rhs α w₁ w₂ hr _ _ ih₁ ih₂ =>
        rw [List.reverse_cons, List.reverse_append]
        have hr' : (A, rhs.reverse) ∈ (revCS63CFG H).rules :=
          List.mem_map.mpr ⟨(A, rhs), hr, rfl⟩
        exact gen_append_iff.mpr ⟨_, _, rfl, ih₂, by simpa using Gen.cons_nonterm hr' ih₁ Gen.nil⟩
  have hrev_inv : revCS63CFG (revCS63CFG G) = G := by
    cases G with
    | mk s rules =>
        simp [revCS63CFG, Function.comp_def]
  ext w
  change w ∈ CS63CFG.lang (revCS63CFG G) ↔ w.reverse ∈ CS63CFG.lang G
  rw [CS63DyckAndCFGCore.mem_lang_iff_generates, CS63DyckAndCFGCore.mem_lang_iff_generates]
  constructor
  · intro h
    have h2 := hrev (revCS63CFG G) h
    rw [hrev_inv] at h2
    simpa [Generates, revCS63CFG] using h2
  · intro h
    simpa [Generates, revCS63CFG] using hrev G h

/-- Context-free languages are closed under reversal. -/
theorem isCFL_rev {T : Type} {L : Language T} (hL : IsCFL L) : IsCFL (revLang L) := by
  obtain ⟨N, hFin, hDec, G, rfl⟩ := hL
  exact ⟨N, hFin, hDec, revCS63CFG G, revCS63CFG_lang G⟩

/-- Left quotient `u⁻¹ L = { w | u ++ w ∈ L }`. -/
def leftQuot {T : Type} (u : List T) (L : Set (List T)) : Set (List T) :=
  { w | u ++ w ∈ L }

/-- Embeds a `GreibCFG` symbol whose nonterminal lies in `allNTs G` into the quotient grammar's
symbol type. -/
def liftQuotSym {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    Sym N T → Option (CS63DyckAndCFGCore.Symbol T (Option { A : N // A ∈ allNTs G }))
  | Sym.tm c => some (Sum.inl c)
  | Sym.nt B => if hB : B ∈ allNTs G then some (Sum.inr (some ⟨B, hB⟩)) else none

/-- One-letter left-quotient grammar for a GNF grammar `G` (using fresh start `none` and finite
active nonterminal subtype `{ A // A ∈ allNTs G }`). -/
def gnfLeftQuotOne {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) (a : T) : CS63CFG T (Option { A : N // A ∈ allNTs G }) where
  start := none
  rules :=
    let initRules : List (Option { A : N // A ∈ allNTs G } ×
        List (CS63DyckAndCFGCore.Symbol T (Option { A : N // A ∈ allNTs G }))) :=
      G.rules.filterMap fun r =>
        if r.lhs = G.start then
          match r.rhs with
          | Sym.tm b :: rest =>
              if b = a then some (none, rest.filterMap (liftQuotSym G)) else none
          | _ => none
        else none
    let mainRules : List (Option { A : N // A ∈ allNTs G } ×
        List (CS63DyckAndCFGCore.Symbol T (Option { A : N // A ∈ allNTs G }))) :=
      G.rules.filterMap fun r =>
        if hA : r.lhs ∈ allNTs G then
          some (some ⟨r.lhs, hA⟩, r.rhs.filterMap (liftQuotSym G))
        else none
    initRules ++ mainRules

/-- Every nonterminal appearing in a rule of `G` belongs to `allNTs G`. -/
theorem mem_allNTs_of_rule_lhs {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : GreibCFG N T} {r : Rule N T} (hr : r ∈ G.rules) : r.lhs ∈ allNTs G := by
  simp only [allNTs, List.mem_dedup, List.mem_cons, List.mem_flatMap]
  right
  exact ⟨r, hr, Or.inl rfl⟩

/-- Every nonterminal appearing on a rule RHS of `G` belongs to `allNTs G`. -/
theorem mem_allNTs_of_rule_rhs {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : GreibCFG N T} {r : Rule N T} (hr : r ∈ G.rules) {B : N}
    (hB : Sym.nt B ∈ r.rhs) : B ∈ allNTs G := by
  simp only [allNTs, List.mem_dedup, List.mem_cons, List.mem_flatMap]
  right
  refine ⟨r, hr, Or.inr ?_⟩
  exact List.mem_filterMap.mpr ⟨Sym.nt B, hB, rfl⟩

/-- For a sentential form whose nonterminals all lie in `allNTs G`, `gnfLeftQuotOne G a` derives
exact `Yields G` words from `some ⟨A, _⟩`. -/
theorem gnfLeftQuotOne_gen_iff {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) (a : T) :
    ∀ (γ : List (Sym N T)), (∀ B, Sym.nt B ∈ γ → B ∈ allNTs G) →
      ∀ w : List T, Gen (gnfLeftQuotOne G a) (γ.filterMap (liftQuotSym G)) w ↔ Yields G γ w := by
  have hlift_rule : ∀ (r : Rule N T) (hr : r ∈ G.rules),
      (some ⟨r.lhs, mem_allNTs_of_rule_lhs hr⟩, r.rhs.filterMap (liftQuotSym G)) ∈
        (gnfLeftQuotOne G a).rules := by
    intro r hr
    simp only [gnfLeftQuotOne, List.mem_append, List.mem_filterMap]
    right
    refine ⟨r, hr, ?_⟩
    simp [mem_allNTs_of_rule_lhs hr]
  have hfwd : ∀ {α : List (CS63DyckAndCFGCore.Symbol T (Option { A : N // A ∈ allNTs G }))}
      {w : List T},
      Gen (gnfLeftQuotOne G a) α w →
      ∀ γ : List (Sym N T), (∀ B, Sym.nt B ∈ γ → B ∈ allNTs G) →
        α = γ.filterMap (liftQuotSym G) → Yields G γ w := by
    intro α w hg
    induction hg with
    | nil =>
        intro γ hγ hα
        cases γ with
        | nil => exact ⟨0, .nil⟩
        | cons s γ' =>
            cases s with
            | tm c => simp [liftQuotSym] at hα
            | nt B =>
                have hB := hγ B (List.mem_cons_self ..)
                simp [liftQuotSym, hB] at hα
    | @cons_term c α' w' _ ih =>
        intro γ hγ hα
        cases γ with
        | nil => simp at hα
        | cons s γ' =>
            cases s with
            | tm c' =>
                simp only [List.filterMap_cons, liftQuotSym, List.cons.injEq, Sum.inl.injEq] at hα
                rcases hα with ⟨rfl, hrest⟩
                obtain ⟨k, hk⟩ := ih γ' (fun B hB => hγ B (List.mem_cons_of_mem _ hB)) hrest
                exact ⟨k, .cons_tm c hk⟩
            | nt B =>
                have hB := hγ B (List.mem_cons_self ..)
                simp [liftQuotSym, hB] at hα
    | @cons_nonterm X rhsX α' w₁ w₂ hr _ _ ih₁ ih₂ =>
        intro γ hγ hα
        cases γ with
        | nil => simp at hα
        | cons s γ' =>
            cases s with
            | tm _ => simp [liftQuotSym] at hα
            | nt B =>
                have hB := hγ B (List.mem_cons_self ..)
                simp only [List.filterMap_cons, liftQuotSym, hB, ↓reduceDIte, List.cons.injEq,
                  Sum.inr.injEq] at hα
                rcases hα with ⟨rfl, hrest⟩
                simp only [gnfLeftQuotOne, List.mem_append, List.mem_filterMap] at hr
                rcases hr with ⟨r, _, hr'⟩ | ⟨r, hrG, hr'⟩
                · split_ifs at hr'
                  · cases hrr : r.rhs with
                    | nil => simp [hrr] at hr'
                    | cons s₀ rs =>
                        cases s₀ with
                        | nt _ => simp [hrr] at hr'
                        | tm b =>
                            simp only [hrr] at hr'
                            split_ifs at hr'
                            simp at hr'
                · split_ifs at hr' with hrl
                  simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at hr'
                  rcases hr' with ⟨rfl, rfl⟩
                  obtain ⟨k₁, h₁⟩ := ih₁ r.rhs
                    (fun C hC => mem_allNTs_of_rule_rhs hrG hC) rfl
                  obtain ⟨k₂, h₂⟩ := ih₂ γ'
                    (fun C hC => hγ C (List.mem_cons_of_mem _ hC)) hrest
                  exact ⟨k₁ + k₂ + 1, .cons_nt hrG h₁ h₂⟩
  have hbwd : ∀ {k : ℕ} {γ : List (Sym N T)} {w : List T},
      YieldsN G k γ w → (∀ B, Sym.nt B ∈ γ → B ∈ allNTs G) →
      Gen (gnfLeftQuotOne G a) (γ.filterMap (liftQuotSym G)) w := by
    intro k γ w hy
    induction hy with
    | nil => intro _; exact Gen.nil
    | cons_tm c _ ih =>
        intro hγ
        simp only [List.filterMap_cons, liftQuotSym]
        exact Gen.cons_term (ih fun B hB => hγ B (List.mem_cons_of_mem _ hB))
    | @cons_nt r hr _ _ _ _ _ _ _ ih₁ ih₂ =>
        intro hγ
        have hA : r.lhs ∈ allNTs G := mem_allNTs_of_rule_lhs hr
        simp only [List.filterMap_cons, liftQuotSym, hA, ↓reduceDIte]
        exact Gen.cons_nonterm (hlift_rule r hr)
          (ih₁ fun B hB => mem_allNTs_of_rule_rhs hr hB)
          (ih₂ fun B hB => hγ B (List.mem_cons_of_mem _ hB))
  intro γ hγ w
  exact ⟨fun h => hfwd h γ hγ rfl, fun ⟨_, hk⟩ => hbwd hk hγ⟩

/-- For any GNF grammar `G`, `(gnfLeftQuotOne G a).lang = leftQuot [a] (lang G)`. -/
theorem gnfLeftQuotOne_lang {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : GreibCFG N T} (hgnf : IsGNF G) (a : T) :
    (gnfLeftQuotOne G a).lang = leftQuot [a] (lang G) := by
  ext w
  rw [mem_lang_iff_generates, generates_iff_exists_rule]
  change (∃ rhs, (none, rhs) ∈ (gnfLeftQuotOne G a).rules ∧ Gen (gnfLeftQuotOne G a) rhs w) ↔
    a :: w ∈ lang G
  rw [mem_lang_iff_yields]
  constructor
  · rintro ⟨rhs, hr, hgen⟩
    simp only [gnfLeftQuotOne, List.mem_append, List.mem_filterMap] at hr
    rcases hr with ⟨r, hrG, hr'⟩ | ⟨r, _, hr'⟩
    · split_ifs at hr' with hlhs
      · obtain ⟨b, α, hrhs⟩ := hgnf r hrG
        rw [hrhs] at hr'
        dsimp only at hr'
        split_ifs at hr' with hba
        · subst hba
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hr'
          subst hr'
          have hsub : ∀ B, Sym.nt B ∈ α.map Sym.nt → B ∈ allNTs G := fun B hB =>
            mem_allNTs_of_rule_rhs hrG (by rw [hrhs]; exact List.mem_cons_of_mem _ hB)
          obtain ⟨k, hk⟩ := (gnfLeftQuotOne_gen_iff G b (α.map Sym.nt) hsub w).mp hgen
          refine ⟨k + 1, ?_⟩
          have hcons : YieldsN G (k + 0 + 1) (Sym.nt r.lhs :: []) ((b :: w) ++ []) :=
            .cons_nt hrG (by rw [hrhs]; exact .cons_tm b hk) .nil
          simpa [hlhs] using hcons
    · split_ifs at hr'
      simp at hr'
  · rintro ⟨k, hk⟩
    obtain ⟨r, k', hrG, hlhs, rfl, h1⟩ := yieldsN_single_nt_iff.mp hk
    obtain ⟨b, α, hrhs⟩ := hgnf r hrG
    rw [hrhs] at h1
    cases h1 with
    | cons_tm _ hrest =>
        have hsub : ∀ B, Sym.nt B ∈ α.map Sym.nt → B ∈ allNTs G := fun B hB =>
          mem_allNTs_of_rule_rhs hrG (by rw [hrhs]; exact List.mem_cons_of_mem _ hB)
        refine ⟨(α.map Sym.nt).filterMap (liftQuotSym G), ?_,
          (gnfLeftQuotOne_gen_iff G a (α.map Sym.nt) hsub w).mpr ⟨k', hrest⟩⟩
        simp only [gnfLeftQuotOne, List.mem_append, List.mem_filterMap]
        left
        refine ⟨r, hrG, ?_⟩
        simp [hlhs, hrhs]

/-- Context-free languages are closed under single-letter left quotients (via `toGNF2`). -/
theorem isCFL_leftQuot_singleton {T : Type} [DecidableEq T] {L : Language T}
    (hL : IsCFL L) (a : T) : IsCFL (leftQuot [a] L) := by
  obtain ⟨N, hFin, hDec, G, rfl⟩ := hL
  let G' := toGNF2 (cs63ToGreib G)
  have hgnf : IsGNF G' := (greib65_toGNF2_isGNF2 _).toIsGNF
  have hlang : lang G' = G.lang \ {[]} := by
    rw [greib65_toGNF2_lang_eq, cs63ToGreib_lang]
    rfl
  let hFinAll : Fintype { A // A ∈ allNTs G' } :=
    Fintype.subtype (allNTs G').toFinset (fun _ => List.mem_toFinset)
  refine ⟨Option { A // A ∈ allNTs G' }, @instFintypeOption _ hFinAll, inferInstance,
    gnfLeftQuotOne G' a, ?_⟩
  rw [gnfLeftQuotOne_lang hgnf a, hlang]
  ext w
  change a :: w ∈ G.lang \ {[]} ↔ a :: w ∈ G.lang
  exact ⟨fun h => h.1, fun h => ⟨h, List.cons_ne_nil a w⟩⟩

/-- Context-free languages are closed under arbitrary finite-word left quotients `u⁻¹ L`. -/
theorem isCFL_leftQuot {T : Type} [DecidableEq T] {L : Language T}
    (hL : IsCFL L) (u : List T) : IsCFL (leftQuot u L) := by
  induction u generalizing L with
  | nil =>
      have heq : leftQuot [] L = L := by ext w; simp [leftQuot]
      rw [heq]; exact hL
  | cons a u ih =>
      have heq : leftQuot (a :: u) L = leftQuot u (leftQuot [a] L) := by
        ext w; simp [leftQuot]
      rw [heq]
      exact ih (isCFL_leftQuot_singleton hL a)

/-- Converts an `RS59DFA Q α` to a Mathlib `DFA α Q`. -/
def rs59ToMathlibDFA {Q α : Type} (D : RS59DFA Q α) : DFA α Q where
  step := D.step
  start := D.start
  accept := { q | D.accept q = true }

/-- `rs59ToMathlibDFA` has exact same accepted language as `D`. -/
theorem rs59ToMathlibDFA_accepts {Q α : Type} (D : RS59DFA Q α) (w : List α) :
    w ∈ (rs59ToMathlibDFA D).accepts ↔ D.accepts w := by
  have hev : ∀ q u, (rs59ToMathlibDFA D).evalFrom q u = D.evalFrom q u := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (D.step q a)
  change (rs59ToMathlibDFA D).evalFrom D.start w ∈ { q | D.accept q = true } ↔ _
  rw [hev]
  rfl

/-- Converts a Mathlib `DFA α Q` into an `RS59DFA Q α`. -/
noncomputable def mathlibToRS59DFA {Q α : Type} (M : DFA α Q) : RS59DFA Q α where
  start := M.start
  step := M.step
  accept := fun q => @decide (q ∈ M.accept) (Classical.propDecidable _)

/-- `mathlibToRS59DFA` has exact same accepted language as `M`. -/
theorem mathlibToRS59DFA_accepts {Q α : Type} (M : DFA α Q) (w : List α) :
    (mathlibToRS59DFA M).accepts w ↔ w ∈ M.accepts := by
  have hev : ∀ q u, (mathlibToRS59DFA M).evalFrom q u = M.evalFrom q u := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (M.step q a)
  unfold RS59DFA.accepts RS59DFA.eval
  rw [hev]
  change (@decide (M.evalFrom M.start w ∈ M.accept) (Classical.propDecidable _)) = true ↔ _
  simp [DFA.mem_accepts, DFA.eval]

/-- Regular languages (Mathlib `Language.IsRegular`) are closed under finite Boolean combinations. -/
theorem isRegular_of_boolComb {α : Type} {B : Set (List α) → Prop}
    (hB : ∀ M, B M → Language.IsRegular M) {L : Set (List α)} (hL : BoolComb B L) :
    Language.IsRegular L := by
  induction hL with
  | base hb => exact hB _ hb
  | compl _ ih =>
      obtain ⟨Q, hFin, M, rfl⟩ := ih
      let D := (mathlibToRS59DFA M).complementDFA
      refine ⟨Q, hFin, rs59ToMathlibDFA D, ?_⟩
      ext w
      rw [rs59ToMathlibDFA_accepts, RS59DFA.complementDFA_accepts, mathlibToRS59DFA_accepts]
      rfl
  | union _ _ ih₁ ih₂ =>
      obtain ⟨Q₁, hFin₁, M₁, rfl⟩ := ih₁
      obtain ⟨Q₂, hFin₂, M₂, rfl⟩ := ih₂
      let D := RS59DFA.unionDFA (mathlibToRS59DFA M₁) (mathlibToRS59DFA M₂)
      refine ⟨Q₁ × Q₂, inferInstance, rs59ToMathlibDFA D, ?_⟩
      ext w
      rw [rs59ToMathlibDFA_accepts, RS59DFA.unionDFA_accepts, mathlibToRS59DFA_accepts,
        mathlibToRS59DFA_accepts]
      rfl

/-- Pulling back a regular language along a letter-to-letter map preserves regularity. -/
theorem isRegular_preimage_map {α Γ : Type} (f : α → Γ) {L : Language Γ}
    (hL : L.IsRegular) : Language.IsRegular { w : List α | w.map f ∈ L } := by
  obtain ⟨Q, hFin, M, rfl⟩ := hL
  let M' : DFA α Q := { step := fun q a => M.step q (f a), start := M.start, accept := M.accept }
  refine ⟨Q, hFin, M', ?_⟩
  ext w
  have hev : ∀ q u, M'.evalFrom q u = M.evalFrom q (u.map f) := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (M.step q (f a))
  change M'.evalFrom M.start w ∈ M.accept ↔ M.evalFrom M.start (w.map f) ∈ M.accept
  rw [hev]

end GrammarBridges

/-! ## Section 6: Section 5 Language `L5`, `3^k`-Arrangements, and `Lemma 12` -/

section ArrangementsAndLemma12

/-- Counts leading `b` (`false`) symbols in a binary word (`true = a`, `false = b`). -/
def leadingBs : List Bool → ℕ
  | [] => 0
  | false :: rest => 1 + leadingBs rest
  | true :: _ => 0

/-- `leadingBs` on `b^k ++ a :: v` equals `k`. -/
@[simp] theorem leadingBs_replicate_false_cons_true (k : ℕ) (v : List Bool) :
    leadingBs (List.replicate k false ++ true :: v) = k := by
  induction k with
  | zero => simp [leadingBs]
  | succ k ih => simp [List.replicate_succ, leadingBs, ih]; omega

/-- `leadingBs` on `b^k` equals `k`. -/
@[simp] theorem leadingBs_replicate_false (k : ℕ) :
    leadingBs (List.replicate k false) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, leadingBs, ih]; omega

/-- `leadingBs (b^k ++ w) = k + leadingBs w`. -/
theorem leadingBs_replicate_false_append (k : ℕ) (w : List Bool) :
    leadingBs (List.replicate k false ++ w) = k + leadingBs w := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, leadingBs, ih]; omega

/-- The deterministic one-turn one-counter language of GJL18 Section 5 (`Eq. (8)`):
`L5 = { a b^k a v | k ≥ 0, |v| ≤ k } ∪ a b^*` (with `true = a`, `false = b`). -/
def L5 : Set (List Bool) :=
  { w | (∃ (k : ℕ) (v : List Bool), w = true :: List.replicate k false ++ true :: v ∧
          v.length ≤ k) ∨
        (∃ k : ℕ, w = true :: List.replicate k false) }

/-- Block-length characterization of `L5`: `w ∈ L5` iff `w` starts with `a` (`true`) and its
leading block `a b^k` has length `≥ |w| / 2`, i.e., `2 * (1 + leadingBs w.tail) ≥ w.length`. -/
theorem mem_L5_iff (w : List Bool) :
    w ∈ L5 ↔ ∃ rest, w = true :: rest ∧ w.length ≤ 2 * (1 + leadingBs rest) := by
  constructor
  · rintro (⟨k, v, rfl, hv⟩ | ⟨k, rfl⟩)
    · refine ⟨List.replicate k false ++ true :: v, rfl, ?_⟩
      rw [leadingBs_replicate_false_cons_true]
      simp only [List.length_cons, List.length_append, List.length_replicate]
      omega
    · refine ⟨List.replicate k false, rfl, ?_⟩
      rw [leadingBs_replicate_false]
      simp only [List.length_cons, List.length_replicate]
      omega
  · rintro ⟨rest, rfl, hlen⟩
    have hsplit : ∀ xs : List Bool,
        xs = List.replicate (leadingBs xs) false ∨
        ∃ v, xs = List.replicate (leadingBs xs) false ++ true :: v := by
      intro xs
      induction xs with
      | nil => left; rfl
      | cons c xs ih =>
          cases c with
          | true => right; exact ⟨xs, by simp [leadingBs]⟩
          | false =>
              rcases ih with h | ⟨v, hv⟩
              · left
                simp only [leadingBs, Nat.add_comm 1, List.replicate_succ]
                exact congrArg (false :: ·) h
              · right
                refine ⟨v, ?_⟩
                simp only [leadingBs, Nat.add_comm 1, List.replicate_succ, List.cons_append]
                exact congrArg (false :: ·) hv
    rcases hsplit rest with h | ⟨v, hv⟩
    · right
      exact ⟨leadingBs rest, by rw [← h]⟩
    · left
      refine ⟨leadingBs rest, v, by rw [List.cons_append, ← hv], ?_⟩
      rw [hv, leadingBs_replicate_false_cons_true] at hlen
      simp only [List.length_cons, List.length_append, List.length_replicate] at hlen
      omega

/-- Concrete membership helper: `a :: b^ℓ ++ v ∈ L5` whenever `v.length ≤ ℓ`. -/
theorem cons_true_replicate_false_append_mem_L5 {ℓ : ℕ} {v : List Bool} (hv : v.length ≤ ℓ) :
    true :: (List.replicate ℓ false ++ v) ∈ L5 := by
  rw [mem_L5_iff]
  refine ⟨List.replicate ℓ false ++ v, rfl, ?_⟩
  rw [leadingBs_replicate_false_append]
  simp only [List.length_cons, List.length_append, List.length_replicate]
  omega

/-- No word starting with `b` (`false`) belongs to `L5`. -/
theorem cons_false_not_mem_L5 (w : List Bool) : false :: w ∉ L5 := by
  rw [mem_L5_iff]
  rintro ⟨_, h, _⟩
  cases h

/-- Prefix word of length `3^k` starting with `a` and containing at most one other `a`:
index `0` yields `a b^(3^k - 1)`, and `1 ≤ i < 3^k` yields `a b^(i-1) a b^(3^k - 1 - i)`. -/
def arrPrefix (k : ℕ) (i : Fin (3 ^ k)) : List Bool :=
  if i.val = 0 then
    true :: List.replicate (3 ^ k - 1) false
  else
    true :: List.replicate (i.val - 1) false ++ true :: List.replicate (3 ^ k - 1 - i.val) false

/-- `arrPrefix k i` has exact length `3^k`. -/
@[simp] theorem arrPrefix_length (k : ℕ) (i : Fin (3 ^ k)) :
    (arrPrefix k i).length = 3 ^ k := by
  have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hi := i.isLt
  unfold arrPrefix
  split_ifs with h0
  · simp; omega
  · simp; omega

/-- For any position `p` with `i.val < p < 3^k`, `(arrPrefix k i).drop p = b^(3^k - p)`. -/
theorem arrPrefix_drop_gt (k : ℕ) (i : Fin (3 ^ k)) {p : ℕ} (hip : i.val < p) (hp : p ≤ 3 ^ k) :
    (arrPrefix k i).drop p = List.replicate (3 ^ k - p) false := by
  have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hi := i.isLt
  unfold arrPrefix
  split_ifs with h0
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [List.drop_succ_cons, List.drop_replicate]
    congr 1; omega
  · rw [show true :: List.replicate (i.val - 1) false ++
        true :: List.replicate (3 ^ k - 1 - i.val) false =
        (true :: List.replicate (i.val - 1) false ++ [true]) ++
          List.replicate (3 ^ k - 1 - i.val) false by simp [List.append_assoc]]
    rw [List.drop_append]
    have hlen1 : (true :: List.replicate (i.val - 1) false ++ [true]).length = i.val + 1 := by
      simp; omega
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append, hlen1, List.drop_replicate]
    congr 1; omega

/-- At position `i.val` (`i.val ≥ 1`), `(arrPrefix k i).drop i.val = a :: b^(3^k - 1 - i.val)`. -/
theorem arrPrefix_drop_eq (k : ℕ) (i : Fin (3 ^ k)) (h0 : i.val ≠ 0) :
    (arrPrefix k i).drop i.val = true :: List.replicate (3 ^ k - 1 - i.val) false := by
  unfold arrPrefix
  rw [ite_eq_right_iff.mpr (fun hc => absurd hc h0)]
  rw [show true :: List.replicate (i.val - 1) false ++
      true :: List.replicate (3 ^ k - 1 - i.val) false =
      (true :: List.replicate (i.val - 1) false) ++
        (true :: List.replicate (3 ^ k - 1 - i.val) false) by rfl]
  have hlen1 : (true :: List.replicate (i.val - 1) false).length = i.val := by simp; omega
  conv_lhs => arg 1; rw [← hlen1]
  rw [List.drop_left]

/-- `arrPrefix k` is injective on `Fin (3 ^ k)`. -/
theorem arrPrefix_injective (k : ℕ) : Function.Injective (arrPrefix k) := by
  intro i j hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exfalso
    have hdrop := congrArg (List.drop j.val) hij
    rw [arrPrefix_drop_gt k i hlt (Nat.le_of_lt j.isLt),
      arrPrefix_drop_eq k j (by omega)] at hdrop
    have hpos : 1 ≤ 3 ^ k - j.val := by have := j.isLt; omega
    obtain ⟨m, hm⟩ : ∃ m, 3 ^ k - j.val = m + 1 := ⟨3 ^ k - j.val - 1, by omega⟩
    rw [hm, List.replicate_succ] at hdrop
    cases hdrop
  · exact Fin.ext heq
  · exfalso
    have hdrop := congrArg (List.drop i.val) hij
    rw [arrPrefix_drop_eq k i (by omega),
      arrPrefix_drop_gt k j hgt (Nat.le_of_lt i.isLt)] at hdrop
    have hpos : 1 ≤ 3 ^ k - i.val := by have := i.isLt; omega
    obtain ⟨m, hm⟩ : ∃ m, 3 ^ k - i.val = m + 1 := ⟨3 ^ k - i.val - 1, by omega⟩
    rw [hm, List.replicate_succ] at hdrop
    cases hdrop

/-- Inductive type of arrangements of order `k` (length `3^k`, GJL18 Lemma 12). -/
def Arr : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin (3 ^ k) × Arr k

/-- `Fintype` instance on `Arr k`. -/
instance arrFintype : ∀ k, Fintype (Arr k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ (inferInstanceAs (Fintype (Fin (3 ^ k)))) (arrFintype k)

/-- `DecidableEq` instance on `Arr k`. -/
instance arrDecEq : ∀ k, DecidableEq (Arr k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqProd _ _ (inferInstanceAs (DecidableEq (Fin (3 ^ k)))) (arrDecEq k)

/-- Exact count of order-`k` arrangements: `|Arr k| = 3 ^ (k * (k - 1) / 2)`. -/
theorem card_arr : ∀ k : ℕ, Fintype.card (Arr k) = 3 ^ (k * (k - 1) / 2)
  | 0 => rfl
  | k + 1 => by
      change Fintype.card (Fin (3 ^ k) × Arr k) = 3 ^ ((k + 1) * k / 2)
      rw [Fintype.card_prod, Fintype.card_fin, card_arr k, ← Nat.pow_add]
      congr 1
      have hdiv : 2 ∣ k * (k - 1) := by
        cases k with
        | zero => simp
        | succ m =>
            simpa [Nat.mul_comm] using Nat.even_mul_succ_self m |>.two_dvd
      have heq : 2 * k + k * (k - 1) = (k + 1) * k := by
        cases k with
        | zero => simp
        | succ m => simp [Nat.add_mul, Nat.mul_add]; omega
      omega

/-- Converts an arrangement `α : Arr k` to its explicit binary word of length `3^k`. -/
def arrToWord : ∀ {k : ℕ}, Arr k → List Bool
  | 0, () => [true]
  | k + 1, (i, v) => arrPrefix k i ++ List.replicate (3 ^ k) false ++ arrToWord v

/-- Every arrangement word `arrToWord α` has exact length `3^k`. -/
@[simp] theorem arrToWord_length : ∀ {k : ℕ} (α : Arr k), (arrToWord α).length = 3 ^ k
  | 0, () => rfl
  | k + 1, (i, v) => by
      simp only [arrToWord, List.length_append, arrPrefix_length, List.length_replicate,
        arrToWord_length v, pow_succ]
      omega

/-- `arrToWord` is injective on `Arr k`. -/
theorem arrToWord_injective : ∀ {k : ℕ}, Function.Injective (arrToWord (k := k))
  | 0, (), (), _ => rfl
  | k + 1, (i₁, v₁), (i₂, v₂), h => by
      simp only [arrToWord, List.append_assoc] at h
      have h1 := (List.append_inj h (by simp)).1
      have h2 := (List.append_inj h (by simp)).2
      have h3 := (List.append_inj h2 (by simp)).2
      exact Prod.ext (arrPrefix_injective k h1) (arrToWord_injective h3)

/-- **Core Pairwise Distinguishability of Arrangements (`Lemma 12`):**
For any two distinct arrangements `α₁ ≠ α₂ : Arr k`, there exists a drop offset `r < 3^k`
such that one of `(arrToWord α₁).drop r`, `(arrToWord α₂).drop r` belongs to `L5` and the
other does not. -/
theorem arr_distinguish : ∀ {k : ℕ} (α₁ α₂ : Arr k), α₁ ≠ α₂ →
    ∃ r < 3 ^ k, ((arrToWord α₁).drop r ∈ L5) ≠ ((arrToWord α₂).drop r ∈ L5)
  | 0, (), (), h => absurd rfl h
  | k + 1, (i₁, v₁), (i₂, v₂), h => by
      by_cases hv : v₁ = v₂
      · subst hv
        have hi : i₁ ≠ i₂ := fun heq => h (congrArg (·, v₁) heq)
        have hdrop_mid : ∀ (i : Fin (3 ^ k)) (p : ℕ), p ≤ 3 ^ k →
            (@arrToWord (k + 1) (i, v₁)).drop p =
              (arrPrefix k i).drop p ++ List.replicate (3 ^ k) false ++ arrToWord v₁ := by
          intro i p hp
          simp [arrToWord, List.append_assoc, List.drop_append, arrPrefix_length,
            Nat.sub_eq_zero_of_le hp]
        rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
        · refine ⟨i₂.val, by have := i₂.isLt; rw [pow_succ]; omega, ?_⟩
          rw [hdrop_mid i₁ i₂.val (Nat.le_of_lt i₂.isLt),
            hdrop_mid i₂ i₂.val (Nat.le_of_lt i₂.isLt)]
          rw [arrPrefix_drop_gt k i₁ hlt (Nat.le_of_lt i₂.isLt),
            arrPrefix_drop_eq k i₂ (by omega)]
          have h1 : (List.replicate (3 ^ k - i₂.val) false ++
              List.replicate (3 ^ k) false ++ arrToWord v₁) ∉ L5 := by
            have hpos : 1 ≤ 3 ^ k - i₂.val := by have := i₂.isLt; omega
            obtain ⟨m, hm⟩ : ∃ m, 3 ^ k - i₂.val = m + 1 := ⟨3 ^ k - i₂.val - 1, by omega⟩
            rw [hm, List.replicate_succ, List.cons_append, List.cons_append]
            exact cons_false_not_mem_L5 _
          have h2 : (true :: List.replicate (3 ^ k - 1 - i₂.val) false ++
              List.replicate (3 ^ k) false ++ arrToWord v₁) ∈ L5 := by
            rw [List.cons_append, List.cons_append, ← List.replicate_add]
            exact cons_true_replicate_false_append_mem_L5
              (by rw [arrToWord_length]; omega)
          intro heq'
          exact h1 (heq'.mpr h2)
        · exact absurd (Fin.ext heq) hi
        · refine ⟨i₁.val, by have := i₁.isLt; rw [pow_succ]; omega, ?_⟩
          rw [hdrop_mid i₁ i₁.val (Nat.le_of_lt i₁.isLt),
            hdrop_mid i₂ i₁.val (Nat.le_of_lt i₁.isLt)]
          rw [arrPrefix_drop_eq k i₁ (by omega),
            arrPrefix_drop_gt k i₂ hgt (Nat.le_of_lt i₁.isLt)]
          have h1 : (true :: List.replicate (3 ^ k - 1 - i₁.val) false ++
              List.replicate (3 ^ k) false ++ arrToWord v₁) ∈ L5 := by
            rw [List.cons_append, List.cons_append, ← List.replicate_add]
            exact cons_true_replicate_false_append_mem_L5
              (by rw [arrToWord_length]; omega)
          have h2 : (List.replicate (3 ^ k - i₁.val) false ++
              List.replicate (3 ^ k) false ++ arrToWord v₁) ∉ L5 := by
            have hpos : 1 ≤ 3 ^ k - i₁.val := by have := i₁.isLt; omega
            obtain ⟨m, hm⟩ : ∃ m, 3 ^ k - i₁.val = m + 1 := ⟨3 ^ k - i₁.val - 1, by omega⟩
            rw [hm, List.replicate_succ, List.cons_append, List.cons_append]
            exact cons_false_not_mem_L5 _
          intro heq'
          exact h2 (heq'.mp h1)
      · obtain ⟨r, hr, hdiff⟩ := arr_distinguish v₁ v₂ hv
        refine ⟨2 * 3 ^ k + r, by rw [pow_succ]; omega, ?_⟩
        have hdrop_v : ∀ (i : Fin (3 ^ k)) (v : Arr k),
            (@arrToWord (k + 1) (i, v)).drop (2 * 3 ^ k + r) = (arrToWord v).drop r := by
          intro i v
          simp only [arrToWord]
          have hlen : (arrPrefix k i ++ List.replicate (3 ^ k) false).length = 2 * 3 ^ k := by
            simp; omega
          rw [← hlen, List.drop_append]
          rw [List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
            Nat.add_sub_cancel_left]
        rw [hdrop_v i₁ v₁, hdrop_v i₂ v₂]
        exact hdiff

/-- Explicit quantitative lower bound on `VL L5 n` via `Arr k`: for any `k` with `3^k ≤ n`,
`k * (k - 1) / 2 ≤ VL L5 n`. -/
theorem VL_L5_ge_arr_quad {k n : ℕ} (hkn : 3 ^ k ≤ n) :
    k * (k - 1) / 2 ≤ VL L5 n := by
  let u : Arr k → List (Option Bool) := fun α => (arrToWord α).map some
  have hbnd : ∀ α : Arr k, BoundedStream n (u α) := fun α =>
    boundedStream_map_some (by rw [arrToWord_length]; exact hkn)
  have hdist : ∀ α₁ α₂ : Arr k, α₁ ≠ α₂ →
      ∃ v : List (Option Bool), (u α₁ ++ v ∈ varLang L5) ≠ (u α₂ ++ v ∈ varLang L5) := by
    intro α₁ α₂ hne
    obtain ⟨r, _, hdiff⟩ := arr_distinguish α₁ α₂ hne
    refine ⟨List.replicate r none, ?_⟩
    change (wnd ((arrToWord α₁).map some ++ List.replicate r none) ∈ L5) ≠
      (wnd ((arrToWord α₂).map some ++ List.replicate r none) ∈ L5)
    rw [wnd_append_replicate_none, wnd_append_replicate_none, wnd_map_some, wnd_map_some]
    exact hdiff
  have hcard := card_le_varReachCard_of_dist L5 n u hbnd hdist
  rw [card_arr] at hcard
  have hpow2 : 2 ^ (k * (k - 1) / 2) ≤ varReachCard L5 n :=
    le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ 3) _) hcard
  have hlog := Nat.log_mono_right (b := 2) hpow2
  rw [Nat.log_pow (by omega : 1 < 2)] at hlog
  exact hlog

/-- Base-change inequality: `Nat.log 2 n ≤ 2 * Nat.log 3 n + 1` for every `n`. -/
theorem log2_le_two_mul_log3_add_one (n : ℕ) :
    Nat.log 2 n ≤ 2 * Nat.log 3 n + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt3 : n < 3 ^ (Nat.log 3 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have h3le4 : 3 ^ (Nat.log 3 n + 1) ≤ 2 ^ (2 * (Nat.log 3 n + 1)) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by omega : 3 ≤ 2 ^ 2) _
    have hlt2 : n < 2 ^ (2 * Nat.log 3 n + 2) :=
      lt_of_lt_of_le hlt3 (by simpa [Nat.mul_add] using h3le4)
    have hlog := (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) hn).mpr hlt2
    omega

/-- **Lemma 12 (GJL18):** `VL L5 n ∈ Ω((log₂ n)^2)`. -/
theorem gjl18_lemma12_VL_lower_bound :
    IsBigOmega (VL L5) (fun n => (Nat.log 2 n) ^ 2) := by
  refine ⟨32, by omega, 27, fun n hn => ?_⟩
  let k := Nat.log 3 n
  have hk3 : 3 ≤ k := by
    have h3 : 3 ^ 3 ≤ n := by omega
    have hlog := Nat.log_mono_right (b := 3) h3
    rw [Nat.log_pow (by omega : 1 < 3)] at hlog
    exact hlog
  have hpow : 3 ^ k ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hVL : k * (k - 1) / 2 ≤ VL L5 n := VL_L5_ge_arr_quad hpow
  have hlog2 : Nat.log 2 n ≤ 2 * k + 1 := log2_le_two_mul_log3_add_one n
  have hsq : (Nat.log 2 n) ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left hlog2 2
  have h1 : (2 * k + 1) ^ 2 ≤ 9 * k ^ 2 := by nlinarith
  have h2 : k ^ 2 ≤ 3 * (k * (k - 1) / 2) := by
    have hdiv : 2 ∣ k * (k - 1) := by
      cases hk : k with
      | zero => omega
      | succ m => simpa [Nat.mul_comm] using Nat.even_mul_succ_self m |>.two_dvd
    have hkm : k * (k - 1) = k * k - k := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hdiv
    have hsqk : k ^ 2 = k * k := sq k
    have hk_le : k ≤ k * k := by nlinarith
    have hkm' : k * (k - 1) + k = k * k := by rw [hkm]; omega
    nlinarith
  calc
    (Nat.log 2 n) ^ 2 ≤ 9 * k ^ 2 := le_trans hsq h1
    _ ≤ 27 * (k * (k - 1) / 2) := by omega
    _ ≤ 32 * VL L5 n := by omega

end ArrangementsAndLemma12

/-! ## Section 7: Relevant Blocks, Shared Log Helpers, and `Lemma 11` -/

section RelevantBlocksAndLemma11

/-- Helper arithmetic bound: `Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1`. -/
theorem log2_mul_le (a b : ℕ) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  have h1 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) a
  have h2 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) b
  have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    rw [show Nat.log 2 a + Nat.log 2 b + 2 = (Nat.log 2 a + 1) + (Nat.log 2 b + 1) by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hlog := (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (Nat.mul_ne_zero ha hb)).mpr hmul; omega

/-- Helper arithmetic bound: `Nat.log 2 (a ^ k) ≤ k * (Nat.log 2 a + 1)`. -/
theorem log2_pow_le (a k : ℕ) : Nat.log 2 (a ^ k) ≤ k * (Nat.log 2 a + 1) := by
  by_cases ha : a = 0
  · subst ha; cases k with | zero => simp | succ k' => simp [zero_pow (Nat.succ_ne_zero k')]
  · have hle : a ^ k ≤ 2 ^ (k * (Nat.log 2 a + 1)) := by
      rw [Nat.mul_comm, Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) a)) k
    have hlog := Nat.log_mono_right (b := 2) hle
    rwa [Nat.log_pow (by omega : 1 < 2)] at hlog

/-- Helper: `Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1` for every `n`. -/
theorem log2_succ_le (n : ℕ) : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
  by_cases hn : n = 0; · subst hn; simp
  have hlog := Nat.log_mono_right (b := 2) (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n)
  rwa [Nat.log_pow (by omega : 1 < 2)] at hlog

/-- Helper: `Nat.log 2 ((n + 1) * (n + 1) + 1) ≤ 2 * Nat.log 2 n + 4`. -/
theorem log2_sq_succ_add_one_le (n : ℕ) :
    Nat.log 2 ((n + 1) * (n + 1) + 1) ≤ 2 * Nat.log 2 n + 4 := by
  have hlt : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hsq : (n + 1) * (n + 1) ≤ 2 ^ (2 * Nat.log 2 n + 2) := by
    rw [show 2 * Nat.log 2 n + 2 = (Nat.log 2 n + 1) + (Nat.log 2 n + 1) by omega, Nat.pow_add]
    exact Nat.mul_le_mul hlt hlt
  have h1 : 1 ≤ 2 ^ (2 * Nat.log 2 n + 2) := Nat.one_le_pow _ _ (by omega)
  have hpow : 2 ^ (2 * Nat.log 2 n + 4) = 4 * 2 ^ (2 * Nat.log 2 n + 2) := by
    rw [show 2 * Nat.log 2 n + 4 = (2 * Nat.log 2 n + 2) + 2 by omega, Nat.pow_add]; ring
  have hlog := Nat.log_mono_right (b := 2) (by omega : (n + 1) * (n + 1) + 1 ≤ 2 ^ (2 * Nat.log 2 n + 4))
  rwa [Nat.log_pow (by omega : 1 < 2)] at hlog

/-- Helper: for `k ≥ 3`, `k ^ 2 ≤ 3 * (k * (k - 1) / 2)`. -/
theorem sq_le_three_mul_half_pred {k : ℕ} (hk : 3 ≤ k) :
    k ^ 2 ≤ 3 * (k * (k - 1) / 2) := by
  have hdiv : 2 ∣ k * (k - 1) := by
    cases h : k with | zero => omega | succ m => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  have hkm : k * (k - 1) = k * k - k := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hdiv
  have hsqk : k ^ 2 = k * k := sq k
  have hk_le : k ≤ k * k := by nlinarith
  have hkm' : k * (k - 1) + k = k * k := by rw [hkm]; omega
  nlinarith

/-- Relevant blocks of a binary word `w` (`true = a`, `false = b`, GJL18 Lemma 11):
pairs `(p, ℓ)` with `w[p] = a`, `ℓ = 1 + leadingBs (w.drop (p + 1))`, and `w.length - p ≤ 2 * ℓ`. -/
def relBlocks (w : List Bool) : List (ℕ × ℕ) :=
  (List.range w.length).filterMap fun p =>
    match w[p]? with
    | some true =>
        let ℓ := 1 + leadingBs (w.drop (p + 1))
        if w.length - p ≤ 2 * ℓ then some (p, ℓ) else none
    | _ => none

/-- Membership characterization of `relBlocks w`. -/
theorem mem_relBlocks_iff {w : List Bool} {p ℓ : ℕ} :
    (p, ℓ) ∈ relBlocks w ↔
      p < w.length ∧ w[p]? = some true ∧
      ℓ = 1 + leadingBs (w.drop (p + 1)) ∧ w.length - p ≤ 2 * ℓ := by
  unfold relBlocks; simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨p', hp', hopt⟩
    cases hget : w[p']? with
    | none => rw [hget] at hopt; cases hopt
    | some c =>
        cases c with
        | false => rw [hget] at hopt; cases hopt
        | true =>
            rw [hget] at hopt; dsimp only at hopt
            by_cases hle : w.length - p' ≤ 2 * (1 + leadingBs (w.drop (p' + 1)))
            · rw [ite_eq_left_iff.mpr (fun hc => absurd hle hc)] at hopt
              cases hopt; exact ⟨hp', hget, rfl, hle⟩
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hle)] at hopt; cases hopt
  · rintro ⟨hp, hget, rfl, hle⟩
    refine ⟨p, hp, ?_⟩
    rw [hget]; dsimp only
    exact ite_eq_left_iff.mpr (fun hc => absurd hle hc)

/-- `w ∈ L5` iff `(0, ℓ) ∈ relBlocks w` for some `ℓ`. -/
theorem mem_L5_iff_exists_relBlocks_zero (w : List Bool) :
    w ∈ L5 ↔ ∃ ℓ, (0, ℓ) ∈ relBlocks w := by
  rw [mem_L5_iff]
  constructor
  · rintro ⟨rest, rfl, hlen⟩
    exact ⟨1 + leadingBs rest, mem_relBlocks_iff.mpr ⟨by simp, rfl, rfl, by simpa using hlen⟩⟩
  · rintro ⟨ℓ, hmem⟩
    obtain ⟨h0, hget, rfl, hle⟩ := mem_relBlocks_iff.mp hmem
    cases w with | nil => simp at h0 | cons c rest => simp at hget; subst hget; exact ⟨rest, rfl, by simpa using hle⟩

/-- Helper: `leadingBs` stops strictly before any `true` at index `j`. -/
theorem leadingBs_le_of_getElem?_true {xs : List Bool} {j : ℕ} (hj : xs[j]? = some true) :
    leadingBs xs ≤ j := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons c xs ih =>
      cases c with
      | true => simp [leadingBs]
      | false => cases j with | zero => simp at hj | succ j' => simp only [leadingBs]; have := ih hj; omega

/-- Helper: `leadingBs xs ≤ xs.length`. -/
theorem leadingBs_le_length (xs : List Bool) : leadingBs xs ≤ xs.length := by
  induction xs with
  | nil => simp [leadingBs]
  | cons c xs ih => cases c with | true => simp [leadingBs] | false => simp [leadingBs]; omega

/-- Helper: `leadingBs (xs ++ [true]) = leadingBs xs`. -/
theorem leadingBs_append_true (xs : List Bool) : leadingBs (xs ++ [true]) = leadingBs xs := by
  induction xs with | nil => rfl | cons c xs ih => cases c <;> simp [leadingBs, ih]

/-- Helper: `leadingBs (xs ++ [false]) = if leadingBs xs = xs.length then xs.length + 1 else leadingBs xs`. -/
theorem leadingBs_append_false (xs : List Bool) :
    leadingBs (xs ++ [false]) =
      if leadingBs xs = xs.length then xs.length + 1 else leadingBs xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
      cases c with
      | true => simp [leadingBs]
      | false =>
          change 1 + leadingBs (xs ++ [false]) =
            if 1 + leadingBs xs = xs.length + 1 then xs.length + 1 + 1 else 1 + leadingBs xs
          rw [ih]
          by_cases h1 : leadingBs xs = xs.length
          · have h2 : 1 + xs.length = xs.length + 1 := by omega
            simp only [h1, h2, ↓reduceIte]; omega
          · have h2 : 1 + leadingBs xs ≠ xs.length + 1 := by omega
            simp only [h1, h2, ↓reduceIte]

/-- Exponential suffix-distance doubling between relevant blocks `p₁ < p₂`: `2 * (|w| - p₂) ≤ |w| - p₁`. -/
theorem relBlocks_double_suffix {w : List Bool} {p₁ ℓ₁ p₂ ℓ₂ : ℕ}
    (h1 : (p₁, ℓ₁) ∈ relBlocks w) (h2 : (p₂, ℓ₂) ∈ relBlocks w) (hlt : p₁ < p₂) :
    2 * (w.length - p₂) ≤ w.length - p₁ := by
  obtain ⟨_, _, rfl, hle1⟩ := mem_relBlocks_iff.mp h1
  obtain ⟨hp2, hget2, _, _⟩ := mem_relBlocks_iff.mp h2
  have hdrop : (w.drop (p₁ + 1))[p₂ - (p₁ + 1)]? = some true := by
    rw [List.getElem?_drop, show p₁ + 1 + (p₂ - (p₁ + 1)) = p₂ by omega]; exact hget2
  have hlb := leadingBs_le_of_getElem?_true hdrop; omega

/-- Two lists strictly increasing in their first coordinate with identical elements are equal. -/
theorem list_eq_of_pairwise_fst_lt {l₁ l₂ : List (ℕ × ℕ)}
    (h1 : l₁.Pairwise (fun a b => a.1 < b.1)) (h2 : l₂.Pairwise (fun a b => a.1 < b.1))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons y _ => exact absurd ((hmem y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
      cases l₂ with
      | nil => exact absurd ((hmem x).mp List.mem_cons_self) List.not_mem_nil
      | cons y ys =>
          have hxy : x = y := by
            rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with rfl | hxys
            · rfl
            · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with rfl | hyxs
              · rfl
              · have := (List.pairwise_cons.mp h1).1 y hyxs
                have := (List.pairwise_cons.mp h2).1 x hxys; omega
          subst hxy
          refine congrArg (x :: ·) (ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 fun z => ?_)
          by_cases hEq : z = x
          · rw [hEq]
            exact iff_of_false (fun hx => lt_irrefl _ ((List.pairwise_cons.mp h1).1 x hx))
              (fun hy => lt_irrefl _ ((List.pairwise_cons.mp h2).1 x hy))
          · have := hmem z; simp [hEq] at this; exact this

/-- `relBlocks w` is strictly increasing in its first coordinate. -/
theorem relBlocks_pairwise_lt (w : List Bool) :
    (relBlocks w).Pairwise (fun a b => a.1 < b.1) := by
  let f : ℕ → Option (ℕ × ℕ) := fun p =>
    match w[p]? with
    | some true => let ℓ := 1 + leadingBs (w.drop (p + 1)); if w.length - p ≤ 2 * ℓ then some (p, ℓ) else none
    | _ => none
  have hfst : ∀ p x, f p = some x → x.1 = p := fun p x hx => by
    simp only [f] at hx
    cases h : w[p]? with
    | none => rw [h] at hx; cases hx
    | some c => cases c with | false => rw [h] at hx; cases hx | true =>
        rw [h] at hx; dsimp only at hx
        by_cases hle : w.length - p ≤ 2 * (1 + leadingBs (w.drop (p + 1)))
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hle hc)] at hx; cases hx; rfl
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hle)] at hx; cases hx
  have hgen : ∀ ls : List ℕ, ls.Pairwise (· < ·) → (ls.filterMap f).Pairwise (fun a b => a.1 < b.1) := by
    intro ls hls; induction hls with
    | nil => simp
    | @cons a l ha _ ih =>
        rw [List.filterMap_cons]
        cases hfa : f a with
        | none => exact ih
        | some x =>
            refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih⟩
            obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hy
            rw [hfst a x hfa, hfst b y hfb]; exact ha b hb
  exact hgen (List.range w.length) List.pairwise_lt_range

/-- Key size bound of GJL18 Lemma 11: every binary word `w` has at most `Nat.log 2 w.length + 1`
relevant blocks. -/
theorem relBlocks_length_le (w : List Bool) :
    (relBlocks w).length ≤ Nat.log 2 w.length + 1 := by
  have hpow : ∀ (bs : List (ℕ × ℕ)), bs.Pairwise (fun a b => a.1 < b.1) →
      (∀ x ∈ bs, x ∈ relBlocks w) →
      ∀ x₀ rest, bs = x₀ :: rest → 2 ^ rest.length ≤ w.length - x₀.1 := by
    intro bs; induction bs with
    | nil => intro _ _ _ _ h; cases h
    | cons a l ih =>
        intro hpw hmem x₀ rest heq; cases heq
        cases l with
        | nil => obtain ⟨ha, _, _, _⟩ := mem_relBlocks_iff.mp (hmem a List.mem_cons_self); simp; omega
        | cons b l' =>
            have hab : a.1 < b.1 := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
            have hih := ih (List.pairwise_cons.mp hpw).2 (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) b l' rfl
            have hdbl := relBlocks_double_suffix (hmem a List.mem_cons_self)
              (hmem b (List.mem_cons_of_mem _ List.mem_cons_self)) hab
            simp only [List.length_cons, pow_succ]; omega
  cases hrb : relBlocks w with
  | nil => simp
  | cons x₀ rest =>
      have h2 := hpow (relBlocks w) (relBlocks_pairwise_lt w) (fun _ h => h) x₀ rest hrb
      have hlog := Nat.log_mono_right (b := 2) (le_trans h2 (Nat.sub_le _ _))
      rw [Nat.log_pow (by omega : 1 < 2)] at hlog; simp; omega

/-- One-step tail update on `relBlocks`: drops `(0, _)` and decrements all other positions by `1`. -/
def relBlocksTail (bs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  bs.filterMap fun p => if p.1 = 0 then none else some (p.1 - 1, p.2)

/-- Exact congruence of `relBlocks` under `List.tail`. -/
theorem relBlocks_tail (w : List Bool) :
    relBlocks w.tail = relBlocksTail (relBlocks w) := by
  have hpw : ∀ l : List (ℕ × ℕ), l.Pairwise (fun a b => a.1 < b.1) →
      (relBlocksTail l).Pairwise (fun a b => a.1 < b.1) := by
    intro l hl; induction hl with
    | nil => simp [relBlocksTail]
    | @cons a l ha _ ih =>
        simp only [relBlocksTail, List.filterMap_cons]
        split_ifs with h0; · exact ih
        · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih⟩
          obtain ⟨c, hc, hopt⟩ := List.mem_filterMap.mp hb
          by_cases hc0 : c.1 = 0
          · rw [ite_eq_left_iff.mpr (fun h => absurd hc0 h)] at hopt; cases hopt
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hc0)] at hopt; cases hopt
            have := ha c hc; omega
  apply list_eq_of_pairwise_fst_lt (relBlocks_pairwise_lt w.tail) (hpw _ (relBlocks_pairwise_lt w))
  rintro ⟨p, ℓ⟩; rw [mem_relBlocks_iff, relBlocksTail, List.mem_filterMap]
  cases w with
  | nil => simp [relBlocks]
  | cons c rest =>
      simp only [List.tail_cons]
      constructor
      · rintro ⟨hp, hget, rfl, hle⟩
        exact ⟨(p + 1, 1 + leadingBs (rest.drop (p + 1))),
          mem_relBlocks_iff.mpr ⟨by simp; omega, hget, rfl, by simp; omega⟩, by simp⟩
      · rintro ⟨⟨q, ℓ'⟩, hmem, hopt⟩
        by_cases hq0 : q = 0
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hq0 hc)] at hopt; cases hopt
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hq0)] at hopt; cases hopt
          obtain ⟨hq, hget, rfl, hle⟩ := mem_relBlocks_iff.mp hmem
          obtain ⟨p', rfl⟩ : ∃ p', q = p' + 1 := ⟨q - 1, by omega⟩
          exact ⟨by simp at hq; omega, hget, rfl, by simp at hle ⊢; omega⟩

/-- One-step append-`a` (`true`) update on `relBlocks` (with `[GJL18-E7]` pruning!). -/
def relBlocksSnocTrue (len : ℕ) (bs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  bs.filter (fun p => decide (len + 1 - p.1 ≤ 2 * p.2)) ++ [(len, 1)]

/-- One-step append-`b` (`false`) update on `relBlocks` (extending trailing open block
`p + ℓ = len` and pruning closed blocks exceeding `2 * ℓ`). -/
def relBlocksSnocFalse (len : ℕ) (bs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  bs.filterMap fun p =>
    let ℓ' := if p.1 + p.2 = len then p.2 + 1 else p.2
    if len + 1 - p.1 ≤ 2 * ℓ' then some (p.1, ℓ') else none

/-- Exact congruence of `relBlocks` under appending `true` (`a`). -/
theorem relBlocks_snoc_true (w : List Bool) :
    relBlocks (w ++ [true]) = relBlocksSnocTrue w.length (relBlocks w) := by
  have hpw : (relBlocksSnocTrue w.length (relBlocks w)).Pairwise (fun a b => a.1 < b.1) :=
    List.pairwise_append.mpr ⟨(relBlocks_pairwise_lt w).filter _, by simp, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact (mem_relBlocks_iff.mp (List.mem_filter.mp ha).1).1⟩
  apply list_eq_of_pairwise_fst_lt (relBlocks_pairwise_lt (w ++ [true])) hpw
  rintro ⟨p, ℓ⟩
  rw [mem_relBlocks_iff, relBlocksSnocTrue, List.mem_append, List.mem_filter, List.mem_singleton]
  simp only [List.length_append, List.length_singleton, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hget, rfl, hle⟩
    by_cases hlt : p < w.length
    · left
      have hget' : w[p]? = some true := by rwa [List.getElem?_append_left hlt] at hget
      have hdrop : (w ++ [true]).drop (p + 1) = w.drop (p + 1) ++ [true] := by
        rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega : p + 1 ≤ w.length), List.drop_zero]
      rw [hdrop, leadingBs_append_true] at hle ⊢
      exact ⟨mem_relBlocks_iff.mpr ⟨hlt, hget', rfl, by omega⟩, hle⟩
    · right; have heq : p = w.length := by omega
      rw [heq, List.drop_eq_nil_of_le (by simp)]; exact ⟨rfl, rfl⟩
  · rintro (⟨hmem, hle⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨hp, hget, rfl, _⟩ := mem_relBlocks_iff.mp hmem
      have hdrop : (w ++ [true]).drop (p + 1) = w.drop (p + 1) ++ [true] := by
        rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega : p + 1 ≤ w.length), List.drop_zero]
      exact ⟨by omega, by rw [List.getElem?_append_left hp]; exact hget, by rw [hdrop, leadingBs_append_true], hle⟩
    · exact ⟨by omega, by simp, by rw [List.drop_eq_nil_of_le (by simp)]; rfl, by omega⟩

/-- Exact congruence of `relBlocks` under appending `false` (`b`). -/
theorem relBlocks_snoc_false (w : List Bool) :
    relBlocks (w ++ [false]) = relBlocksSnocFalse w.length (relBlocks w) := by
  have hpw : ∀ l : List (ℕ × ℕ), l.Pairwise (fun a b => a.1 < b.1) →
      (relBlocksSnocFalse w.length l).Pairwise (fun a b => a.1 < b.1) := by
    intro l hl; induction hl with
    | nil => simp [relBlocksSnocFalse]
    | @cons a l ha _ ih =>
        simp only [relBlocksSnocFalse, List.filterMap_cons]
        by_cases h0 : w.length + 1 - a.1 ≤ 2 * (if a.1 + a.2 = w.length then a.2 + 1 else a.2)
        · rw [ite_eq_left_iff.mpr (fun hc => absurd h0 hc)]
          refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih⟩
          obtain ⟨c, hc, hopt⟩ := List.mem_filterMap.mp hb
          have hfst : b.1 = c.1 := by
            by_cases h2 : w.length + 1 - c.1 ≤ 2 * (if c.1 + c.2 = w.length then c.2 + 1 else c.2)
            · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)] at hopt; cases hopt; rfl
            · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)] at hopt; cases hopt
          rw [hfst]; exact ha c hc
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h0)]; exact ih
  apply list_eq_of_pairwise_fst_lt (relBlocks_pairwise_lt (w ++ [false])) (hpw _ (relBlocks_pairwise_lt w))
  rintro ⟨p, ℓ⟩; rw [mem_relBlocks_iff, relBlocksSnocFalse, List.mem_filterMap]
  simp only [List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hp, hget, rfl, hle⟩
    have hlt : p < w.length := by
      by_contra hge
      have hbad : (w ++ [false])[w.length]? = some true := by
        rw [← show p = w.length by omega]; exact hget
      simp at hbad
    have hget' : w[p]? = some true := by rwa [List.getElem?_append_left hlt] at hget
    have hdrop : (w ++ [false]).drop (p + 1) = w.drop (p + 1) ++ [false] := by
      rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega : p + 1 ≤ w.length), List.drop_zero]
    rw [hdrop, leadingBs_append_false] at hle ⊢
    have hdl : (w.drop (p + 1)).length = w.length - (p + 1) := by simp
    by_cases hopen : leadingBs (w.drop (p + 1)) = (w.drop (p + 1)).length
    · refine ⟨(p, 1 + leadingBs (w.drop (p + 1))), mem_relBlocks_iff.mpr ⟨hlt, hget', rfl, by omega⟩, ?_⟩
      dsimp only
      have h1 : p + (1 + leadingBs (w.drop (p + 1))) = w.length := by omega
      have h2 : w.length + 1 - p ≤ 2 * (1 + leadingBs (w.drop (p + 1)) + 1) := by omega
      rw [ite_eq_left_iff.mpr (fun hc => absurd h1 hc), ite_eq_left_iff.mpr (fun hc => absurd h2 hc),
        ite_eq_left_iff.mpr (fun hc => absurd hopen hc)]
      exact congrArg some (Prod.ext rfl (by omega))
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hopen)] at hle ⊢
      refine ⟨(p, 1 + leadingBs (w.drop (p + 1))), mem_relBlocks_iff.mpr ⟨hlt, hget', rfl, by omega⟩, ?_⟩
      dsimp only
      have h1 : p + (1 + leadingBs (w.drop (p + 1))) ≠ w.length := by omega
      simp only [h1, hle, ↓reduceIte]
  · rintro ⟨⟨p', ℓ'⟩, hmem, hopt⟩
    obtain ⟨hp, hget, rfl, _⟩ := mem_relBlocks_iff.mp hmem
    have hdrop : (w ++ [false]).drop (p' + 1) = w.drop (p' + 1) ++ [false] := by
      rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega : p' + 1 ≤ w.length), List.drop_zero]
    have hdl : (w.drop (p' + 1)).length = w.length - (p' + 1) := by simp
    dsimp only at hopt
    by_cases hopen : leadingBs (w.drop (p' + 1)) = (w.drop (p' + 1)).length
    · have h1 : p' + (1 + leadingBs (w.drop (p' + 1))) = w.length := by omega
      simp only [h1, ↓reduceIte] at hopt
      by_cases hle : w.length + 1 - p' ≤ 2 * (1 + leadingBs (w.drop (p' + 1)) + 1)
      · rw [ite_eq_left_iff.mpr (fun hc => absurd hle hc)] at hopt; cases hopt
        exact ⟨by omega, by rw [List.getElem?_append_left hp]; exact hget,
          by rw [hdrop, leadingBs_append_false, ite_eq_left_iff.mpr (fun hc => absurd hopen hc)]; omega, hle⟩
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hle)] at hopt; cases hopt
    · have h1 : p' + (1 + leadingBs (w.drop (p' + 1))) ≠ w.length := by omega
      simp only [h1, ↓reduceIte] at hopt
      by_cases hle : w.length + 1 - p' ≤ 2 * (1 + leadingBs (w.drop (p' + 1)))
      · rw [ite_eq_left_iff.mpr (fun hc => absurd hle hc)] at hopt; cases hopt
        exact ⟨by omega, by rw [List.getElem?_append_left hp]; exact hget,
          by rw [hdrop, leadingBs_append_false, ite_eq_right_iff.mpr (fun hc => absurd hc hopen)], hle⟩
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hle)] at hopt; cases hopt

/-- Variable-size streaming state transition for `L5` (`Lemma 11`): maintains `(len, relBlocks w)`. -/
def lem11Step (st : ℕ × List (ℕ × ℕ)) : Option Bool → ℕ × List (ℕ × ℕ)
  | none => (st.1 - 1, relBlocksTail st.2)
  | some true => (st.1 + 1, relBlocksSnocTrue st.1 st.2)
  | some false => (st.1 + 1, relBlocksSnocFalse st.1 st.2)

/-- Exact invariant: folding `lem11Step` over `u` computes `((wnd u).length, relBlocks (wnd u))`. -/
theorem lem11Step_foldl (u : List (Option Bool)) :
    u.foldl lem11Step (0, []) = ((wnd u).length, relBlocks (wnd u)) := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      cases x with
      | none => rw [wnd_snoc_none]; simp [lem11Step, relBlocks_tail]
      | some b => rw [wnd_snoc_some]; cases b <;> simp [lem11Step, relBlocks_snoc_true, relBlocks_snoc_false]

/-- Every `(p, ℓ) ∈ relBlocks w` satisfies `p ≤ w.length` and `ℓ ≤ w.length`. -/
theorem relBlocks_coords_le {w : List Bool} {p ℓ : ℕ} (h : (p, ℓ) ∈ relBlocks w) :
    p ≤ w.length ∧ ℓ ≤ w.length := by
  obtain ⟨hp, _, rfl, _⟩ := mem_relBlocks_iff.mp h
  have hlb := leadingBs_le_length (w.drop (p + 1)); simp only [List.length_drop] at hlb; omega

/-- Finite code type for relevant-block lists of length `≤ Nat.log 2 n + 1` with entries `≤ n`. -/
abbrev RelBlocksCode (n : ℕ) : Type :=
  Fin (Nat.log 2 n + 1) → Option (Fin (n + 1) × Fin (n + 1))

/-- Encodes a relevant-block list into `RelBlocksCode n`. -/
def encodeRelBlocks (n : ℕ) (bs : List (ℕ × ℕ)) : RelBlocksCode n := fun i =>
  match bs[i.val]? with
  | some (p, ℓ) => if h : p ≤ n ∧ ℓ ≤ n then some (⟨p, by omega⟩, ⟨ℓ, by omega⟩) else none
  | none => none

/-- Decodes a `RelBlocksCode n` back into `List (ℕ × ℕ)`. -/
def decodeRelBlocks (n : ℕ) (f : RelBlocksCode n) : List (ℕ × ℕ) :=
  (List.finRange (Nat.log 2 n + 1)).filterMap fun i => (f i).map fun p => (p.1.val, p.2.val)

/-- Left-inverse round-trip: `decodeRelBlocks n (encodeRelBlocks n bs) = bs`. -/
theorem decodeRelBlocks_encodeRelBlocks (n : ℕ) {bs : List (ℕ × ℕ)}
    (hlen : bs.length ≤ Nat.log 2 n + 1) (hb : ∀ x ∈ bs, x.1 ≤ n ∧ x.2 ≤ n) :
    decodeRelBlocks n (encodeRelBlocks n bs) = bs := by
  have hrec : ∀ (m : ℕ) (l : List (ℕ × ℕ)), l.length ≤ m → (∀ x ∈ l, x.1 ≤ n ∧ x.2 ≤ n) →
      ((List.finRange m).filterMap fun i =>
        ((match l[i.val]? with
          | some (p, ℓ) => if h : p ≤ n ∧ ℓ ≤ n then
              some ((⟨p, by omega⟩ : Fin (n + 1)), (⟨ℓ, by omega⟩ : Fin (n + 1))) else none
          | none => none) : Option (Fin (n + 1) × Fin (n + 1))).map fun p => (p.1.val, p.2.val)) = l := by
    intro m; induction m with
    | zero => intro l hl _; exact (List.eq_nil_of_length_eq_zero (by omega)).symm
    | succ m ih =>
        intro l hl hlb
        rw [List.finRange_succ, List.filterMap_cons]
        cases l with
        | nil => simp [List.filterMap_map]
        | cons hd tl =>
            rcases hd with ⟨p0, ℓ0⟩
            have hhd : p0 ≤ n ∧ ℓ0 ≤ n := hlb (p0, ℓ0) List.mem_cons_self
            dsimp only [Fin.val_zero, List.getElem?_cons_zero]
            split_ifs
            simp only [Option.map_some, List.filterMap_map, Function.comp_def, Fin.val_succ,
              List.getElem?_cons_succ]
            exact congrArg ((p0, ℓ0) :: ·) (ih tl (by simp at hl; omega)
              fun x hx => hlb x (List.mem_cons_of_mem _ hx))
  exact hrec (Nat.log 2 n + 1) bs hlen hb

/-- **Lemma 11 (GJL18):** `VL L5 n ∈ O((log₂ n)^2)`. -/
theorem gjl18_lemma11_VL_upper_bound :
    IsBigO (VL L5) (fun n => (Nat.log 2 n) ^ 2) := by
  refine ⟨12, 2, fun n hn => ?_⟩
  let Code := Fin (n + 1) × RelBlocksCode n
  let T : Finset (ℕ × List (ℕ × ℕ)) := Finset.univ.image fun c : Code => (c.1.val, decodeRelBlocks n c.2)
  have hmemT : ∀ u : List (Option Bool), BoundedStream n u → u.foldl lem11Step (0, []) ∈ T := by
    intro u hu; rw [lem11Step_foldl]
    have hwLen : (wnd u).length ≤ n := hu u (List.prefix_refl u)
    have hrbLen : (relBlocks (wnd u)).length ≤ Nat.log 2 n + 1 :=
      le_trans (relBlocks_length_le (wnd u)) (Nat.add_le_add_right (Nat.log_mono_right hwLen) 1)
    have hrbBnd : ∀ x ∈ relBlocks (wnd u), x.1 ≤ n ∧ x.2 ≤ n := fun x hx => by
      have h := relBlocks_coords_le hx; exact ⟨le_trans h.1 hwLen, le_trans h.2 hwLen⟩
    exact Finset.mem_image.mpr ⟨(⟨(wnd u).length, by omega⟩, encodeRelBlocks n (relBlocks (wnd u))),
      Finset.mem_univ _, by simp only [decodeRelBlocks_encodeRelBlocks n hrbLen hrbBnd]⟩
  have hcard : varReachCard L5 n ≤ T.card :=
    varReachCard_le_of_state_map L5 n lem11Step (0, []) (fun st => ∃ ℓ, (0, ℓ) ∈ st.2)
      (fun u => by rw [lem11Step_foldl]; exact (mem_L5_iff_exists_relBlocks_zero (wnd u)).symm) hmemT
  have hCodeCard : Fintype.card Code = (n + 1) * ((n + 1) * (n + 1) + 1) ^ (Nat.log 2 n + 1) := by
    simp [Code, RelBlocksCode, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  have hVL : VL L5 n ≤ Nat.log 2 ((n + 1) * ((n + 1) * (n + 1) + 1) ^ (Nat.log 2 n + 1)) := by
    unfold VL; rw [← hCodeCard]; exact Nat.log_mono_right (le_trans hcard Finset.card_image_le)
  have hlog_n : 1 ≤ Nat.log 2 n := by
    have h := Nat.log_mono_right (b := 2) hn; rw [show Nat.log 2 2 = 1 by decide] at h; exact h
  have hsucc := log2_succ_le n
  have hlog_base := log2_sq_succ_add_one_le n
  have h1 := log2_mul_le (n + 1) (((n + 1) * (n + 1) + 1) ^ (Nat.log 2 n + 1))
  have h2 := log2_pow_le ((n + 1) * (n + 1) + 1) (Nat.log 2 n + 1)
  have h3 : (Nat.log 2 n + 1) * (Nat.log 2 ((n + 1) * (n + 1) + 1) + 1) ≤
      (Nat.log 2 n + 1) * (2 * Nat.log 2 n + 5) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

end RelevantBlocksAndLemma11

end PNP.GJL18SlidingWindowModelCore
