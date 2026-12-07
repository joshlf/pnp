/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular Expressions with Squaring, Exponential Compression, and Savitch Upper Bounds

This module formalizes the foundational syntax, semantics, succinctness separation, and
deterministic space upper bounds from A. R. Meyer and L. J. Stockmeyer,
*The equivalence problem for regular expressions with squaring requires exponential space*,
*13th Annual Symposium on Switching and Automata Theory (SWAT 1972)*, pp. 125–129 (1972),
`doi:10.1109/swat.1972.29`.

## Main contents

1. **Formal language operations (`langConcat`, `langPow`, `langStar`):**
   concatenation, finite powers, Kleene star, and exact length characterizations for
   character-set and optional-character alphabets.
2. **Ordinary regular expressions (`RegExp`) and regular expressions with squaring (`SqRegex`):**
   AST syntax, language semantics (`RegExp.lang`, `SqRegex.lang`), syntactic size (`size`),
   and squaring expansion (`expandSq`) proving `(expandSq e).lang = e.lang` and
   `(expandSq e).size ≤ 2 ^ e.size`.
3. **Exponential compression and succinctness gap:**
   - `ms72_iterated_square_size_and_lang`: `iterSquare k e` has AST size `e.size + k` while
     recognizing the exact `2 ^ k`-fold concatenation `langPow e.lang (2 ^ k)`.
   - `powBits`: binary-decomposed exact power `L(e)^{n mod 2^k}` in size `≤ k * (e.size + k) + 1`.
   - `ms72_iterSquare_succinctness_gap`: every ordinary squaring-free `RegExp` recognizing
     `{List.replicate (2 ^ k) a}` has size at least `2 ^ k`, matching the expansion upper bound.
4. **Thompson `EpsNFA` construction (`toNFA`):**
   converts any `RegExp α` into an ε-NFA with at most `2 * e.size` states and exact language
   equivalence (`toNFA_accepts_iff`).
5. **Subset construction and executable Savitch decision procedures:**
   - Finite-horizon pigeonhole bounds (`nfa_nonuniv_iff_short_counterexample`,
     `nfa_not_sub_iff_short_witness`) showing shortest distinguishing words have length `< 2 ^ N`.
   - Executable recursive Savitch reachability (`savitchReach`, `savitchPairReach`) with explicit
     deterministic stack-space accounting `3 * N * (N + 1)` bits:
     * `ms72_plain_regex_univ_in_pspace`: ordinary regex universality in `O(|e|²)` space (`PSPACE`).
     * `ms72_sqregex_univ_in_expspace`: `SqRegex` universality in `O(4 ^ |e|)` space (`EXPSPACE`).
     * `ms72_sqregex_equiv_in_expspace`: `SqRegex` equivalence in `2^{O(|e₁| + |e₂|)}` space.
-/

namespace PNP.MS72RegexWithSquaringCore

/-! ## Section 1: Formal Language Operations -/

/-- Concatenation of two formal languages over `α`. -/
def langConcat {α : Type*} (L₁ L₂ : Set (List α)) : Set (List α) :=
  { w | ∃ u v, u ∈ L₁ ∧ v ∈ L₂ ∧ u ++ v = w }

/-- The `n`-fold concatenation power `L^n` of a formal language `L`. -/
def langPow {α : Type*} (L : Set (List α)) : ℕ → Set (List α)
  | 0 => {[]}
  | n + 1 => langConcat L (langPow L n)

/-- The Kleene star `L* = ⋃ n, L^n` of a formal language `L`. -/
def langStar {α : Type*} (L : Set (List α)) : Set (List α) :=
  { w | ∃ n : ℕ, w ∈ langPow L n }

/-- Membership characterization for `langConcat`. -/
@[simp] theorem mem_langConcat {α : Type*} {L₁ L₂ : Set (List α)} {w : List α} :
    w ∈ langConcat L₁ L₂ ↔ ∃ u v, u ∈ L₁ ∧ v ∈ L₂ ∧ u ++ v = w :=
  Iff.rfl

/-- Membership characterization for `langStar`. -/
@[simp] theorem mem_langStar {α : Type*} {L : Set (List α)} {w : List α} :
    w ∈ langStar L ↔ ∃ n : ℕ, w ∈ langPow L n :=
  Iff.rfl

/-- Concatenation with `{[]}` on the left is the identity. -/
theorem langConcat_nil_left {α : Type*} (L : Set (List α)) :
    langConcat ({[]} : Set (List α)) L = L := by
  ext w
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    simpa using hv
  · intro hw
    exact ⟨[], w, rfl, hw, rfl⟩

/-- Concatenation with `{[]}` on the right is the identity. -/
theorem langConcat_nil_right {α : Type*} (L : Set (List α)) :
    langConcat L ({[]} : Set (List α)) = L := by
  ext w
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    simpa using hu
  · intro hw
    exact ⟨w, [], hw, rfl, List.append_nil w⟩

/-- Language concatenation is associative. -/
theorem langConcat_assoc {α : Type*} (L₁ L₂ L₃ : Set (List α)) :
    langConcat (langConcat L₁ L₂) L₃ = langConcat L₁ (langConcat L₂ L₃) := by
  ext w
  constructor
  · rintro ⟨uv, z, ⟨u, v, hu, hv, rfl⟩, hz, rfl⟩
    exact ⟨u, v ++ z, hu, ⟨v, z, hv, hz, rfl⟩, (List.append_assoc u v z).symm⟩
  · rintro ⟨u, vz, hu, ⟨v, z, hv, hz, rfl⟩, rfl⟩
    exact ⟨u ++ v, z, ⟨u, v, hu, hv, rfl⟩, hz, List.append_assoc u v z⟩

/-- Concatenation distributes over set union on the left. -/
theorem langConcat_union_left {α : Type*} (L₁ L₂ L₃ : Set (List α)) :
    langConcat (L₁ ∪ L₂) L₃ = langConcat L₁ L₃ ∪ langConcat L₂ L₃ := by
  ext w
  constructor
  · rintro ⟨u, v, hu | hu, hv, rfl⟩
    · exact Or.inl ⟨u, v, hu, hv, rfl⟩
    · exact Or.inr ⟨u, v, hu, hv, rfl⟩
  · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨u, v, hu, hv, rfl⟩)
    · exact ⟨u, v, Or.inl hu, hv, rfl⟩
    · exact ⟨u, v, Or.inr hu, hv, rfl⟩

/-- Concatenation with the empty language on the left is empty. -/
theorem langConcat_empty_left {α : Type*} (L : Set (List α)) :
    langConcat (∅ : Set (List α)) L = ∅ := by
  ext w
  simp [langConcat]

/-- Concatenation with the empty language on the right is empty. -/
theorem langConcat_empty_right {α : Type*} (L : Set (List α)) :
    langConcat L (∅ : Set (List α)) = ∅ := by
  ext w
  simp [langConcat]

/-- First power `L^1 = L`. -/
theorem langPow_one {α : Type*} (L : Set (List α)) : langPow L 1 = L :=
  langConcat_nil_right L

/-- Second power `L^2 = L · L`. -/
theorem langPow_two {α : Type*} (L : Set (List α)) : langPow L 2 = langConcat L L := by
  change langConcat L (langPow L 1) = langConcat L L
  rw [langPow_one]

/-- Exponent addition law `L^(m + n) = L^m · L^n`. -/
theorem langPow_add {α : Type*} (L : Set (List α)) (m n : ℕ) :
    langPow L (m + n) = langConcat (langPow L m) (langPow L n) := by
  induction m with
  | zero =>
      simp only [Nat.zero_add, langPow, langConcat_nil_left]
  | succ m ih =>
      rw [Nat.succ_add, langPow, ih, langPow, langConcat_assoc]

/-- Exponent multiplication law `(L^a)^b = L^(a * b)`. -/
theorem langPow_mul {α : Type*} (L : Set (List α)) (a b : ℕ) :
    langPow (langPow L a) b = langPow L (a * b) := by
  induction b with
  | zero => simp [langPow]
  | succ b ih =>
      rw [langPow, ih, Nat.mul_succ, Nat.add_comm, langPow_add]

/-- Squaring exponent law `(L · L)^b = L^(2 * b)`. -/
theorem langPow_square {α : Type*} (L : Set (List α)) (b : ℕ) :
    langPow (langConcat L L) b = langPow L (2 * b) := by
  rw [← langPow_two, langPow_mul]

/-- The `n`-th power of a singleton word `{[a]}` is `{List.replicate n a}`. -/
theorem langPow_singleton_char {α : Type*} (a : α) :
    ∀ n : ℕ, langPow ({[a]} : Set (List α)) n = {List.replicate n a}
  | 0 => rfl
  | n + 1 => by
      rw [langPow, langPow_singleton_char a n]
      ext w
      simp only [mem_langConcat, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, v, rfl, rfl, rfl⟩
        rfl
      · rintro rfl
        exact ⟨[a], List.replicate n a, rfl, rfl, rfl⟩

/-- The `n`-th power of `{w | w.length = 1}` is `{w | w.length = n}`. -/
theorem langPow_len_one {α : Type*} :
    ∀ n : ℕ, langPow ({ w : List α | w.length = 1 }) n = { w : List α | w.length = n }
  | 0 => by
      ext w
      simp [langPow]
  | n + 1 => by
      rw [langPow, langPow_len_one n]
      ext w
      simp only [mem_langConcat, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, v, hu, hv, rfl⟩
        simp [hu, hv]; omega
      · intro hw
        cases w with
        | nil => simp at hw
        | cons a tl =>
            exact ⟨[a], tl, rfl, by simpa using hw, rfl⟩

/-- The `n`-th power of `{w | w.length ≤ 1}` is `{w | w.length ≤ n}`. -/
theorem langPow_len_le_one {α : Type*} :
    ∀ n : ℕ, langPow ({ w : List α | w.length ≤ 1 }) n = { w : List α | w.length ≤ n }
  | 0 => by
      ext w
      simp [langPow]
  | n + 1 => by
      rw [langPow, langPow_len_le_one n]
      ext w
      simp only [mem_langConcat, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, v, hu, hv, rfl⟩
        simp only [List.length_append]
        omega
      · intro hw
        cases w with
        | nil =>
            exact ⟨[], [], by simp, by simp, rfl⟩
        | cons a tl =>
            exact ⟨[a], tl, by simp, by simp only [List.length_cons] at hw; omega, rfl⟩

/-- The Kleene star of `{w | w.length = 1}` is `Set.univ`. -/
theorem langStar_len_one {α : Type*} :
    langStar ({ w : List α | w.length = 1 }) = Set.univ := by
  ext w
  simp only [mem_langStar, langPow_len_one, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨w.length, rfl⟩

/-- The Kleene star of a subset of single characters matches words whose every character lies in
that predicate. -/
theorem langStar_pred_char {α : Type*} (P : α → Prop) :
    langStar { w : List α | ∃ a, P a ∧ w = [a] } = { w : List α | ∀ a ∈ w, P a } := by
  ext w
  simp only [mem_langStar, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing w with
    | zero =>
        rw [langPow, Set.mem_singleton_iff] at hn
        subst hn
        simp
    | succ n ih =>
        obtain ⟨u, v, ⟨a, ha, rfl⟩, hv, rfl⟩ := hn
        intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with rfl | hb
        · exact ha
        · exact ih v hv b hb
  · intro hw
    induction w with
    | nil => exact ⟨0, rfl⟩
    | cons a tl ih =>
        obtain ⟨n, hn⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
        exact ⟨n + 1, [a], tl, ⟨a, hw a (List.mem_cons_self), rfl⟩, hn, rfl⟩

/-- If `w ∈ langStar L` and `w' ∈ L`, then `w' ++ w ∈ langStar L`. -/
theorem append_mem_langStar {α : Type*} {L : Set (List α)} {u v : List α}
    (hu : u ∈ L) (hv : v ∈ langStar L) : u ++ v ∈ langStar L := by
  obtain ⟨n, hn⟩ := hv
  exact ⟨n + 1, u, v, hu, hn, rfl⟩

/-- `langStar L` is closed under concatenation. -/
theorem langConcat_langStar_sub {α : Type*} {L : Set (List α)} {u v : List α}
    (hu : u ∈ langStar L) (hv : v ∈ langStar L) : u ++ v ∈ langStar L := by
  obtain ⟨m, hm⟩ := hu
  obtain ⟨n, hn⟩ := hv
  refine ⟨m + n, ?_⟩
  rw [langPow_add]
  exact ⟨u, v, hm, hn, rfl⟩

/-! ## Section 2: Ordinary Regular Expressions and Regular Expressions with Squaring -/

/-- Ordinary squaring-free regular expressions over alphabet `α`. -/
inductive RegExp (α : Type*) where
  | empty : RegExp α
  | eps : RegExp α
  | char : α → RegExp α
  | union : RegExp α → RegExp α → RegExp α
  | concat : RegExp α → RegExp α → RegExp α
  | star : RegExp α → RegExp α
  deriving DecidableEq, Repr

/-- Regular expressions with squaring (`square e` denotes `e · e`) over alphabet `α`. -/
inductive SqRegex (α : Type*) where
  | empty : SqRegex α
  | eps : SqRegex α
  | char : α → SqRegex α
  | union : SqRegex α → SqRegex α → SqRegex α
  | concat : SqRegex α → SqRegex α → SqRegex α
  | star : SqRegex α → SqRegex α
  | square : SqRegex α → SqRegex α
  deriving DecidableEq, Repr

/-- Exact formal language recognized by an ordinary regular expression. -/
def RegExp.lang {α : Type*} : RegExp α → Set (List α)
  | .empty => ∅
  | .eps => {[]}
  | .char a => {[a]}
  | .union e₁ e₂ => e₁.lang ∪ e₂.lang
  | .concat e₁ e₂ => langConcat e₁.lang e₂.lang
  | .star e => langStar e.lang

/-- Exact formal language recognized by a regular expression with squaring. -/
def SqRegex.lang {α : Type*} : SqRegex α → Set (List α)
  | .empty => ∅
  | .eps => {[]}
  | .char a => {[a]}
  | .union e₁ e₂ => e₁.lang ∪ e₂.lang
  | .concat e₁ e₂ => langConcat e₁.lang e₂.lang
  | .star e => langStar e.lang
  | .square e => langConcat e.lang e.lang

/-- Syntactic AST size (node count) of an ordinary regular expression. -/
def RegExp.size {α : Type*} : RegExp α → ℕ
  | .empty => 1
  | .eps => 1
  | .char _ => 1
  | .union e₁ e₂ => e₁.size + e₂.size + 1
  | .concat e₁ e₂ => e₁.size + e₂.size + 1
  | .star e => e.size + 1

/-- Syntactic AST size (node count) of a regular expression with squaring. -/
def SqRegex.size {α : Type*} : SqRegex α → ℕ
  | .empty => 1
  | .eps => 1
  | .char _ => 1
  | .union e₁ e₂ => e₁.size + e₂.size + 1
  | .concat e₁ e₂ => e₁.size + e₂.size + 1
  | .star e => e.size + 1
  | .square e => e.size + 1

/-- Every ordinary regular expression has size at least `1`. -/
theorem RegExp.size_pos {α : Type*} (e : RegExp α) : 1 ≤ e.size := by
  cases e <;> simp [RegExp.size]

/-- Every regular expression with squaring has size at least `1`. -/
theorem SqRegex.size_pos {α : Type*} (e : SqRegex α) : 1 ≤ e.size := by
  cases e <;> simp [SqRegex.size]

/-- Canonical embedding of an ordinary regular expression into `SqRegex`. -/
def SqRegex.ofRegExp {α : Type*} : RegExp α → SqRegex α
  | .empty => .empty
  | .eps => .eps
  | .char a => .char a
  | .union e₁ e₂ => .union (ofRegExp e₁) (ofRegExp e₂)
  | .concat e₁ e₂ => .concat (ofRegExp e₁) (ofRegExp e₂)
  | .star e => .star (ofRegExp e)

/-- `SqRegex.ofRegExp` preserves language semantics. -/
theorem SqRegex.ofRegExp_lang {α : Type*} (e : RegExp α) :
    (SqRegex.ofRegExp e).lang = e.lang := by
  induction e with
  | empty | eps | char _ => rfl
  | union _ _ ih₁ ih₂ => simp [ofRegExp, SqRegex.lang, RegExp.lang, ih₁, ih₂]
  | concat _ _ ih₁ ih₂ => simp [ofRegExp, SqRegex.lang, RegExp.lang, ih₁, ih₂]
  | star _ ih => simp [ofRegExp, SqRegex.lang, RegExp.lang, ih]

/-- `SqRegex.ofRegExp` preserves AST size. -/
theorem SqRegex.ofRegExp_size {α : Type*} (e : RegExp α) :
    (SqRegex.ofRegExp e).size = e.size := by
  induction e with
  | empty | eps | char _ => rfl
  | union _ _ ih₁ ih₂ => simp [ofRegExp, SqRegex.size, RegExp.size, ih₁, ih₂]
  | concat _ _ ih₁ ih₂ => simp [ofRegExp, SqRegex.size, RegExp.size, ih₁, ih₂]
  | star _ ih => simp [ofRegExp, SqRegex.size, RegExp.size, ih]

/-- Eliminate all `square` operators by expanding `square e` into `concat (expandSq e) (expandSq e)`. -/
def expandSq {α : Type*} : SqRegex α → RegExp α
  | .empty => .empty
  | .eps => .eps
  | .char a => .char a
  | .union e₁ e₂ => .union (expandSq e₁) (expandSq e₂)
  | .concat e₁ e₂ => .concat (expandSq e₁) (expandSq e₂)
  | .star e => .star (expandSq e)
  | .square e => .concat (expandSq e) (expandSq e)

/-- Squaring expansion preserves language semantics exactly. -/
theorem expandSq_lang {α : Type*} (e : SqRegex α) :
    (expandSq e).lang = e.lang := by
  induction e with
  | empty | eps | char _ => rfl
  | union _ _ ih₁ ih₂ => simp [expandSq, RegExp.lang, SqRegex.lang, ih₁, ih₂]
  | concat _ _ ih₁ ih₂ => simp [expandSq, RegExp.lang, SqRegex.lang, ih₁, ih₂]
  | star _ ih => simp [expandSq, RegExp.lang, SqRegex.lang, ih]
  | square _ ih => simp [expandSq, RegExp.lang, SqRegex.lang, ih]

private theorem two_pow_add_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ a + 2 ^ b ≤ 2 ^ (a + b + 1) := by
  have h1 : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 2 ^ (a + b) := Nat.add_le_add h1 h2
    _ = 2 ^ (a + b + 1) := by rw [pow_succ]; omega

/-- Sharp size bound for squaring expansion: `(expandSq e).size + 1 ≤ 2 ^ e.size`. -/
theorem expandSq_size_add_one_le {α : Type*} (e : SqRegex α) :
    (expandSq e).size + 1 ≤ 2 ^ e.size := by
  induction e with
  | empty | eps | char _ => simp [expandSq, RegExp.size, SqRegex.size]
  | union e₁ e₂ ih₁ ih₂ =>
      simp only [expandSq, RegExp.size, SqRegex.size]
      have h12 := two_pow_add_le e₁.size_pos e₂.size_pos
      omega
  | concat e₁ e₂ ih₁ ih₂ =>
      simp only [expandSq, RegExp.size, SqRegex.size]
      have h12 := two_pow_add_le e₁.size_pos e₂.size_pos
      omega
  | star e ih =>
      simp only [expandSq, RegExp.size, SqRegex.size, pow_succ]
      have hpos : 1 ≤ 2 ^ e.size := Nat.one_le_pow _ _ (by omega)
      omega
  | square e ih =>
      simp only [expandSq, RegExp.size, SqRegex.size, pow_succ]
      omega

/-- Exponential upper bound on squaring expansion: `(expandSq e).size ≤ 2 ^ e.size`. -/
theorem expandSq_size_le {α : Type*} (e : SqRegex α) :
    (expandSq e).size ≤ 2 ^ e.size := by
  have h := expandSq_size_add_one_le e
  omega

/-! ## Section 3: Exponential Compression, Binary Powers, and Succinctness Lower Bound -/

/-- Apply the squaring operator `k` times to `e`. -/
def iterSquare {α : Type*} : ℕ → SqRegex α → SqRegex α
  | 0, e => e
  | k + 1, e => .square (iterSquare k e)

/-- **Exponential Compression Lemma (Meyer–Stockmeyer 1972):**
`iterSquare k e` has AST size `e.size + k` while recognizing the `2 ^ k`-fold
concatenation `langPow e.lang (2 ^ k)`. -/
theorem ms72_iterated_square_size_and_lang {α : Type*} (k : ℕ) (e : SqRegex α) :
    (iterSquare k e).size = e.size + k ∧
      (iterSquare k e).lang = langPow e.lang (2 ^ k) := by
  induction k with
  | zero =>
      simp [iterSquare, langPow_one]
  | succ k ih =>
      obtain ⟨hsz, hlang⟩ := ih
      constructor
      · simp [iterSquare, SqRegex.size, hsz]; omega
      · simp only [iterSquare, SqRegex.lang, hlang]
        rw [← langPow_add, pow_succ, Nat.mul_two]

/-- Binary-decomposed power expression `powBits k n e`, matching `L(e)^(n % 2^k)` in size
`≤ k * (e.size + k) + 1`. -/
def powBits {α : Type*} : ℕ → ℕ → SqRegex α → SqRegex α
  | 0, _, _ => .eps
  | k + 1, n, e =>
      if n % 2 = 1 then
        .concat e (powBits k (n / 2) (.square e))
      else
        powBits k (n / 2) (.square e)

/-- Exact language of `powBits k n e`: `langPow e.lang (n % 2 ^ k)`. -/
theorem powBits_lang {α : Type*} :
    ∀ (k n : ℕ) (e : SqRegex α), (powBits k n e).lang = langPow e.lang (n % 2 ^ k)
  | 0, n, e => by
      simp [powBits, SqRegex.lang, langPow, Nat.mod_one]
  | k + 1, n, e => by
      have hmod : n % 2 ^ (k + 1) = n % 2 + 2 * ((n / 2) % 2 ^ k) := by
        rw [pow_succ', Nat.mod_mul]
      by_cases hodd : n % 2 = 1
      · simp only [powBits, hodd, ↓reduceIte, SqRegex.lang, powBits_lang k (n / 2) (.square e),
          langPow_square, hmod]
        rw [Nat.add_comm 1, ← Nat.succ_eq_add_one, langPow]
      · have heven : n % 2 = 0 := by omega
        simp only [powBits, hodd, ↓reduceIte, powBits_lang k (n / 2) (.square e), SqRegex.lang,
          langPow_square]
        rw [hmod, heven, Nat.zero_add]

/-- When `n < 2 ^ k`, `powBits k n e` recognizes the exact power `langPow e.lang n`. -/
theorem powBits_lang_of_lt {α : Type*} {k n : ℕ} (h : n < 2 ^ k) (e : SqRegex α) :
    (powBits k n e).lang = langPow e.lang n := by
  rw [powBits_lang, Nat.mod_eq_of_lt h]

/-- Quadratic-in-`k` AST size bound for `powBits k n e`: `size ≤ k * (e.size + k) + 1`. -/
theorem powBits_size_le {α : Type*} :
    ∀ (k n : ℕ) (e : SqRegex α), (powBits k n e).size ≤ k * (e.size + k) + 1
  | 0, _, _ => by simp [powBits, SqRegex.size]
  | k + 1, n, e => by
      have ih := powBits_size_le k (n / 2) (.square e)
      simp only [SqRegex.size] at ih
      by_cases hodd : n % 2 = 1
      · simp only [powBits, hodd, ↓reduceIte, SqRegex.size]
        have hexp1 : k * (e.size + 1 + k) = k * e.size + k * k + k := by ring
        have hexp2 : (k + 1) * (e.size + (k + 1)) = k * e.size + e.size + k * k + 2 * k + 1 := by
          ring
        omega
      · simp only [powBits, hodd, ↓reduceIte]
        have hexp1 : k * (e.size + 1 + k) = k * e.size + k * k + k := by ring
        have hexp2 : (k + 1) * (e.size + (k + 1)) = k * e.size + e.size + k * k + 2 * k + 1 := by
          ring
        omega

/-- Finite union of a list of `SqRegex` expressions. -/
def unionList {α : Type*} : List (SqRegex α) → SqRegex α
  | [] => .empty
  | e :: es => .union e (unionList es)

/-- Membership characterization for `unionList`. -/
theorem mem_unionList_lang {α : Type*} {es : List (SqRegex α)} {w : List α} :
    w ∈ (unionList es).lang ↔ ∃ e ∈ es, w ∈ e.lang := by
  induction es with
  | nil => simp [unionList, SqRegex.lang]
  | cons e es ih =>
      simp only [unionList, SqRegex.lang, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨e', he', hw⟩)
        · exact ⟨e, Or.inl rfl, h⟩
        · exact ⟨e', Or.inr he', hw⟩
      · rintro ⟨e', rfl | he', hw⟩
        · exact Or.inl hw
        · exact Or.inr ⟨e', he', hw⟩

/-- Uniform AST size bound for `unionList` when each element has size at most `B`. -/
theorem unionList_size_le {α : Type*} {es : List (SqRegex α)} {B : ℕ}
    (hB : ∀ e ∈ es, e.size ≤ B) :
    (unionList es).size ≤ es.length * (B + 1) + 1 := by
  induction es with
  | nil => simp [unionList, SqRegex.size]
  | cons e es ih =>
      have he : e.size ≤ B := hB e List.mem_cons_self
      have hes := ih (fun e' he' => hB e' (List.mem_cons_of_mem e he'))
      simp only [unionList, SqRegex.size, List.length_cons]
      have hmul : (es.length + 1) * (B + 1) = es.length * (B + 1) + B + 1 := by ring
      omega

/-- Exact-size union of character literals `anyChar chars`. -/
def anyChar {α : Type*} (chars : List α) : SqRegex α :=
  unionList (chars.map .char)

/-- Language of `anyChar chars`: single-character strings drawn from `chars`. -/
theorem anyChar_lang {α : Type*} (chars : List α) :
    (anyChar chars).lang = { w : List α | ∃ a ∈ chars, w = [a] } := by
  ext w
  simp only [anyChar, mem_unionList_lang, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hw⟩
    exact ⟨a, ha, hw⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.char a, ⟨a, ha, rfl⟩, rfl⟩

/-- When `chars` covers all of `α`, `anyChar chars` matches all strings of length `1`. -/
theorem anyChar_lang_complete {α : Type*} {chars : List α} (h : ∀ a : α, a ∈ chars) :
    (anyChar chars).lang = { w : List α | w.length = 1 } := by
  rw [anyChar_lang]
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, _, rfl⟩; rfl
  · intro hw
    cases w with
    | nil => simp at hw
    | cons a tl =>
        cases tl with
        | nil => exact ⟨a, h a, rfl⟩
        | cons _ _ => simp at hw

/-- AST size bound for `anyChar chars`. -/
theorem anyChar_size_le {α : Type*} (chars : List α) :
    (anyChar chars).size ≤ 2 * chars.length + 1 := by
  have h := unionList_size_le (es := chars.map SqRegex.char) (B := 1) (by
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    simp [SqRegex.size])
  simp only [List.length_map] at h
  have : chars.length * (1 + 1) = 2 * chars.length := by ring
  unfold anyChar
  omega

/-- Universal regular expression `Σ*` built from an exhaustive alphabet list `chars`. -/
def sigmaStar {α : Type*} (chars : List α) : SqRegex α :=
  .star (anyChar chars)

/-- When `chars` covers all of `α`, `sigmaStar chars` recognizes `Set.univ`. -/
theorem sigmaStar_lang {α : Type*} {chars : List α} (h : ∀ a : α, a ∈ chars) :
    (sigmaStar chars).lang = Set.univ := by
  simp [sigmaStar, SqRegex.lang, anyChar_lang_complete h, langStar_len_one]

/-- AST size bound for `sigmaStar chars`. -/
theorem sigmaStar_size_le {α : Type*} (chars : List α) :
    (sigmaStar chars).size ≤ 2 * chars.length + 2 := by
  have h := anyChar_size_le chars
  simp only [sigmaStar, SqRegex.size]
  omega

/-- Optional single character `ε ∪ Σ` recognizing `{w | w.length ≤ 1}`. -/
def optAnyChar {α : Type*} (chars : List α) : SqRegex α :=
  .union .eps (anyChar chars)

/-- When `chars` covers `α`, `optAnyChar chars` recognizes `{w | w.length ≤ 1}`. -/
theorem optAnyChar_lang {α : Type*} {chars : List α} (h : ∀ a : α, a ∈ chars) :
    (optAnyChar chars).lang = { w : List α | w.length ≤ 1 } := by
  simp only [optAnyChar, SqRegex.lang, anyChar_lang_complete h]
  ext w
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  cases w with
  | nil => simp
  | cons a tl =>
      cases tl with
      | nil => simp
      | cons _ _ => simp

/-- AST size bound for `optAnyChar chars`. -/
theorem optAnyChar_size_le {α : Type*} (chars : List α) :
    (optAnyChar chars).size ≤ 2 * chars.length + 3 := by
  have h := anyChar_size_le chars
  simp only [optAnyChar, SqRegex.size]
  omega

/-- Exact-length expression `Σ^n` (for `n < 2 ^ k`) via `powBits`. -/
def exactLen {α : Type*} (chars : List α) (k n : ℕ) : SqRegex α :=
  powBits k n (anyChar chars)

/-- Language of `exactLen chars k n` for `n < 2 ^ k`. -/
theorem exactLen_lang {α : Type*} {chars : List α} (h : ∀ a : α, a ∈ chars)
    {k n : ℕ} (hn : n < 2 ^ k) :
    (exactLen chars k n).lang = { w : List α | w.length = n } := by
  rw [exactLen, powBits_lang_of_lt hn, anyChar_lang_complete h, langPow_len_one]

/-- AST size bound for `exactLen chars k n`. -/
theorem exactLen_size_le {α : Type*} (chars : List α) (k n : ℕ) :
    (exactLen chars k n).size ≤ k * (2 * chars.length + 1 + k) + 1 := by
  have h1 := powBits_size_le k n (anyChar chars)
  have h2 := anyChar_size_le chars
  exact le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 1)

/-- Bounded-length expression `(ε ∪ Σ)^n` (for `n < 2 ^ k`) recognizing `{w | w.length ≤ n}`. -/
def lenAtMost {α : Type*} (chars : List α) (k n : ℕ) : SqRegex α :=
  powBits k n (optAnyChar chars)

/-- Language of `lenAtMost chars k n` for `n < 2 ^ k`. -/
theorem lenAtMost_lang {α : Type*} {chars : List α} (h : ∀ a : α, a ∈ chars)
    {k n : ℕ} (hn : n < 2 ^ k) :
    (lenAtMost chars k n).lang = { w : List α | w.length ≤ n } := by
  rw [lenAtMost, powBits_lang_of_lt hn, optAnyChar_lang h, langPow_len_le_one]

/-- AST size bound for `lenAtMost chars k n`. -/
theorem lenAtMost_size_le {α : Type*} (chars : List α) (k n : ℕ) :
    (lenAtMost chars k n).size ≤ k * (2 * chars.length + 3 + k) + 1 := by
  have h1 := powBits_size_le k n (optAnyChar chars)
  have h2 := optAnyChar_size_le chars
  exact le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 1)

/-- Single character from `chars` excluding `a`. -/
def anyOtherChar {α : Type*} [DecidableEq α] (chars : List α) (a : α) : SqRegex α :=
  anyChar (chars.filter (fun b => decide (b ≠ a)))

/-- Language of `anyOtherChar chars a` when `chars` covers `α`. -/
theorem anyOtherChar_lang {α : Type*} [DecidableEq α] {chars : List α} (h : ∀ b : α, b ∈ chars)
    (a : α) :
    (anyOtherChar chars a).lang = { w : List α | ∃ b, b ≠ a ∧ w = [b] } := by
  rw [anyOtherChar, anyChar_lang]
  ext w
  simp only [List.mem_filter, decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, ⟨_, hne⟩, rfl⟩
    exact ⟨b, hne, rfl⟩
  · rintro ⟨b, hne, rfl⟩
    exact ⟨b, ⟨h b, hne⟩, rfl⟩

/-- AST size bound for `anyOtherChar chars a`. -/
theorem anyOtherChar_size_le {α : Type*} [DecidableEq α] (chars : List α) (a : α) :
    (anyOtherChar chars a).size ≤ 2 * chars.length + 1 := by
  have h1 := anyChar_size_le (chars.filter (fun b => decide (b ≠ a)))
  have h2 : (chars.filter (fun b => decide (b ≠ a))).length ≤ chars.length :=
    List.length_filter_le _ _
  unfold anyOtherChar
  omega

/-- Squaring-free repeated concatenation `plainPow n e` in `RegExp`. -/
def plainPow {α : Type*} : ℕ → RegExp α → RegExp α
  | 0, _ => .eps
  | n + 1, e => .concat e (plainPow n e)

/-- Language of `plainPow n e` is `langPow e.lang n`. -/
theorem plainPow_lang {α : Type*} (n : ℕ) (e : RegExp α) :
    (plainPow n e).lang = langPow e.lang n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [plainPow, RegExp.lang, langPow, ih]

/-- AST size of `plainPow n e` is `n * (e.size + 1) + 1`. -/
theorem plainPow_size {α : Type*} (n : ℕ) (e : RegExp α) :
    (plainPow n e).size = n * (e.size + 1) + 1 := by
  induction n with
  | zero => simp [plainPow, RegExp.size]
  | succ n ih =>
      simp only [plainPow, RegExp.size, ih]
      ring

/-- Finite union of a list of squaring-free `RegExp` expressions. -/
def plainUnionList {α : Type*} : List (RegExp α) → RegExp α
  | [] => .empty
  | e :: es => .union e (plainUnionList es)

/-- Membership characterization for `plainUnionList`. -/
theorem mem_plainUnionList_lang {α : Type*} {es : List (RegExp α)} {w : List α} :
    w ∈ (plainUnionList es).lang ↔ ∃ e ∈ es, w ∈ e.lang := by
  induction es with
  | nil => simp [plainUnionList, RegExp.lang]
  | cons e es ih =>
      simp only [plainUnionList, RegExp.lang, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨e', he', hw⟩)
        · exact ⟨e, Or.inl rfl, h⟩
        · exact ⟨e', Or.inr he', hw⟩
      · rintro ⟨e', rfl | he', hw⟩
        · exact Or.inl hw
        · exact Or.inr ⟨e', he', hw⟩

/-- Uniform AST size bound for `plainUnionList`. -/
theorem plainUnionList_size_le {α : Type*} {es : List (RegExp α)} {B : ℕ}
    (hB : ∀ e ∈ es, e.size ≤ B) :
    (plainUnionList es).size ≤ es.length * (B + 1) + 1 := by
  induction es with
  | nil => simp [plainUnionList, RegExp.size]
  | cons e es ih =>
      have he : e.size ≤ B := hB e List.mem_cons_self
      have hes := ih (fun e' he' => hB e' (List.mem_cons_of_mem e he'))
      simp only [plainUnionList, RegExp.size, List.length_cons]
      have hmul : (es.length + 1) * (B + 1) = es.length * (B + 1) + B + 1 := by ring
      omega

/-- Squaring-free single-character union `plainAnyChar chars`. -/
def plainAnyChar {α : Type*} (chars : List α) : RegExp α :=
  plainUnionList (chars.map .char)

/-- Language of `plainAnyChar chars`. -/
theorem plainAnyChar_lang {α : Type*} (chars : List α) :
    (plainAnyChar chars).lang = { w : List α | ∃ a ∈ chars, w = [a] } := by
  ext w
  simp only [plainAnyChar, mem_plainUnionList_lang, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hw⟩; exact ⟨a, ha, hw⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨.char a, ⟨a, ha, rfl⟩, rfl⟩

/-- Complete alphabet characterization of `plainAnyChar chars`. -/
theorem plainAnyChar_lang_complete {α : Type*} {chars : List α} (h : ∀ a : α, a ∈ chars) :
    (plainAnyChar chars).lang = { w : List α | w.length = 1 } := by
  rw [plainAnyChar_lang]
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, _, rfl⟩; rfl
  · intro hw
    cases w with
    | nil => simp at hw
    | cons a tl =>
        cases tl with
        | nil => exact ⟨a, h a, rfl⟩
        | cons _ _ => simp at hw

/-- AST size bound for `plainAnyChar chars`. -/
theorem plainAnyChar_size_le {α : Type*} (chars : List α) :
    (plainAnyChar chars).size ≤ 2 * chars.length + 1 := by
  have h := plainUnionList_size_le (es := chars.map RegExp.char) (B := 1) (by
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    simp [RegExp.size])
  simp only [List.length_map] at h
  have : chars.length * (1 + 1) = 2 * chars.length := by ring
  unfold plainAnyChar
  omega

/-- Squaring-free universal regular expression `Σ*`. -/
def plainSigmaStar {α : Type*} (chars : List α) : RegExp α :=
  .star (plainAnyChar chars)

/-- Language of `plainSigmaStar chars` for an exhaustive alphabet list. -/
theorem plainSigmaStar_lang {α : Type*} {chars : List α} (h : ∀ a : α, a ∈ chars) :
    (plainSigmaStar chars).lang = Set.univ := by
  simp [plainSigmaStar, RegExp.lang, plainAnyChar_lang_complete h, langStar_len_one]

/-- AST size bound for `plainSigmaStar chars`. -/
theorem plainSigmaStar_size_le {α : Type*} (chars : List α) :
    (plainSigmaStar chars).size ≤ 2 * chars.length + 2 := by
  have h := plainAnyChar_size_le chars
  simp only [plainSigmaStar, RegExp.size]
  omega

/-- Squaring-free optional single character `ε ∪ Σ`. -/
def plainOptAnyChar {α : Type*} (chars : List α) : RegExp α :=
  .union .eps (plainAnyChar chars)

/-- Language of `plainOptAnyChar chars` for an exhaustive alphabet list. -/
theorem plainOptAnyChar_lang {α : Type*} {chars : List α} (h : ∀ a : α, a ∈ chars) :
    (plainOptAnyChar chars).lang = { w : List α | w.length ≤ 1 } := by
  simp only [plainOptAnyChar, RegExp.lang, plainAnyChar_lang_complete h]
  ext w
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  cases w with
  | nil => simp
  | cons a tl =>
      cases tl with
      | nil => simp
      | cons _ _ => simp

/-- AST size bound for `plainOptAnyChar chars`. -/
theorem plainOptAnyChar_size_le {α : Type*} (chars : List α) :
    (plainOptAnyChar chars).size ≤ 2 * chars.length + 3 := by
  have h := plainAnyChar_size_le chars
  simp only [plainOptAnyChar, RegExp.size]
  omega

/-- Squaring-free single character excluding `a`. -/
def plainAnyOtherChar {α : Type*} [DecidableEq α] (chars : List α) (a : α) : RegExp α :=
  plainAnyChar (chars.filter (fun b => decide (b ≠ a)))

/-- Language of `plainAnyOtherChar chars a`. -/
theorem plainAnyOtherChar_lang {α : Type*} [DecidableEq α] {chars : List α}
    (h : ∀ b : α, b ∈ chars) (a : α) :
    (plainAnyOtherChar chars a).lang = { w : List α | ∃ b, b ≠ a ∧ w = [b] } := by
  rw [plainAnyOtherChar, plainAnyChar_lang]
  ext w
  simp only [List.mem_filter, decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, ⟨_, hne⟩, rfl⟩; exact ⟨b, hne, rfl⟩
  · rintro ⟨b, hne, rfl⟩; exact ⟨b, ⟨h b, hne⟩, rfl⟩

/-- AST size bound for `plainAnyOtherChar chars a`. -/
theorem plainAnyOtherChar_size_le {α : Type*} [DecidableEq α] (chars : List α) (a : α) :
    (plainAnyOtherChar chars a).size ≤ 2 * chars.length + 1 := by
  have h1 := plainAnyChar_size_le (chars.filter (fun b => decide (b ≠ a)))
  have h2 : (chars.filter (fun b => decide (b ≠ a))).length ≤ chars.length :=
    List.length_filter_le _ _
  unfold plainAnyOtherChar
  omega

private theorem langPow_repeat_mem {α : Type*} {L : Set (List α)} {u : List α} (hu : u ∈ L) :
    ∀ n : ℕ, (List.replicate n u).flatten ∈ langPow L n
  | 0 => rfl
  | n + 1 => ⟨u, (List.replicate n u).flatten, hu, langPow_repeat_mem hu n, rfl⟩

private theorem length_flatten_replicate {α : Type*} (n : ℕ) (u : List α) :
    (List.replicate n u).flatten.length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
      omega

/-- Every squaring-free regular expression whose language has a uniform word-length bound `M`
satisfies `w.length ≤ e.size` for every `w ∈ e.lang`. -/
theorem regexp_finite_len_le_size {α : Type*} (e : RegExp α) :
    ∀ {M : ℕ}, (∀ u ∈ e.lang, u.length ≤ M) → ∀ w ∈ e.lang, w.length ≤ e.size := by
  induction e with
  | empty =>
      intro M _ w hw; cases hw
  | eps =>
      intro M _ w hw
      rw [RegExp.lang, Set.mem_singleton_iff] at hw
      subst hw; simp [RegExp.size]
  | char a =>
      intro M _ w hw
      rw [RegExp.lang, Set.mem_singleton_iff] at hw
      subst hw; simp [RegExp.size]
  | union e₁ e₂ ih₁ ih₂ =>
      intro M hM w hw
      rcases hw with hw | hw
      · have h1 := ih₁ (fun u hu => hM u (Or.inl hu)) w hw
        simp only [RegExp.size]; omega
      · have h2 := ih₂ (fun u hu => hM u (Or.inr hu)) w hw
        simp only [RegExp.size]; omega
  | concat e₁ e₂ ih₁ ih₂ =>
      intro M hM w hw
      obtain ⟨u, v, hu, hv, rfl⟩ := hw
      have hM1 : ∀ u' ∈ e₁.lang, u'.length ≤ M := fun u' hu' => by
        have h := hM (u' ++ v) ⟨u', v, hu', hv, rfl⟩
        simp only [List.length_append] at h; omega
      have hM2 : ∀ v' ∈ e₂.lang, v'.length ≤ M := fun v' hv' => by
        have h := hM (u ++ v') ⟨u, v', hu, hv', rfl⟩
        simp only [List.length_append] at h; omega
      have h1 := ih₁ hM1 u hu
      have h2 := ih₂ hM2 v hv
      simp only [List.length_append, RegExp.size]
      omega
  | star e ih =>
      intro M hM w hw
      obtain ⟨n, hn⟩ := hw
      by_cases hw0 : w = []
      · subst hw0; simp [RegExp.size]
      · exfalso
        have hex : ∃ u ∈ e.lang, u ≠ [] := by
          induction n generalizing w with
          | zero =>
              rw [langPow, Set.mem_singleton_iff] at hn
              exact absurd hn hw0
          | succ n ihn =>
              obtain ⟨u, v, hu, hv, rfl⟩ := hn
              by_cases hu0 : u = []
              · subst hu0; exact ihn v hv (by simpa using hw0)
              · exact ⟨u, hu, hu0⟩
        obtain ⟨u, hu, hu_ne⟩ := hex
        have hulen : 1 ≤ u.length := List.length_pos_iff.mpr hu_ne
        have hmem : (List.replicate (M + 1) u).flatten ∈ (RegExp.star e).lang :=
          ⟨M + 1, langPow_repeat_mem hu (M + 1)⟩
        have hle := hM _ hmem
        rw [length_flatten_replicate] at hle
        have : M + 1 ≤ (M + 1) * u.length := Nat.le_mul_of_pos_right _ (by omega)
        omega

/-- **Unconditional Exponential Succinctness Separation (`SqRegex` vs. `RegExp`):**
`iterSquare k (.char a)` has AST size `k + 1` and recognizes `{List.replicate (2 ^ k) a}`,
whereas every equivalent squaring-free `RegExp` has AST size at least `2 ^ k`. -/
theorem ms72_iterSquare_succinctness_gap {α : Type*} (k : ℕ) (a : α) :
    (iterSquare k (.char a)).size = k + 1 ∧
      (iterSquare k (.char a)).lang = {List.replicate (2 ^ k) a} ∧
      ∀ r : RegExp α, r.lang = (iterSquare k (.char a)).lang → 2 ^ k ≤ r.size := by
  obtain ⟨hsz, hlang⟩ := ms72_iterated_square_size_and_lang k (.char a)
  have hlang' : (iterSquare k (.char a)).lang = {List.replicate (2 ^ k) a} := by
    rw [hlang, SqRegex.lang, langPow_singleton_char]
  refine ⟨by simp [SqRegex.size, Nat.add_comm] at hsz; exact hsz, hlang', fun r hr => ?_⟩
  rw [hlang'] at hr
  have hbound : ∀ u ∈ r.lang, u.length ≤ 2 ^ k := by
    intro u hu
    rw [hr, Set.mem_singleton_iff] at hu
    subst hu
    simp
  have hmem : List.replicate (2 ^ k) a ∈ r.lang := by rw [hr]; rfl
  have hle := regexp_finite_len_le_size r hbound _ hmem
  simpa using hle

/-! ## Section 4: Thompson ε-NFA Construction -/

/-- A finite automaton with ε-transitions over state space `Fin numStates`. -/
structure EpsNFA (α : Type*) where
  -- Number of states.
  numStates : ℕ
  -- Distinguished start state.
  start : Fin numStates
  -- Distinguished accept state.
  accept : Fin numStates
  -- Boolean adjacency matrix for ε-transitions.
  epsStep : Fin numStates → Fin numStates → Bool
  -- Boolean transition relation for alphabet symbols.
  charStep : Fin numStates → α → Fin numStates → Bool

/-- Reflexive-transitive closure of ε-transitions in `A`. -/
def EpsNFA.epsReach {α : Type*} (A : EpsNFA α) : Fin A.numStates → Fin A.numStates → Prop :=
  Relation.ReflTransGen (fun u v => A.epsStep u v = true)

/-- Acceptance of word `w` from state `u` to state `v` in `A`. -/
def EpsNFA.acceptsFrom {α : Type*} (A : EpsNFA α) :
    Fin A.numStates → List α → Fin A.numStates → Prop
  | u, [], v => A.epsReach u v
  | u, a :: w, v => ∃ u₁ u₂, A.epsReach u u₁ ∧ A.charStep u₁ a u₂ = true ∧ A.acceptsFrom u₂ w v

/-- Acceptance of word `w` by `A` (from `A.start` to `A.accept`). -/
def EpsNFA.accepts {α : Type*} (A : EpsNFA α) (w : List α) : Prop :=
  A.acceptsFrom A.start w A.accept

/-- Structural Thompson invariant: distinct start/accept, no incoming edges to `start`, and no
outgoing edges from `accept`. -/
structure EpsNFA.WellShaped {α : Type*} (A : EpsNFA α) : Prop where
  -- Start and accept states are distinct.
  start_ne_accept : A.start ≠ A.accept
  -- No ε-transition enters `start`.
  no_eps_to_start : ∀ u, A.epsStep u A.start = false
  -- No character transition enters `start`.
  no_char_to_start : ∀ u a, A.charStep u a A.start = false
  -- No ε-transition leaves `accept`.
  no_eps_from_accept : ∀ v, A.epsStep A.accept v = false
  -- No character transition leaves `accept`.
  no_char_from_accept : ∀ a v, A.charStep A.accept a v = false

/-- Prefixing an ε-path preserves `acceptsFrom`. -/
theorem EpsNFA.acceptsFrom_eps_left {α : Type*} {A : EpsNFA α}
    {u u' v : Fin A.numStates} {w : List α}
    (hε : A.epsReach u u') (h : A.acceptsFrom u' w v) :
    A.acceptsFrom u w v := by
  cases w with
  | nil => exact Relation.ReflTransGen.trans hε h
  | cons a tl =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      exact ⟨u₁, u₂, Relation.ReflTransGen.trans hε h1, h2, h3⟩

/-- Suffixing an ε-path preserves `acceptsFrom`. -/
theorem EpsNFA.acceptsFrom_eps_right {α : Type*} {A : EpsNFA α}
    {u v v' : Fin A.numStates} {w : List α}
    (h : A.acceptsFrom u w v) (hε : A.epsReach v v') :
    A.acceptsFrom u w v' := by
  induction w generalizing u with
  | nil => exact Relation.ReflTransGen.trans h hε
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      exact ⟨u₁, u₂, h1, h2, ih h3⟩

/-- Concatenating two `acceptsFrom` paths concatenates their words. -/
theorem EpsNFA.acceptsFrom_append {α : Type*} {A : EpsNFA α}
    {u m v : Fin A.numStates} {w₁ w₂ : List α}
    (h₁ : A.acceptsFrom u w₁ m) (h₂ : A.acceptsFrom m w₂ v) :
    A.acceptsFrom u (w₁ ++ w₂) v := by
  induction w₁ generalizing u with
  | nil => exact A.acceptsFrom_eps_left h₁ h₂
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h₁
      exact ⟨u₁, u₂, h1, h2, ih h3⟩

/-- Thompson automaton for the empty language `∅`. -/
def nfaEmpty (α : Type*) : EpsNFA α where
  numStates := 2
  start := ⟨0, by omega⟩
  accept := ⟨1, by omega⟩
  epsStep _ _ := false
  charStep _ _ _ := false

/-- Thompson automaton for `{[]}`. -/
def nfaEps (α : Type*) : EpsNFA α where
  numStates := 2
  start := ⟨0, by omega⟩
  accept := ⟨1, by omega⟩
  epsStep u v := decide (u.val = 0 ∧ v.val = 1)
  charStep _ _ _ := false

/-- Thompson automaton for `{[a]}`. -/
def nfaChar {α : Type*} [DecidableEq α] (a : α) : EpsNFA α where
  numStates := 2
  start := ⟨0, by omega⟩
  accept := ⟨1, by omega⟩
  epsStep _ _ := false
  charStep u c v := decide (u.val = 0 ∧ c = a ∧ v.val = 1)

/-- Thompson union automaton `nfaUnion A₁ A₂` with `A₁.numStates + A₂.numStates + 2` states. -/
def nfaUnion {α : Type*} (A₁ A₂ : EpsNFA α) : EpsNFA α where
  numStates := A₁.numStates + A₂.numStates + 2
  start := ⟨0, by omega⟩
  accept := ⟨A₁.numStates + A₂.numStates + 1, by omega⟩
  epsStep u v :=
    if hu : u.val = 0 then
      decide (v.val = 1 + A₁.start.val ∨ v.val = 1 + A₁.numStates + A₂.start.val)
    else if hu1 : u.val ≤ A₁.numStates then
      if hv1 : 1 ≤ v.val ∧ v.val ≤ A₁.numStates then
        A₁.epsStep ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩
      else
        decide (u.val = 1 + A₁.accept.val ∧ v.val = A₁.numStates + A₂.numStates + 1)
    else if hu2 : u.val ≤ A₁.numStates + A₂.numStates then
      if hv2 : A₁.numStates + 1 ≤ v.val ∧ v.val ≤ A₁.numStates + A₂.numStates then
        A₂.epsStep ⟨u.val - 1 - A₁.numStates, by omega⟩ ⟨v.val - 1 - A₁.numStates, by omega⟩
      else
        decide (u.val = 1 + A₁.numStates + A₂.accept.val ∧
          v.val = A₁.numStates + A₂.numStates + 1)
    else false
  charStep u c v :=
    if hu1 : 1 ≤ u.val ∧ u.val ≤ A₁.numStates then
      if hv1 : 1 ≤ v.val ∧ v.val ≤ A₁.numStates then
        A₁.charStep ⟨u.val - 1, by omega⟩ c ⟨v.val - 1, by omega⟩
      else false
    else if hu2 : A₁.numStates + 1 ≤ u.val ∧ u.val ≤ A₁.numStates + A₂.numStates then
      if hv2 : A₁.numStates + 1 ≤ v.val ∧ v.val ≤ A₁.numStates + A₂.numStates then
        A₂.charStep ⟨u.val - 1 - A₁.numStates, by omega⟩ c ⟨v.val - 1 - A₁.numStates, by omega⟩
      else false
    else false

/-- Thompson concatenation automaton `nfaConcat A₁ A₂` with `A₁.numStates + A₂.numStates` states. -/
def nfaConcat {α : Type*} (A₁ A₂ : EpsNFA α) : EpsNFA α where
  numStates := A₁.numStates + A₂.numStates
  start := ⟨A₁.start.val, by omega⟩
  accept := ⟨A₁.numStates + A₂.accept.val, by omega⟩
  epsStep u v :=
    if hu : u.val < A₁.numStates then
      if hv : v.val < A₁.numStates then
        A₁.epsStep ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else
        decide (u.val = A₁.accept.val ∧ v.val = A₁.numStates + A₂.start.val)
    else
      if hv : v.val < A₁.numStates then false
      else A₂.epsStep ⟨u.val - A₁.numStates, by omega⟩ ⟨v.val - A₁.numStates, by omega⟩
  charStep u c v :=
    if hu : u.val < A₁.numStates then
      if hv : v.val < A₁.numStates then
        A₁.charStep ⟨u.val, hu⟩ c ⟨v.val, hv⟩
      else false
    else
      if hv : v.val < A₁.numStates then false
      else A₂.charStep ⟨u.val - A₁.numStates, by omega⟩ c ⟨v.val - A₁.numStates, by omega⟩

/-- Thompson Kleene-star automaton `nfaStar A` with `A.numStates + 2` states. -/
def nfaStar {α : Type*} (A : EpsNFA α) : EpsNFA α where
  numStates := A.numStates + 2
  start := ⟨0, by omega⟩
  accept := ⟨A.numStates + 1, by omega⟩
  epsStep u v :=
    if hu : u.val = 0 then
      decide (v.val = 1 + A.start.val ∨ v.val = A.numStates + 1)
    else if hu1 : u.val ≤ A.numStates then
      if hv1 : 1 ≤ v.val ∧ v.val ≤ A.numStates then
        A.epsStep ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩ ||
          decide (u.val = 1 + A.accept.val ∧ v.val = 1 + A.start.val)
      else
        decide (u.val = 1 + A.accept.val ∧ v.val = A.numStates + 1)
    else false
  charStep u c v :=
    if hu1 : 1 ≤ u.val ∧ u.val ≤ A.numStates then
      if hv1 : 1 ≤ v.val ∧ v.val ≤ A.numStates then
        A.charStep ⟨u.val - 1, by omega⟩ c ⟨v.val - 1, by omega⟩
      else false
    else false

/-- Thompson construction compiling an ordinary regular expression `e` into an `EpsNFA`. -/
def toNFA {α : Type*} [DecidableEq α] : RegExp α → EpsNFA α
  | .empty => nfaEmpty α
  | .eps => nfaEps α
  | .char a => nfaChar a
  | .union e₁ e₂ => nfaUnion (toNFA e₁) (toNFA e₂)
  | .concat e₁ e₂ => nfaConcat (toNFA e₁) (toNFA e₂)
  | .star e => nfaStar (toNFA e)

/-- Thompson state count bound: `(toNFA e).numStates ≤ 2 * e.size`. -/
theorem toNFA_numStates_le {α : Type*} [DecidableEq α] (e : RegExp α) :
    (toNFA e).numStates ≤ 2 * e.size := by
  induction e with
  | empty | eps | char _ => simp [toNFA, nfaEmpty, nfaEps, nfaChar, RegExp.size]
  | union e₁ e₂ ih₁ ih₂ =>
      simp only [toNFA, nfaUnion, RegExp.size]; omega
  | concat e₁ e₂ ih₁ ih₂ =>
      simp only [toNFA, nfaConcat, RegExp.size]; omega
  | star e ih =>
      simp only [toNFA, nfaStar, RegExp.size]; omega

private def uIn1 {α : Type*} (A₁ A₂ : EpsNFA α) (u : Fin A₁.numStates) :
    Fin (nfaUnion A₁ A₂).numStates :=
  ⟨1 + u.val, by change 1 + u.val < A₁.numStates + A₂.numStates + 2; omega⟩

private def uIn2 {α : Type*} (A₁ A₂ : EpsNFA α) (u : Fin A₂.numStates) :
    Fin (nfaUnion A₁ A₂).numStates :=
  ⟨1 + A₁.numStates + u.val, by change 1 + A₁.numStates + u.val < A₁.numStates + A₂.numStates + 2; omega⟩

private theorem nfaUnion_lift1_eps {α : Type*} {A₁ A₂ : EpsNFA α} {u v : Fin A₁.numStates}
    (h : A₁.epsReach u v) :
    (nfaUnion A₁ A₂).epsReach (uIn1 A₁ A₂ u) (uIn1 A₁ A₂ v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp only [nfaUnion, uIn1, show ¬ (1 + b.val = 0) by omega,
        show 1 + b.val ≤ A₁.numStates by omega,
        show 1 ≤ 1 + c.val ∧ 1 + c.val ≤ A₁.numStates by omega, ↓reduceDIte]
      simpa using hstep

private theorem nfaUnion_lift1_acc {α : Type*} {A₁ A₂ : EpsNFA α}
    {u v : Fin A₁.numStates} {w : List α} (h : A₁.acceptsFrom u w v) :
    (nfaUnion A₁ A₂).acceptsFrom (uIn1 A₁ A₂ u) w (uIn1 A₁ A₂ v) := by
  induction w generalizing u with
  | nil => exact nfaUnion_lift1_eps h
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      refine ⟨uIn1 A₁ A₂ u₁, uIn1 A₁ A₂ u₂, nfaUnion_lift1_eps h1, ?_, ih h3⟩
      simp only [nfaUnion, uIn1, show 1 ≤ 1 + u₁.val ∧ 1 + u₁.val ≤ A₁.numStates by omega,
        show 1 ≤ 1 + u₂.val ∧ 1 + u₂.val ≤ A₁.numStates by omega]
      simpa using h2

private theorem nfaUnion_lift2_eps {α : Type*} {A₁ A₂ : EpsNFA α} {u v : Fin A₂.numStates}
    (h : A₂.epsReach u v) :
    (nfaUnion A₁ A₂).epsReach (uIn2 A₁ A₂ u) (uIn2 A₁ A₂ v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp only [nfaUnion, uIn2, show ¬ (1 + A₁.numStates + b.val = 0) by omega,
        show ¬ (1 + A₁.numStates + b.val ≤ A₁.numStates) by omega,
        show 1 + A₁.numStates + b.val ≤ A₁.numStates + A₂.numStates by omega,
        show A₁.numStates + 1 ≤ 1 + A₁.numStates + c.val ∧
          1 + A₁.numStates + c.val ≤ A₁.numStates + A₂.numStates by omega, ↓reduceDIte]
      have hb : 1 + A₁.numStates + b.val - 1 - A₁.numStates = b.val := by omega
      have hc : 1 + A₁.numStates + c.val - 1 - A₁.numStates = c.val := by omega
      simpa [hb, hc] using hstep

private theorem nfaUnion_lift2_acc {α : Type*} {A₁ A₂ : EpsNFA α}
    {u v : Fin A₂.numStates} {w : List α} (h : A₂.acceptsFrom u w v) :
    (nfaUnion A₁ A₂).acceptsFrom (uIn2 A₁ A₂ u) w (uIn2 A₁ A₂ v) := by
  induction w generalizing u with
  | nil => exact nfaUnion_lift2_eps h
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      refine ⟨uIn2 A₁ A₂ u₁, uIn2 A₁ A₂ u₂, nfaUnion_lift2_eps h1, ?_, ih h3⟩
      simp only [nfaUnion, uIn2,
        show ¬ (1 ≤ 1 + A₁.numStates + u₁.val ∧ 1 + A₁.numStates + u₁.val ≤ A₁.numStates) by omega,
        show A₁.numStates + 1 ≤ 1 + A₁.numStates + u₁.val ∧
          1 + A₁.numStates + u₁.val ≤ A₁.numStates + A₂.numStates by omega,
        show A₁.numStates + 1 ≤ 1 + A₁.numStates + u₂.val ∧
          1 + A₁.numStates + u₂.val ≤ A₁.numStates + A₂.numStates by omega, ↓reduceDIte]
      have h1' : 1 + A₁.numStates + u₁.val - 1 - A₁.numStates = u₁.val := by omega
      have h2' : 1 + A₁.numStates + u₂.val - 1 - A₁.numStates = u₂.val := by omega
      simpa [h1', h2'] using h2

private theorem nfaUnion_proj1_eps {α : Type*} {A₁ A₂ : EpsNFA α}
    {u v : Fin (nfaUnion A₁ A₂).numStates}
    (hu : 1 ≤ u.val ∧ u.val ≤ A₁.numStates)
    (h : (nfaUnion A₁ A₂).epsReach u v) :
    (∃ hv : 1 ≤ v.val ∧ v.val ≤ A₁.numStates,
      A₁.epsReach ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩) ∨
    (v = (nfaUnion A₁ A₂).accept ∧ A₁.epsReach ⟨u.val - 1, by omega⟩ A₁.accept) := by
  induction h with
  | refl => exact Or.inl ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hstep ih =>
      rcases ih with ⟨hb, hreach⟩ | ⟨rfl, _⟩
      · simp only [nfaUnion, show ¬ (b.val = 0) by omega, show b.val ≤ A₁.numStates by omega,
          ↓reduceDIte] at hstep
        by_cases hc : 1 ≤ c.val ∧ c.val ≤ A₁.numStates
        · simp only [hc] at hstep
          exact Or.inl ⟨hc, Relation.ReflTransGen.tail hreach hstep⟩
        · simp only [hc, ↓reduceDIte, decide_eq_true_eq] at hstep
          obtain ⟨hbacc, hcacc⟩ := hstep
          refine Or.inr ⟨Fin.ext hcacc, ?_⟩
          have : (⟨b.val - 1, by omega⟩ : Fin A₁.numStates) = A₁.accept := Fin.ext (by dsimp; omega)
          rwa [← this]
      · simp only [nfaUnion, show ¬ (A₁.numStates + A₂.numStates + 1 = 0) by omega,
          show ¬ (A₁.numStates + A₂.numStates + 1 ≤ A₁.numStates) by omega,
          show ¬ (A₁.numStates + A₂.numStates + 1 ≤ A₁.numStates + A₂.numStates) by omega,
          ↓reduceDIte] at hstep
        cases hstep

private theorem nfaUnion_proj1_acc {α : Type*} {A₁ A₂ : EpsNFA α}
    {u : Fin (nfaUnion A₁ A₂).numStates} {w : List α}
    (hu : 1 ≤ u.val ∧ u.val ≤ A₁.numStates)
    (h : (nfaUnion A₁ A₂).acceptsFrom u w (nfaUnion A₁ A₂).accept) :
    A₁.acceptsFrom ⟨u.val - 1, by omega⟩ w A₁.accept := by
  induction w generalizing u with
  | nil =>
      rcases nfaUnion_proj1_eps hu h with ⟨hv, _⟩ | ⟨_, hacc⟩
      · exfalso; simp [nfaUnion] at hv; omega
      · exact hacc
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      rcases nfaUnion_proj1_eps hu h1 with ⟨hu1, hreach⟩ | ⟨rfl, _⟩
      · simp only [nfaUnion, hu1] at h2
        by_cases hu2 : 1 ≤ u₂.val ∧ u₂.val ≤ A₁.numStates
        · simp only [hu2] at h2
          exact ⟨⟨u₁.val - 1, by omega⟩, ⟨u₂.val - 1, by omega⟩, hreach, h2, ih hu2 h3⟩
        · simp only [hu2, ↓reduceDIte] at h2; cases h2
      · simp only [nfaUnion,
          show ¬ (1 ≤ A₁.numStates + A₂.numStates + 1 ∧
            A₁.numStates + A₂.numStates + 1 ≤ A₁.numStates) by omega,
          show ¬ (A₁.numStates + 1 ≤ A₁.numStates + A₂.numStates + 1 ∧
            A₁.numStates + A₂.numStates + 1 ≤ A₁.numStates + A₂.numStates) by omega,
          ↓reduceDIte] at h2
        cases h2

private theorem nfaUnion_proj2_eps {α : Type*} {A₁ A₂ : EpsNFA α}
    {u v : Fin (nfaUnion A₁ A₂).numStates}
    (hu : A₁.numStates + 1 ≤ u.val ∧ u.val ≤ A₁.numStates + A₂.numStates)
    (h : (nfaUnion A₁ A₂).epsReach u v) :
    (∃ hv : A₁.numStates + 1 ≤ v.val ∧ v.val ≤ A₁.numStates + A₂.numStates,
      A₂.epsReach ⟨u.val - 1 - A₁.numStates, by omega⟩ ⟨v.val - 1 - A₁.numStates, by omega⟩) ∨
    (v = (nfaUnion A₁ A₂).accept ∧ A₂.epsReach ⟨u.val - 1 - A₁.numStates, by omega⟩ A₂.accept) := by
  induction h with
  | refl => exact Or.inl ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hstep ih =>
      rcases ih with ⟨hb, hreach⟩ | ⟨rfl, _⟩
      · simp only [nfaUnion, show ¬ (b.val = 0) by omega, show ¬ (b.val ≤ A₁.numStates) by omega,
          show b.val ≤ A₁.numStates + A₂.numStates by omega, ↓reduceDIte] at hstep
        by_cases hc : A₁.numStates + 1 ≤ c.val ∧ c.val ≤ A₁.numStates + A₂.numStates
        · simp only [hc] at hstep
          exact Or.inl ⟨hc, Relation.ReflTransGen.tail hreach hstep⟩
        · simp only [hc, ↓reduceDIte, decide_eq_true_eq] at hstep
          obtain ⟨hbacc, hcacc⟩ := hstep
          refine Or.inr ⟨Fin.ext hcacc, ?_⟩
          have : (⟨b.val - 1 - A₁.numStates, by omega⟩ : Fin A₂.numStates) = A₂.accept :=
            Fin.ext (by dsimp; omega)
          rwa [← this]
      · simp only [nfaUnion, show ¬ (A₁.numStates + A₂.numStates + 1 = 0) by omega,
          show ¬ (A₁.numStates + A₂.numStates + 1 ≤ A₁.numStates) by omega,
          show ¬ (A₁.numStates + A₂.numStates + 1 ≤ A₁.numStates + A₂.numStates) by omega,
          ↓reduceDIte] at hstep
        cases hstep

private theorem nfaUnion_proj2_acc {α : Type*} {A₁ A₂ : EpsNFA α}
    {u : Fin (nfaUnion A₁ A₂).numStates} {w : List α}
    (hu : A₁.numStates + 1 ≤ u.val ∧ u.val ≤ A₁.numStates + A₂.numStates)
    (h : (nfaUnion A₁ A₂).acceptsFrom u w (nfaUnion A₁ A₂).accept) :
    A₂.acceptsFrom ⟨u.val - 1 - A₁.numStates, by omega⟩ w A₂.accept := by
  induction w generalizing u with
  | nil =>
      rcases nfaUnion_proj2_eps hu h with ⟨hv, _⟩ | ⟨_, hacc⟩
      · exfalso; simp [nfaUnion] at hv
      · exact hacc
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      rcases nfaUnion_proj2_eps hu h1 with ⟨hu1, hreach⟩ | ⟨rfl, _⟩
      · simp only [nfaUnion,
          show ¬ (1 ≤ u₁.val ∧ u₁.val ≤ A₁.numStates) by omega, hu1, ↓reduceDIte] at h2
        by_cases hu2 : A₁.numStates + 1 ≤ u₂.val ∧ u₂.val ≤ A₁.numStates + A₂.numStates
        · simp only [hu2] at h2
          exact ⟨⟨u₁.val - 1 - A₁.numStates, by omega⟩,
            ⟨u₂.val - 1 - A₁.numStates, by omega⟩, hreach, h2, ih hu2 h3⟩
        · simp only [hu2, ↓reduceDIte] at h2; cases h2
      · simp only [nfaUnion,
          show ¬ (1 ≤ A₁.numStates + A₂.numStates + 1 ∧
            A₁.numStates + A₂.numStates + 1 ≤ A₁.numStates) by omega,
          show ¬ (A₁.numStates + 1 ≤ A₁.numStates + A₂.numStates + 1 ∧
            A₁.numStates + A₂.numStates + 1 ≤ A₁.numStates + A₂.numStates) by omega,
          ↓reduceDIte] at h2
        cases h2

/-- Exact language characterization for `nfaUnion`. -/
theorem nfaUnion_accepts_iff {α : Type*} (A₁ A₂ : EpsNFA α) (w : List α) :
    (nfaUnion A₁ A₂).accepts w ↔ A₁.accepts w ∨ A₂.accepts w := by
  constructor
  · intro h
    have hstep0 : ∀ {v : Fin (nfaUnion A₁ A₂).numStates},
        (nfaUnion A₁ A₂).epsReach (nfaUnion A₁ A₂).start v →
        v = (nfaUnion A₁ A₂).start ∨
        (nfaUnion A₁ A₂).epsReach (uIn1 A₁ A₂ A₁.start) v ∨
        (nfaUnion A₁ A₂).epsReach (uIn2 A₁ A₂ A₂.start) v := by
      intro v hv
      rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨m, h0m, hmv⟩
      · exact Or.inl rfl
      · simp only [nfaUnion, ↓reduceDIte, decide_eq_true_eq] at h0m
        rcases h0m with hm1 | hm2
        · have hm1' : uIn1 A₁ A₂ A₁.start = m := Fin.ext (by simp [uIn1, hm1])
          exact Or.inr (Or.inl (hm1' ▸ hmv))
        · have hm2' : uIn2 A₁ A₂ A₂.start = m := Fin.ext (by simp [uIn2, hm2])
          exact Or.inr (Or.inr (hm2' ▸ hmv))
    cases w with
    | nil =>
        rcases hstep0 h with heq | h1 | h2
        · exfalso; have := congrArg Fin.val heq; simp [nfaUnion] at this
        · left
          have hacc := nfaUnion_proj1_acc (u := uIn1 A₁ A₂ A₁.start) (w := [])
            (by simp [uIn1]; omega) h1
          simpa [EpsNFA.accepts, uIn1] using hacc
        · right
          have hacc := nfaUnion_proj2_acc (u := uIn2 A₁ A₂ A₂.start) (w := [])
            (by simp [uIn2]; omega) h2
          have hst : 1 + A₁.numStates + A₂.start.val - 1 - A₁.numStates = A₂.start.val := by omega
          simpa [EpsNFA.accepts, uIn2, hst] using hacc
    | cons a tl =>
        obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
        rcases hstep0 h1 with rfl | h1' | h2'
        · exfalso; simp [nfaUnion] at h2
        · left
          have hacc := nfaUnion_proj1_acc (u := uIn1 A₁ A₂ A₁.start) (w := a :: tl)
            (by simp [uIn1]; omega) ⟨u₁, u₂, h1', h2, h3⟩
          simpa [EpsNFA.accepts, uIn1] using hacc
        · right
          have hacc := nfaUnion_proj2_acc (u := uIn2 A₁ A₂ A₂.start) (w := a :: tl)
            (by simp [uIn2]; omega) ⟨u₁, u₂, h2', h2, h3⟩
          have hst : 1 + A₁.numStates + A₂.start.val - 1 - A₁.numStates = A₂.start.val := by omega
          simpa [EpsNFA.accepts, uIn2, hst] using hacc
  · rintro (h₁ | h₂)
    · have hs : (nfaUnion A₁ A₂).epsReach (nfaUnion A₁ A₂).start (uIn1 A₁ A₂ A₁.start) :=
        Relation.ReflTransGen.single (by simp [nfaUnion, uIn1])
      have ha : (nfaUnion A₁ A₂).epsReach (uIn1 A₁ A₂ A₁.accept) (nfaUnion A₁ A₂).accept :=
        Relation.ReflTransGen.single (by
          simp [nfaUnion, uIn1, show 1 + A₁.accept.val ≤ A₁.numStates by omega]
          omega)
      exact (nfaUnion A₁ A₂).acceptsFrom_eps_left hs
        ((nfaUnion A₁ A₂).acceptsFrom_eps_right (nfaUnion_lift1_acc h₁) ha)
    · have hs : (nfaUnion A₁ A₂).epsReach (nfaUnion A₁ A₂).start (uIn2 A₁ A₂ A₂.start) :=
        Relation.ReflTransGen.single (by simp [nfaUnion, uIn2])
      have ha : (nfaUnion A₁ A₂).epsReach (uIn2 A₁ A₂ A₂.accept) (nfaUnion A₁ A₂).accept :=
        Relation.ReflTransGen.single (by
          simp [nfaUnion, uIn2, show ¬ (1 + A₁.numStates + A₂.accept.val ≤ A₁.numStates) by omega,
            show 1 + A₁.numStates + A₂.accept.val ≤ A₁.numStates + A₂.numStates by omega])
      exact (nfaUnion A₁ A₂).acceptsFrom_eps_left hs
        ((nfaUnion A₁ A₂).acceptsFrom_eps_right (nfaUnion_lift2_acc h₂) ha)

private def cIn1 {α : Type*} (A₁ A₂ : EpsNFA α) (u : Fin A₁.numStates) :
    Fin (nfaConcat A₁ A₂).numStates :=
  ⟨u.val, by change u.val < A₁.numStates + A₂.numStates; omega⟩

private def cIn2 {α : Type*} (A₁ A₂ : EpsNFA α) (u : Fin A₂.numStates) :
    Fin (nfaConcat A₁ A₂).numStates :=
  ⟨A₁.numStates + u.val, by change A₁.numStates + u.val < A₁.numStates + A₂.numStates; omega⟩

private theorem nfaConcat_lift1_eps {α : Type*} {A₁ A₂ : EpsNFA α} {u v : Fin A₁.numStates}
    (h : A₁.epsReach u v) :
    (nfaConcat A₁ A₂).epsReach (cIn1 A₁ A₂ u) (cIn1 A₁ A₂ v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp [nfaConcat, cIn1, b.isLt, c.isLt, hstep]

private theorem nfaConcat_lift1_acc {α : Type*} {A₁ A₂ : EpsNFA α}
    {u v : Fin A₁.numStates} {w : List α} (h : A₁.acceptsFrom u w v) :
    (nfaConcat A₁ A₂).acceptsFrom (cIn1 A₁ A₂ u) w (cIn1 A₁ A₂ v) := by
  induction w generalizing u with
  | nil => exact nfaConcat_lift1_eps h
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      exact ⟨cIn1 A₁ A₂ u₁, cIn1 A₁ A₂ u₂, nfaConcat_lift1_eps h1,
        by simp [nfaConcat, cIn1, u₁.isLt, u₂.isLt, h2], ih h3⟩

private theorem nfaConcat_lift2_eps {α : Type*} {A₁ A₂ : EpsNFA α} {u v : Fin A₂.numStates}
    (h : A₂.epsReach u v) :
    (nfaConcat A₁ A₂).epsReach (cIn2 A₁ A₂ u) (cIn2 A₁ A₂ v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp only [nfaConcat, cIn2, show ¬ (A₁.numStates + b.val < A₁.numStates) by omega,
        show ¬ (A₁.numStates + c.val < A₁.numStates) by omega, ↓reduceDIte]
      have hb : A₁.numStates + b.val - A₁.numStates = b.val := by omega
      have hc : A₁.numStates + c.val - A₁.numStates = c.val := by omega
      simpa [hb, hc] using hstep

private theorem nfaConcat_lift2_acc {α : Type*} {A₁ A₂ : EpsNFA α}
    {u v : Fin A₂.numStates} {w : List α} (h : A₂.acceptsFrom u w v) :
    (nfaConcat A₁ A₂).acceptsFrom (cIn2 A₁ A₂ u) w (cIn2 A₁ A₂ v) := by
  induction w generalizing u with
  | nil => exact nfaConcat_lift2_eps h
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      refine ⟨cIn2 A₁ A₂ u₁, cIn2 A₁ A₂ u₂, nfaConcat_lift2_eps h1, ?_, ih h3⟩
      simp only [nfaConcat, cIn2, show ¬ (A₁.numStates + u₁.val < A₁.numStates) by omega,
        show ¬ (A₁.numStates + u₂.val < A₁.numStates) by omega, ↓reduceDIte]
      have h1' : A₁.numStates + u₁.val - A₁.numStates = u₁.val := by omega
      have h2' : A₁.numStates + u₂.val - A₁.numStates = u₂.val := by omega
      simpa [h1', h2'] using h2

private theorem nfaConcat_proj2_eps {α : Type*} {A₁ A₂ : EpsNFA α}
    {u v : Fin (nfaConcat A₁ A₂).numStates}
    (hu : ¬ u.val < A₁.numStates)
    (h : (nfaConcat A₁ A₂).epsReach u v) :
    ∃ hv : ¬ v.val < A₁.numStates,
      A₂.epsReach ⟨u.val - A₁.numStates, by have := u.isLt; simp only [nfaConcat] at this; omega⟩
        ⟨v.val - A₁.numStates, by have := v.isLt; simp only [nfaConcat] at this; omega⟩ := by
  induction h with
  | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hstep ih =>
      obtain ⟨hb, hreach⟩ := ih
      simp only [nfaConcat, hb, ↓reduceDIte] at hstep
      by_cases hc : c.val < A₁.numStates
      · simp only [hc, ↓reduceDIte] at hstep; cases hstep
      · simp only [hc, ↓reduceDIte] at hstep
        exact ⟨hc, Relation.ReflTransGen.tail hreach hstep⟩

private theorem nfaConcat_proj2_acc {α : Type*} {A₁ A₂ : EpsNFA α}
    {u : Fin (nfaConcat A₁ A₂).numStates} {w : List α}
    (hu : ¬ u.val < A₁.numStates)
    (h : (nfaConcat A₁ A₂).acceptsFrom u w (nfaConcat A₁ A₂).accept) :
    A₂.acceptsFrom ⟨u.val - A₁.numStates, by have := u.isLt; simp only [nfaConcat] at this; omega⟩
      w A₂.accept := by
  induction w generalizing u with
  | nil =>
      obtain ⟨_, hreach⟩ := nfaConcat_proj2_eps hu h
      have hacc : A₁.numStates + A₂.accept.val - A₁.numStates = A₂.accept.val := by omega
      simpa [EpsNFA.acceptsFrom, nfaConcat, hacc] using hreach
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      obtain ⟨hu1, hreach⟩ := nfaConcat_proj2_eps hu h1
      simp only [nfaConcat, hu1, ↓reduceDIte] at h2
      by_cases hu2 : u₂.val < A₁.numStates
      · simp only [hu2, ↓reduceDIte] at h2; cases h2
      · simp only [hu2, ↓reduceDIte] at h2
        exact ⟨⟨u₁.val - A₁.numStates, by have := u₁.isLt; simp only [nfaConcat] at this; omega⟩,
          ⟨u₂.val - A₁.numStates, by have := u₂.isLt; simp only [nfaConcat] at this; omega⟩,
          hreach, h2, ih hu2 h3⟩

private theorem nfaConcat_proj1_eps {α : Type*} {A₁ A₂ : EpsNFA α}
    {u v : Fin (nfaConcat A₁ A₂).numStates}
    (hu : u.val < A₁.numStates)
    (h : (nfaConcat A₁ A₂).epsReach u v) :
    (∃ hv : v.val < A₁.numStates, A₁.epsReach ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (∃ hv : ¬ v.val < A₁.numStates,
      A₁.epsReach ⟨u.val, hu⟩ A₁.accept ∧
        A₂.epsReach A₂.start
          ⟨v.val - A₁.numStates, by have := v.isLt; simp only [nfaConcat] at this; omega⟩) := by
  induction h with
  | refl => exact Or.inl ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hstep ih =>
      rcases ih with ⟨hb, hreach⟩ | ⟨hb, h1, h2⟩
      · simp only [nfaConcat, hb, ↓reduceDIte] at hstep
        by_cases hc : c.val < A₁.numStates
        · simp only [hc, ↓reduceDIte] at hstep
          exact Or.inl ⟨hc, Relation.ReflTransGen.tail hreach hstep⟩
        · simp only [hc, ↓reduceDIte, decide_eq_true_eq] at hstep
          obtain ⟨hbacc, hcst⟩ := hstep
          refine Or.inr ⟨hc, ?_, ?_⟩
          · have : (⟨b.val, hb⟩ : Fin A₁.numStates) = A₁.accept := Fin.ext hbacc
            rwa [← this]
          · have : (⟨c.val - A₁.numStates,
                by have := c.isLt; simp only [nfaConcat] at this; omega⟩ : Fin A₂.numStates) =
                A₂.start := Fin.ext (by dsimp; omega)
            rw [this]
            exact Relation.ReflTransGen.refl
      · simp only [nfaConcat, hb, ↓reduceDIte] at hstep
        by_cases hc : c.val < A₁.numStates
        · simp only [hc, ↓reduceDIte] at hstep; cases hstep
        · simp only [hc, ↓reduceDIte] at hstep
          exact Or.inr ⟨hc, h1, Relation.ReflTransGen.tail h2 hstep⟩

private theorem nfaConcat_proj1_acc {α : Type*} {A₁ A₂ : EpsNFA α}
    {u : Fin (nfaConcat A₁ A₂).numStates} {w : List α}
    (hu : u.val < A₁.numStates)
    (h : (nfaConcat A₁ A₂).acceptsFrom u w (nfaConcat A₁ A₂).accept) :
    ∃ w₁ w₂, A₁.acceptsFrom ⟨u.val, hu⟩ w₁ A₁.accept ∧ A₂.accepts w₂ ∧ w₁ ++ w₂ = w := by
  induction w generalizing u with
  | nil =>
      rcases nfaConcat_proj1_eps hu h with ⟨hv, _⟩ | ⟨_, h1, h2⟩
      · exfalso; simp [nfaConcat] at hv
      · refine ⟨[], [], h1, ?_, rfl⟩
        have hacc : A₁.numStates + A₂.accept.val - A₁.numStates = A₂.accept.val := by omega
        simpa [EpsNFA.accepts, EpsNFA.acceptsFrom, nfaConcat, hacc] using h2
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      rcases nfaConcat_proj1_eps hu h1 with ⟨hu1, hr1⟩ | ⟨hu1, hr1, hr2⟩
      · simp only [nfaConcat, hu1, ↓reduceDIte] at h2
        by_cases hu2 : u₂.val < A₁.numStates
        · simp only [hu2, ↓reduceDIte] at h2
          obtain ⟨w₁, w₂, hw₁, hw₂, hcat⟩ := ih hu2 h3
          exact ⟨a :: w₁, w₂, ⟨⟨u₁.val, hu1⟩, ⟨u₂.val, hu2⟩, hr1, h2, hw₁⟩, hw₂,
            by simp [hcat]⟩
        · simp only [hu2, ↓reduceDIte] at h2; cases h2
      · simp only [nfaConcat, hu1, ↓reduceDIte] at h2
        by_cases hu2 : u₂.val < A₁.numStates
        · simp only [hu2, ↓reduceDIte] at h2; cases h2
        · simp only [hu2, ↓reduceDIte] at h2
          have htail := nfaConcat_proj2_acc hu2 h3
          exact ⟨[], a :: tl, hr1,
            ⟨⟨u₁.val - A₁.numStates, by have := u₁.isLt; simp only [nfaConcat] at this; omega⟩,
              ⟨u₂.val - A₁.numStates, by have := u₂.isLt; simp only [nfaConcat] at this; omega⟩,
              hr2, h2, htail⟩, rfl⟩

/-- Exact language characterization for `nfaConcat`. -/
theorem nfaConcat_accepts_iff {α : Type*} (A₁ A₂ : EpsNFA α) (w : List α) :
    (nfaConcat A₁ A₂).accepts w ↔ ∃ w₁ w₂, A₁.accepts w₁ ∧ A₂.accepts w₂ ∧ w₁ ++ w₂ = w := by
  constructor
  · intro h
    exact nfaConcat_proj1_acc (u := (nfaConcat A₁ A₂).start) A₁.start.isLt h
  · rintro ⟨w₁, w₂, h₁, h₂, rfl⟩
    have hbridge : (nfaConcat A₁ A₂).epsReach (cIn1 A₁ A₂ A₁.accept) (cIn2 A₁ A₂ A₂.start) :=
      Relation.ReflTransGen.single (by
        simp [nfaConcat, cIn1, cIn2, A₁.accept.isLt,
          show ¬ (A₁.numStates + A₂.start.val < A₁.numStates) by omega])
    have p1 := (nfaConcat A₁ A₂).acceptsFrom_eps_right (nfaConcat_lift1_acc (A₂ := A₂) h₁) hbridge
    exact (nfaConcat A₁ A₂).acceptsFrom_append p1 (nfaConcat_lift2_acc (A₁ := A₁) h₂)

private def sIn {α : Type*} (A : EpsNFA α) (u : Fin A.numStates) : Fin (nfaStar A).numStates :=
  ⟨1 + u.val, by change 1 + u.val < A.numStates + 2; omega⟩

private theorem nfaStar_lift_eps {α : Type*} {A : EpsNFA α} {u v : Fin A.numStates}
    (h : A.epsReach u v) :
    (nfaStar A).epsReach (sIn A u) (sIn A v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp [nfaStar, sIn, show 1 + b.val ≤ A.numStates by omega,
        show 1 ≤ 1 + c.val ∧ 1 + c.val ≤ A.numStates by omega, hstep]

private theorem nfaStar_lift_acc {α : Type*} {A : EpsNFA α} {u v : Fin A.numStates} {w : List α}
    (h : A.acceptsFrom u w v) :
    (nfaStar A).acceptsFrom (sIn A u) w (sIn A v) := by
  induction w generalizing u with
  | nil => exact nfaStar_lift_eps h
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      refine ⟨sIn A u₁, sIn A u₂, nfaStar_lift_eps h1, ?_, ih h3⟩
      simp only [nfaStar, sIn, show 1 ≤ 1 + u₁.val ∧ 1 + u₁.val ≤ A.numStates by omega,
        show 1 ≤ 1 + u₂.val ∧ 1 + u₂.val ≤ A.numStates by omega]
      simpa using h2

private theorem nfaStar_proj_eps {α : Type*} {A : EpsNFA α}
    {u v : Fin (nfaStar A).numStates}
    (hu : 1 ≤ u.val ∧ u.val ≤ A.numStates)
    (h : (nfaStar A).epsReach u v) :
    (∃ hv : 1 ≤ v.val ∧ v.val ≤ A.numStates,
      A.epsReach ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩ ∨
      (A.epsReach ⟨u.val - 1, by omega⟩ A.accept ∧
        A.epsReach A.start ⟨v.val - 1, by omega⟩)) ∨
    (v = (nfaStar A).accept ∧ A.epsReach ⟨u.val - 1, by omega⟩ A.accept) := by
  induction h with
  | refl => exact Or.inl ⟨hu, Or.inl Relation.ReflTransGen.refl⟩
  | @tail b c _ hstep ih =>
      rcases ih with ⟨hb, hbody⟩ | ⟨rfl, _⟩
      · simp only [nfaStar, show ¬ (b.val = 0) by omega, show b.val ≤ A.numStates by omega,
          ↓reduceDIte] at hstep
        by_cases hc : 1 ≤ c.val ∧ c.val ≤ A.numStates
        · simp only [hc] at hstep
          rcases Bool.or_eq_true _ _ |>.mp hstep with hA | hloop
          · rcases hbody with hdir | ⟨h1, h2⟩
            · exact Or.inl ⟨hc, Or.inl (Relation.ReflTransGen.tail hdir hA)⟩
            · exact Or.inl ⟨hc, Or.inr ⟨h1, Relation.ReflTransGen.tail h2 hA⟩⟩
          · rw [decide_eq_true_eq] at hloop
            obtain ⟨hbacc, hcst⟩ := hloop
            have hbEq : (⟨b.val - 1, by omega⟩ : Fin A.numStates) = A.accept := Fin.ext (by dsimp; omega)
            have hcEq : (⟨c.val - 1, by omega⟩ : Fin A.numStates) = A.start := Fin.ext (by dsimp; omega)
            rcases hbody with hdir | ⟨h1, _⟩
            · exact Or.inl ⟨hc, Or.inr ⟨hbEq ▸ hdir, hcEq ▸ Relation.ReflTransGen.refl⟩⟩
            · exact Or.inl ⟨hc, Or.inr ⟨h1, hcEq ▸ Relation.ReflTransGen.refl⟩⟩
        · simp only [hc, ↓reduceDIte, decide_eq_true_eq] at hstep
          obtain ⟨hbacc, hcacc⟩ := hstep
          have hbEq : (⟨b.val - 1, by omega⟩ : Fin A.numStates) = A.accept := Fin.ext (by dsimp; omega)
          rcases hbody with hdir | ⟨h1, _⟩
          · exact Or.inr ⟨Fin.ext hcacc, hbEq ▸ hdir⟩
          · exact Or.inr ⟨Fin.ext hcacc, h1⟩
      · simp only [nfaStar, show ¬ (A.numStates + 1 = 0) by omega,
          show ¬ (A.numStates + 1 ≤ A.numStates) by omega, ↓reduceDIte] at hstep
        cases hstep

private theorem nfaStar_proj_acc {α : Type*} {A : EpsNFA α}
    {u : Fin (nfaStar A).numStates} {w : List α}
    (hu : 1 ≤ u.val ∧ u.val ≤ A.numStates)
    (h : (nfaStar A).acceptsFrom u w (nfaStar A).accept) :
    ∃ w₁ w₂, A.acceptsFrom ⟨u.val - 1, by omega⟩ w₁ A.accept ∧
      w₂ ∈ langStar { s | A.accepts s } ∧ w₁ ++ w₂ = w := by
  induction w generalizing u with
  | nil =>
      rcases nfaStar_proj_eps hu h with ⟨hv, _⟩ | ⟨_, hacc⟩
      · exfalso; simp [nfaStar] at hv
      · exact ⟨[], [], hacc, ⟨0, rfl⟩, rfl⟩
  | cons a tl ih =>
      obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
      rcases nfaStar_proj_eps hu h1 with ⟨hu1, hbody⟩ | ⟨rfl, _⟩
      · simp only [nfaStar, hu1] at h2
        by_cases hu2 : 1 ≤ u₂.val ∧ u₂.val ≤ A.numStates
        · simp only [hu2] at h2
          obtain ⟨w₁, w₂, hw₁, hw₂, hcat⟩ := ih hu2 h3
          rcases hbody with hdir | ⟨hacc1, hst1⟩
          · exact ⟨a :: w₁, w₂,
              ⟨⟨u₁.val - 1, by omega⟩, ⟨u₂.val - 1, by omega⟩, hdir, h2, hw₁⟩,
              hw₂, by simp [hcat]⟩
          · have hseg : a :: w₁ ∈ { s | A.accepts s } :=
              ⟨⟨u₁.val - 1, by omega⟩, ⟨u₂.val - 1, by omega⟩, hst1, h2, hw₁⟩
            exact ⟨[], a :: tl, hacc1,
              by rw [← hcat]; exact append_mem_langStar hseg hw₂, rfl⟩
        · simp only [hu2, ↓reduceDIte] at h2; cases h2
      · simp only [nfaStar,
          show ¬ (1 ≤ A.numStates + 1 ∧ A.numStates + 1 ≤ A.numStates) by omega,
          ↓reduceDIte] at h2
        cases h2

/-- Exact language characterization for `nfaStar`. -/
theorem nfaStar_accepts_iff {α : Type*} (A : EpsNFA α) (w : List α) :
    (nfaStar A).accepts w ↔ w ∈ langStar { s | A.accepts s } := by
  constructor
  · intro h
    have hstep0 : ∀ {v : Fin (nfaStar A).numStates},
        (nfaStar A).epsReach (nfaStar A).start v →
        v = (nfaStar A).start ∨
        v = (nfaStar A).accept ∨
        (nfaStar A).epsReach (sIn A A.start) v := by
      intro v hv
      rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨m, h0m, hmv⟩
      · exact Or.inl rfl
      · simp only [nfaStar, ↓reduceDIte, decide_eq_true_eq] at h0m
        rcases h0m with hm1 | hm2
        · have hm1' : sIn A A.start = m := Fin.ext (by simp [sIn, hm1])
          exact Or.inr (Or.inr (hm1' ▸ hmv))
        · rcases Relation.ReflTransGen.cases_head hmv with rfl | ⟨m', hmm', _⟩
          · exact Or.inr (Or.inl (Fin.ext hm2))
          · exfalso
            simp only [nfaStar, hm2, show ¬ (A.numStates + 1 = 0) by omega,
              show ¬ (A.numStates + 1 ≤ A.numStates) by omega, ↓reduceDIte] at hmm'
            cases hmm'
    cases w with
    | nil => exact ⟨0, rfl⟩
    | cons a tl =>
        obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
        rcases hstep0 h1 with rfl | rfl | h1'
        · exfalso; simp [nfaStar] at h2
        · exfalso
          simp only [nfaStar, show ¬ (1 ≤ A.numStates + 1 ∧ A.numStates + 1 ≤ A.numStates) by omega,
            ↓reduceDIte] at h2
          cases h2
        · obtain ⟨w₁, w₂, hw₁, hw₂, hcat⟩ :=
            nfaStar_proj_acc (u := sIn A A.start) (w := a :: tl)
              (by simp [sIn]; omega) ⟨u₁, u₂, h1', h2, h3⟩
          have hw₁' : A.accepts w₁ := by simpa [EpsNFA.accepts, sIn] using hw₁
          rw [← hcat]
          exact append_mem_langStar hw₁' hw₂
  · rintro ⟨n, hn⟩
    have hstart_acc : (nfaStar A).epsReach (nfaStar A).start (nfaStar A).accept :=
      Relation.ReflTransGen.single (by simp [nfaStar])
    have hstart_in : (nfaStar A).epsReach (nfaStar A).start (sIn A A.start) :=
      Relation.ReflTransGen.single (by simp [nfaStar, sIn])
    have hback : (nfaStar A).epsReach (sIn A A.accept) (sIn A A.start) :=
      Relation.ReflTransGen.single (by
        simp [nfaStar, sIn, show 1 + A.accept.val ≤ A.numStates by omega,
          show 1 ≤ 1 + A.start.val ∧ 1 + A.start.val ≤ A.numStates by omega])
    have hout : (nfaStar A).epsReach (sIn A A.accept) (nfaStar A).accept :=
      Relation.ReflTransGen.single (by
        simp [nfaStar, sIn, show 1 + A.accept.val ≤ A.numStates by omega])
    have hpow_inner : ∀ k s, s ∈ langPow { t | A.accepts t } (k + 1) →
        (nfaStar A).acceptsFrom (sIn A A.start) s (sIn A A.accept) := by
      intro k
      induction k with
      | zero =>
          intro s hs
          rw [langPow_one] at hs
          exact nfaStar_lift_acc hs
      | succ k ih =>
          intro s hs
          obtain ⟨u, v, hu, hv, rfl⟩ := hs
          have pu := (nfaStar A).acceptsFrom_eps_right (nfaStar_lift_acc hu) hback
          exact (nfaStar A).acceptsFrom_append pu (ih v hv)
    cases n with
    | zero =>
        rw [langPow, Set.mem_singleton_iff] at hn
        subst hn
        exact hstart_acc
    | succ k =>
        exact (nfaStar A).acceptsFrom_eps_left hstart_in
          ((nfaStar A).acceptsFrom_eps_right (hpow_inner k w hn) hout)

/-- **Thompson Construction Exactness:** `(toNFA e).accepts w ↔ w ∈ e.lang`. -/
theorem toNFA_accepts_iff {α : Type*} [DecidableEq α] (e : RegExp α) (w : List α) :
    (toNFA e).accepts w ↔ w ∈ e.lang := by
  induction e generalizing w with
  | empty =>
      simp only [toNFA, RegExp.lang, Set.mem_empty_iff_false, iff_false]
      cases w with
      | nil =>
          intro h
          rcases Relation.ReflTransGen.cases_head h with heq | ⟨_, hstep, _⟩
          · have := congrArg Fin.val heq; simp [nfaEmpty] at this
          · simp [nfaEmpty] at hstep
      | cons a tl =>
          rintro ⟨_, _, _, hstep, _⟩
          simp [nfaEmpty] at hstep
  | eps =>
      simp only [toNFA, RegExp.lang, Set.mem_singleton_iff]
      constructor
      · intro h
        cases w with
        | nil => rfl
        | cons a tl =>
            obtain ⟨_, _, _, hstep, _⟩ := h
            simp [nfaEps] at hstep
      · rintro rfl
        exact Relation.ReflTransGen.single (by simp [nfaEps])
  | char a =>
      simp only [toNFA, RegExp.lang, Set.mem_singleton_iff]
      constructor
      · intro h
        cases w with
        | nil =>
            rcases Relation.ReflTransGen.cases_head h with heq | ⟨_, hstep, _⟩
            · have := congrArg Fin.val heq; simp [nfaChar] at this
            · simp [nfaChar] at hstep
        | cons b tl =>
            obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
            simp only [nfaChar, decide_eq_true_eq] at h2
            obtain ⟨_, rfl, hu2⟩ := h2
            cases tl with
            | nil => rfl
            | cons _ _ =>
                obtain ⟨w₁, _, hε, hstep, _⟩ := h3
                rcases Relation.ReflTransGen.cases_head hε with rfl | ⟨_, hne, _⟩
                · simp only [nfaChar, decide_eq_true_eq] at hstep; omega
                · simp [nfaChar] at hne
      · rintro rfl
        exact ⟨(nfaChar a).start, (nfaChar a).accept, Relation.ReflTransGen.refl,
          by simp [nfaChar], Relation.ReflTransGen.refl⟩
  | union e₁ e₂ ih₁ ih₂ =>
      simp only [toNFA, RegExp.lang, Set.mem_union, nfaUnion_accepts_iff, ih₁, ih₂]
  | concat e₁ e₂ ih₁ ih₂ =>
      simp only [toNFA, RegExp.lang, mem_langConcat, nfaConcat_accepts_iff]
      constructor
      · rintro ⟨w₁, w₂, h₁, h₂, rfl⟩
        exact ⟨w₁, w₂, (ih₁ w₁).mp h₁, (ih₂ w₂).mp h₂, rfl⟩
      · rintro ⟨w₁, w₂, h₁, h₂, rfl⟩
        exact ⟨w₁, w₂, (ih₁ w₁).mpr h₁, (ih₂ w₂).mpr h₂, rfl⟩
  | star e ih =>
      simp only [toNFA, RegExp.lang, nfaStar_accepts_iff]
      have hset : { s | (toNFA e).accepts s } = e.lang := by
        ext s; exact ih s
      rw [hset]

/-! ## Section 5: Subset Construction and Savitch Space Upper Bounds -/

/-- One round of Boolean ε-expansion on a state-set bitvector `S : Fin A.numStates → Bool`. -/
def epsStepSet {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool) :
    Fin A.numStates → Bool :=
  fun v => S v || decide (∃ u : Fin A.numStates, S u = true ∧ A.epsStep u v = true)

/-- Iterated ε-expansion for `k` rounds. -/
def epsExpand {α : Type*} (A : EpsNFA α) :
    ℕ → (Fin A.numStates → Bool) → (Fin A.numStates → Bool)
  | 0, S => S
  | k + 1, S => epsStepSet A (epsExpand A k S)

/-- Full ε-closure computed in `A.numStates` rounds. -/
def epsClosure {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool) :
    Fin A.numStates → Bool :=
  epsExpand A A.numStates S

private theorem epsExpand_sound {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool) :
    ∀ k v, epsExpand A k S v = true → ∃ u, S u = true ∧ A.epsReach u v
  | 0, v, hv => ⟨v, hv, Relation.ReflTransGen.refl⟩
  | k + 1, v, hv => by
      simp only [epsExpand, epsStepSet, Bool.or_eq_true, decide_eq_true_eq] at hv
      rcases hv with hprev | ⟨u', hu', hstep⟩
      · exact epsExpand_sound A S k v hprev
      · obtain ⟨u, hu, hreach⟩ := epsExpand_sound A S k u' hu'
        exact ⟨u, hu, Relation.ReflTransGen.tail hreach hstep⟩

private theorem epsExpand_mono {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool)
    {k : ℕ} {v : Fin A.numStates} (h : epsExpand A k S v = true) :
    epsExpand A (k + 1) S v = true := by
  simp [epsExpand, epsStepSet, h]

private theorem epsExpand_mono_le {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {v : Fin A.numStates} (h : epsExpand A k₁ S v = true) :
    epsExpand A k₂ S v = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact epsExpand_mono A S ih

private theorem epsExpand_stable {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool)
    {k : ℕ} (hfix : epsExpand A (k + 1) S = epsExpand A k S) :
    ∀ m : ℕ, epsExpand A (k + m) S = epsExpand A k S
  | 0 => rfl
  | m + 1 => by
      rw [← Nat.add_assoc, epsExpand, epsExpand_stable A S hfix m]
      exact hfix

private theorem epsExpand_reaches_fixpoint {α : Type*} (A : EpsNFA α)
    (S : Fin A.numStates → Bool) :
    ∃ k ≤ A.numStates, epsExpand A (k + 1) S = epsExpand A k S := by
  by_contra hno
  push Not at hno
  have hgrow : ∀ k ≤ A.numStates + 1,
      k ≤ (Finset.univ.filter (fun v : Fin A.numStates => epsExpand A k S v = true)).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hlt_k : k ≤ A.numStates := by omega
        have hne := hno k hlt_k
        have hsub :
            Finset.univ.filter (fun v : Fin A.numStates => epsExpand A k S v = true) ⊂
            Finset.univ.filter (fun v : Fin A.numStates => epsExpand A (k + 1) S v = true) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => ?_, fun heq => hne ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact epsExpand_mono A S hv
          · funext v
            have hiff : epsExpand A k S v = true ↔ epsExpand A (k + 1) S v = true := by
              have hv := Finset.ext_iff.mp heq v
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hv
            cases hk1 : epsExpand A (k + 1) S v <;> cases hk0 : epsExpand A k S v <;> simp_all
        have hcard_lt := Finset.card_lt_card hsub
        have ih' := ih (by omega)
        omega
  have htoo_big := hgrow (A.numStates + 1) (le_refl _)
  have hle_univ :
      (Finset.univ.filter (fun v : Fin A.numStates =>
        epsExpand A (A.numStates + 1) S v = true)).card ≤ A.numStates := by
    calc
      (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin A.numStates)).card :=
        Finset.card_filter_le _ _
      _ = A.numStates := Fintype.card_fin A.numStates
  omega

private theorem epsClosure_step_closed {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool)
    {u v : Fin A.numStates} (hu : epsClosure A S u = true) (hstep : A.epsStep u v = true) :
    epsClosure A S v = true := by
  obtain ⟨k, hkle, hfix⟩ := epsExpand_reaches_fixpoint A S
  have hcl_eq : epsClosure A S = epsExpand A k S := by
    have hst := epsExpand_stable A S hfix (A.numStates - k)
    rwa [Nat.add_sub_of_le hkle] at hst
  rw [hcl_eq] at hu ⊢
  rw [← hfix, epsExpand, epsStepSet, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨u, hu, hstep⟩

/-- Exact characterization of `epsClosure`: `v` is in `epsClosure A S` iff reachable via ε-edges
from some `u` in `S`. -/
theorem epsClosure_iff {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool)
    (v : Fin A.numStates) :
    epsClosure A S v = true ↔ ∃ u, S u = true ∧ A.epsReach u v := by
  constructor
  · exact epsExpand_sound A S A.numStates v
  · rintro ⟨u, hu, hreach⟩
    have hu_cl : epsClosure A S u = true :=
      epsExpand_mono_le A S (Nat.zero_le A.numStates) hu
    induction hreach with
    | refl => exact hu_cl
    | @tail b c _ hstep ih => exact epsClosure_step_closed A S ih hstep

/-- Initial subset state of the determinized automaton: ε-closure of `{A.start}`. -/
def subsetStart {α : Type*} (A : EpsNFA α) : Fin A.numStates → Bool :=
  epsClosure A (fun q => decide (q = A.start))

/-- Single-symbol transition of the determinized subset automaton. -/
def subsetStep {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool) (a : α) :
    Fin A.numStates → Bool :=
  epsClosure A (fun v => decide (∃ u : Fin A.numStates, S u = true ∧ A.charStep u a v = true))

/-- Multi-symbol transition of the determinized subset automaton. -/
def subsetRun {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool) (w : List α) :
    Fin A.numStates → Bool :=
  w.foldl (subsetStep A) S

/-- Running `subsetRun` on a concatenation splits into sequential runs. -/
theorem subsetRun_append {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool)
    (w₁ w₂ : List α) :
    subsetRun A S (w₁ ++ w₂) = subsetRun A (subsetRun A S w₁) w₂ :=
  List.foldl_append

private theorem subsetRun_iff_from {α : Type*} (A : EpsNFA α) (S : Fin A.numStates → Bool)
    (hS : ∀ u v, S u = true → A.epsReach u v → S v = true) :
    ∀ (w : List α) (v : Fin A.numStates),
      subsetRun A S w v = true ↔ ∃ u, S u = true ∧ A.acceptsFrom u w v := by
  intro w
  induction w generalizing S with
  | nil =>
      intro v
      simp only [subsetRun, List.foldl_nil, EpsNFA.acceptsFrom]
      exact ⟨fun hv => ⟨v, hv, Relation.ReflTransGen.refl⟩,
        fun ⟨u, hu, hreach⟩ => hS u v hu hreach⟩
  | cons a tl ih =>
      intro v
      have hfold : subsetRun A S (a :: tl) v = subsetRun A (subsetStep A S a) tl v := rfl
      rw [hfold]
      have hstep_closed : ∀ u' v', subsetStep A S a u' = true → A.epsReach u' v' →
          subsetStep A S a v' = true := by
        intro u' v' hu' hreach
        unfold subsetStep at hu' ⊢
        rw [epsClosure_iff] at hu' ⊢
        obtain ⟨u₀, hu₀, hr₀⟩ := hu'
        exact ⟨u₀, hu₀, Relation.ReflTransGen.trans hr₀ hreach⟩
      rw [ih (subsetStep A S a) hstep_closed v]
      constructor
      · rintro ⟨u', hu', hacc⟩
        rw [subsetStep, epsClosure_iff] at hu'
        obtain ⟨u₂, hu₂, hreach⟩ := hu'
        simp only [decide_eq_true_eq] at hu₂
        obtain ⟨u₁, hu₁, hchar⟩ := hu₂
        exact ⟨u₁, hu₁, u₁, u₂, Relation.ReflTransGen.refl, hchar,
          A.acceptsFrom_eps_left hreach hacc⟩
      · rintro ⟨u, hu, u₁, u₂, hε, hchar, hacc⟩
        have hu₁ : S u₁ = true := hS u u₁ hu hε
        have hu₂ : subsetStep A S a u₂ = true := by
          rw [subsetStep, epsClosure_iff]
          exact ⟨u₂, by simp only [decide_eq_true_eq]; exact ⟨u₁, hu₁, hchar⟩,
            Relation.ReflTransGen.refl⟩
        exact ⟨u₂, hu₂, hacc⟩

/-- **Subset Construction Exactness:** `subsetRun A (subsetStart A) w` contains `A.accept` iff
`A.accepts w`. -/
theorem subsetRun_accepts_iff {α : Type*} (A : EpsNFA α) (w : List α) :
    subsetRun A (subsetStart A) w A.accept = true ↔ A.accepts w := by
  have hclosed : ∀ u v, subsetStart A u = true → A.epsReach u v → subsetStart A v = true := by
    intro u v hu hreach
    rw [subsetStart, epsClosure_iff] at hu ⊢
    obtain ⟨u₀, hu₀, hr₀⟩ := hu
    exact ⟨u₀, hu₀, Relation.ReflTransGen.trans hr₀ hreach⟩
  rw [subsetRun_iff_from A (subsetStart A) hclosed w A.accept]
  constructor
  · rintro ⟨u, hu, hacc⟩
    rw [subsetStart, epsClosure_iff] at hu
    obtain ⟨u₀, hu₀, hreach⟩ := hu
    simp only [decide_eq_true_eq] at hu₀
    subst hu₀
    exact A.acceptsFrom_eps_left hreach hacc
  · intro hacc
    exact ⟨A.start, by
      rw [subsetStart, epsClosure_iff]
      exact ⟨A.start, by simp, Relation.ReflTransGen.refl⟩, hacc⟩

/-- **Short-Word Reachability Lemma (Pigeonhole):** if state set `S₂` is reachable from `S₁` in
`A`'s subset automaton, then it is reachable by a word of length `< 2 ^ A.numStates`. -/
theorem subsetRun_short_witness {α : Type*} (A : EpsNFA α)
    (S₁ S₂ : Fin A.numStates → Bool)
    (h : ∃ w : List α, subsetRun A S₁ w = S₂) :
    ∃ w : List α, w.length < 2 ^ A.numStates ∧ subsetRun A S₁ w = S₂ := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ subsetRun A S₁ w = S₂ := by
    obtain ⟨w, hw⟩ := h; exact ⟨w.length, w, rfl, hw⟩
  let m := Nat.find hex
  obtain ⟨w, hwlen, hwrun⟩ := Nat.find_spec hex
  refine ⟨w, ?_, hwrun⟩
  by_contra hge
  push Not at hge
  let states : Fin (m + 1) → (Fin A.numStates → Bool) :=
    fun i => subsetRun A S₁ (w.take i.val)
  have hcard : Fintype.card (Fin A.numStates → Bool) < Fintype.card (Fin (m + 1)) := by
    simp; omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt states hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  let w' := w.take i.val ++ w.drop j.val
  have hw'len : w'.length < m := by
    simp only [w', List.length_append, List.length_take, List.length_drop, hwlen]
    omega
  have heq' : subsetRun A S₁ (w.take i.val) = subsetRun A S₁ (w.take j.val) := heq
  have hw'run : subsetRun A S₁ w' = S₂ := by
    calc
      subsetRun A S₁ (w.take i.val ++ w.drop j.val)
          = subsetRun A (subsetRun A S₁ (w.take i.val)) (w.drop j.val) := subsetRun_append ..
      _ = subsetRun A (subsetRun A S₁ (w.take j.val)) (w.drop j.val) := by rw [heq']
      _ = subsetRun A S₁ (w.take j.val ++ w.drop j.val) := (subsetRun_append ..).symm
      _ = subsetRun A S₁ w := by rw [List.take_append_drop]
      _ = S₂ := hwrun
  exact Nat.find_min hex hw'len ⟨w', rfl, hw'run⟩

/-- **Finite-Horizon Non-Universality Lemma:** `A` fails to be universal iff there is a rejected
word of length `< 2 ^ A.numStates`. -/
theorem nfa_nonuniv_iff_short_counterexample {α : Type*} (A : EpsNFA α) :
    (¬ ∀ w : List α, A.accepts w) ↔
      ∃ w : List α, w.length < 2 ^ A.numStates ∧ ¬ A.accepts w := by
  constructor
  · intro h
    push Not at h
    obtain ⟨w, hw⟩ := h
    obtain ⟨w', hlen, hrun⟩ := subsetRun_short_witness A (subsetStart A)
      (subsetRun A (subsetStart A) w) ⟨w, rfl⟩
    refine ⟨w', hlen, ?_⟩
    intro hacc
    rw [← subsetRun_accepts_iff, hrun, subsetRun_accepts_iff] at hacc
    exact hw hacc
  · rintro ⟨w, _, hw⟩ hall
    exact hw (hall w)

/-- **Short-Word Pair Reachability Lemma (Pigeonhole):** in the product subset automaton of
`A₁` and `A₂`, any reachable pair `(T₁, T₂)` is reachable in `< 2 ^ (A₁.numStates + A₂.numStates)`
steps. -/
theorem subsetPairRun_short_witness {α : Type*} (A₁ A₂ : EpsNFA α)
    (S₁ T₁ : Fin A₁.numStates → Bool) (S₂ T₂ : Fin A₂.numStates → Bool)
    (h : ∃ w : List α, subsetRun A₁ S₁ w = T₁ ∧ subsetRun A₂ S₂ w = T₂) :
    ∃ w : List α, w.length < 2 ^ (A₁.numStates + A₂.numStates) ∧
      subsetRun A₁ S₁ w = T₁ ∧ subsetRun A₂ S₂ w = T₂ := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List α, w.length = n ∧
      subsetRun A₁ S₁ w = T₁ ∧ subsetRun A₂ S₂ w = T₂ := by
    obtain ⟨w, hw1, hw2⟩ := h; exact ⟨w.length, w, rfl, hw1, hw2⟩
  let m := Nat.find hex
  obtain ⟨w, hwlen, hw1, hw2⟩ := Nat.find_spec hex
  refine ⟨w, ?_, hw1, hw2⟩
  by_contra hge
  push Not at hge
  let states : Fin (m + 1) → (Fin A₁.numStates → Bool) × (Fin A₂.numStates → Bool) :=
    fun i => (subsetRun A₁ S₁ (w.take i.val), subsetRun A₂ S₂ (w.take i.val))
  have hcard :
      Fintype.card ((Fin A₁.numStates → Bool) × (Fin A₂.numStates → Bool)) <
        Fintype.card (Fin (m + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add]
    omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt states hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  have heq1 : subsetRun A₁ S₁ (w.take i.val) = subsetRun A₁ S₁ (w.take j.val) :=
    congrArg Prod.fst heq
  have heq2 : subsetRun A₂ S₂ (w.take i.val) = subsetRun A₂ S₂ (w.take j.val) :=
    congrArg Prod.snd heq
  let w' := w.take i.val ++ w.drop j.val
  have hw'len : w'.length < m := by
    simp only [w', List.length_append, List.length_take, List.length_drop, hwlen]
    omega
  have hw'1 : subsetRun A₁ S₁ w' = T₁ := by
    rw [subsetRun_append, heq1, ← subsetRun_append, List.take_append_drop]; exact hw1
  have hw'2 : subsetRun A₂ S₂ w' = T₂ := by
    rw [subsetRun_append, heq2, ← subsetRun_append, List.take_append_drop]; exact hw2
  exact Nat.find_min hex hw'len ⟨w', rfl, hw'1, hw'2⟩

/-- **Executable Savitch Midpoint Reachability (`savitchReach`):** decides whether `S₂` is
reachable from `S₁` in `A`'s subset automaton in at most `2 ^ k` steps, using recursion depth
`k + 1` and `3 * A.numStates` bits per stack frame. -/
def savitchReach {α : Type*} [Fintype α] (A : EpsNFA α) :
    ℕ → (Fin A.numStates → Bool) → (Fin A.numStates → Bool) → Bool
  | 0, S₁, S₂ => decide (S₁ = S₂) || decide (∃ a : α, subsetStep A S₁ a = S₂)
  | k + 1, S₁, S₂ =>
      decide (∃ M : Fin A.numStates → Bool,
        savitchReach A k S₁ M = true ∧ savitchReach A k M S₂ = true)

/-- Exact correctness of `savitchReach A k S₁ S₂`. -/
theorem savitchReach_iff {α : Type*} [Fintype α] (A : EpsNFA α) :
    ∀ (k : ℕ) (S₁ S₂ : Fin A.numStates → Bool),
      savitchReach A k S₁ S₂ = true ↔
        ∃ w : List α, w.length ≤ 2 ^ k ∧ subsetRun A S₁ w = S₂
  | 0, S₁, S₂ => by
      simp only [savitchReach, Bool.or_eq_true, decide_eq_true_eq, pow_zero]
      constructor
      · rintro (rfl | ⟨a, ha⟩)
        · exact ⟨[], by simp, rfl⟩
        · exact ⟨[a], by simp, ha⟩
      · rintro ⟨w, hlen, hrun⟩
        cases w with
        | nil => exact Or.inl hrun
        | cons a tl =>
            cases tl with
            | nil => exact Or.inr ⟨a, hrun⟩
            | cons _ _ => simp at hlen
  | k + 1, S₁, S₂ => by
      simp only [savitchReach, decide_eq_true_eq]
      constructor
      · rintro ⟨M, h1, h2⟩
        obtain ⟨w₁, hl1, hr1⟩ := (savitchReach_iff A k S₁ M).mp h1
        obtain ⟨w₂, hl2, hr2⟩ := (savitchReach_iff A k M S₂).mp h2
        refine ⟨w₁ ++ w₂, ?_, by rw [subsetRun_append, hr1, hr2]⟩
        simp only [List.length_append, pow_succ]; omega
      · rintro ⟨w, hlen, hrun⟩
        let w₁ := w.take (2 ^ k)
        let w₂ := w.drop (2 ^ k)
        refine ⟨subsetRun A S₁ w₁, ?_, ?_⟩
        · rw [savitchReach_iff A k S₁ _]
          exact ⟨w₁, by simp [w₁], rfl⟩
        · rw [savitchReach_iff A k _ S₂]
          refine ⟨w₂, ?_, by rw [← subsetRun_append, List.take_append_drop]; exact hrun⟩
          simp only [w₂, List.length_drop]; rw [pow_succ] at hlen; omega

/-- Deterministic Savitch universality decider for an `EpsNFA`. -/
def savitchUnivCheck {α : Type*} [Fintype α] (A : EpsNFA α) : Bool :=
  !decide (∃ S : Fin A.numStates → Bool,
    S A.accept = false ∧ savitchReach A A.numStates (subsetStart A) S = true)

/-- Exact correctness of `savitchUnivCheck`: returns `true` iff `A` accepts every word. -/
theorem savitchUnivCheck_iff {α : Type*} [Fintype α] (A : EpsNFA α) :
    savitchUnivCheck A = true ↔ ∀ w : List α, A.accepts w := by
  simp only [savitchUnivCheck, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h w
    by_contra hnot
    obtain ⟨w', hlen, hnot'⟩ := (nfa_nonuniv_iff_short_counterexample A).mp (fun hall => hnot (hall w))
    have hfalse : subsetRun A (subsetStart A) w' A.accept = false := by
      cases hval : subsetRun A (subsetStart A) w' A.accept with
      | false => rfl
      | true => exact absurd ((subsetRun_accepts_iff A w').mp hval) hnot'
    have hreach : savitchReach A A.numStates (subsetStart A) (subsetRun A (subsetStart A) w') = true :=
      (savitchReach_iff A A.numStates _ _).mpr ⟨w', le_of_lt hlen, rfl⟩
    exact h _ hfalse hreach
  · intro hall S hS hreach
    obtain ⟨w, _, hw⟩ := (savitchReach_iff A A.numStates _ _).mp hreach
    have hacc : subsetRun A (subsetStart A) w A.accept = true :=
      (subsetRun_accepts_iff A w).mpr (hall w)
    rw [hw] at hacc
    rw [hS] at hacc
    cases hacc

/-- Executable Savitch midpoint reachability on the product subset automaton of `(A₁, A₂)`. -/
def savitchPairReach {α : Type*} [Fintype α] (A₁ A₂ : EpsNFA α) :
    ℕ → (Fin A₁.numStates → Bool) × (Fin A₂.numStates → Bool) →
      (Fin A₁.numStates → Bool) × (Fin A₂.numStates → Bool) → Bool
  | 0, P₁, P₂ =>
      decide (P₁ = P₂) ||
        decide (∃ a : α, (subsetStep A₁ P₁.1 a, subsetStep A₂ P₁.2 a) = P₂)
  | k + 1, P₁, P₂ =>
      decide (∃ M : (Fin A₁.numStates → Bool) × (Fin A₂.numStates → Bool),
        savitchPairReach A₁ A₂ k P₁ M = true ∧ savitchPairReach A₁ A₂ k M P₂ = true)

/-- Exact correctness of `savitchPairReach`. -/
theorem savitchPairReach_iff {α : Type*} [Fintype α] (A₁ A₂ : EpsNFA α) :
    ∀ (k : ℕ) (P₁ P₂ : (Fin A₁.numStates → Bool) × (Fin A₂.numStates → Bool)),
      savitchPairReach A₁ A₂ k P₁ P₂ = true ↔
        ∃ w : List α, w.length ≤ 2 ^ k ∧
          subsetRun A₁ P₁.1 w = P₂.1 ∧ subsetRun A₂ P₁.2 w = P₂.2
  | 0, P₁, P₂ => by
      simp only [savitchPairReach, Bool.or_eq_true, decide_eq_true_eq, pow_zero]
      constructor
      · rintro (rfl | ⟨a, ha⟩)
        · exact ⟨[], by simp, rfl, rfl⟩
        · exact ⟨[a], by simp, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
      · rintro ⟨w, hlen, h1, h2⟩
        cases w with
        | nil => exact Or.inl (Prod.ext h1 h2)
        | cons a tl =>
            cases tl with
            | nil => exact Or.inr ⟨a, Prod.ext h1 h2⟩
            | cons _ _ => simp at hlen
  | k + 1, P₁, P₂ => by
      simp only [savitchPairReach, decide_eq_true_eq]
      constructor
      · rintro ⟨M, h1, h2⟩
        obtain ⟨w₁, hl1, hr11, hr12⟩ := (savitchPairReach_iff A₁ A₂ k P₁ M).mp h1
        obtain ⟨w₂, hl2, hr21, hr22⟩ := (savitchPairReach_iff A₁ A₂ k M P₂).mp h2
        refine ⟨w₁ ++ w₂, ?_, by rw [subsetRun_append, hr11, hr21],
          by rw [subsetRun_append, hr12, hr22]⟩
        simp only [List.length_append, pow_succ]; omega
      · rintro ⟨w, hlen, h1, h2⟩
        let w₁ := w.take (2 ^ k)
        let w₂ := w.drop (2 ^ k)
        refine ⟨(subsetRun A₁ P₁.1 w₁, subsetRun A₂ P₁.2 w₁), ?_, ?_⟩
        · rw [savitchPairReach_iff A₁ A₂ k P₁ _]
          exact ⟨w₁, by simp [w₁], rfl, rfl⟩
        · rw [savitchPairReach_iff A₁ A₂ k _ P₂]
          refine ⟨w₂, ?_, by rw [← subsetRun_append, List.take_append_drop]; exact h1,
            by rw [← subsetRun_append, List.take_append_drop]; exact h2⟩
          simp only [w₂, List.length_drop]; rw [pow_succ] at hlen; omega

/-- Deterministic Savitch equivalence decider for two `EpsNFA`s. -/
def savitchEquivCheck {α : Type*} [Fintype α] (A₁ A₂ : EpsNFA α) : Bool :=
  !decide (∃ P : (Fin A₁.numStates → Bool) × (Fin A₂.numStates → Bool),
    P.1 A₁.accept ≠ P.2 A₂.accept ∧
    savitchPairReach A₁ A₂ (A₁.numStates + A₂.numStates) (subsetStart A₁, subsetStart A₂) P = true)

/-- Exact correctness of `savitchEquivCheck`: returns `true` iff `A₁` and `A₂` accept the exact
same language. -/
theorem savitchEquivCheck_iff {α : Type*} [Fintype α] (A₁ A₂ : EpsNFA α) :
    savitchEquivCheck A₁ A₂ = true ↔ ∀ w : List α, A₁.accepts w ↔ A₂.accepts w := by
  simp only [savitchEquivCheck, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h w
    by_contra hdiff
    have hneq : subsetRun A₁ (subsetStart A₁) w A₁.accept ≠
        subsetRun A₂ (subsetStart A₂) w A₂.accept := by
      intro heq
      apply hdiff
      rw [← subsetRun_accepts_iff, ← subsetRun_accepts_iff, heq]
    obtain ⟨w', hlen, hr1, hr2⟩ := subsetPairRun_short_witness A₁ A₂
      (subsetStart A₁) (subsetRun A₁ (subsetStart A₁) w)
      (subsetStart A₂) (subsetRun A₂ (subsetStart A₂) w) ⟨w, rfl, rfl⟩
    have hreach : savitchPairReach A₁ A₂ (A₁.numStates + A₂.numStates)
        (subsetStart A₁, subsetStart A₂)
        (subsetRun A₁ (subsetStart A₁) w, subsetRun A₂ (subsetStart A₂) w) = true :=
      (savitchPairReach_iff A₁ A₂ _ _ _).mpr ⟨w', le_of_lt hlen, hr1, hr2⟩
    exact h _ hneq hreach
  · intro hall P hneq hreach
    obtain ⟨w, _, hr1, hr2⟩ := (savitchPairReach_iff A₁ A₂ _ _ _).mp hreach
    apply hneq
    rw [← hr1, ← hr2]
    cases h1 : subsetRun A₁ (subsetStart A₁) w A₁.accept with
    | true =>
        have ha2 : A₂.accepts w := (hall w).mp ((subsetRun_accepts_iff A₁ w).mp h1)
        exact ((subsetRun_accepts_iff A₂ w).mpr ha2).symm
    | false =>
        cases h2 : subsetRun A₂ (subsetStart A₂) w A₂.accept with
        | false => rfl
        | true =>
            have ha1 : A₁.accepts w := (hall w).mpr ((subsetRun_accepts_iff A₂ w).mp h2)
            rw [(subsetRun_accepts_iff A₁ w).mpr ha1] at h1
            cases h1

/-- Deterministic bit-space of `savitchReach A A.numStates`: `A.numStates + 1` stack frames, each
holding 3 bitvectors of length `A.numStates`. -/
def savitchSpaceBits (N : ℕ) : ℕ :=
  3 * N * (N + 1)

/-- Deterministic bit-space of `savitchPairReach A₁ A₂ (N₁ + N₂)`. -/
def savitchPairSpaceBits (N₁ N₂ : ℕ) : ℕ :=
  3 * (N₁ + N₂) * (N₁ + N₂ + 1)

/-- **Upper Bound: Ordinary `RegExp` Universality is in `PSPACE` (`O(|e|²)` deterministic bits):**
`savitchUnivCheck (toNFA e)` decides `e.lang = Set.univ` exactly with deterministic Savitch stack
space at most `12 * e.size ^ 2 + 6 * e.size`. -/
theorem ms72_plain_regex_univ_in_pspace {α : Type*} [Fintype α] [DecidableEq α] (e : RegExp α) :
    (savitchUnivCheck (toNFA e) = true ↔ e.lang = Set.univ) ∧
      savitchSpaceBits (toNFA e).numStates ≤ 12 * e.size ^ 2 + 6 * e.size := by
  constructor
  · rw [savitchUnivCheck_iff]
    simp only [toNFA_accepts_iff, Set.eq_univ_iff_forall]
  · have hN := toNFA_numStates_le e
    unfold savitchSpaceBits
    have hmul : (toNFA e).numStates * ((toNFA e).numStates + 1) ≤
        (2 * e.size) * (2 * e.size + 1) :=
      Nat.mul_le_mul hN (Nat.add_le_add_right hN 1)
    have hcalc : 3 * (2 * e.size * (2 * e.size + 1)) = 12 * e.size ^ 2 + 6 * e.size := by ring
    calc
      3 * (toNFA e).numStates * ((toNFA e).numStates + 1)
          = 3 * ((toNFA e).numStates * ((toNFA e).numStates + 1)) := by ring
      _ ≤ 3 * (2 * e.size * (2 * e.size + 1)) := Nat.mul_le_mul_left 3 hmul
      _ = 12 * e.size ^ 2 + 6 * e.size := hcalc

/-- **Upper Bound: `SqRegex` Universality is in `EXPSPACE` (`2^{O(|e|)}` deterministic bits):**
expanding `e : SqRegex α` via `expandSq` and running `savitchUnivCheck (toNFA (expandSq e))`
decides `e.lang = Set.univ` exactly with deterministic Savitch stack space at most
`18 * 4 ^ e.size`. -/
theorem ms72_sqregex_univ_in_expspace {α : Type*} [Fintype α] [DecidableEq α] (e : SqRegex α) :
    (savitchUnivCheck (toNFA (expandSq e)) = true ↔ e.lang = Set.univ) ∧
      savitchSpaceBits (toNFA (expandSq e)).numStates ≤ 18 * 4 ^ e.size := by
  constructor
  · rw [savitchUnivCheck_iff]
    simp only [toNFA_accepts_iff, expandSq_lang, Set.eq_univ_iff_forall]
  · have hN : (toNFA (expandSq e)).numStates ≤ 2 * 2 ^ e.size :=
      le_trans (toNFA_numStates_le (expandSq e)) (Nat.mul_le_mul_left 2 (expandSq_size_le e))
    have hpos : 1 ≤ 2 ^ e.size := Nat.one_le_pow _ _ (by omega)
    have hsq : (2 ^ e.size) * (2 ^ e.size) = 4 ^ e.size := by
      rw [← Nat.mul_pow]
    unfold savitchSpaceBits
    have h1 : (toNFA (expandSq e)).numStates + 1 ≤ 3 * 2 ^ e.size := by omega
    have h2 : (toNFA (expandSq e)).numStates * ((toNFA (expandSq e)).numStates + 1) ≤
        (2 * 2 ^ e.size) * (3 * 2 ^ e.size) := Nat.mul_le_mul hN h1
    calc
      3 * (toNFA (expandSq e)).numStates * ((toNFA (expandSq e)).numStates + 1)
          = 3 * ((toNFA (expandSq e)).numStates * ((toNFA (expandSq e)).numStates + 1)) := by ring
      _ ≤ 3 * ((2 * 2 ^ e.size) * (3 * 2 ^ e.size)) := Nat.mul_le_mul_left 3 h2
      _ = 18 * ((2 ^ e.size) * (2 ^ e.size)) := by ring
      _ = 18 * 4 ^ e.size := by rw [hsq]

/-- **Upper Bound: `SqRegex` Equivalence is in `EXPSPACE` (`2^{O(|e₁| + |e₂|)}` deterministic bits):**
`savitchEquivCheck (toNFA (expandSq e₁)) (toNFA (expandSq e₂))` decides `e₁.lang = e₂.lang`
exactly with deterministic Savitch stack space at most `18 * (2 ^ e₁.size + 2 ^ e₂.size) ^ 2`. -/
theorem ms72_sqregex_equiv_in_expspace {α : Type*} [Fintype α] [DecidableEq α]
    (e₁ e₂ : SqRegex α) :
    (savitchEquivCheck (toNFA (expandSq e₁)) (toNFA (expandSq e₂)) = true ↔
        e₁.lang = e₂.lang) ∧
      savitchPairSpaceBits (toNFA (expandSq e₁)).numStates (toNFA (expandSq e₂)).numStates ≤
        18 * (2 ^ e₁.size + 2 ^ e₂.size) ^ 2 := by
  constructor
  · rw [savitchEquivCheck_iff]
    simp only [toNFA_accepts_iff, expandSq_lang, Set.ext_iff]
  · have hN1 : (toNFA (expandSq e₁)).numStates ≤ 2 * 2 ^ e₁.size :=
      le_trans (toNFA_numStates_le (expandSq e₁)) (Nat.mul_le_mul_left 2 (expandSq_size_le e₁))
    have hN2 : (toNFA (expandSq e₂)).numStates ≤ 2 * 2 ^ e₂.size :=
      le_trans (toNFA_numStates_le (expandSq e₂)) (Nat.mul_le_mul_left 2 (expandSq_size_le e₂))
    let S := 2 ^ e₁.size + 2 ^ e₂.size
    have hS : 1 ≤ S := by
      have : 1 ≤ 2 ^ e₁.size := Nat.one_le_pow _ _ (by omega)
      omega
    have hsum : (toNFA (expandSq e₁)).numStates + (toNFA (expandSq e₂)).numStates ≤ 2 * S := by
      change _ ≤ 2 * (2 ^ e₁.size + 2 ^ e₂.size)
      omega
    have hsum1 : (toNFA (expandSq e₁)).numStates + (toNFA (expandSq e₂)).numStates + 1 ≤ 3 * S := by
      omega
    unfold savitchPairSpaceBits
    have hmul : ((toNFA (expandSq e₁)).numStates + (toNFA (expandSq e₂)).numStates) *
        ((toNFA (expandSq e₁)).numStates + (toNFA (expandSq e₂)).numStates + 1) ≤
        (2 * S) * (3 * S) := Nat.mul_le_mul hsum hsum1
    calc
      3 * ((toNFA (expandSq e₁)).numStates + (toNFA (expandSq e₂)).numStates) *
          ((toNFA (expandSq e₁)).numStates + (toNFA (expandSq e₂)).numStates + 1)
          = 3 * (((toNFA (expandSq e₁)).numStates + (toNFA (expandSq e₂)).numStates) *
              ((toNFA (expandSq e₁)).numStates + (toNFA (expandSq e₂)).numStates + 1)) := by ring
      _ ≤ 3 * ((2 * S) * (3 * S)) := Nat.mul_le_mul_left 3 hmul
      _ = 18 * S ^ 2 := by ring

end PNP.MS72RegexWithSquaringCore
