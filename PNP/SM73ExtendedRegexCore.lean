/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended Regular Expressions, Star-Free Fragment, Power-Tower, and Yardstick Strings

This module establishes the foundational syntax, formal language semantics, complexity measures,
alphabet encodings, power-tower hierarchy, and Stockmeyer–Meyer iterated ruler strings for
L. J. Stockmeyer and A. R. Meyer, *Word problems requiring exponential time (Preliminary Report)*,
*Proceedings of the Fifth Annual ACM Symposium on Theory of Computing (STOC '73)*, pp. 1–9 (1973),
`doi:10.1145/800125.804029`.

## Main contents

1. **Formal language operations (`langConcat`, `langPow`, `langStar`):**
   concatenation, finite concatenation powers, Kleene star, and length invariants.
2. **Regular expression fragments (`ERegExp`, `SFRegex`, `PlainRegex`, `FinRegex`):**
   - `ERegExp α`: full extended regular expressions over `{∅, ε, a, ∪, ·, *, ∩, ¬}` with
     AST size `erSize`, negation depth `negDepth`, and algebraic identities (`¬(¬E) ≡ E`, De Morgan).
   - `SFRegex α`: star-free (`¬`-only, zero `*`) fragment over `{∅, ε, a, ∪, ·, ¬}` together with
     derived intersection `sfInter`, `Σ* = ¬∅`, `Σ+ = ¬ε`, finite powers `sfPow`, and forbidden-symbol
     patterns `noChar`.
   - `PlainRegex α`: ordinary `{∪, ·, *}` expressions (`negDepth = 0`).
   - `FinRegex α`: finite `{∪, ·}` expressions (`negDepth = 0`, zero `*`, bounded word length
     `finRegex_mem_length_le`).
   - Language-preserving embeddings between fragments (`toPlain`, `toSF`, `toER`).
3. **Level-indexed and fixed-alphabet encodings (`SM73Alpha K`, `FiveSym`, `compileToFive`):**
   - `SM73Alpha K`: binary data symbols `{b0, b1}` plus explicit level-`j` markers `mark j` (`j < K`).
   - `FiveSym`: fixed 5-symbol alphabet `{b0, b1, sep, m0, tag}` independent of `K`, with prefix-free
     encoding `encodeAlphaWord`, bad-marker detector `badMarkerRegex`, and linear-overhead
     universality-preserving compiler `compileToFive`.
4. **Power-tower function `tower k m` and iterated yardstick strings (`frame`, `yardstickStr`):**
   - `tower 0 m = m`, `tower (k + 1) m = 2 ^ (tower k m)`, monotonicity and tower-shift laws.
   - Binary counter carry-chain invariants (`carryBit`, `testBit_succ_eq_xor`, `all_bits_true_iff_last`).
   - Recursive ruler/counter frame `frame K m k hk leaf` and unique level-`k` yardstick string
     `yardstickStr K m k hk` of proved length `≥ tower k m` (in particular `≥ tower k 1` and
     `≥ tower k n`).
-/

namespace PNP.SM73ExtendedRegexCore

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

/-- Concatenation distributes over set union on the right. -/
theorem langConcat_union_right {α : Type*} (L₁ L₂ L₃ : Set (List α)) :
    langConcat L₁ (L₂ ∪ L₃) = langConcat L₁ L₂ ∪ langConcat L₁ L₃ := by
  ext w
  constructor
  · rintro ⟨u, v, hu, hv | hv, rfl⟩
    · exact Or.inl ⟨u, v, hu, hv, rfl⟩
    · exact Or.inr ⟨u, v, hu, hv, rfl⟩
  · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨u, v, hu, hv, rfl⟩)
    · exact ⟨u, v, hu, Or.inl hv, rfl⟩
    · exact ⟨u, v, hu, Or.inr hv, rfl⟩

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

/-- Exponent addition law `L^(m + n) = L^m · L^n`. -/
theorem langPow_add {α : Type*} (L : Set (List α)) (m n : ℕ) :
    langPow L (m + n) = langConcat (langPow L m) (langPow L n) := by
  induction m with
  | zero => simp only [Nat.zero_add, langPow, langConcat_nil_left]
  | succ m ih => rw [Nat.succ_add, langPow, ih, langPow, langConcat_assoc]

/-- If every word in `L` has length `1`, then every word in `L^n` has length `n`. -/
theorem langPow_len_one {α : Type*} {L : Set (List α)}
    (hL : ∀ u ∈ L, u.length = 1) : ∀ {n : ℕ} {w : List α}, w ∈ langPow L n → w.length = n := by
  intro n
  induction n with
  | zero =>
      intro w hw
      rw [langPow, Set.mem_singleton_iff] at hw
      subst hw
      rfl
  | succ n ih =>
      intro w hw
      rcases hw with ⟨u, v, hu, hv, rfl⟩
      rw [List.length_append, hL u hu, ih hv]
      omega

/-- If `L` consists of single-character words `{[a] | P a}`, then `w ∈ L^n` iff `w.length = n`
and every character in `w` satisfies `P`. -/
theorem langPow_pred_char {α : Type*} (P : α → Prop) (n : ℕ) (w : List α) :
    w ∈ langPow { u | ∃ a, P a ∧ u = [a] } n ↔ w.length = n ∧ ∀ a ∈ w, P a := by
  induction n generalizing w with
  | zero =>
      simp only [langPow, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact ⟨rfl, fun _ ha => by cases ha⟩
      · rintro ⟨hl, _⟩
        exact List.eq_nil_of_length_eq_zero hl
  | succ n ih =>
      constructor
      · rintro ⟨u, v, ⟨a, ha, rfl⟩, hv, rfl⟩
        obtain ⟨hlen, hP⟩ := (ih v).mp hv
        refine ⟨by simp [hlen], fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hbv
        · exact ha
        · exact hP b hbv
      · rintro ⟨hlen, hP⟩
        cases w with
        | nil => simp at hlen
        | cons a v =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            refine ⟨[a], v, ⟨a, hP a List.mem_cons_self, rfl⟩, ?_, rfl⟩
            exact (ih v).mpr ⟨hlen, fun b hb => hP b (List.mem_cons_of_mem a hb)⟩

/-- If `L` consists of single-character words `{[a] | P a}`, then `w ∈ L*` iff every character
in `w` satisfies `P`. -/
theorem langStar_pred_char {α : Type*} (P : α → Prop) (w : List α) :
    w ∈ langStar { u | ∃ a, P a ∧ u = [a] } ↔ ∀ a ∈ w, P a := by
  constructor
  · rintro ⟨n, hn⟩
    exact ((langPow_pred_char P n w).mp hn).2
  · intro hw
    exact ⟨w.length, (langPow_pred_char P w.length w).mpr ⟨rfl, hw⟩⟩

/-- Every word in `langPow L n` decomposes if every word in `L` has length bounded by `B`. -/
theorem langPow_length_le {α : Type*} {L : Set (List α)} {B : ℕ}
    (hL : ∀ u ∈ L, u.length ≤ B) : ∀ {n : ℕ} {w : List α}, w ∈ langPow L n → w.length ≤ n * B := by
  intro n
  induction n with
  | zero =>
      intro w hw
      rw [langPow, Set.mem_singleton_iff] at hw
      subst hw
      simp
  | succ n ih =>
      intro w hw
      rcases hw with ⟨u, v, hu, hv, rfl⟩
      rw [List.length_append, Nat.succ_mul]
      have hu' := hL u hu
      have hv' := ih hv
      omega

/-- Concatenation of two words in `langStar L` stays in `langStar L`. -/
theorem append_mem_langStar {α : Type*} {L : Set (List α)} {u v : List α}
    (hu : u ∈ langStar L) (hv : v ∈ langStar L) : u ++ v ∈ langStar L := by
  rcases hu with ⟨m, hm⟩
  rcases hv with ⟨n, hn⟩
  exact ⟨m + n, (langPow_add L m n).symm ▸ ⟨u, v, hm, hn, rfl⟩⟩

/-! ## Section 2: Extended, Star-Free, Plain, and Finite Regular Expressions -/

/-- Extended regular expressions (`ERegExp α`) over `{∅, ε, a, ∪, ·, *, ∩, ¬}`. -/
inductive ERegExp (α : Type*) : Type _ where
  | empty : ERegExp α
  | epsilon : ERegExp α
  | char : α → ERegExp α
  | union : ERegExp α → ERegExp α → ERegExp α
  | concat : ERegExp α → ERegExp α → ERegExp α
  | star : ERegExp α → ERegExp α
  | inter : ERegExp α → ERegExp α → ERegExp α
  | compl : ERegExp α → ERegExp α
  deriving DecidableEq, Repr

/-- Star-free regular expressions (`SFRegex α`) over `{∅, ε, a, ∪, ·, ¬}` (zero Kleene star). -/
inductive SFRegex (α : Type*) : Type _ where
  | empty : SFRegex α
  | epsilon : SFRegex α
  | char : α → SFRegex α
  | union : SFRegex α → SFRegex α → SFRegex α
  | concat : SFRegex α → SFRegex α → SFRegex α
  | compl : SFRegex α → SFRegex α
  deriving DecidableEq, Repr

/-- Ordinary plain regular expressions (`PlainRegex α`) over `{∅, ε, a, ∪, ·, *}` (zero `¬`). -/
inductive PlainRegex (α : Type*) : Type _ where
  | empty : PlainRegex α
  | epsilon : PlainRegex α
  | char : α → PlainRegex α
  | union : PlainRegex α → PlainRegex α → PlainRegex α
  | concat : PlainRegex α → PlainRegex α → PlainRegex α
  | star : PlainRegex α → PlainRegex α
  deriving DecidableEq, Repr

/-- Finite regular expressions (`FinRegex α`) over `{∅, ε, a, ∪, ·}` (zero `¬`, zero `*`). -/
inductive FinRegex (α : Type*) : Type _ where
  | empty : FinRegex α
  | epsilon : FinRegex α
  | char : α → FinRegex α
  | union : FinRegex α → FinRegex α → FinRegex α
  | concat : FinRegex α → FinRegex α → FinRegex α
  deriving DecidableEq, Repr

/-- Language semantics of `ERegExp α` over `List α`. -/
def ERegExp.lang {α : Type*} : ERegExp α → Set (List α)
  | .empty => ∅
  | .epsilon => {[]}
  | .char a => {[a]}
  | .union e₁ e₂ => e₁.lang ∪ e₂.lang
  | .concat e₁ e₂ => langConcat e₁.lang e₂.lang
  | .star e => langStar e.lang
  | .inter e₁ e₂ => e₁.lang ∩ e₂.lang
  | .compl e => (e.lang)ᶜ

/-- Syntactic AST node size `erSize` of an `ERegExp α`. -/
def ERegExp.erSize {α : Type*} : ERegExp α → ℕ
  | .empty => 1
  | .epsilon => 1
  | .char _ => 1
  | .union e₁ e₂ => 1 + e₁.erSize + e₂.erSize
  | .concat e₁ e₂ => 1 + e₁.erSize + e₂.erSize
  | .star e => 1 + e.erSize
  | .inter e₁ e₂ => 1 + e₁.erSize + e₂.erSize
  | .compl e => 1 + e.erSize

/-- Maximum nesting depth of complementation (`¬`) in an `ERegExp α`. -/
def ERegExp.negDepth {α : Type*} : ERegExp α → ℕ
  | .empty => 0
  | .epsilon => 0
  | .char _ => 0
  | .union e₁ e₂ => max e₁.negDepth e₂.negDepth
  | .concat e₁ e₂ => max e₁.negDepth e₂.negDepth
  | .star e => e.negDepth
  | .inter e₁ e₂ => max e₁.negDepth e₂.negDepth
  | .compl e => e.negDepth + 1

/-- Language semantics of `SFRegex α` over `List α`. -/
def SFRegex.lang {α : Type*} : SFRegex α → Set (List α)
  | .empty => ∅
  | .epsilon => {[]}
  | .char a => {[a]}
  | .union e₁ e₂ => e₁.lang ∪ e₂.lang
  | .concat e₁ e₂ => langConcat e₁.lang e₂.lang
  | .compl e => (e.lang)ᶜ

/-- Syntactic AST node size `size` of an `SFRegex α`. -/
def SFRegex.size {α : Type*} : SFRegex α → ℕ
  | .empty => 1
  | .epsilon => 1
  | .char _ => 1
  | .union e₁ e₂ => 1 + e₁.size + e₂.size
  | .concat e₁ e₂ => 1 + e₁.size + e₂.size
  | .compl e => 1 + e.size

/-- Maximum nesting depth of complementation (`¬`) in an `SFRegex α`. -/
def SFRegex.negDepth {α : Type*} : SFRegex α → ℕ
  | .empty => 0
  | .epsilon => 0
  | .char _ => 0
  | .union e₁ e₂ => max e₁.negDepth e₂.negDepth
  | .concat e₁ e₂ => max e₁.negDepth e₂.negDepth
  | .compl e => e.negDepth + 1

/-- Language semantics of `PlainRegex α` over `List α`. -/
def PlainRegex.lang {α : Type*} : PlainRegex α → Set (List α)
  | .empty => ∅
  | .epsilon => {[]}
  | .char a => {[a]}
  | .union e₁ e₂ => e₁.lang ∪ e₂.lang
  | .concat e₁ e₂ => langConcat e₁.lang e₂.lang
  | .star e => langStar e.lang

/-- Syntactic AST node size `size` of a `PlainRegex α`. -/
def PlainRegex.size {α : Type*} : PlainRegex α → ℕ
  | .empty => 1
  | .epsilon => 1
  | .char _ => 1
  | .union e₁ e₂ => 1 + e₁.size + e₂.size
  | .concat e₁ e₂ => 1 + e₁.size + e₂.size
  | .star e => 1 + e.size

/-- Language semantics of `FinRegex α` over `List α`. -/
def FinRegex.lang {α : Type*} : FinRegex α → Set (List α)
  | .empty => ∅
  | .epsilon => {[]}
  | .char a => {[a]}
  | .union e₁ e₂ => e₁.lang ∪ e₂.lang
  | .concat e₁ e₂ => langConcat e₁.lang e₂.lang

/-- Syntactic AST node size `size` of a `FinRegex α`. -/
def FinRegex.size {α : Type*} : FinRegex α → ℕ
  | .empty => 1
  | .epsilon => 1
  | .char _ => 1
  | .union e₁ e₂ => 1 + e₁.size + e₂.size
  | .concat e₁ e₂ => 1 + e₁.size + e₂.size

/-- Embed a `FinRegex α` into `PlainRegex α`. -/
def FinRegex.toPlain {α : Type*} : FinRegex α → PlainRegex α
  | .empty => .empty
  | .epsilon => .epsilon
  | .char a => .char a
  | .union e₁ e₂ => .union e₁.toPlain e₂.toPlain
  | .concat e₁ e₂ => .concat e₁.toPlain e₂.toPlain

/-- Embed a `FinRegex α` into `SFRegex α`. -/
def FinRegex.toSF {α : Type*} : FinRegex α → SFRegex α
  | .empty => .empty
  | .epsilon => .epsilon
  | .char a => .char a
  | .union e₁ e₂ => .union e₁.toSF e₂.toSF
  | .concat e₁ e₂ => .concat e₁.toSF e₂.toSF

/-- Embed a `PlainRegex α` into `ERegExp α`. -/
def PlainRegex.toER {α : Type*} : PlainRegex α → ERegExp α
  | .empty => .empty
  | .epsilon => .epsilon
  | .char a => .char a
  | .union e₁ e₂ => .union e₁.toER e₂.toER
  | .concat e₁ e₂ => .concat e₁.toER e₂.toER
  | .star e => .star e.toER

/-- Embed an `SFRegex α` into `ERegExp α`. -/
def SFRegex.toER {α : Type*} : SFRegex α → ERegExp α
  | .empty => .empty
  | .epsilon => .epsilon
  | .char a => .char a
  | .union e₁ e₂ => .union e₁.toER e₂.toER
  | .concat e₁ e₂ => .concat e₁.toER e₂.toER
  | .compl e => .compl e.toER

/-- `FinRegex.toPlain` preserves language semantics, size, and zero negation depth. -/
theorem FinRegex.toPlain_spec {α : Type*} (e : FinRegex α) :
    e.toPlain.lang = e.lang ∧ e.toPlain.size = e.size := by
  induction e with
  | empty => exact ⟨rfl, rfl⟩
  | epsilon => exact ⟨rfl, rfl⟩
  | char a => exact ⟨rfl, rfl⟩
  | union e₁ e₂ ih₁ ih₂ =>
      simp [FinRegex.toPlain, PlainRegex.lang, FinRegex.lang, PlainRegex.size, FinRegex.size,
        ih₁.1, ih₁.2, ih₂.1, ih₂.2]
  | concat e₁ e₂ ih₁ ih₂ =>
      simp [FinRegex.toPlain, PlainRegex.lang, FinRegex.lang, PlainRegex.size, FinRegex.size,
        ih₁.1, ih₁.2, ih₂.1, ih₂.2]

/-- `FinRegex.toSF` preserves language semantics, size, and has negation depth `0`. -/
theorem FinRegex.toSF_spec {α : Type*} (e : FinRegex α) :
    e.toSF.lang = e.lang ∧ e.toSF.size = e.size ∧ e.toSF.negDepth = 0 := by
  induction e with
  | empty => exact ⟨rfl, rfl, rfl⟩
  | epsilon => exact ⟨rfl, rfl, rfl⟩
  | char a => exact ⟨rfl, rfl, rfl⟩
  | union e₁ e₂ ih₁ ih₂ =>
      simp [FinRegex.toSF, SFRegex.lang, FinRegex.lang, SFRegex.size, FinRegex.size,
        SFRegex.negDepth, ih₁.1, ih₁.2.1, ih₁.2.2, ih₂.1, ih₂.2.1, ih₂.2.2]
  | concat e₁ e₂ ih₁ ih₂ =>
      simp [FinRegex.toSF, SFRegex.lang, FinRegex.lang, SFRegex.size, FinRegex.size,
        SFRegex.negDepth, ih₁.1, ih₁.2.1, ih₁.2.2, ih₂.1, ih₂.2.1, ih₂.2.2]

/-- `PlainRegex.toER` preserves language semantics, AST size, and has negation depth `0`. -/
theorem PlainRegex.toER_spec {α : Type*} (e : PlainRegex α) :
    e.toER.lang = e.lang ∧ e.toER.erSize = e.size ∧ e.toER.negDepth = 0 := by
  induction e with
  | empty => exact ⟨rfl, rfl, rfl⟩
  | epsilon => exact ⟨rfl, rfl, rfl⟩
  | char a => exact ⟨rfl, rfl, rfl⟩
  | union e₁ e₂ ih₁ ih₂ =>
      simp [PlainRegex.toER, ERegExp.lang, PlainRegex.lang, ERegExp.erSize, PlainRegex.size,
        ERegExp.negDepth, ih₁.1, ih₁.2.1, ih₁.2.2, ih₂.1, ih₂.2.1, ih₂.2.2]
  | concat e₁ e₂ ih₁ ih₂ =>
      simp [PlainRegex.toER, ERegExp.lang, PlainRegex.lang, ERegExp.erSize, PlainRegex.size,
        ERegExp.negDepth, ih₁.1, ih₁.2.1, ih₁.2.2, ih₂.1, ih₂.2.1, ih₂.2.2]
  | star e ih =>
      simp [PlainRegex.toER, ERegExp.lang, PlainRegex.lang, ERegExp.erSize, PlainRegex.size,
        ERegExp.negDepth, ih.1, ih.2.1, ih.2.2]

/-- `SFRegex.toER` preserves language semantics, AST size, and negation depth. -/
theorem SFRegex.toER_spec {α : Type*} (e : SFRegex α) :
    e.toER.lang = e.lang ∧ e.toER.erSize = e.size ∧ e.toER.negDepth = e.negDepth := by
  induction e with
  | empty => exact ⟨rfl, rfl, rfl⟩
  | epsilon => exact ⟨rfl, rfl, rfl⟩
  | char a => exact ⟨rfl, rfl, rfl⟩
  | union e₁ e₂ ih₁ ih₂ =>
      simp [SFRegex.toER, ERegExp.lang, SFRegex.lang, ERegExp.erSize, SFRegex.size,
        ERegExp.negDepth, SFRegex.negDepth, ih₁.1, ih₁.2.1, ih₁.2.2, ih₂.1, ih₂.2.1, ih₂.2.2]
  | concat e₁ e₂ ih₁ ih₂ =>
      simp [SFRegex.toER, ERegExp.lang, SFRegex.lang, ERegExp.erSize, SFRegex.size,
        ERegExp.negDepth, SFRegex.negDepth, ih₁.1, ih₁.2.1, ih₁.2.2, ih₂.1, ih₂.2.1, ih₂.2.2]
  | compl e ih =>
      simp [SFRegex.toER, ERegExp.lang, SFRegex.lang, ERegExp.erSize, SFRegex.size,
        ERegExp.negDepth, SFRegex.negDepth, ih.1, ih.2.1, ih.2.2]

/-- Double complementation identity on `ERegExp`: `¬(¬E) ≡ E`. -/
@[simp] theorem ERegExp.compl_compl_lang {α : Type*} (e : ERegExp α) :
    (ERegExp.compl (.compl e)).lang = e.lang := by
  simp [ERegExp.lang, compl_compl]

/-- De Morgan intersection identity on `ERegExp`: `¬(E₁ ∪ E₂) ≡ ¬E₁ ∩ ¬E₂`. -/
theorem ERegExp.deMorgan_union_lang {α : Type*} (e₁ e₂ : ERegExp α) :
    (ERegExp.compl (.union e₁ e₂)).lang = (ERegExp.inter (.compl e₁) (.compl e₂)).lang := by
  simp [ERegExp.lang, Set.compl_union]

/-- De Morgan union identity on `ERegExp`: `¬(E₁ ∩ E₂) ≡ ¬E₁ ∪ ¬E₂`. -/
theorem ERegExp.deMorgan_inter_lang {α : Type*} (e₁ e₂ : ERegExp α) :
    (ERegExp.compl (.inter e₁ e₂)).lang = (ERegExp.union (.compl e₁) (.compl e₂)).lang := by
  simp [ERegExp.lang, Set.compl_inter]

/-- `Σ^*` identity on `ERegExp`: `¬∅ ≡ Σ^*`. -/
@[simp] theorem ERegExp.compl_empty_lang {α : Type*} :
    (ERegExp.compl (.empty : ERegExp α)).lang = Set.univ := by
  simp [ERegExp.lang]

/-- Positive AST size for `ERegExp`. -/
theorem ERegExp.erSize_pos {α : Type*} (e : ERegExp α) : 1 ≤ e.erSize := by
  cases e <;> simp [ERegExp.erSize] <;> omega

/-- Positive AST size for `SFRegex`. -/
theorem SFRegex.size_pos {α : Type*} (e : SFRegex α) : 1 ≤ e.size := by
  cases e <;> simp [SFRegex.size] <;> omega

/-- Positive AST size for `PlainRegex`. -/
theorem PlainRegex.size_pos {α : Type*} (e : PlainRegex α) : 1 ≤ e.size := by
  cases e <;> simp [PlainRegex.size] <;> omega

/-- Positive AST size for `FinRegex`. -/
theorem FinRegex.size_pos {α : Type*} (e : FinRegex α) : 1 ≤ e.size := by
  cases e <;> simp [FinRegex.size] <;> omega

/-- Double complementation identity on `SFRegex`: `¬(¬E) ≡ E`. -/
@[simp] theorem SFRegex.compl_compl_lang {α : Type*} (e : SFRegex α) :
    (SFRegex.compl (.compl e)).lang = e.lang := by
  simp [SFRegex.lang, compl_compl]

/-- Every word accepted by a `FinRegex` has length at most its AST size. -/
theorem finRegex_mem_length_le {α : Type*} {e : FinRegex α} {w : List α}
    (hw : w ∈ e.lang) : w.length ≤ e.size := by
  induction e generalizing w with
  | empty => simp [FinRegex.lang] at hw
  | epsilon =>
      simp only [FinRegex.lang, Set.mem_singleton_iff] at hw
      subst hw
      simp [FinRegex.size]
  | char a =>
      simp only [FinRegex.lang, Set.mem_singleton_iff] at hw
      subst hw
      simp [FinRegex.size]
  | union e₁ e₂ ih₁ ih₂ =>
      rcases hw with h₁ | h₂
      · exact le_trans (ih₁ h₁) (by simp only [FinRegex.size]; omega)
      · exact le_trans (ih₂ h₂) (by simp only [FinRegex.size]; omega)
  | concat e₁ e₂ ih₁ ih₂ =>
      rcases hw with ⟨u, v, hu, hv, rfl⟩
      rw [List.length_append]
      have h₁ := ih₁ hu
      have h₂ := ih₂ hv
      simp only [FinRegex.size]
      omega

/-- Derived star-free `Σ* = ¬∅`. -/
def SFRegex.sigmaStar {α : Type*} : SFRegex α := .compl .empty

/-- Derived star-free `Σ+ = ¬ε` (all nonempty words). -/
def SFRegex.sigmaPlus {α : Type*} : SFRegex α := .compl .epsilon

/-- Derived star-free intersection `E₁ ∩ E₂ = ¬(¬E₁ ∪ ¬E₂)`. -/
def SFRegex.sfInter {α : Type*} (e₁ e₂ : SFRegex α) : SFRegex α :=
  .compl (.union (.compl e₁) (.compl e₂))

/-- Language of `SFRegex.sigmaStar` is `Set.univ`. -/
@[simp] theorem SFRegex.sigmaStar_lang {α : Type*} :
    (SFRegex.sigmaStar : SFRegex α).lang = Set.univ := by
  simp [SFRegex.sigmaStar, SFRegex.lang]

/-- Size and negation depth of `SFRegex.sigmaStar`. -/
@[simp] theorem SFRegex.sigmaStar_metrics {α : Type*} :
    (SFRegex.sigmaStar : SFRegex α).size = 2 ∧
      (SFRegex.sigmaStar : SFRegex α).negDepth = 1 :=
  ⟨rfl, rfl⟩

/-- Language of `SFRegex.sigmaPlus` is the set of nonempty words `{w | w ≠ []}`. -/
@[simp] theorem SFRegex.sigmaPlus_lang {α : Type*} :
    (SFRegex.sigmaPlus : SFRegex α).lang = { w : List α | w ≠ [] } := by
  ext w
  simp [SFRegex.sigmaPlus, SFRegex.lang]

/-- Size and negation depth of `SFRegex.sigmaPlus`. -/
@[simp] theorem SFRegex.sigmaPlus_metrics {α : Type*} :
    (SFRegex.sigmaPlus : SFRegex α).size = 2 ∧
      (SFRegex.sigmaPlus : SFRegex α).negDepth = 1 :=
  ⟨rfl, rfl⟩

/-- Language of `SFRegex.sfInter` is `e₁.lang ∩ e₂.lang`. -/
@[simp] theorem SFRegex.sfInter_lang {α : Type*} (e₁ e₂ : SFRegex α) :
    (SFRegex.sfInter e₁ e₂).lang = e₁.lang ∩ e₂.lang := by
  ext w
  simp [SFRegex.sfInter, SFRegex.lang]

/-- AST size of `SFRegex.sfInter`. -/
@[simp] theorem SFRegex.sfInter_size {α : Type*} (e₁ e₂ : SFRegex α) :
    (SFRegex.sfInter e₁ e₂).size = 4 + e₁.size + e₂.size := by
  simp [SFRegex.sfInter, SFRegex.size]
  omega

/-- Negation depth of `SFRegex.sfInter`. -/
@[simp] theorem SFRegex.sfInter_negDepth {α : Type*} (e₁ e₂ : SFRegex α) :
    (SFRegex.sfInter e₁ e₂).negDepth = max e₁.negDepth e₂.negDepth + 2 := by
  simp [SFRegex.sfInter, SFRegex.negDepth]

/-- Disjunction of a list of star-free regular expressions. -/
def SFRegex.unionList {α : Type*} : List (SFRegex α) → SFRegex α
  | [] => .empty
  | [e] => e
  | e :: es => .union e (unionList es)

/-- Membership in `(SFRegex.unionList es).lang`. -/
theorem SFRegex.mem_unionList_lang {α : Type*} {es : List (SFRegex α)} {w : List α} :
    w ∈ (SFRegex.unionList es).lang ↔ ∃ e ∈ es, w ∈ e.lang := by
  induction es with
  | nil => simp [SFRegex.unionList, SFRegex.lang]
  | cons e es ih =>
      cases es with
      | nil => simp [SFRegex.unionList]
      | cons e' es' =>
          simp only [SFRegex.unionList, SFRegex.lang, Set.mem_union, ih, List.mem_cons]
          constructor
          · rintro (h | ⟨f, hf, hw⟩)
            · exact ⟨e, Or.inl rfl, h⟩
            · exact ⟨f, Or.inr hf, hw⟩
          · rintro ⟨f, rfl | hf, hw⟩
            · exact Or.inl hw
            · exact Or.inr ⟨f, hf, hw⟩

/-- AST size bound for `SFRegex.unionList`. -/
theorem SFRegex.unionList_size_le {α : Type*} {es : List (SFRegex α)} {B : ℕ}
    (hB : ∀ e ∈ es, e.size ≤ B) : (SFRegex.unionList es).size ≤ es.length * (B + 1) + 1 := by
  induction es with
  | nil => simp [SFRegex.unionList, SFRegex.size]
  | cons e es ih =>
      cases es with
      | nil =>
          simp only [SFRegex.unionList, List.length_singleton, Nat.one_mul]
          have := hB e List.mem_cons_self
          omega
      | cons e' es' =>
          have he := hB e List.mem_cons_self
          have ih' := ih (fun f hf => hB f (List.mem_cons_of_mem e hf))
          simp only [SFRegex.unionList, SFRegex.size, List.length_cons] at ih' ⊢
          nlinarith

/-- Negation depth bound for `SFRegex.unionList`. -/
theorem SFRegex.unionList_negDepth_le {α : Type*} {es : List (SFRegex α)} {D : ℕ}
    (hD : ∀ e ∈ es, e.negDepth ≤ D) : (SFRegex.unionList es).negDepth ≤ D := by
  induction es with
  | nil => simp [SFRegex.unionList, SFRegex.negDepth]
  | cons e es ih =>
      cases es with
      | nil => exact hD e List.mem_cons_self
      | cons e' es' =>
          simp only [SFRegex.unionList, SFRegex.negDepth]
          exact max_le (hD e List.mem_cons_self) (ih fun f hf => hD f (List.mem_cons_of_mem e hf))

/-- Exact word matcher in `SFRegex α`. -/
def SFRegex.exactWord {α : Type*} : List α → SFRegex α
  | [] => .epsilon
  | [a] => .char a
  | a :: w => .concat (.char a) (exactWord w)

/-- `(SFRegex.exactWord w).lang = {w}`. -/
@[simp] theorem SFRegex.exactWord_lang {α : Type*} (w : List α) :
    (SFRegex.exactWord w).lang = {w} := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons b w' =>
          simp only [SFRegex.exactWord, SFRegex.lang, ih]
          ext u
          simp [langConcat]

/-- AST size of `SFRegex.exactWord`. -/
theorem SFRegex.exactWord_size_le {α : Type*} (w : List α) :
    (SFRegex.exactWord w).size ≤ 2 * w.length + 1 := by
  induction w with
  | nil => simp [SFRegex.exactWord, SFRegex.size]
  | cons a w ih =>
      cases w with
      | nil => simp [SFRegex.exactWord, SFRegex.size]
      | cons b w' =>
          simp only [SFRegex.exactWord, SFRegex.size, List.length_cons] at ih ⊢
          omega

/-- `SFRegex.exactWord` has negation depth `0`. -/
@[simp] theorem SFRegex.exactWord_negDepth {α : Type*} (w : List α) :
    (SFRegex.exactWord w).negDepth = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons b w' => simp [SFRegex.exactWord, SFRegex.negDepth, ih]

/-- Finite concatenation power `e^n` in `SFRegex α`. -/
def SFRegex.pow {α : Type*} (e : SFRegex α) : ℕ → SFRegex α
  | 0 => .epsilon
  | n + 1 => .concat e (pow e n)

/-- `(SFRegex.pow e n).lang = langPow e.lang n`. -/
@[simp] theorem SFRegex.pow_lang {α : Type*} (e : SFRegex α) (n : ℕ) :
    (SFRegex.pow e n).lang = langPow e.lang n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SFRegex.pow, SFRegex.lang, langPow, ih]

/-- Size of `SFRegex.pow e n`. -/
theorem SFRegex.pow_size_le {α : Type*} (e : SFRegex α) (n : ℕ) :
    (SFRegex.pow e n).size ≤ n * (e.size + 1) + 1 := by
  induction n with
  | zero => simp [SFRegex.pow, SFRegex.size]
  | succ n ih =>
      simp only [SFRegex.pow, SFRegex.size]
      nlinarith

/-- Negation depth of `SFRegex.pow e n`. -/
theorem SFRegex.pow_negDepth {α : Type*} (e : SFRegex α) (n : ℕ) :
    (SFRegex.pow e n).negDepth ≤ e.negDepth := by
  induction n with
  | zero => simp [SFRegex.pow, SFRegex.negDepth]
  | succ n ih => simp [SFRegex.pow, SFRegex.negDepth, ih]

/-- Star-free regex matching all words NOT containing symbol `c`. -/
def SFRegex.noChar {α : Type*} (c : α) : SFRegex α :=
  .compl (.concat SFRegex.sigmaStar (.concat (.char c) SFRegex.sigmaStar))

/-- `w ∈ (SFRegex.noChar c).lang ↔ c ∉ w`. -/
@[simp] theorem SFRegex.noChar_lang {α : Type*} (c : α) (w : List α) :
    w ∈ (SFRegex.noChar c).lang ↔ c ∉ w := by
  simp only [SFRegex.noChar, SFRegex.lang, Set.mem_compl_iff, mem_langConcat,
    SFRegex.sigmaStar_lang, Set.mem_univ, true_and]
  constructor
  · intro h hmem
    rcases List.append_of_mem hmem with ⟨u, v, rfl⟩
    exact h ⟨u, c :: v, ⟨[c], v, rfl, rfl⟩, rfl⟩
  · rintro h ⟨u, _, ⟨x, t, hx, rfl⟩, rfl⟩
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact h (by simp)

/-- Size and negation depth of `SFRegex.noChar c`. -/
@[simp] theorem SFRegex.noChar_metrics {α : Type*} (c : α) :
    (SFRegex.noChar c).size = 8 ∧ (SFRegex.noChar c).negDepth = 2 := by
  simp [SFRegex.noChar, SFRegex.size, SFRegex.negDepth, SFRegex.sigmaStar]

/-- Star-free regex matching all words NOT containing any symbol in `forbidden`. -/
def SFRegex.noChars {α : Type*} (forbidden : List α) : SFRegex α :=
  .compl (.concat SFRegex.sigmaStar
    (.concat (SFRegex.unionList (forbidden.map SFRegex.char)) SFRegex.sigmaStar))

/-- `w ∈ (SFRegex.noChars forbidden).lang ↔ ∀ c ∈ forbidden, c ∉ w`. -/
theorem SFRegex.noChars_lang {α : Type*} (forbidden : List α) (w : List α) :
    w ∈ (SFRegex.noChars forbidden).lang ↔ ∀ c ∈ forbidden, c ∉ w := by
  simp only [SFRegex.noChars, SFRegex.lang, Set.mem_compl_iff, mem_langConcat,
    SFRegex.sigmaStar_lang, Set.mem_univ, true_and, SFRegex.mem_unionList_lang,
    List.mem_map]
  constructor
  · intro h c hc hmem
    rcases List.append_of_mem hmem with ⟨u, v, rfl⟩
    exact h ⟨u, c :: v, ⟨[c], v, ⟨.char c, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro h ⟨u, _, ⟨x, v, ⟨e, ⟨c, hc, rfl⟩, hu⟩, rfl⟩, rfl⟩
    simp only [SFRegex.lang, Set.mem_singleton_iff] at hu
    subst hu
    exact h c hc (by simp)

/-- Size bound for `SFRegex.noChars forbidden`. -/
theorem SFRegex.noChars_size_le {α : Type*} (forbidden : List α) :
    (SFRegex.noChars forbidden).size ≤ 2 * forbidden.length + 9 := by
  have hun : (SFRegex.unionList (forbidden.map SFRegex.char)).size ≤
      2 * forbidden.length + 1 := by
    have h := SFRegex.unionList_size_le (es := forbidden.map SFRegex.char) (B := 1)
      (fun e he => by rcases List.mem_map.mp he with ⟨c, _, rfl⟩; simp [SFRegex.size])
    rw [List.length_map] at h
    omega
  simp only [SFRegex.noChars, SFRegex.size, SFRegex.sigmaStar_metrics]
  omega

/-- Negation depth of `SFRegex.noChars forbidden` is at most `2`. -/
theorem SFRegex.noChars_negDepth_le {α : Type*} (forbidden : List α) :
    (SFRegex.noChars forbidden).negDepth ≤ 2 := by
  have hun : (SFRegex.unionList (forbidden.map SFRegex.char)).negDepth ≤ 0 :=
    SFRegex.unionList_negDepth_le (fun e he => by
      rcases List.mem_map.mp he with ⟨c, _, rfl⟩; rfl)
  simp only [SFRegex.noChars, SFRegex.negDepth, SFRegex.sigmaStar_metrics]
  omega

/-- Helper: finite union of `FinRegex α`. -/
def FinRegex.unionList {α : Type*} : List (FinRegex α) → FinRegex α
  | [] => .empty
  | [e] => e
  | e :: es => .union e (unionList es)

/-- Membership in `(FinRegex.unionList es).lang`. -/
theorem FinRegex.mem_unionList_lang {α : Type*} {es : List (FinRegex α)} {w : List α} :
    w ∈ (FinRegex.unionList es).lang ↔ ∃ e ∈ es, w ∈ e.lang := by
  induction es with
  | nil => simp [FinRegex.unionList, FinRegex.lang]
  | cons e es ih =>
      cases es with
      | nil => simp [FinRegex.unionList]
      | cons e' es' =>
          simp only [FinRegex.unionList, FinRegex.lang, Set.mem_union, ih, List.mem_cons]
          constructor
          · rintro (h | ⟨f, hf, hw⟩)
            · exact ⟨e, Or.inl rfl, h⟩
            · exact ⟨f, Or.inr hf, hw⟩
          · rintro ⟨f, rfl | hf, hw⟩
            · exact Or.inl hw
            · exact Or.inr ⟨f, hf, hw⟩

/-- AST size bound for `FinRegex.unionList`. -/
theorem FinRegex.unionList_size_le {α : Type*} {es : List (FinRegex α)} {B : ℕ}
    (hB : ∀ e ∈ es, e.size ≤ B) : (FinRegex.unionList es).size ≤ es.length * (B + 1) + 1 := by
  induction es with
  | nil => simp [FinRegex.unionList, FinRegex.size]
  | cons e es ih =>
      cases es with
      | nil =>
          simp only [FinRegex.unionList, List.length_singleton, Nat.one_mul]
          have := hB e List.mem_cons_self
          omega
      | cons e' es' =>
          have he := hB e List.mem_cons_self
          have ih' := ih (fun f hf => hB f (List.mem_cons_of_mem e hf))
          simp only [FinRegex.unionList, FinRegex.size, List.length_cons] at ih' ⊢
          nlinarith

/-- Finite concatenation of a list of `FinRegex α`. -/
def FinRegex.concatList {α : Type*} : List (FinRegex α) → FinRegex α
  | [] => .epsilon
  | [e] => e
  | e :: es => .concat e (concatList es)

/-- AST size bound for `FinRegex.concatList`. -/
theorem FinRegex.concatList_size_le {α : Type*} {es : List (FinRegex α)} {B : ℕ}
    (hB : ∀ e ∈ es, e.size ≤ B) : (FinRegex.concatList es).size ≤ es.length * (B + 1) + 1 := by
  induction es with
  | nil => simp [FinRegex.concatList, FinRegex.size]
  | cons e es ih =>
      cases es with
      | nil =>
          simp only [FinRegex.concatList, List.length_singleton, Nat.one_mul]
          have := hB e List.mem_cons_self
          omega
      | cons e' es' =>
          have he := hB e List.mem_cons_self
          have ih' := ih (fun f hf => hB f (List.mem_cons_of_mem e hf))
          simp only [FinRegex.concatList, FinRegex.size, List.length_cons] at ih' ⊢
          nlinarith

/-- `w ∈ (FinRegex.concatList es).lang` iff `w` splits across `es`. -/
theorem FinRegex.mem_concatList_lang {α : Type*} {es : List (FinRegex α)} {w : List α} :
    w ∈ (FinRegex.concatList es).lang ↔
      ∃ ws : List (List α), ws.length = es.length ∧ List.Forall₂ (· ∈ ·.lang) ws es ∧ ws.flatten = w := by
  induction es generalizing w with
  | nil =>
      simp only [FinRegex.concatList, FinRegex.lang, Set.mem_singleton_iff, List.length_nil]
      constructor
      · rintro rfl; exact ⟨[], rfl, List.Forall₂.nil, rfl⟩
      · rintro ⟨ws, hlen, _, rfl⟩
        cases ws with
        | nil => rfl
        | cons _ _ => simp at hlen
  | cons e es ih =>
      cases es with
      | nil =>
          simp only [FinRegex.concatList, List.length_singleton]
          constructor
          · intro hw
            exact ⟨[w], rfl, List.Forall₂.cons hw List.Forall₂.nil, by simp⟩
          · rintro ⟨ws, hlen, h2, rfl⟩
            rcases ws with _ | ⟨u, _ | _⟩ <;> simp at hlen
            cases h2 with
            | cons hu _ => simpa using hu
      | cons e' es' =>
          simp only [FinRegex.concatList, FinRegex.lang, mem_langConcat]
          constructor
          · rintro ⟨u, v, hu, hv, rfl⟩
            obtain ⟨ws, hlen, h2, rfl⟩ := ih.mp hv
            exact ⟨u :: ws, by simp [hlen], List.Forall₂.cons hu h2, by simp⟩
          · rintro ⟨ws, hlen, h2, rfl⟩
            cases h2 with
            | cons hu h2' =>
                refine ⟨_, _, hu, ih.mpr ⟨_, by simp_all, h2', rfl⟩, by simp⟩

/-- Decision problem predicates for regex fragments. -/
def ERegExpUniversality {α : Type*} (e : ERegExp α) : Prop := e.lang = Set.univ

/-- Equivalence problem for `ERegExp`. -/
def ERegExpEquivalence {α : Type*} (e₁ e₂ : ERegExp α) : Prop := e₁.lang = e₂.lang

/-- Universality problem for `SFRegex`. -/
def SFRegexUniversality {α : Type*} (e : SFRegex α) : Prop := e.lang = Set.univ

/-- Equivalence problem for `SFRegex`. -/
def SFRegexEquivalence {α : Type*} (e₁ e₂ : SFRegex α) : Prop := e₁.lang = e₂.lang

/-- Universality problem for `PlainRegex`. -/
def PlainRegexUniversality {α : Type*} (e : PlainRegex α) : Prop := e.lang = Set.univ

/-- Equivalence problem for `PlainRegex`. -/
def PlainRegexEquivalence {α : Type*} (e₁ e₂ : PlainRegex α) : Prop := e₁.lang = e₂.lang

/-- Inequivalence problem for `FinRegex`: `L(e₁) ≠ L(e₂)`. -/
def FinRegexInequiv {α : Type*} (e₁ e₂ : FinRegex α) : Prop := e₁.lang ≠ e₂.lang

/-! ## Section 3: Level-Indexed Alphabet, Fixed 5-Symbol Alphabet, and `compileToFive` -/

/-- Level-indexed alphabet `SM73Alpha K`: binary payload bits `{b0, b1}` plus `K` level
markers `mark j` (`#_0, ..., #_{K-1}`). -/
inductive SM73Alpha (K : ℕ) : Type where
  | b0 : SM73Alpha K
  | b1 : SM73Alpha K
  | mark : Fin K → SM73Alpha K
  deriving DecidableEq, Repr

/-- Equivalence `SM73Alpha K ≃ Option (Option (Fin K))` for `Fintype`. -/
def sm73AlphaEquiv (K : ℕ) : SM73Alpha K ≃ Option (Option (Fin K)) where
  toFun
    | .b0 => none
    | .b1 => some none
    | .mark j => some (some j)
  invFun
    | none => .b0
    | some none => .b1
    | some (some j) => .mark j
  left_inv a := by cases a <;> rfl
  right_inv o := by rcases o with _ | (_ | _) <;> rfl

instance instFintypeSM73Alpha (K : ℕ) : Fintype (SM73Alpha K) :=
  Fintype.ofEquiv (Option (Option (Fin K))) (sm73AlphaEquiv K).symm

/-- Exact cardinality of `SM73Alpha K`: `K + 2`. -/
theorem card_sm73Alpha (K : ℕ) : Fintype.card (SM73Alpha K) = K + 2 := by
  rw [Fintype.card_congr (sm73AlphaEquiv K), Fintype.card_option, Fintype.card_option,
    Fintype.card_fin]

/-- Fixed 5-symbol alphabet independent of `K` and input size: `{b0, b1, sep, m0, tag}`. -/
inductive FiveSym : Type where
  | b0 : FiveSym
  | b1 : FiveSym
  | sep : FiveSym
  | m0 : FiveSym
  | tag : FiveSym
  deriving DecidableEq, Repr

/-- Equivalence `FiveSym ≃ Fin 5` for `Fintype`. -/
def fiveSymEquiv : FiveSym ≃ Fin 5 where
  toFun
    | .b0 => ⟨0, by omega⟩
    | .b1 => ⟨1, by omega⟩
    | .sep => ⟨2, by omega⟩
    | .m0 => ⟨3, by omega⟩
    | .tag => ⟨4, by omega⟩
  invFun
    | ⟨0, _⟩ => .b0
    | ⟨1, _⟩ => .b1
    | ⟨2, _⟩ => .sep
    | ⟨3, _⟩ => .m0
    | ⟨4, _⟩ => .tag
  left_inv a := by cases a <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    interval_cases v <;> rfl

instance instFintypeFiveSym : Fintype FiveSym :=
  Fintype.ofEquiv (Fin 5) fiveSymEquiv.symm

/-- Exact cardinality of `FiveSym`: `5`. -/
theorem card_fiveSym : Fintype.card FiveSym = 5 := by
  rw [Fintype.card_congr fiveSymEquiv, Fintype.card_fin]

/-- Encode one symbol of `SM73Alpha K` as a prefix-free word over `FiveSym`:
`b0 ↦ [b0]`, `b1 ↦ [b1]`, `mark j ↦ [sep] ++ replicate j m0 ++ [tag]`. -/
def encodeAlphaSym {K : ℕ} : SM73Alpha K → List FiveSym
  | .b0 => [.b0]
  | .b1 => [.b1]
  | .mark j => [.sep] ++ List.replicate j.val .m0 ++ [.tag]

/-- Encode a word over `SM73Alpha K` into `List FiveSym`. -/
def encodeAlphaWord {K : ℕ} : List (SM73Alpha K) → List FiveSym
  | [] => []
  | a :: u => encodeAlphaSym a ++ encodeAlphaWord u

/-- `encodeAlphaWord` distributes over list concatenation. -/
@[simp] theorem encodeAlphaWord_append {K : ℕ} (u v : List (SM73Alpha K)) :
    encodeAlphaWord (u ++ v) = encodeAlphaWord u ++ encodeAlphaWord v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [encodeAlphaWord, ih, List.append_assoc]

/-- Length of `encodeAlphaSym a` is at most `K + 2` and at least `1`. -/
theorem encodeAlphaSym_length_bounds {K : ℕ} (a : SM73Alpha K) :
    1 ≤ (encodeAlphaSym a).length ∧ (encodeAlphaSym a).length ≤ K + 2 := by
  cases a with
  | b0 => simp [encodeAlphaSym]
  | b1 => simp [encodeAlphaSym]
  | mark j =>
      simp only [encodeAlphaSym, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      have hj := j.isLt
      omega

private theorem replicate_m0_cons_tag_inj {j₁ j₂ : ℕ} {t₁ t₂ : List FiveSym}
    (h : List.replicate j₁ FiveSym.m0 ++ .tag :: t₁ =
      List.replicate j₂ FiveSym.m0 ++ .tag :: t₂) :
    j₁ = j₂ ∧ t₁ = t₂ := by
  induction j₁ generalizing j₂ with
  | zero =>
      cases j₂ with
      | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at h
          exact ⟨rfl, h⟩
      | succ j₂ =>
          simp [List.replicate_succ] at h
  | succ j₁ ih =>
      cases j₂ with
      | zero => simp [List.replicate_succ] at h
      | succ j₂ =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hj, ht⟩ := ih h
          exact ⟨congrArg Nat.succ hj, ht⟩

/-- Prefix-freeness / unique decodability of `encodeAlphaSym`: if `encodeAlphaSym a ++ r₁ =
encodeAlphaSym b ++ r₂`, then `a = b` and `r₁ = r₂`. -/
theorem encodeAlphaSym_prefix_free {K : ℕ} {a b : SM73Alpha K} {r₁ r₂ : List FiveSym}
    (h : encodeAlphaSym a ++ r₁ = encodeAlphaSym b ++ r₂) : a = b ∧ r₁ = r₂ := by
  cases a <;> cases b <;>
    simp only [encodeAlphaSym, List.append_assoc, List.cons_append,
      List.cons.injEq] at h
  · exact ⟨rfl, h.2⟩
  · cases h.1
  · cases h.1
  · cases h.1
  · exact ⟨rfl, h.2⟩
  · cases h.1
  · cases h.1
  · cases h.1
  · obtain ⟨hj, hr⟩ := replicate_m0_cons_tag_inj h.2
    exact ⟨congrArg SM73Alpha.mark (Fin.ext hj), hr⟩

/-- `encodeAlphaWord` is injective. -/
theorem encodeAlphaWord_injective {K : ℕ} :
    Function.Injective (encodeAlphaWord (K := K)) := by
  intro u v h
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b v =>
          have hlen := congrArg List.length h
          have hb := (encodeAlphaSym_length_bounds b).1
          simp only [encodeAlphaWord, List.length_nil, List.length_append] at hlen
          omega
  | cons a u ih =>
      cases v with
      | nil =>
          have hlen := congrArg List.length h
          have ha := (encodeAlphaSym_length_bounds a).1
          simp only [encodeAlphaWord, List.length_append, List.length_nil] at hlen
          omega
      | cons b v =>
          simp only [encodeAlphaWord] at h
          obtain ⟨hab, hrest⟩ := encodeAlphaSym_prefix_free h
          subst hab
          exact congrArg (a :: ·) (ih hrest)

/-- Star-free regex matching all words over `FiveSym` consisting solely of `.m0`. -/
private def onlyM0Star : SFRegex FiveSym :=
  SFRegex.noChars [.b0, .b1, .sep, .tag]

private theorem mem_onlyM0Star (w : List FiveSym) :
    w ∈ onlyM0Star.lang ↔ ∀ c ∈ w, c = .m0 := by
  rw [onlyM0Star, SFRegex.noChars_lang]
  constructor
  · intro h c hc
    cases c with
    | m0 => rfl
    | b0 => exact absurd hc (h .b0 (by simp))
    | b1 => exact absurd hc (h .b1 (by simp))
    | sep => exact absurd hc (h .sep (by simp))
    | tag => exact absurd hc (h .tag (by simp))
  · intro h c hc hc_mem
    have hm := h c hc_mem
    subst hm
    simp at hc

/-- Star-free regex over `FiveSym` matching every string that is NOT in the image of
`encodeAlphaWord (K := K)` (i.e., contains a malformed marker or out-of-range marker `≥ K`). -/
def badMarkerRegex (K : ℕ) : SFRegex FiveSym :=
  let nonSep : SFRegex FiveSym := SFRegex.unionList [.char .b0, .char .b1, .char .tag]
  let nonTag : SFRegex FiveSym := SFRegex.unionList [.char .b0, .char .b1, .char .sep]
  let badStandaloneM0 : SFRegex FiveSym :=
    SFRegex.unionList
      [ -- `m0` at start or immediately after `b0`, `b1`, or `tag`:
        .concat (.char .m0) SFRegex.sigmaStar,
        .concat SFRegex.sigmaStar (.concat nonSep (.concat (.char .m0) SFRegex.sigmaStar)),
        -- `m0` at end or immediately before `b0`, `b1`, or `sep`:
        .concat SFRegex.sigmaStar (.char .m0),
        .concat SFRegex.sigmaStar (.concat (.char .m0) (.concat nonTag SFRegex.sigmaStar)) ]
  let badTag : SFRegex FiveSym :=
    SFRegex.unionList
      [ -- `tag` without preceding `sep · m0*`:
        .concat onlyM0Star (.concat (.char .tag) SFRegex.sigmaStar),
        .concat SFRegex.sigmaStar (.concat nonSep (.concat onlyM0Star (.concat (.char .tag) SFRegex.sigmaStar))) ]
  let badSep : SFRegex FiveSym :=
    SFRegex.unionList
      [ -- `sep` not closed by `m0* · tag`:
        .concat SFRegex.sigmaStar (.concat (.char .sep) onlyM0Star),
        .concat SFRegex.sigmaStar (.concat (.char .sep) (.concat onlyM0Star (.concat nonTag SFRegex.sigmaStar))),
        -- `sep` followed by `≥ K` copies of `m0` (marker index `≥ K`):
        .concat SFRegex.sigmaStar (.concat (.char .sep) (.concat (SFRegex.pow (.char .m0) K) SFRegex.sigmaStar)) ]
  SFRegex.unionList [badStandaloneM0, badTag, badSep]

/-- Size bound for `badMarkerRegex K`. -/
theorem badMarkerRegex_size_le (K : ℕ) : (badMarkerRegex K).size ≤ 4 * K + 200 := by
  dsimp only [badMarkerRegex]
  have h1 : (SFRegex.unionList [.char FiveSym.b0, .char .b1, .char .tag]).size = 5 := rfl
  have h2 : (SFRegex.unionList [.char FiveSym.b0, .char .b1, .char .sep]).size = 5 := rfl
  have h3 : onlyM0Star.size ≤ 17 := by
    have := SFRegex.noChars_size_le ([FiveSym.b0, .b1, .sep, .tag])
    simpa [onlyM0Star] using this
  have h4 : (SFRegex.pow (.char FiveSym.m0) K).size ≤ 2 * K + 1 := by
    have h4' := SFRegex.pow_size_le (.char FiveSym.m0) K
    have h4c : (SFRegex.char FiveSym.m0).size = 1 := rfl
    rw [h4c] at h4'
    omega
  have hbm : (badMarkerRegex K).size ≤ 4 * K + 200 := by
    dsimp only [badMarkerRegex]
    simp only [SFRegex.unionList, SFRegex.size, SFRegex.sigmaStar_metrics] at h1 h2 h3 h4 ⊢
    omega
  exact hbm

/-- Negation depth of `badMarkerRegex K` is at most `2`. -/
theorem badMarkerRegex_negDepth_le (K : ℕ) : (badMarkerRegex K).negDepth ≤ 2 := by
  have hm0 : onlyM0Star.negDepth ≤ 2 := SFRegex.noChars_negDepth_le _
  have hpow : (SFRegex.pow (.char FiveSym.m0) K).negDepth ≤ 0 := SFRegex.pow_negDepth _ _
  dsimp only [badMarkerRegex]
  simp only [SFRegex.unionList, SFRegex.negDepth, SFRegex.sigmaStar_metrics]
  omega

private theorem drop_append_add_left {α : Type*} (a b : List α) (k : ℕ) :
    (a ++ b).drop (a.length + k) = b.drop k := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [List.length_cons, Nat.succ_add, ih]

/-- Local index invariants of `encodeAlphaWord u`. -/
private theorem encodeAlphaWord_local_inv {K : ℕ} (u : List (SM73Alpha K)) :
    (∀ i, (encodeAlphaWord u)[i]? = some .m0 →
      0 < i ∧
      ((encodeAlphaWord u)[i - 1]? = some .sep ∨ (encodeAlphaWord u)[i - 1]? = some .m0) ∧
      ((encodeAlphaWord u)[i + 1]? = some .m0 ∨ (encodeAlphaWord u)[i + 1]? = some .tag)) ∧
    (∀ i, (encodeAlphaWord u)[i]? = some .tag →
      0 < i ∧ ((encodeAlphaWord u)[i - 1]? = some .sep ∨ (encodeAlphaWord u)[i - 1]? = some .m0)) ∧
    (∀ i, (encodeAlphaWord u)[i]? = some .sep →
      ∃ j : Fin K, ∃ b, (encodeAlphaWord u).drop (i + 1) =
        List.replicate j.val .m0 ++ [.tag] ++ b) := by
  induction u with
  | nil =>
      refine ⟨fun i h => ?_, fun i h => ?_, fun i h => ?_⟩ <;> simp [encodeAlphaWord] at h
  | cons a rest ih =>
      obtain ⟨ih_m0, ih_tag, ih_sep⟩ := ih
      have hbit : ∀ {c : FiveSym}, (c = .b0 ∨ c = .b1) →
          (∀ i, (c :: encodeAlphaWord rest)[i]? = some .m0 →
            0 < i ∧
            ((c :: encodeAlphaWord rest)[i - 1]? = some .sep ∨
              (c :: encodeAlphaWord rest)[i - 1]? = some .m0) ∧
            ((c :: encodeAlphaWord rest)[i + 1]? = some .m0 ∨
              (c :: encodeAlphaWord rest)[i + 1]? = some .tag)) ∧
          (∀ i, (c :: encodeAlphaWord rest)[i]? = some .tag →
            0 < i ∧ ((c :: encodeAlphaWord rest)[i - 1]? = some .sep ∨
              (c :: encodeAlphaWord rest)[i - 1]? = some .m0)) ∧
          (∀ i, (c :: encodeAlphaWord rest)[i]? = some .sep →
            ∃ j : Fin K, ∃ b, (c :: encodeAlphaWord rest).drop (i + 1) =
              List.replicate j.val .m0 ++ [.tag] ++ b) := by
        intro c hc
        refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · cases i with
          | zero => rcases hc with rfl | rfl <;> simp at hi
          | succ i =>
              obtain ⟨hi0, hprev, hnext⟩ := ih_m0 i hi
              refine ⟨Nat.succ_pos _, ?_, hnext⟩
              cases i with
              | zero => omega
              | succ i' => simpa using hprev
        · cases i with
          | zero => rcases hc with rfl | rfl <;> simp at hi
          | succ i =>
              obtain ⟨hi0, hprev⟩ := ih_tag i hi
              refine ⟨Nat.succ_pos _, ?_⟩
              cases i with
              | zero => omega
              | succ i' => simpa using hprev
        · cases i with
          | zero => rcases hc with rfl | rfl <;> simp at hi
          | succ i => exact ih_sep i hi
      cases a with
      | b0 => simpa [encodeAlphaWord, encodeAlphaSym] using hbit (Or.inl rfl)
      | b1 => simpa [encodeAlphaWord, encodeAlphaSym] using hbit (Or.inr rfl)
      | mark j =>
          let p : List FiveSym := [.sep] ++ List.replicate j.val .m0 ++ [.tag]
          have hp_len : p.length = j.val + 2 := by simp [p]
          have hp_elem : ∀ i (hi : i < j.val + 2),
              (p ++ encodeAlphaWord rest)[i]? =
                if i = 0 then some .sep
                else if i ≤ j.val then some .m0
                else some .tag := by
            intro i hi
            rw [List.getElem?_append_left (by omega)]
            cases i with
            | zero => simp [p]
            | succ i' =>
                simp only [p, List.append_assoc, List.singleton_append, List.getElem?_cons_succ]
                by_cases hij : i' < j.val
                · rw [List.getElem?_append_left (by simp [hij])]
                  simp [hij, show i' + 1 ≤ j.val by omega]
                · have heq : i' = j.val := by omega
                  subst heq
                  rw [List.getElem?_append_right (by simp)]
                  simp
          have hp_eq : encodeAlphaWord (SM73Alpha.mark j :: rest) = p ++ encodeAlphaWord rest := by
            simp [encodeAlphaWord, encodeAlphaSym, p]
          rw [hp_eq]
          refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
          · by_cases hlt : i < j.val + 2
            · rw [hp_elem i hlt] at hi
              split_ifs at hi with h0 hle
              · cases hi
              · have hi0 : 0 < i := Nat.pos_of_ne_zero h0
                refine ⟨hi0, ?_, ?_⟩
                · rw [hp_elem (i - 1) (by omega)]
                  by_cases h1 : i = 1
                  · left; simp [h1]
                  · right; simp [show i - 1 ≠ 0 by omega, show i - 1 ≤ j.val by omega]
                · rw [hp_elem (i + 1) (by omega)]
                  by_cases hij : i < j.val
                  · left; simp [show i + 1 ≤ j.val by omega]
                  · right; simp [show ¬ i + 1 ≤ j.val by omega]
              · cases hi
            · have hge : j.val + 2 ≤ i := Nat.le_of_not_lt hlt
              rw [List.getElem?_append_right (by omega), hp_len] at hi
              obtain ⟨hi0, hprev, hnext⟩ := ih_m0 (i - (j.val + 2)) hi
              have hge1 : j.val + 2 ≤ i - 1 := by omega
              refine ⟨by omega, ?_, ?_⟩
              · rw [List.getElem?_append_right (by omega), hp_len,
                  show i - 1 - (j.val + 2) = i - (j.val + 2) - 1 by omega]
                exact hprev
              · rw [List.getElem?_append_right (by omega), hp_len,
                  show i + 1 - (j.val + 2) = i - (j.val + 2) + 1 by omega]
                exact hnext
          · by_cases hlt : i < j.val + 2
            · rw [hp_elem i hlt] at hi
              split_ifs at hi with h0 hle
              · cases hi
              · cases hi
              · have hi_eq : i = j.val + 1 := by omega
                refine ⟨by omega, ?_⟩
                rw [hp_elem (i - 1) (by omega)]
                cases hj : j.val with
                | zero => left; simp [hi_eq, hj]
                | succ j' => right; simp [hi_eq, hj]
            · have hge : j.val + 2 ≤ i := Nat.le_of_not_lt hlt
              rw [List.getElem?_append_right (by omega), hp_len] at hi
              obtain ⟨hi0, hprev⟩ := ih_tag (i - (j.val + 2)) hi
              refine ⟨by omega, ?_⟩
              rw [List.getElem?_append_right (by omega), hp_len,
                show i - 1 - (j.val + 2) = i - (j.val + 2) - 1 by omega]
              exact hprev
          · by_cases hlt : i < j.val + 2
            · rw [hp_elem i hlt] at hi
              split_ifs at hi with h0 hle
              · subst h0
                exact ⟨j, encodeAlphaWord rest, by simp [p, List.append_assoc]⟩
              · cases hi
              · cases hi
            · have hge : j.val + 2 ≤ i := Nat.le_of_not_lt hlt
              rw [List.getElem?_append_right (by omega), hp_len] at hi
              obtain ⟨j', b, hb⟩ := ih_sep (i - (j.val + 2)) hi
              refine ⟨j', b, ?_⟩
              rw [show i + 1 = p.length + (i + 1 - p.length) by omega, drop_append_add_left,
                hp_len, show i + 1 - (j.val + 2) = i - (j.val + 2) + 1 by omega]
              exact hb

private theorem mem_sigmaStar {α : Type*} (w : List α) :
    w ∈ (SFRegex.sigmaStar : SFRegex α).lang := by
  simp

/-- Auxiliary: every encoded word over `SM73Alpha K` avoids `badMarkerRegex K`. -/
private theorem encodeAlphaWord_not_mem_badMarker {K : ℕ} (u : List (SM73Alpha K)) :
    encodeAlphaWord u ∉ (badMarkerRegex K).lang := by
  obtain ⟨hm0, htag, hsep⟩ := encodeAlphaWord_local_inv u
  have hnonSep : ∀ x, x ∈ (SFRegex.unionList [.char FiveSym.b0, .char .b1, .char .tag]).lang →
      x = [.b0] ∨ x = [.b1] ∨ x = [.tag] := by
    intro x hx
    rw [SFRegex.mem_unionList_lang] at hx
    rcases hx with ⟨e, he, hxe⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl (by simpa [SFRegex.lang] using hxe)
    · exact Or.inr (Or.inl (by simpa [SFRegex.lang] using hxe))
    · exact Or.inr (Or.inr (by simpa [SFRegex.lang] using hxe))
  have hnonTag : ∀ x, x ∈ (SFRegex.unionList [.char FiveSym.b0, .char .b1, .char .sep]).lang →
      x = [.b0] ∨ x = [.b1] ∨ x = [.sep] := by
    intro x hx
    rw [SFRegex.mem_unionList_lang] at hx
    rcases hx with ⟨e, he, hxe⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl (by simpa [SFRegex.lang] using hxe)
    · exact Or.inr (Or.inl (by simpa [SFRegex.lang] using hxe))
    · exact Or.inr (Or.inr (by simpa [SFRegex.lang] using hxe))
  intro hmem
  rw [badMarkerRegex, SFRegex.mem_unionList_lang] at hmem
  rcases hmem with ⟨e, he, hw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · -- badStandaloneM0
    rw [SFRegex.mem_unionList_lang] at hw
    rcases hw with ⟨e', he', hw'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · rcases hw' with ⟨a, b, ha, _, hab⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at ha; subst ha
      have hget : (encodeAlphaWord u)[0]? = some .m0 := by rw [← hab]; rfl
      exact Nat.lt_irrefl 0 (hm0 0 hget).1
    · rcases hw' with ⟨a, _, _, ⟨x, _, hx, ⟨y, b, hy, _, rfl⟩, rfl⟩, hab⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at hy; subst hy
      have hx' := hnonSep x hx
      have hlen : x.length = 1 := by rcases hx' with rfl | rfl | rfl <;> rfl
      have hget : (encodeAlphaWord u)[a.length + 1]? = some .m0 := by
        rw [← hab, ← List.append_assoc, List.getElem?_append_right (by simp [hlen]),
          show a.length + 1 - (a ++ x).length = 0 by simp [hlen]]
        rfl
      have hp := (hm0 (a.length + 1) hget).2.1
      rw [Nat.add_sub_cancel] at hp
      have hprev : (encodeAlphaWord u)[a.length]? = x[0]? := by
        rw [← hab, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_append_left (by omega)]
      rw [hprev] at hp
      rcases hx' with rfl | rfl | rfl <;> simp at hp
    · rcases hw' with ⟨a, b, _, hb, hab⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at hb; subst hb
      have hget : (encodeAlphaWord u)[a.length]? = some .m0 := by
        rw [← hab, List.getElem?_append_right (le_refl _)]; simp
      have hn := (hm0 a.length hget).2.2
      have hnone : (encodeAlphaWord u)[a.length + 1]? = none := by
        rw [← hab, List.getElem?_eq_none_iff]; simp
      rw [hnone] at hn; cases hn with | inl h => cases h | inr h => cases h
    · rcases hw' with ⟨a, _, _, ⟨x, _, hx, ⟨y, b, hy, _, rfl⟩, rfl⟩, hab⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at hx; subst hx
      have hy' := hnonTag y hy
      have hlen_y : y.length = 1 := by rcases hy' with rfl | rfl | rfl <;> rfl
      have hget : (encodeAlphaWord u)[a.length]? = some .m0 := by
        rw [← hab, List.getElem?_append_right (le_refl _)]; simp
      have hn := (hm0 a.length hget).2.2
      have hnext : (encodeAlphaWord u)[a.length + 1]? = y[0]? := by
        rw [← hab, List.getElem?_append_right (by omega), show a.length + 1 - a.length = 1 by omega]
        change (y ++ b)[0]? = y[0]?
        rw [List.getElem?_append_left (by omega)]
      rw [hnext] at hn
      rcases hy' with rfl | rfl | rfl <;> simp at hn
  · -- badTag
    rw [SFRegex.mem_unionList_lang] at hw
    rcases hw with ⟨e', he', hw'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · rcases hw' with ⟨r, _, hr, ⟨y, b, hy, _, rfl⟩, hab⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at hy; subst hy
      rw [mem_onlyM0Star] at hr
      have hget : (encodeAlphaWord u)[r.length]? = some .tag := by
        rw [← hab, List.getElem?_append_right (le_refl _)]; simp
      have hr0 : 0 < r.length := (htag r.length hget).1
      cases r with
      | nil => simp at hr0
      | cons r0 rs =>
          have h0 : (encodeAlphaWord u)[0]? = some .m0 := by
            rw [← hab, List.cons_append, List.getElem?_cons_zero]
            exact congrArg some (hr r0 List.mem_cons_self)
          exact Nat.lt_irrefl 0 (hm0 0 h0).1
    · rcases hw' with ⟨a, _, _, ⟨x, _, hx, ⟨r, _, hr, ⟨y, b, hy, _, rfl⟩, rfl⟩, rfl⟩, hab⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at hy; subst hy
      rw [mem_onlyM0Star] at hr
      have hx' := hnonSep x hx
      have hlen : x.length = 1 := by rcases hx' with rfl | rfl | rfl <;> rfl
      have hxa : (encodeAlphaWord u)[a.length]? = x[0]? := by
        rw [← hab, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_append_left (by omega)]
      cases r with
      | nil =>
          have hget : (encodeAlphaWord u)[a.length + 1]? = some .tag := by
            rw [← hab, ← List.append_assoc, List.getElem?_append_right (by simp [hlen]),
              show a.length + 1 - (a ++ x).length = 0 by simp [hlen]]
            rfl
          have hp := (htag (a.length + 1) hget).2
          rw [Nat.add_sub_cancel, hxa] at hp
          rcases hx' with rfl | rfl | rfl <;> simp at hp
      | cons r0 rs =>
          have hr0 : r0 = .m0 := hr r0 List.mem_cons_self
          have hget : (encodeAlphaWord u)[a.length + 1]? = some .m0 := by
            rw [← hab, ← List.append_assoc, List.getElem?_append_right (by simp [hlen]),
              show a.length + 1 - (a ++ x).length = 0 by simp [hlen]]
            simp [hr0]
          have hp := (hm0 (a.length + 1) hget).2.1
          rw [Nat.add_sub_cancel, hxa] at hp
          rcases hx' with rfl | rfl | rfl <;> simp at hp
  · -- badSep
    rw [SFRegex.mem_unionList_lang] at hw
    rcases hw with ⟨e', he', hw'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · rcases hw' with ⟨a, _, _, ⟨x, r, hx, hr, rfl⟩, hab⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at hx; subst hx
      rw [mem_onlyM0Star] at hr
      have hget : (encodeAlphaWord u)[a.length]? = some .sep := by
        rw [← hab, List.getElem?_append_right (le_refl _)]; simp
      obtain ⟨j, b', hb'⟩ := hsep a.length hget
      have hdrop : (encodeAlphaWord u).drop (a.length + 1) = r := by
        rw [← hab, drop_append_add_left]
        rfl
      rw [hdrop] at hb'
      have htag_mem : FiveSym.tag ∈ r := by
        rw [hb']; simp
      exact absurd (hr .tag htag_mem) (by decide)
    · rcases hw' with ⟨a, _, _, ⟨x, _, hx, ⟨r, _, hr, ⟨y, b, hy, _, rfl⟩, rfl⟩, rfl⟩, hab⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at hx; subst hx
      rw [mem_onlyM0Star] at hr
      have hy' := hnonTag y hy
      have hy_len : y.length = 1 := by rcases hy' with rfl | rfl | rfl <;> rfl
      have hget : (encodeAlphaWord u)[a.length]? = some .sep := by
        rw [← hab, List.getElem?_append_right (le_refl _)]; simp
      obtain ⟨j, b', hb'⟩ := hsep a.length hget
      have hdrop : (encodeAlphaWord u).drop (a.length + 1) = r ++ y ++ b := by
        rw [← hab, drop_append_add_left]
        simp [List.append_assoc]
      rw [hdrop] at hb'
      by_cases hj : j.val < r.length
      · have helem := congrArg (fun l => l[j.val]?) hb'
        rw [List.append_assoc, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
          List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
          Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at helem
        have hrm0 : r[j.val] = .m0 := hr _ (List.getElem_mem hj)
        rw [hrm0] at helem
        cases helem
      · have helem := congrArg (fun l => l[r.length]?) hb'
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_append_left (by omega)] at helem
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hj) with hrj | hrlt
        · rw [hrj, List.append_assoc, List.getElem?_append_right (by simp),
            List.length_replicate, Nat.sub_self, List.singleton_append,
            List.getElem?_cons_zero] at helem
          rcases hy' with rfl | rfl | rfl <;> simp at helem
        · rw [List.append_assoc, List.getElem?_append_left (by simp [hrlt]),
            List.getElem?_replicate] at helem
          simp only [hrlt, ↓reduceIte] at helem
          rcases hy' with rfl | rfl | rfl <;> simp at helem
    · rcases hw' with ⟨a, _, _, ⟨x, _, hx, ⟨r, b, hr, _, rfl⟩, rfl⟩, hab⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at hx; subst hx
      have hr_m0 : r = List.replicate K .m0 := List.eq_replicate_iff.mpr
        ((langPow_pred_char (fun c => c = .m0) K r).mp (by simpa [SFRegex.lang] using hr))
      subst hr_m0
      have hget : (encodeAlphaWord u)[a.length]? = some .sep := by
        rw [← hab, List.getElem?_append_right (le_refl _)]; simp
      obtain ⟨j, b', hb'⟩ := hsep a.length hget
      have hdrop : (encodeAlphaWord u).drop (a.length + 1) = List.replicate K .m0 ++ b := by
        rw [← hab, drop_append_add_left]
        rfl
      rw [hdrop] at hb'
      have hjlt : j.val < K := j.isLt
      have helem := congrArg (fun l => l[j.val]?) hb'
      rw [List.getElem?_append_left (by simp [hjlt]), List.getElem?_replicate,
        List.append_assoc, List.getElem?_append_right (by simp)] at helem
      simp [hjlt] at helem

/-- Auxiliary: prepending a non-`sep`/`m0` boundary (`.b0`, `.b1`, or `.tag`) preserves
membership in `badMarkerRegex K`. -/
private theorem prepend_nonSep_badMarker {K : ℕ} (pfx : List FiveSym) {tail : List FiveSym}
    (hpfx_last : ∃ a x, pfx = a ++ [x] ∧ (x = .b0 ∨ x = .b1 ∨ x = .tag))
    (hbad : tail ∈ (badMarkerRegex K).lang) :
    (pfx ++ tail) ∈ (badMarkerRegex K).lang := by
  obtain ⟨ap, x, rfl, hx⟩ := hpfx_last
  have hx_mem : [x] ∈ (SFRegex.unionList [.char FiveSym.b0, .char .b1, .char .tag]).lang := by
    rw [SFRegex.mem_unionList_lang]
    rcases hx with rfl | rfl | rfl
    · exact ⟨.char .b0, List.mem_cons_self, rfl⟩
    · exact ⟨.char .b1, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · exact ⟨.char .tag, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
  rw [badMarkerRegex, SFRegex.mem_unionList_lang] at hbad ⊢
  rcases hbad with ⟨e, he, hw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · refine ⟨_, List.mem_cons_self, ?_⟩
    rw [SFRegex.mem_unionList_lang] at hw ⊢
    rcases hw with ⟨e', he', hw'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · rcases hw' with ⟨a, b, ha, _, rfl⟩
      simp only [SFRegex.lang, Set.mem_singleton_iff] at ha; subst ha
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        ⟨ap, [x] ++ (.m0 :: b), mem_sigmaStar _, ⟨[x], .m0 :: b, hx_mem,
          ⟨[.m0], b, rfl, mem_sigmaStar _, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩⟩
    · rcases hw' with ⟨a, b, _, hb, rfl⟩
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        ⟨(ap ++ [x]) ++ a, b, mem_sigmaStar _, hb, by simp [List.append_assoc]⟩⟩
    · rcases hw' with ⟨a, b, _, hb, rfl⟩
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        ⟨(ap ++ [x]) ++ a, b, mem_sigmaStar _, hb, by simp [List.append_assoc]⟩⟩
    · rcases hw' with ⟨a, b, _, hb, rfl⟩
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)),
        ⟨(ap ++ [x]) ++ a, b, mem_sigmaStar _, hb, by simp [List.append_assoc]⟩⟩
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    rw [SFRegex.mem_unionList_lang] at hw ⊢
    rcases hw with ⟨e', he', hw'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · rcases hw' with ⟨a, b, ha, hb, rfl⟩
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        ⟨ap, [x] ++ (a ++ b), mem_sigmaStar _, ⟨[x], a ++ b, hx_mem,
          ⟨a, b, ha, hb, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩⟩
    · rcases hw' with ⟨a, b, _, hb, rfl⟩
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        ⟨(ap ++ [x]) ++ a, b, mem_sigmaStar _, hb, by simp [List.append_assoc]⟩⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
    rw [SFRegex.mem_unionList_lang] at hw ⊢
    rcases hw with ⟨e', he', hw'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · rcases hw' with ⟨a, b, _, hb, rfl⟩
      exact ⟨_, List.mem_cons_self, ⟨(ap ++ [x]) ++ a, b, mem_sigmaStar _, hb, by simp [List.append_assoc]⟩⟩
    · rcases hw' with ⟨a, b, _, hb, rfl⟩
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        ⟨(ap ++ [x]) ++ a, b, mem_sigmaStar _, hb, by simp [List.append_assoc]⟩⟩
    · rcases hw' with ⟨a, b, _, hb, rfl⟩
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        ⟨(ap ++ [x]) ++ a, b, mem_sigmaStar _, hb, by simp [List.append_assoc]⟩⟩

/-- Exact characterization of `badMarkerRegex K`: a string over `FiveSym` avoids `badMarkerRegex K`
iff it is the encoding `encodeAlphaWord u` of some `u : List (SM73Alpha K)`. -/
theorem not_mem_badMarkerRegex_iff {K : ℕ} (w : List FiveSym) :
    w ∉ (badMarkerRegex K).lang ↔ ∃ u : List (SM73Alpha K), encodeAlphaWord u = w := by
  constructor
  · intro hw
    have hind : ∀ n : ℕ, ∀ w' : List FiveSym, w'.length ≤ n →
        w' ∉ (badMarkerRegex K).lang → ∃ u : List (SM73Alpha K), encodeAlphaWord u = w' := by
      intro n
      induction n with
      | zero =>
          intro w' hlen _
          have hnil : w' = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
          subst hnil
          exact ⟨[], rfl⟩
      | succ n ih =>
          intro w' hlen hw'
          cases w' with
          | nil => exact ⟨[], rfl⟩
          | cons c rest =>
              cases c with
              | b0 =>
                  have hrest : rest ∉ (badMarkerRegex K).lang := fun hbad =>
                    hw' (prepend_nonSep_badMarker [.b0] ⟨[], .b0, rfl, Or.inl rfl⟩ hbad)
                  obtain ⟨u', hu'⟩ := ih rest (by simp at hlen; omega) hrest
                  exact ⟨.b0 :: u', by simp [encodeAlphaWord, encodeAlphaSym, hu']⟩
              | b1 =>
                  have hrest : rest ∉ (badMarkerRegex K).lang := fun hbad =>
                    hw' (prepend_nonSep_badMarker [.b1] ⟨[], .b1, rfl, Or.inr (Or.inl rfl)⟩ hbad)
                  obtain ⟨u', hu'⟩ := ih rest (by simp at hlen; omega) hrest
                  exact ⟨.b1 :: u', by simp [encodeAlphaWord, encodeAlphaSym, hu']⟩
              | m0 =>
                  exfalso; apply hw'
                  rw [badMarkerRegex, SFRegex.mem_unionList_lang]
                  exact ⟨_, List.mem_cons_self, (SFRegex.mem_unionList_lang).mpr
                    ⟨_, List.mem_cons_self, ⟨[.m0], rest, rfl, mem_sigmaStar _, rfl⟩⟩⟩
              | tag =>
                  exfalso; apply hw'
                  rw [badMarkerRegex, SFRegex.mem_unionList_lang]
                  refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (SFRegex.mem_unionList_lang).mpr
                    ⟨_, List.mem_cons_self, ⟨[], .tag :: rest, ?_, ⟨[.tag], rest, rfl, mem_sigmaStar _, rfl⟩, rfl⟩⟩⟩
                  rw [mem_onlyM0Star]; intro _ hc; cases hc
              | sep =>
                  have hsplit_m0 : ∀ l : List FiveSym,
                      ∃ m r, (∀ x ∈ m, x = .m0) ∧ l = m ++ r ∧
                        (r = [] ∨ ∃ d, d ≠ .m0 ∧ r.head? = some d) := by
                    intro l
                    induction l with
                    | nil =>
                        refine ⟨[], [], ?_, rfl, Or.inl rfl⟩
                        intro _ hx; simp at hx
                    | cons d l ih_l =>
                        by_cases hd : d = .m0
                        · subst hd
                          obtain ⟨m, r, hm, hl, hr⟩ := ih_l
                          refine ⟨.m0 :: m, r, fun x hx => ?_, by simp [hl], hr⟩
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · rfl
                          · exact hm x hx'
                        · refine ⟨[], d :: l, ?_, rfl, Or.inr ⟨d, hd, rfl⟩⟩
                          intro _ hx; simp at hx
                  obtain ⟨m, r, hm, hrest_eq, hr_end⟩ := hsplit_m0 rest
                  have hm_rep : m = List.replicate m.length FiveSym.m0 :=
                    List.eq_replicate_iff.mpr ⟨rfl, hm⟩
                  rcases hr_end with rfl | ⟨d, hd_m0, hd_head⟩
                  · exfalso; apply hw'
                    rw [badMarkerRegex, SFRegex.mem_unionList_lang]
                    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                      (SFRegex.mem_unionList_lang).mpr ⟨_, List.mem_cons_self,
                        ⟨[], .sep :: rest, mem_sigmaStar _,
                          ⟨[.sep], m, rfl, (mem_onlyM0Star m).mpr hm, by simp [hrest_eq]⟩, rfl⟩⟩⟩
                  · cases r with
                    | nil => simp at hd_head
                    | cons d0 tail =>
                        simp only [List.head?_cons, Option.some.injEq] at hd_head
                        subst hd_head
                        have hd0_tag : d0 = .tag := by
                          by_contra hnot
                          apply hw'
                          rw [badMarkerRegex, SFRegex.mem_unionList_lang]
                          refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                            (SFRegex.mem_unionList_lang).mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                              ⟨[], .sep :: rest, mem_sigmaStar _,
                                ⟨[.sep], m ++ d0 :: tail, rfl,
                                  ⟨m, d0 :: tail, (mem_onlyM0Star m).mpr hm,
                                    ⟨[d0], tail, ?_, mem_sigmaStar _, rfl⟩, rfl⟩,
                                  by simp [hrest_eq]⟩, rfl⟩⟩⟩
                          rw [SFRegex.mem_unionList_lang]
                          cases d0 with
                          | b0 => exact ⟨.char .b0, List.mem_cons_self, rfl⟩
                          | b1 => exact ⟨.char .b1, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
                          | sep => exact ⟨.char .sep, List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
                          | m0 => exact absurd rfl hd_m0
                          | tag => exact absurd rfl hnot
                        subst hd0_tag
                        have hm_lt : m.length < K := by
                          by_contra hge
                          have hKle : K ≤ m.length := Nat.le_of_not_lt hge
                          apply hw'
                          rw [badMarkerRegex, SFRegex.mem_unionList_lang]
                          refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                            (SFRegex.mem_unionList_lang).mpr ⟨_, List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ List.mem_cons_self),
                              ⟨[], .sep :: rest, mem_sigmaStar _, ⟨[.sep], rest, rfl,
                                ⟨List.replicate K FiveSym.m0,
                                  List.replicate (m.length - K) FiveSym.m0 ++ [FiveSym.tag] ++ tail,
                                  ?_, mem_sigmaStar _, ?_⟩,
                                rfl⟩, rfl⟩⟩⟩
                          · rw [SFRegex.pow_lang]
                            have hpred : (SFRegex.char FiveSym.m0).lang =
                                {u | ∃ a, a = FiveSym.m0 ∧ u = [a]} := by
                              ext x; simp [SFRegex.lang]
                            rw [hpred]
                            exact (langPow_pred_char (fun x => x = FiveSym.m0) K
                              (List.replicate K FiveSym.m0)).mpr
                              ⟨List.length_replicate, fun x hx => List.eq_of_mem_replicate hx⟩
                          · rw [hrest_eq, hm_rep, ← List.append_assoc, ← List.append_assoc,
                              ← List.replicate_add, List.length_replicate, Nat.add_sub_of_le hKle]
                            simp [List.append_assoc]
                        have htail : tail ∉ (badMarkerRegex K).lang := fun hbad => by
                          apply hw'
                          have hfull : FiveSym.sep :: rest = ([.sep] ++ m ++ [.tag]) ++ tail := by
                            simp [hrest_eq, List.append_assoc]
                          rw [hfull]
                          exact prepend_nonSep_badMarker ([.sep] ++ m ++ [.tag])
                            ⟨[.sep] ++ m, .tag, rfl, Or.inr (Or.inr rfl)⟩ hbad
                        obtain ⟨u', hu'⟩ := ih tail (by
                          have : (FiveSym.sep :: rest).length = m.length + 2 + tail.length := by
                            simp [hrest_eq]; omega
                          omega) htail
                        refine ⟨.mark ⟨m.length, hm_lt⟩ :: u', ?_⟩
                        simp only [encodeAlphaWord, encodeAlphaSym, hu', hrest_eq, List.append_assoc,
                          List.cons_append, List.nil_append]
                        rw [hm_rep, List.length_replicate]
    exact hind w.length w (le_refl _) hw
  · rintro ⟨u, rfl⟩
    exact encodeAlphaWord_not_mem_badMarker u

/-- Exact homomorphic translation of an `SFRegex (SM73Alpha K)` onto `encodeAlphaWord`'s image
in `FiveSym`: `L(liftExact K E) = encodeAlphaWord '' E.lang`. -/
def liftExact (K : ℕ) : SFRegex (SM73Alpha K) → SFRegex FiveSym
  | .empty => .empty
  | .epsilon => .epsilon
  | .char a => SFRegex.exactWord (encodeAlphaSym a)
  | .union e₁ e₂ => .union (liftExact K e₁) (liftExact K e₂)
  | .concat e₁ e₂ => .concat (liftExact K e₁) (liftExact K e₂)
  | .compl e => SFRegex.sfInter (.compl (badMarkerRegex K)) (.compl (liftExact K e))

/-- Language characterization of `liftExact K e`: matches `w` iff `w = encodeAlphaWord u` for some
`u ∈ e.lang`. -/
theorem liftExact_lang {K : ℕ} (e : SFRegex (SM73Alpha K)) (w : List FiveSym) :
    w ∈ (liftExact K e).lang ↔ ∃ u ∈ e.lang, encodeAlphaWord u = w := by
  induction e generalizing w with
  | empty => simp [liftExact, SFRegex.lang]
  | epsilon =>
      simp only [liftExact, SFRegex.lang, Set.mem_singleton_iff]
      constructor
      · rintro rfl; exact ⟨[], rfl, rfl⟩
      · rintro ⟨u, rfl, rfl⟩; rfl
  | char a =>
      simp only [liftExact, SFRegex.exactWord_lang, SFRegex.lang, Set.mem_singleton_iff]
      constructor
      · rintro rfl; exact ⟨[a], rfl, by simp [encodeAlphaWord]⟩
      · rintro ⟨u, rfl, rfl⟩; simp [encodeAlphaWord]
  | union e₁ e₂ ih₁ ih₂ =>
      simp only [liftExact, SFRegex.lang, Set.mem_union, ih₁, ih₂]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨u, Or.inl hu, rfl⟩
        · exact ⟨u, Or.inr hu, rfl⟩
      · rintro ⟨u, hu | hu, rfl⟩
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩
  | concat e₁ e₂ ih₁ ih₂ =>
      simp only [liftExact, SFRegex.lang, mem_langConcat]
      constructor
      · rintro ⟨v₁, v₂, hv₁, hv₂, rfl⟩
        obtain ⟨u₁, hu₁, rfl⟩ := (ih₁ v₁).mp hv₁
        obtain ⟨u₂, hu₂, rfl⟩ := (ih₂ v₂).mp hv₂
        exact ⟨u₁ ++ u₂, ⟨u₁, u₂, hu₁, hu₂, rfl⟩, encodeAlphaWord_append u₁ u₂⟩
      · rintro ⟨u, ⟨u₁, u₂, hu₁, hu₂, rfl⟩, rfl⟩
        exact ⟨encodeAlphaWord u₁, encodeAlphaWord u₂,
          (ih₁ _).mpr ⟨u₁, hu₁, rfl⟩, (ih₂ _).mpr ⟨u₂, hu₂, rfl⟩, (encodeAlphaWord_append u₁ u₂).symm⟩
  | compl e ih =>
      simp only [liftExact, SFRegex.sfInter_lang, Set.mem_inter_iff, SFRegex.lang,
        Set.mem_compl_iff, not_mem_badMarkerRegex_iff, ih]
      constructor
      · rintro ⟨⟨u, rfl⟩, hnot⟩
        refine ⟨u, ?_, rfl⟩
        intro hu
        exact hnot ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨⟨u, rfl⟩, ?_⟩
        rintro ⟨v, hv, heq⟩
        exact hu ((encodeAlphaWord_injective heq) ▸ hv)

/-- Universality-preserving compiler from `SFRegex (SM73Alpha K)` to the fixed 5-symbol
alphabet `FiveSym`. -/
def compileToFive (K : ℕ) (e : SFRegex (SM73Alpha K)) : SFRegex FiveSym :=
  .union (badMarkerRegex K) (liftExact K e)

/-- Bidirectional universality preservation of `compileToFive`:
`L(compileToFive K e) = Σ_5^* ↔ L(e) = Σ_K^*`. -/
theorem compileToFive_univ_iff {K : ℕ} (e : SFRegex (SM73Alpha K)) :
    SFRegexUniversality (compileToFive K e) ↔ SFRegexUniversality e := by
  simp only [SFRegexUniversality, Set.eq_univ_iff_forall, compileToFive, SFRegex.lang,
    Set.mem_union]
  constructor
  · intro h u
    have hw := h (encodeAlphaWord u)
    rcases hw with hbad | hgood
    · exact absurd hbad (encodeAlphaWord_not_mem_badMarker u)
    · obtain ⟨v, hv, heq⟩ := (liftExact_lang e _).mp hgood
      exact (encodeAlphaWord_injective heq) ▸ hv
  · intro h w
    by_cases hw : w ∈ (badMarkerRegex K).lang
    · exact Or.inl hw
    · right
      obtain ⟨u, rfl⟩ := (not_mem_badMarkerRegex_iff w).mp hw
      exact (liftExact_lang e _).mpr ⟨u, h u, rfl⟩

/-- Linear AST size bound for `liftExact` and `compileToFive`: `O(K * e.size)`. -/
theorem compileToFive_size_le (K : ℕ) (e : SFRegex (SM73Alpha K)) :
    (compileToFive K e).size ≤ (4 * K + 215) * e.size + (4 * K + 201) := by
  have hl : ∀ f : SFRegex (SM73Alpha K), (liftExact K f).size ≤ (4 * K + 215) * f.size := by
    intro f
    induction f with
    | empty => simp [liftExact, SFRegex.size]
    | epsilon => simp [liftExact, SFRegex.size]
    | char a =>
        have h1 := SFRegex.exactWord_size_le (encodeAlphaSym a)
        have h2 := (encodeAlphaSym_length_bounds a).2
        simp only [liftExact, SFRegex.size]
        nlinarith
    | union f₁ f₂ ih₁ ih₂ =>
        simp only [liftExact, SFRegex.size]
        nlinarith
    | concat f₁ f₂ ih₁ ih₂ =>
        simp only [liftExact, SFRegex.size]
        nlinarith
    | compl f ih =>
        have hbm := badMarkerRegex_size_le K
        simp only [liftExact, SFRegex.sfInter_size, SFRegex.size]
        nlinarith
  have hbm := badMarkerRegex_size_le K
  have hle := hl e
  simp only [compileToFive, SFRegex.size]
  omega

/-- Negation depth bound for `compileToFive`: `≤ 3 * e.negDepth + 5`. -/
theorem compileToFive_negDepth_le (K : ℕ) (e : SFRegex (SM73Alpha K)) :
    (compileToFive K e).negDepth ≤ 3 * e.negDepth + 5 := by
  have hl : ∀ f : SFRegex (SM73Alpha K), (liftExact K f).negDepth ≤ 3 * f.negDepth + 5 := by
    intro f
    induction f with
    | empty => simp [liftExact, SFRegex.negDepth]
    | epsilon => simp [liftExact, SFRegex.negDepth]
    | char a => simp [liftExact, SFRegex.exactWord_negDepth]
    | union f₁ f₂ ih₁ ih₂ =>
        simp only [liftExact, SFRegex.negDepth]
        omega
    | concat f₁ f₂ ih₁ ih₂ =>
        simp only [liftExact, SFRegex.negDepth]
        omega
    | compl f ih =>
        have hbm := badMarkerRegex_negDepth_le K
        simp only [liftExact, SFRegex.sfInter_negDepth, SFRegex.negDepth]
        omega
  have hbm := badMarkerRegex_negDepth_le K
  have hle := hl e
  simp only [compileToFive, SFRegex.negDepth]
  omega

/-! ## Section 4: Power-Tower Function and Iterated Yardstick Strings -/

/-- Power-tower function: `tower 0 m = m`, `tower (k + 1) m = 2 ^ (tower k m)`. -/
def tower : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => 2 ^ tower k m

/-- Base case `tower 0 m = m`. -/
@[simp] theorem tower_zero (m : ℕ) : tower 0 m = m := rfl

/-- Step case `tower (k + 1) m = 2 ^ tower k m`. -/
@[simp] theorem tower_succ (k m : ℕ) : tower (k + 1) m = 2 ^ tower k m := rfl

/-- `tower k m ≥ 1` whenever `m ≥ 1`. -/
theorem tower_pos {k m : ℕ} (hm : 1 ≤ m) : 1 ≤ tower k m := by
  induction k with
  | zero => exact hm
  | succ k ih =>
      rw [tower_succ]
      exact Nat.one_le_pow _ _ (by decide)

/-- `tower (k + 1) m ≥ 1` for all `m`. -/
theorem tower_succ_pos (k m : ℕ) : 1 ≤ tower (k + 1) m :=
  Nat.one_le_pow _ _ (by decide)

/-- Strict monotonicity of `tower` in its height `k` (when `m ≥ 1` or `k ≥ 1`). -/
theorem tower_lt_succ (k m : ℕ) : tower k m < tower (k + 1) m :=
  Nat.lt_two_pow_self

/-- Monotonicity of `tower` in height `k`: `k₁ ≤ k₂ → tower k₁ m ≤ tower k₂ m`. -/
theorem tower_mono_left {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (m : ℕ) : tower k₁ m ≤ tower k₂ m := by
  induction h with
  | refl => exact le_refl _
  | @step k' _ ih => exact le_trans ih (le_of_lt (tower_lt_succ k' m))

/-- Monotonicity of `tower` in base `m`: `m₁ ≤ m₂ → tower k m₁ ≤ tower k m₂`. -/
theorem tower_mono_right (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : tower k m₁ ≤ tower k m₂ := by
  induction k with
  | zero => exact hm
  | succ k ih => exact Nat.pow_le_pow_right (by decide) ih

/-- Strict monotonicity of `tower` in base `m`: `m₁ < m₂ → tower k m₁ < tower k m₂`. -/
theorem tower_strictMono_right (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ < m₂) : tower k m₁ < tower k m₂ := by
  induction k with
  | zero => exact hm
  | succ k ih => exact Nat.pow_lt_pow_right (by decide) ih

/-- Tower-shift identity: `tower k (2 ^ n) = tower (k + 1) n`. -/
theorem tower_two_pow (k n : ℕ) : tower k (2 ^ n) = tower (k + 1) n := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tower_succ, ih]

/-- Explicit small values `tower 0 2 = 2`, `tower 1 2 = 4`, `tower 2 2 = 16`,
`tower 1 1 = 2`, `tower 2 1 = 4`. -/
theorem tower_small_values :
    tower 0 2 = 2 ∧ tower 1 2 = 4 ∧ tower 2 2 = 16 ∧
      tower 0 1 = 1 ∧ tower 1 1 = 2 ∧ tower 2 1 = 4 := by
  decide

/-- Computable carry-in bit at bit position `p` when incrementing `n` by `1`:
`true` iff every lower bit `q < p` of `n` is `true`. -/
def carryBit (n p : ℕ) : Bool :=
  (List.range p).all (fun q => n.testBit q)

/-- Base case `carryBit n 0 = true`. -/
@[simp] theorem carryBit_zero (n : ℕ) : carryBit n 0 = true := rfl

/-- Characterization: `carryBit n p = true ↔ ∀ q < p, n.testBit q = true`. -/
theorem carryBit_iff (n p : ℕ) : carryBit n p = true ↔ ∀ q < p, n.testBit q = true := by
  simp [carryBit, List.all_eq_true, List.mem_range]

/-- Recurrence `carryBit n (p + 1) = (n.testBit p && carryBit n p)`. -/
theorem carryBit_succ (n p : ℕ) :
    carryBit n (p + 1) = (n.testBit p && carryBit n p) := by
  rw [Bool.eq_iff_iff]
  simp only [carryBit_iff, Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨h p (Nat.lt_succ_self p), fun q hq => h q (Nat.lt_succ_of_lt hq)⟩
  · rintro ⟨hp, hrest⟩ q hq
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
    · exact hrest q hq'
    · exact hp

/-- Modular characterization: `carryBit n p = true ↔ n % 2 ^ p = 2 ^ p - 1`. -/
theorem carryBit_iff_mod (n p : ℕ) : carryBit n p = true ↔ n % 2 ^ p = 2 ^ p - 1 := by
  induction p with
  | zero => simp [carryBit_zero]; omega
  | succ p ih =>
      rw [carryBit_succ, Bool.and_eq_true, ih]
      have hpos : 0 < 2 ^ p := Nat.pow_pos (by decide)
      have hmod2 : n % 2 ^ (p + 1) = n % 2 ^ p + 2 ^ p * ((n / 2 ^ p) % 2) := by
        have h1 : 2 * (n / 2 ^ p / 2) + (n / 2 ^ p) % 2 = n / 2 ^ p := Nat.div_add_mod _ 2
        have h2 : 2 ^ p * (n / 2 ^ p) + n % 2 ^ p = n := Nat.div_add_mod n (2 ^ p)
        have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := Nat.pow_succ 2 p
        have hdiv : n = 2 ^ (p + 1) * (n / 2 ^ (p + 1)) +
            (n % 2 ^ p + 2 ^ p * ((n / 2 ^ p) % 2)) := by
          have hd : n / 2 ^ p / 2 = n / 2 ^ (p + 1) := by
            rw [Nat.div_div_eq_div_mul, ← hpow]
          rw [← hd, hpow]
          calc n = 2 ^ p * (2 * (n / 2 ^ p / 2) + (n / 2 ^ p) % 2) + n % 2 ^ p := by
                    rw [h1, h2]
            _ = (2 ^ p * 2) * (n / 2 ^ p / 2) + (n % 2 ^ p + 2 ^ p * ((n / 2 ^ p) % 2)) := by
                    ring
        have hltp : n % 2 ^ p < 2 ^ p := Nat.mod_lt _ hpos
        have hlt2 : (n / 2 ^ p) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hlt_rhs : n % 2 ^ p + 2 ^ p * ((n / 2 ^ p) % 2) < 2 ^ (p + 1) := by
          rw [hpow]; nlinarith
        have hmod_eq := congrArg (· % 2 ^ (p + 1)) hdiv
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rhs] at hmod_eq
        exact hmod_eq
      have htb : n.testBit p = decide ((n / 2 ^ p) % 2 = 1) := by
        simp [Nat.testBit_eq_decide_div_mod_eq]
      rw [htb, decide_eq_true_eq, hmod2]
      have hpow_sub : 2 ^ (p + 1) - 1 = (2 ^ p - 1) + 2 ^ p * 1 := by
        rw [Nat.pow_succ]; omega
      rw [hpow_sub]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
      · intro heq
        have hltp : n % 2 ^ p < 2 ^ p := Nat.mod_lt _ hpos
        have hmod_b : (n / 2 ^ p) % 2 < 2 := Nat.mod_lt _ (by decide)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmod_b) with h0 | h1'
        · have hz : (n / 2 ^ p) % 2 = 0 := by omega
          rw [hz] at heq
          omega
        · rw [h1'] at heq ⊢
          exact ⟨rfl, by omega⟩

/-- Fundamental increment-carry identity: `(n + 1).testBit p = xor (n.testBit p) (carryBit n p)`. -/
theorem testBit_succ_eq_xor (n p : ℕ) :
    (n + 1).testBit p = xor (n.testBit p) (carryBit n p) := by
  have hpow : 0 < 2 ^ p := Nat.pow_pos (by decide)
  have hmod : n % 2 ^ p < 2 ^ p := Nat.mod_lt _ hpow
  have h1 : (n + 1).testBit p = decide (((n + 1) / 2 ^ p) % 2 = 1) := by
    simp [Nat.testBit_eq_decide_div_mod_eq]
  have h2 : n.testBit p = decide ((n / 2 ^ p) % 2 = 1) := by
    simp [Nat.testBit_eq_decide_div_mod_eq]
  rw [h1, h2]
  by_cases hc : carryBit n p = true
  · rw [hc, Bool.xor_true]
    have hcm := (carryBit_iff_mod n p).mp hc
    have hdiv : (n + 1) / 2 ^ p = n / 2 ^ p + 1 := by
      have hdiv_n : 2 ^ p * (n / 2 ^ p) + n % 2 ^ p = n := Nat.div_add_mod n (2 ^ p)
      have hadd : n + 1 = 2 ^ p * (n / 2 ^ p + 1) + 0 := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hadd, Nat.mul_add_div hpow, Nat.div_eq_of_lt hpow, Nat.add_zero]
    rw [hdiv]
    have hmod2 : (n / 2 ^ p) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmod2) with h0 | h1'
    · have : (n / 2 ^ p) % 2 = 0 := by omega
      simp [this, Nat.add_mod]
    · simp [h1', Nat.add_mod]
  · have hcf : carryBit n p = false := Bool.eq_false_iff.mpr hc
    rw [hcf, Bool.xor_false]
    have hne : n % 2 ^ p ≠ 2 ^ p - 1 := fun h => hc ((carryBit_iff_mod n p).mpr h)
    have hlt_sub : n % 2 ^ p + 1 < 2 ^ p := by omega
    have hdiv : (n + 1) / 2 ^ p = n / 2 ^ p := by
      have hdiv_n := Nat.div_add_mod n (2 ^ p)
      have hadd : n + 1 = 2 ^ p * (n / 2 ^ p) + (n % 2 ^ p + 1) := by omega
      rw [hadd, Nat.mul_add_div hpow, Nat.div_eq_of_lt hlt_sub, Nat.add_zero]
    rw [hdiv]

/-- Any sequence of `(bit, carry)` pairs satisfying `c 0 = true` and `c (p+1) = (b p && c p)`
determines `c` uniquely from `b` (`c p = true ↔ ∀ q < p, b q = true`). -/
theorem carry_chain_unique {W : ℕ} (b c : ℕ → Bool)
    (hc0 : c 0 = true) (hcs : ∀ p, p + 1 < W → c (p + 1) = (b p && c p)) :
    ∀ p < W, c p = true ↔ ∀ q < p, b q = true := by
  intro p hp
  induction p with
  | zero => simp [hc0]
  | succ p ih =>
      rw [hcs p hp, Bool.and_eq_true, ih (by omega)]
      constructor
      · rintro ⟨hbp, hlt⟩ q hq
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
        · exact hlt q hq'
        · exact hbp
      · intro hall
        exact ⟨hall p (Nat.lt_succ_self p), fun q hq => hall q (Nat.lt_succ_of_lt hq)⟩

/-- Any `(bit, carry)` sequence satisfying the carry-chain invariant decodes to a unique `v < 2 ^ W`
with `v.testBit p = b p` and `carryBit v p = c p` for all `p < W`! -/
def bitsToVal (W : ℕ) (b : ℕ → Bool) : ℕ :=
  (List.range W).foldr (fun p acc => if b p then acc + 2 ^ p else acc) 0

/-- `bitsToVal W b < 2 ^ W` and `testBit (bitsToVal W b) p = b p` for all `p < W`. -/
theorem bitsToVal_spec (W : ℕ) (b : ℕ → Bool) :
    bitsToVal W b < 2 ^ W ∧ ∀ p < W, (bitsToVal W b).testBit p = b p := by
  induction W generalizing b with
  | zero => simp [bitsToVal]
  | succ W ih =>
      have hsplit : bitsToVal (W + 1) b =
          (if b 0 then 1 else 0) + 2 * bitsToVal W (fun p => b (p + 1)) := by
        have hfold : ∀ (n : ℕ) (f : ℕ → ℕ),
            (List.range (n + 1)).foldr (fun p acc => if b p then acc + f p else acc) 0 =
              (if b 0 then f 0 else 0) +
                (List.range n).foldr (fun p acc => if b (p + 1) then acc + f (p + 1) else acc) 0 := by
          intro n f
          rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
          change (if b 0 then (List.range n).foldr (fun x y => if b (x + 1) then y + f (x + 1) else y) 0 + f 0
              else (List.range n).foldr (fun x y => if b (x + 1) then y + f (x + 1) else y) 0) = _
          split_ifs <;> omega
        have hmul2 : ∀ (n : ℕ),
            (List.range n).foldr (fun p acc => if b (p + 1) then acc + 2 ^ (p + 1) else acc) 0 =
              2 * (List.range n).foldr (fun p acc => if b (p + 1) then acc + 2 ^ p else acc) 0 := by
          intro n
          induction n with
          | zero => simp
          | succ n ihm =>
              rw [List.range_succ, List.foldr_append, List.foldr_append]
              simp only [List.foldr_cons, List.foldr_nil]
              have hstep : ∀ (xs : List ℕ) (init₁ init₂ : ℕ),
                  init₁ = 2 * init₂ →
                  xs.foldr (fun p acc => if b (p + 1) then acc + 2 ^ (p + 1) else acc) init₁ =
                    2 * xs.foldr (fun p acc => if b (p + 1) then acc + 2 ^ p else acc) init₂ := by
                intro xs init₁ init₂ hi
                induction xs with
                | nil => exact hi
                | cons x xs' ihx =>
                    simp only [List.foldr_cons]
                    rw [ihx]
                    by_cases hbx : b (x + 1) = true
                    · simp [hbx, Nat.pow_succ]; omega
                    · simp [hbx]
              apply hstep
              by_cases hbn : b (n + 1) = true
              · simp [hbn, Nat.pow_succ]; omega
              · simp [hbn]
        unfold bitsToVal
        rw [hfold W (2 ^ ·), hmul2 W]
        simp
      obtain ⟨ih_lt, ih_tb⟩ := ih (fun p => b (p + 1))
      rw [hsplit]
      constructor
      · rw [Nat.pow_succ]; cases b 0 <;> simp <;> omega
      · intro p hp
        cases p with
        | zero =>
            cases b 0 <;> simp [Nat.testBit_zero]
        | succ p =>
            have hp' : p < W := by omega
            have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToVal W (fun p => b (p + 1))) / 2 =
                bitsToVal W (fun p => b (p + 1)) := by
              cases b 0
              · simp
              · simp; omega
            rw [Nat.testBit_succ, hdiv]
            exact ih_tb p hp'

/-- Uniqueness of binary representations below `2 ^ W`. -/
theorem eq_of_testBit_lt {W x y : ℕ} (hx : x < 2 ^ W) (hy : y < 2 ^ W)
    (h : ∀ p < W, x.testBit p = y.testBit p) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < W
  · exact h p hp
  · have hge : W ≤ p := Nat.le_of_not_lt hp
    have hpow : 2 ^ W ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hpow)]

/-- All `W` bits of `i` are `true` iff `i.testBit (W - 1) && carryBit i (W - 1) = true`
(when `1 ≤ W`). -/
theorem all_bits_true_iff_last {W : ℕ} (hW : 1 ≤ W) (i : ℕ) :
    (∀ p < W, i.testBit p = true) ↔ (i.testBit (W - 1) && carryBit i (W - 1)) = true := by
  rw [Bool.and_eq_true, carryBit_iff]
  constructor
  · intro hall
    exact ⟨hall (W - 1) (by omega), fun q hq => hall q (by omega)⟩
  · rintro ⟨hlast, hprev⟩ p hp
    rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hp) with hlt | rfl
    · exact hprev p hlt
    · exact hlast

/-- All `W` bits of `i < 2 ^ W` are `true` iff `i = 2 ^ W - 1`. -/
theorem all_bits_true_iff_eq_pred {W i : ℕ} (hi : i < 2 ^ W) :
    (∀ p < W, i.testBit p = true) ↔ i = 2 ^ W - 1 := by
  constructor
  · intro h
    apply eq_of_testBit_lt hi (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
    intro p hp
    rw [h p hp]
    have hmod := (carryBit_iff_mod (2 ^ W - 1) W).mpr (by
      rw [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))])
    exact ((carryBit_iff (2 ^ W - 1) W).mp hmod p hp).symm
  · rintro rfl p hp
    have hmod : (2 ^ W - 1) % 2 ^ W = 2 ^ W - 1 :=
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
    exact (carryBit_iff (2 ^ W - 1) W).mp ((carryBit_iff_mod (2 ^ W - 1) W).mpr hmod) p hp

/-- All `W` bits of `i < 2 ^ W` are `false` iff `i = 0`. -/
theorem all_bits_false_iff_eq_zero {W i : ℕ} (hi : i < 2 ^ W) :
    (∀ p < W, i.testBit p = false) ↔ i = 0 := by
  constructor
  · intro h
    apply eq_of_testBit_lt hi (Nat.pow_pos (by decide))
    intro p hp
    rw [h p hp, Nat.zero_testBit]
  · rintro rfl p _
    exact Nat.zero_testBit p

/-- Encode a Boolean as `.b0` / `.b1` in `SM73Alpha K`. -/
def boolSym {K : ℕ} (b : Bool) : SM73Alpha K :=
  if b then .b1 else .b0

/-- Encode a `(bit, carry)` pair as a 2-symbol list in `SM73Alpha K`. -/
def pairBits {K : ℕ} (p : Bool × Bool) : List (SM73Alpha K) :=
  [boolSym p.1, boolSym p.2]

/-- `boolSym` is injective. -/
theorem boolSym_injective {K : ℕ} : Function.Injective (boolSym (K := K)) := by
  intro a b h
  cases a <;> cases b <;> simp [boolSym] at h ⊢

/-- `pairBits` is injective. -/
theorem pairBits_injective {K : ℕ} : Function.Injective (pairBits (K := K)) := by
  intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
  simp only [pairBits, List.cons.injEq, and_true] at h
  exact Prod.ext (boolSym_injective h.1) (boolSym_injective h.2)

/-- Address `(bit, carry)` vector of index `i` across bit positions `p`. -/
def addrBits (_W i p : ℕ) : Bool × Bool :=
  (i.testBit p, carryBit i p)

/-- Recursive level-`k` ruler/counter frame over `SM73Alpha K` with base width `m` (`1 ≤ m`)
and leaf payload function `leaf : Fin (tower k m) → List (SM73Alpha K)`:
- Level `0`: `[#_0] ++ leaf 0 ++ [#_0] ++ ... ++ leaf (m-1) ++ [#_0]`.
- Level `k + 1`: `[#_{k+1}] ++ (addrFrame 0 ++ leaf 0) ++ [#_{k+1}] ++ ... ++ [#_{k+1}]`,
  where `addrFrame i = frame K m k _ (fun p => pairBits (addrBits (tower k m) i.val p.val))`. -/
def frame (K m : ℕ) : (k : ℕ) → k < K → (Fin (tower k m) → List (SM73Alpha K)) → List (SM73Alpha K)
  | 0, hk, leaf =>
      [.mark ⟨0, hk⟩] ++ (List.finRange m).flatMap (fun i => leaf i ++ [.mark ⟨0, hk⟩])
  | k + 1, hk, leaf =>
      [.mark ⟨k + 1, hk⟩] ++
        (List.finRange (tower (k + 1) m)).flatMap (fun i =>
          frame K m k (by omega) (fun p => pairBits (addrBits (tower k m) i.val p.val)) ++
            leaf i ++ [.mark ⟨k + 1, hk⟩])

/-- Unique level-`k` Stockmeyer–Meyer yardstick string over `SM73Alpha K` with base width `m`:
all outer leaves are `pairBits (false, false) = [.b0, .b0]`. -/
def yardstickStr (K m k : ℕ) (hk : k < K) : List (SM73Alpha K) :=
  frame K m k hk (fun _ => pairBits (false, false))

/-- Every `frame K m k hk leaf` with `1 ≤ m` and nonempty leaves has length at least `tower k m`. -/
theorem frame_length_ge {K m k : ℕ} (hk : k < K) (hm : 1 ≤ m)
    {leaf : Fin (tower k m) → List (SM73Alpha K)} (hleaf : ∀ i, 1 ≤ (leaf i).length) :
    tower k m ≤ (frame K m k hk leaf).length := by
  have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (c : ℕ),
      (∀ x ∈ l, c ≤ (f x).length) → l.length * c ≤ (l.flatMap f).length := by
    intro α β l f c hc
    induction l with
    | nil => simp
    | cons x l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hx := hc x List.mem_cons_self
        have hl := ih (fun y hy => hc y (List.mem_cons_of_mem x hy))
        omega
  cases k with
  | zero =>
      simp only [frame, List.length_append, List.length_cons, List.length_nil, tower_zero]
      have hl := hflat (List.finRange m) (fun (i : Fin m) => leaf i ++ [.mark ⟨0, hk⟩]) 2
        (fun i _ => by
          simp only [List.length_append, List.length_cons, List.length_nil]
          have := hleaf i
          omega)
      rw [List.length_finRange] at hl
      nlinarith
  | succ k =>
      simp only [frame, List.length_append, List.length_cons, List.length_nil]
      have hl := hflat (List.finRange (tower (k + 1) m))
        (fun (i : Fin (tower (k + 1) m)) =>
          frame K m k (by omega) (fun p => pairBits (addrBits (tower k m) i.val p.val)) ++
            leaf i ++ [.mark ⟨k + 1, hk⟩])
        1 (fun _ _ => by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [List.length_finRange, Nat.mul_one] at hl
      omega

/-- Unconditional length lower bound: for all `1 ≤ m`, `(yardstickStr K m k hk).length ≥ tower k m`
(in particular `≥ tower k 1` for `m = 1` and `≥ tower k n` for `m = n`). -/
theorem yardstickStr_length_ge {K m k : ℕ} (hk : k < K) (hm : 1 ≤ m) :
    tower k m ≤ (yardstickStr K m k hk).length :=
  frame_length_ge hk hm (fun _ => by simp [pairBits])

/-- Every symbol inside `frame K m k hk leaf` (when leaves contain only `b0, b1`) is either `b0`,
`b1`, or `mark j` with `j ≤ k`. -/
theorem frame_marks_le {K m k : ℕ} (hk : k < K)
    {leaf : Fin (tower k m) → List (SM73Alpha K)}
    (hleaf : ∀ i c, c ∈ leaf i → c = .b0 ∨ c = .b1) :
    ∀ c ∈ frame K m k hk leaf, c = .b0 ∨ c = .b1 ∨ ∃ j : Fin K, j.val ≤ k ∧ c = .mark j := by
  induction k with
  | zero =>
      intro c hc
      simp only [frame, List.mem_append, List.mem_cons] at hc
      rcases hc with (rfl | h0) | hfm
      · exact Or.inr (Or.inr ⟨⟨0, hk⟩, le_refl 0, rfl⟩)
      · cases h0
      · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hfm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hci
        rcases hci with hci | rfl
        · rcases hleaf i c hci with rfl | rfl <;> simp
        · exact Or.inr (Or.inr ⟨⟨0, hk⟩, le_refl 0, rfl⟩)
  | succ k ih =>
      intro c hc
      simp only [frame, List.mem_append, List.mem_cons] at hc
      rcases hc with (rfl | h0) | hfm
      · exact Or.inr (Or.inr ⟨⟨k + 1, hk⟩, le_refl (k + 1), rfl⟩)
      · cases h0
      · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hfm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hci
        rcases hci with (hci | hci) | rfl
        · have ih' := ih (by omega) (fun p x hx => by
            simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> [cases (addrBits (tower k m) i.val p.val).1;
              cases (addrBits (tower k m) i.val p.val).2] <;> simp [boolSym]) c hci
          rcases ih' with rfl | rfl | ⟨j, hj, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨j, Nat.le_succ_of_le hj, rfl⟩)
        · rcases hleaf i c hci with rfl | rfl <;> simp
        · exact Or.inr (Or.inr ⟨⟨k + 1, hk⟩, le_refl (k + 1), rfl⟩)

/-- Every `frame K m k hk leaf` with `1 ≤ m` begins and ends with `.mark ⟨k, hk⟩`
(and has length `≥ 2`). -/
theorem frame_head_last {K m k : ℕ} (hk : k < K) (hm : 1 ≤ m)
    (leaf : Fin (tower k m) → List (SM73Alpha K)) :
    ∃ mid : List (SM73Alpha K), frame K m k hk leaf = [.mark ⟨k, hk⟩] ++ mid ++ [.mark ⟨k, hk⟩] := by
  have hflat_last : ∀ {α : Type} (l : List α) (f : α → List (SM73Alpha K)) (c : SM73Alpha K),
      l ≠ [] → (∀ x ∈ l, ∃ p, f x = p ++ [c]) → ∃ p, l.flatMap f = p ++ [c] := by
    intro α l f c hlne hf
    obtain ⟨p0, x0, hpx⟩ : ∃ p0 x0, l = p0 ++ [x0] :=
      ⟨l.dropLast, l.getLast hlne, (List.dropLast_append_getLast hlne).symm⟩
    obtain ⟨px, hfx⟩ := hf x0 (by rw [hpx]; simp)
    refine ⟨p0.flatMap f ++ px, ?_⟩
    rw [hpx, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hfx,
      List.append_assoc]
  cases k with
  | zero =>
      have hne : List.finRange (tower 0 m) ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [tower_zero] at this; omega
      obtain ⟨mid, hmid⟩ := hflat_last (List.finRange (tower 0 m)) (fun j => leaf j ++ [.mark ⟨0, hk⟩])
        (.mark ⟨0, hk⟩) hne (fun j _ => ⟨leaf j, rfl⟩)
      refine ⟨mid, ?_⟩
      change [SM73Alpha.mark ⟨0, hk⟩] ++
        (List.finRange (tower 0 m)).flatMap (fun i => leaf i ++ [SM73Alpha.mark ⟨0, hk⟩]) = _
      rw [hmid, List.append_assoc]
  | succ k =>
      have hne : List.finRange (tower (k + 1) m) ≠ [] := by
        intro h0; have := congrArg List.length h0; simp at this
      obtain ⟨mid, hmid⟩ := hflat_last (List.finRange (tower (k + 1) m))
        (fun j => frame K m k (by omega) (fun p => pairBits (addrBits (tower k m) j.val p.val)) ++
          leaf j ++ [.mark ⟨k + 1, hk⟩])
        (.mark ⟨k + 1, hk⟩) hne (fun j _ => ⟨_, rfl⟩)
      refine ⟨mid, ?_⟩
      change [SM73Alpha.mark ⟨k + 1, hk⟩] ++ _ = _
      rw [hmid, List.append_assoc]

/-! ## Section 5: Tower Evaluation Witnesses, Delimiter Decomposition, and `frame` Injectivity -/

/-- Small exact values of `tower` for concrete witnesses (`k = 0, 1, 2` with base `2`). -/
@[simp] theorem tower_eval_base2 :
    tower 0 2 = 2 ∧ tower 1 2 = 4 ∧ tower 2 2 = 16 ∧
      tower 0 1 = 1 ∧ tower 1 1 = 2 ∧ tower 2 1 = 4 ∧ tower 3 1 = 16 := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> decide

/-- Delimiter prefix uniqueness: if `sep ∉ a` and `sep ∉ b`, then `a ++ sep :: r₁ = b ++ sep :: r₂`
forces `a = b` and `r₁ = r₂`. -/
theorem delim_prefix_unique {α : Type*} (sep : α) :
    ∀ {a b r₁ r₂ : List α}, sep ∉ a → sep ∉ b →
      a ++ sep :: r₁ = b ++ sep :: r₂ → a = b ∧ r₁ = r₂
  | [], [], r₁, r₂, _, _, h => by simp only [List.nil_append, List.cons.injEq, true_and] at h; exact ⟨rfl, h⟩
  | [], x :: b, r₁, r₂, _, hb, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (fun he => hb (he ▸ List.mem_cons_self))
  | x :: a, [], r₁, r₂, ha, _, h => by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (fun he => ha (he ▸ List.mem_cons_self))
  | x :: a, y :: b, r₁, r₂, ha, hb, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      have hxy := h.1
      subst hxy
      obtain ⟨hab, hr⟩ := delim_prefix_unique sep
        (fun hm => ha (List.mem_cons_of_mem _ hm))
        (fun hm => hb (List.mem_cons_of_mem _ hm)) h.2
      exact ⟨congrArg (x :: ·) hab, hr⟩

/-- Injectivity of `bs.flatMap (· ++ [sep])` on lists of `sep`-free blocks. -/
theorem delim_flatMap_injective {α : Type*} (sep : α) :
    ∀ {bs₁ bs₂ : List (List α)},
      (∀ b ∈ bs₁, sep ∉ b) → (∀ b ∈ bs₂, sep ∉ b) →
      bs₁.flatMap (· ++ [sep]) = bs₂.flatMap (· ++ [sep]) → bs₁ = bs₂
  | [], [], _, _, _ => rfl
  | [], b :: bs₂, _, _, h => by
      have hlen := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        List.length_cons] at hlen
      omega
  | a :: bs₁, [], _, _, h => by
      have hlen := congrArg List.length h
      simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons,
        List.length_nil] at hlen
      omega
  | a :: bs₁, b :: bs₂, h₁, h₂, h => by
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨hab, hrest⟩ := delim_prefix_unique sep
        (h₁ a List.mem_cons_self) (h₂ b List.mem_cons_self) h
      subst hab
      exact congrArg (a :: ·) (delim_flatMap_injective sep
        (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) hrest)

/-- Every word `p` splits as `bs.flatMap (· ++ [sep]) ++ tail` with `sep ∉ b` for all `b ∈ bs`
and `sep ∉ tail`. -/
theorem delim_split_exists {α : Type*} [DecidableEq α] (sep : α) (p : List α) :
    ∃ (bs : List (List α)) (tail : List α),
      (∀ b ∈ bs, sep ∉ b) ∧ sep ∉ tail ∧ p = bs.flatMap (· ++ [sep]) ++ tail := by
  induction p with
  | nil => exact ⟨[], [], fun _ hx => False.elim (List.not_mem_nil hx), by simp, rfl⟩
  | cons x xs ih =>
      obtain ⟨bs, tail, hbs, htail, hpx⟩ := ih
      by_cases hx : x = sep
      · subst hx
        refine ⟨[] :: bs, tail, fun b hb => ?_, htail, ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · simp
          · exact hbs b hb'
        · simp [hpx]
      · cases bs with
        | nil =>
            refine ⟨[], x :: tail, fun _ h => False.elim (List.not_mem_nil h), ?_, ?_⟩
            · simp [Ne.symm hx, htail]
            · simp [hpx]
        | cons b bs' =>
            refine ⟨(x :: b) :: bs', tail, fun c hc => ?_, htail, ?_⟩
            · rcases List.mem_cons.mp hc with rfl | hc'
              · have hb0 := hbs b List.mem_cons_self
                simp [Ne.symm hx, hb0]
              · exact hbs c (List.mem_cons_of_mem _ hc')
            · simp [hpx]

/-- Any word starting and ending with `sep` of length `≥ 2` decomposes as `[sep] ++ bs.flatMap (· ++ [sep])`
with `bs ≠ []` and `∀ b ∈ bs, sep ∉ b`. -/
theorem delim_blocks_of_head_last {α : Type*} [DecidableEq α] (sep : α) {w mid : List α}
    (hw : w = [sep] ++ mid ++ [sep]) :
    ∃ bs : List (List α), bs ≠ [] ∧ (∀ b ∈ bs, sep ∉ b) ∧
      w = [sep] ++ bs.flatMap (· ++ [sep]) := by
  obtain ⟨bs, tail, hbs, htail, hmid⟩ := delim_split_exists sep mid
  refine ⟨bs ++ [tail], by simp, fun b hb => ?_, ?_⟩
  · rcases List.mem_append.mp hb with hb' | hbt
    · exact hbs b hb'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbt
      subst hbt
      exact htail
  · rw [hw, hmid, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp [List.append_assoc]

/-- Every marker inside `frame K m k hk leaf` (when leaves contain only `.b0`/`.b1`) has index
`≤ k`; hence `.mark j` never occurs when `k < j.val`. -/
theorem frame_not_mem_mark_gt {K m k : ℕ} (hk : k < K)
    {leaf : Fin (tower k m) → List (SM73Alpha K)}
    (hleaf : ∀ i c, c ∈ leaf i → c = .b0 ∨ c = .b1)
    {j : Fin K} (hj : k < j.val) :
    SM73Alpha.mark j ∉ frame K m k hk leaf := by
  intro hmem
  rcases frame_marks_le hk hleaf _ hmem with h0 | h1 | ⟨j', hj', heq⟩
  · cases h0
  · cases h1
  · cases heq
    omega

/-- Injectivity of `frame`: if `leaf₁, leaf₂` use only `{b0, b1}`, then
`frame K m k hk leaf₁ = frame K m k hk leaf₂` forces `leaf₁ = leaf₂`. -/
theorem frame_injective {K m k : ℕ} (hk : k < K)
    {leaf₁ leaf₂ : Fin (tower k m) → List (SM73Alpha K)}
    (h₁ : ∀ i c, c ∈ leaf₁ i → c = .b0 ∨ c = .b1)
    (h₂ : ∀ i c, c ∈ leaf₂ i → c = .b0 ∨ c = .b1)
    (heq : frame K m k hk leaf₁ = frame K m k hk leaf₂) :
    leaf₁ = leaf₂ := by
  funext i
  cases k with
  | zero =>
      simp only [frame] at heq
      have hrest := List.append_cancel_left heq
      have hnot₁ : ∀ b ∈ (List.finRange (tower 0 m)).map leaf₁,
          SM73Alpha.mark ⟨0, hk⟩ ∉ b := by
        intro b hb hm
        rcases List.mem_map.mp hb with ⟨r, _, rfl⟩
        rcases h₁ r _ hm with h | h <;> cases h
      have hnot₂ : ∀ b ∈ (List.finRange (tower 0 m)).map leaf₂,
          SM73Alpha.mark ⟨0, hk⟩ ∉ b := by
        intro b hb hm
        rcases List.mem_map.mp hb with ⟨r, _, rfl⟩
        rcases h₂ r _ hm with h | h <;> cases h
      have hmap_rew₁ : (List.finRange (tower 0 m)).flatMap (fun r => leaf₁ r ++ [.mark ⟨0, hk⟩]) =
          ((List.finRange (tower 0 m)).map leaf₁).flatMap (· ++ [.mark ⟨0, hk⟩]) := by
        rw [List.flatMap_map]
      have hmap_rew₂ : (List.finRange (tower 0 m)).flatMap (fun r => leaf₂ r ++ [.mark ⟨0, hk⟩]) =
          ((List.finRange (tower 0 m)).map leaf₂).flatMap (· ++ [.mark ⟨0, hk⟩]) := by
        rw [List.flatMap_map]
      change (List.finRange (tower 0 m)).flatMap (fun r => leaf₁ r ++ [.mark ⟨0, hk⟩]) =
          (List.finRange (tower 0 m)).flatMap (fun r => leaf₂ r ++ [.mark ⟨0, hk⟩]) at hrest
      rw [hmap_rew₁, hmap_rew₂] at hrest
      have hmap := delim_flatMap_injective (SM73Alpha.mark ⟨0, hk⟩) hnot₁ hnot₂ hrest
      have hidx := congrArg (·[i.val]?) hmap
      have hfr : (List.finRange (tower 0 m))[i.val]? = some i := by
        rw [List.getElem?_eq_getElem (List.length_finRange.symm ▸ i.isLt), List.getElem_finRange]
        rfl
      rw [List.getElem?_map, List.getElem?_map, hfr] at hidx
      simp only [Option.map_some, Option.some.injEq] at hidx
      exact hidx
  | succ k =>
      simp only [frame] at heq
      have hrest := List.append_cancel_left heq
      have haddr_bits : ∀ (r : Fin (tower (k + 1) m)) (p : Fin (tower k m)) (c : SM73Alpha K),
          c ∈ pairBits (addrBits (tower k m) r.val p.val) → c = .b0 ∨ c = .b1 := by
        intro r p c hc
        simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> [cases (addrBits (tower k m) r.val p.val).1;
          cases (addrBits (tower k m) r.val p.val).2] <;> simp [boolSym]
      let blk₁ (r : Fin (tower (k + 1) m)) :=
        frame K m k (by omega) (fun p => pairBits (addrBits (tower k m) r.val p.val)) ++ leaf₁ r
      let blk₂ (r : Fin (tower (k + 1) m)) :=
        frame K m k (by omega) (fun p => pairBits (addrBits (tower k m) r.val p.val)) ++ leaf₂ r
      have hnot₁ : ∀ b ∈ (List.finRange (tower (k + 1) m)).map blk₁,
          SM73Alpha.mark ⟨k + 1, hk⟩ ∉ b := by
        intro b hb hm
        rcases List.mem_map.mp hb with ⟨r, _, rfl⟩
        rcases List.mem_append.mp hm with hm_f | hm_l
        · exact frame_not_mem_mark_gt (by omega) (haddr_bits r) (Nat.lt_succ_self k) hm_f
        · rcases h₁ r _ hm_l with h | h <;> cases h
      have hnot₂ : ∀ b ∈ (List.finRange (tower (k + 1) m)).map blk₂,
          SM73Alpha.mark ⟨k + 1, hk⟩ ∉ b := by
        intro b hb hm
        rcases List.mem_map.mp hb with ⟨r, _, rfl⟩
        rcases List.mem_append.mp hm with hm_f | hm_l
        · exact frame_not_mem_mark_gt (by omega) (haddr_bits r) (Nat.lt_succ_self k) hm_f
        · rcases h₂ r _ hm_l with h | h <;> cases h
      have hmap_rew₁ : (List.finRange (tower (k + 1) m)).flatMap (fun r => blk₁ r ++ [.mark ⟨k + 1, hk⟩]) =
          ((List.finRange (tower (k + 1) m)).map blk₁).flatMap (· ++ [.mark ⟨k + 1, hk⟩]) := by
        rw [List.flatMap_map]
      have hmap_rew₂ : (List.finRange (tower (k + 1) m)).flatMap (fun r => blk₂ r ++ [.mark ⟨k + 1, hk⟩]) =
          ((List.finRange (tower (k + 1) m)).map blk₂).flatMap (· ++ [.mark ⟨k + 1, hk⟩]) := by
        rw [List.flatMap_map]
      change (List.finRange (tower (k + 1) m)).flatMap (fun r => blk₁ r ++ [.mark ⟨k + 1, hk⟩]) =
          (List.finRange (tower (k + 1) m)).flatMap (fun r => blk₂ r ++ [.mark ⟨k + 1, hk⟩]) at hrest
      rw [hmap_rew₁, hmap_rew₂] at hrest
      have hmap := delim_flatMap_injective (SM73Alpha.mark ⟨k + 1, hk⟩) hnot₁ hnot₂ hrest
      have hidx := congrArg (·[i.val]?) hmap
      have hfr : (List.finRange (tower (k + 1) m))[i.val]? = some i := by
        rw [List.getElem?_eq_getElem (List.length_finRange.symm ▸ i.isLt), List.getElem_finRange]
        rfl
      rw [List.getElem?_map, List.getElem?_map, hfr] at hidx
      simp only [Option.map_some, Option.some.injEq] at hidx
      exact List.append_cancel_left hidx

/-! ## Section 5: Star-Free Alphabet/Delimiter Primitives & Frame Decompositions -/

/-- Regex matching a single binary symbol `.b0` or `.b1` in `SM73Alpha K`. -/
def anyBit (K : ℕ) : SFRegex (SM73Alpha K) :=
  .union (.char .b0) (.char .b1)

/-- Language of `anyBit K`. -/
@[simp] theorem anyBit_lang (K : ℕ) (w : List (SM73Alpha K)) :
    w ∈ (anyBit K).lang ↔ w = [.b0] ∨ w = [.b1] := by
  simp [anyBit, SFRegex.lang, or_comm]

/-- Size and negation depth of `anyBit K`. -/
@[simp] theorem anyBit_metrics (K : ℕ) :
    (anyBit K).size = 3 ∧ (anyBit K).negDepth = 0 :=
  ⟨rfl, rfl⟩

/-- Regex matching pure binary words `{.b0, .b1}^len` of exact length `len`. -/
def bitsLen (K len : ℕ) : SFRegex (SM73Alpha K) :=
  SFRegex.pow (anyBit K) len

/-- Exact language characterization of `bitsLen K len`. -/
theorem bitsLen_lang (K len : ℕ) (w : List (SM73Alpha K)) :
    w ∈ (bitsLen K len).lang ↔ w.length = len ∧ ∀ c ∈ w, c = .b0 ∨ c = .b1 := by
  rw [bitsLen, SFRegex.pow_lang]
  have hpred : (anyBit K).lang = { u : List (SM73Alpha K) | ∃ a, (a = .b0 ∨ a = .b1) ∧ u = [a] } := by
    ext u
    simp only [anyBit_lang, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.b0, Or.inl rfl, rfl⟩
      · exact ⟨.b1, Or.inr rfl, rfl⟩
    · rintro ⟨a, ha | ha, rfl⟩ <;> simp [ha]
  rw [hpred]
  exact langPow_pred_char (fun a : SM73Alpha K => a = .b0 ∨ a = .b1) len w

/-- AST size bound for `bitsLen K len`. -/
theorem bitsLen_size_le (K len : ℕ) : (bitsLen K len).size ≤ 4 * len + 1 := by
  have h := SFRegex.pow_size_le (anyBit K) len
  have hsz : (anyBit K).size = 3 := rfl
  rw [hsz] at h
  dsimp only [bitsLen]
  omega

/-- Negation depth of `bitsLen K len` is `0`. -/
@[simp] theorem bitsLen_negDepth (K len : ℕ) : (bitsLen K len).negDepth = 0 := by
  rw [bitsLen]
  exact Nat.eq_zero_of_le_zero (by simpa [anyBit_metrics] using SFRegex.pow_negDepth (anyBit K) len)

/-- Regex matching `len`-bit words whose `pos`-th symbol equals `boolSym b`. -/
def bitAt (K len : ℕ) (pos : Fin len) (b : Bool) : SFRegex (SM73Alpha K) :=
  .concat (bitsLen K pos.val) (.concat (.char (boolSym b)) (bitsLen K (len - 1 - pos.val)))

/-- Exact language characterization of `bitAt K len pos b`. -/
theorem bitAt_lang (K len : ℕ) (pos : Fin len) (b : Bool) (w : List (SM73Alpha K)) :
    w ∈ (bitAt K len pos b).lang ↔
      w.length = len ∧ (∀ c ∈ w, c = .b0 ∨ c = .b1) ∧ w[pos.val]? = some (boolSym b) := by
  simp only [bitAt, SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, bitsLen_lang]
  have hbool : @boolSym K b = .b0 ∨ @boolSym K b = .b1 := by cases b <;> simp [boolSym]
  constructor
  · rintro ⟨u, _, ⟨hu_len, hu_bits⟩, ⟨x, v, rfl, ⟨hv_len, hv_bits⟩, rfl⟩, rfl⟩
    refine ⟨?_, fun c hc => ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rcases List.mem_append.mp hc with hcu | hcv
      · exact hu_bits c hcu
      · rcases List.mem_cons.mp hcv with rfl | hcv'
        · exact hbool
        · exact hv_bits c hcv'
    · rw [List.getElem?_append_right (by omega), hu_len, Nat.sub_self, List.singleton_append,
        List.getElem?_cons_zero]
  · rintro ⟨hlen, hbits, hget⟩
    have hlt : pos.val < w.length := hlen ▸ pos.isLt
    have heq_take := List.take_append_drop pos.val w
    have hdrop : w.drop pos.val = boolSym b :: w.drop (pos.val + 1) := by
      have hne : w.drop pos.val ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_drop, List.length_nil] at this
        omega
      cases hd : w.drop pos.val with
      | nil => exact absurd hd hne
      | cons c cs =>
          have hc : w[pos.val]? = some c := by
            rw [← heq_take, List.getElem?_append_right (by simp), List.length_take_of_le (by omega),
              Nat.sub_self, hd, List.getElem?_cons_zero]
          rw [hget, Option.some.injEq] at hc
          subst hc
          have hcs : cs = w.drop (pos.val + 1) := by
            have := congrArg (List.drop 1) hd
            simpa [List.drop_drop, Nat.add_comm] using this.symm
          rw [hcs]
    refine ⟨w.take pos.val, boolSym b :: w.drop (pos.val + 1), ?_, ⟨[boolSym b], w.drop (pos.val + 1),
      rfl, ⟨by simp; omega, fun c hc => hbits c (List.mem_of_mem_drop hc)⟩, rfl⟩,
      by rw [← hdrop, heq_take]⟩
    exact ⟨by simp; omega, fun c hc => hbits c (List.mem_of_mem_take hc)⟩

/-- AST size bound for `bitAt K len pos b`. -/
theorem bitAt_size_le (K len : ℕ) (pos : Fin len) (b : Bool) :
    (bitAt K len pos b).size ≤ 4 * len + 5 := by
  have h1 := bitsLen_size_le K pos.val
  have h2 := bitsLen_size_le K (len - 1 - pos.val)
  have hlt := pos.isLt
  simp only [bitAt, SFRegex.size]
  omega

/-- Negation depth of `bitAt K len pos b` is `0`. -/
@[simp] theorem bitAt_negDepth (K len : ℕ) (pos : Fin len) (b : Bool) :
    (bitAt K len pos b).negDepth = 0 := by
  simp [bitAt, SFRegex.negDepth]

/-- Regex matching 2-bit word `pairBits (b, c)`. -/
def pairRegex (K : ℕ) (b c : Bool) : SFRegex (SM73Alpha K) :=
  SFRegex.exactWord (pairBits (b, c))

/-- List of all markers `.mark r` in `SM73Alpha K` with `j ≤ r.val`. -/
def marksGeList (K j : ℕ) : List (SM73Alpha K) :=
  ((List.finRange K).filter (fun r : Fin K => decide (j ≤ r.val))).map SM73Alpha.mark

/-- Membership in `marksGeList K j`. -/
theorem mem_marksGeList_iff {K j : ℕ} {a : SM73Alpha K} :
    a ∈ marksGeList K j ↔ ∃ r : Fin K, j ≤ r.val ∧ a = .mark r := by
  simp only [marksGeList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩

/-- Length of `marksGeList K j` is at most `K`. -/
theorem marksGeList_length_le (K j : ℕ) : (marksGeList K j).length ≤ K := by
  rw [marksGeList, List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- Regex matching words containing at least one marker `.mark r` with `j ≤ r.val`. -/
def hasMarkGe (K j : ℕ) : SFRegex (SM73Alpha K) :=
  .concat SFRegex.sigmaStar
    (.concat (SFRegex.unionList ((marksGeList K j).map SFRegex.char)) SFRegex.sigmaStar)

/-- Exact language characterization of `hasMarkGe K j`. -/
theorem hasMarkGe_lang (K j : ℕ) (w : List (SM73Alpha K)) :
    w ∈ (hasMarkGe K j).lang ↔ ∃ r : Fin K, j ≤ r.val ∧ SM73Alpha.mark r ∈ w := by
  simp only [hasMarkGe, SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
    true_and, SFRegex.mem_unionList_lang, List.mem_map, mem_marksGeList_iff]
  constructor
  · rintro ⟨u, _, ⟨x, v, ⟨e, ⟨a, ⟨r, hr, rfl⟩, rfl⟩, hxe⟩, rfl⟩, rfl⟩
    simp only [SFRegex.lang, Set.mem_singleton_iff] at hxe
    subst hxe
    exact ⟨r, hr, by simp⟩
  · rintro ⟨r, hr, hmem⟩
    rcases List.append_of_mem hmem with ⟨u, v, rfl⟩
    exact ⟨u, .mark r :: v, ⟨[.mark r], v, ⟨.char (.mark r), ⟨.mark r, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩

/-- AST size bound for `hasMarkGe K j`. -/
theorem hasMarkGe_size_le (K j : ℕ) : (hasMarkGe K j).size ≤ 2 * K + 8 := by
  have hun : (SFRegex.unionList ((marksGeList K j).map SFRegex.char)).size ≤ 2 * K + 1 := by
    have h := SFRegex.unionList_size_le (es := (marksGeList K j).map SFRegex.char) (B := 1)
      (fun e he => by rcases List.mem_map.mp he with ⟨c, _, rfl⟩; rfl)
    rw [List.length_map] at h
    have hm := marksGeList_length_le K j
    nlinarith
  simp only [hasMarkGe, SFRegex.size, SFRegex.sigmaStar_metrics]
  omega

/-- Negation depth of `hasMarkGe K j` is at most `1`. -/
theorem hasMarkGe_negDepth_le (K j : ℕ) : (hasMarkGe K j).negDepth ≤ 1 := by
  have hun : (SFRegex.unionList ((marksGeList K j).map SFRegex.char)).negDepth ≤ 0 :=
    SFRegex.unionList_negDepth_le (fun e he => by
      rcases List.mem_map.mp he with ⟨c, _, rfl⟩; rfl)
  simp only [hasMarkGe, SFRegex.negDepth, SFRegex.sigmaStar_metrics]
  omega

/-- Regex matching words containing NO marker `.mark r` with `j ≤ r.val`. -/
def noMarkGe (K j : ℕ) : SFRegex (SM73Alpha K) :=
  .compl (hasMarkGe K j)

/-- Exact language characterization of `noMarkGe K j`. -/
theorem noMarkGe_lang (K j : ℕ) (w : List (SM73Alpha K)) :
    w ∈ (noMarkGe K j).lang ↔ ∀ r : Fin K, j ≤ r.val → SM73Alpha.mark r ∉ w := by
  simp only [noMarkGe, SFRegex.lang, Set.mem_compl_iff, hasMarkGe_lang, not_exists, not_and]

/-- AST size bound for `noMarkGe K j`. -/
theorem noMarkGe_size_le (K j : ℕ) : (noMarkGe K j).size ≤ 2 * K + 9 := by
  have := hasMarkGe_size_le K j
  simp only [noMarkGe, SFRegex.size]
  omega

/-- Negation depth of `noMarkGe K j` is at most `2`. -/
theorem noMarkGe_negDepth_le (K j : ℕ) : (noMarkGe K j).negDepth ≤ 2 := by
  have := hasMarkGe_negDepth_le K j
  simp only [noMarkGe, SFRegex.negDepth]
  omega

/-- Pure `{.b0, .b1}` words belong to `noMarkGe K j`. -/
theorem bits_mem_noMarkGe {K j : ℕ} {w : List (SM73Alpha K)}
    (hw : ∀ c ∈ w, c = .b0 ∨ c = .b1) : w ∈ (noMarkGe K j).lang := by
  rw [noMarkGe_lang]
  intro r _ hmem
  rcases hw _ hmem with h | h <;> cases h

/-- Monotonicity of `noMarkGe`: lowering threshold preserves avoidance at higher indices. -/
theorem noMarkGe_mono {K a b : ℕ} (hab : a ≤ b) {w : List (SM73Alpha K)}
    (hw : w ∈ (noMarkGe K a).lang) : w ∈ (noMarkGe K b).lang := by
  rw [noMarkGe_lang] at hw ⊢
  intro s hs
  exact hw s (le_trans hab hs)

/-- Concatenation closure of `noMarkGe K j`. -/
theorem noMarkGe_append {K j : ℕ} {u v : List (SM73Alpha K)}
    (hu : u ∈ (noMarkGe K j).lang) (hv : v ∈ (noMarkGe K j).lang) :
    (u ++ v) ∈ (noMarkGe K j).lang := by
  rw [noMarkGe_lang] at hu hv ⊢
  intro s hs hmem
  rcases List.mem_append.mp hmem with h | h
  · exact hu s hs h
  · exact hv s hs h

/-- Words produced by `frame K m k hk leaf` with binary leaves belong to `noMarkGe K (k + 1)`. -/
theorem frame_mem_noMarkGe_succ {K m k : ℕ} (hk : k < K)
    {leaf : Fin (tower k m) → List (SM73Alpha K)}
    (hleaf : ∀ i c, c ∈ leaf i → c = .b0 ∨ c = .b1) :
    frame K m k hk leaf ∈ (noMarkGe K (k + 1)).lang := by
  rw [noMarkGe_lang]
  intro r hr
  exact frame_not_mem_mark_gt hk hleaf (by omega)

/-- Auxiliary splitting lemma at the first occurrence of delimiter `sep` after a `sep`-free block `b`. -/
theorem split_no_sep_eq {α : Type*} (sep : α) :
    ∀ {xs b r₁ r₂ : List α}, sep ∉ b →
      xs ++ sep :: r₁ = b ++ sep :: r₂ →
      (xs = b ∧ r₁ = r₂) ∨ (∃ xs', xs = b ++ sep :: xs' ∧ xs' ++ sep :: r₁ = r₂)
  | [], [], r₁, r₂, _, h => by
      simp only [List.nil_append, List.cons.injEq, true_and] at h
      exact Or.inl ⟨rfl, h⟩
  | y :: xs, [], r₁, r₂, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨xs, by simp [h.1], h.2⟩
  | [], z :: b, r₁, r₂, hb, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (fun he => hb (he ▸ List.mem_cons_self))
  | y :: xs, z :: b, r₁, r₂, hb, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      rcases split_no_sep_eq sep (fun hm => hb (List.mem_cons_of_mem _ hm)) hrest with
        ⟨rfl, rfl⟩ | ⟨xs', rfl, hr⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨xs', by simp, hr⟩

/-- Middle subblock extraction from `bs.flatMap (· ++ [sep])` without a leading `sep`. -/
theorem delim_split_subblock_mid {α : Type*} (sep : α) :
    ∀ {bs : List (List α)} {u c v : List α},
      (∀ b ∈ bs, sep ∉ b) → sep ∉ c →
      u ++ [sep] ++ c ++ [sep] ++ v = bs.flatMap (· ++ [sep]) →
      ∃ b0 : List α, ∃ pre post : List (List α),
        bs = b0 :: (pre ++ [c] ++ post) ∧
        b0 ++ [sep] ++ pre.flatMap (· ++ [sep]) = u ++ [sep] ∧
        post.flatMap (· ++ [sep]) = v
  | [], u, c, v, _, _, h => by
      exfalso
      have hlen := congrArg List.length h
      simp only [List.flatMap_nil, List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  | b :: bs', u, c, v, hbs, hc, h => by
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      rcases split_no_sep_eq sep (hbs b List.mem_cons_self) h with ⟨hub, hrest⟩ | ⟨xs', hux, hrest⟩
      · cases bs' with
        | nil =>
            exfalso
            have hlen := congrArg List.length hrest
            simp at hlen
        | cons b₁ post =>
            simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at hrest
            obtain ⟨hcb, hpost⟩ := delim_prefix_unique sep hc (hbs b₁ (by simp)) hrest
            rw [hcb]
            exact ⟨b, [], post, rfl, by simp [hub], hpost.symm⟩
      · obtain ⟨b₁, pre', post', hbs', hu', hv'⟩ := delim_split_subblock_mid sep
          (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hc (by simpa [List.append_assoc] using hrest)
        refine ⟨b, b₁ :: pre', post', ?_, ?_, hv'⟩
        · simp [hbs']
        · simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at hu' ⊢
          rw [hu', hux]
          simp [List.append_assoc]

/-- Exact subblock decomposition inside `[sep] ++ bs.flatMap (· ++ [sep])`. -/
theorem delim_split_subblock {α : Type*} (sep : α) {bs : List (List α)} {u c v : List α}
    (hbs : ∀ b ∈ bs, sep ∉ b) (hc : sep ∉ c)
    (h : u ++ [sep] ++ c ++ [sep] ++ v = [sep] ++ bs.flatMap (· ++ [sep])) :
    ∃ pre post : List (List α),
      bs = pre ++ [c] ++ post ∧
      [sep] ++ pre.flatMap (· ++ [sep]) = u ++ [sep] ∧
      post.flatMap (· ++ [sep]) = v := by
  cases u with
  | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at h
      cases bs with
      | nil =>
          exfalso
          have hlen := congrArg List.length h
          simp at hlen
      | cons b post =>
          simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
          obtain ⟨hcb, hv⟩ := delim_prefix_unique sep hc (hbs b List.mem_cons_self) h
          rw [hcb]
          exact ⟨[], post, rfl, rfl, hv.symm⟩
  | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hx, hrest⟩ := h
      obtain ⟨b0, pre', post, rfl, hu', hv⟩ := delim_split_subblock_mid sep hbs hc (by
        simpa [List.append_assoc] using hrest)
      refine ⟨b0 :: pre', post, rfl, ?_, hv⟩
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at hu' ⊢
      rw [hu', hx]
      simp

/-- Exact adjacent-pair decomposition inside `[sep] ++ bs.flatMap (· ++ [sep])`. -/
theorem delim_split_adj_subblocks {α : Type*} (sep : α) {bs : List (List α)} {u c₁ c₂ v : List α}
    (hbs : ∀ b ∈ bs, sep ∉ b) (hc₁ : sep ∉ c₁) (hc₂ : sep ∉ c₂)
    (h : u ++ [sep] ++ c₁ ++ [sep] ++ c₂ ++ [sep] ++ v = [sep] ++ bs.flatMap (· ++ [sep])) :
    ∃ pre post : List (List α),
      bs = pre ++ [c₁, c₂] ++ post ∧
      [sep] ++ pre.flatMap (· ++ [sep]) = u ++ [sep] ∧
      post.flatMap (· ++ [sep]) = v := by
  obtain ⟨pre, rest, hbs_eq, hpre, hrest⟩ := delim_split_subblock sep hbs hc₁ (by
    simpa [List.append_assoc] using h)
  cases rest with
  | nil =>
      exfalso
      have hlen := congrArg List.length hrest
      simp at hlen
  | cons b₂ post =>
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at hrest
      have hb₂ : sep ∉ b₂ := hbs b₂ (by rw [hbs_eq]; simp)
      obtain ⟨hcb, hpost⟩ := delim_prefix_unique sep hc₂ hb₂ (by
        simpa [List.append_assoc] using hrest.symm)
      rw [← hcb] at hbs_eq
      exact ⟨pre, post, by simp [hbs_eq], hpre, hpost.symm⟩

/-- Stripping a matching block prefix `blks.flatMap (· ++ [sep])` from `bs.flatMap (· ++ [sep])`. -/
theorem delim_flatMap_drop_prefix {α : Type*} (sep : α) :
    ∀ {blks bs : List (List α)} {rest : List α},
      (∀ b ∈ blks, sep ∉ b) → (∀ b ∈ bs, sep ∉ b) →
      blks.flatMap (· ++ [sep]) ++ rest = bs.flatMap (· ++ [sep]) →
      ∃ post : List (List α), bs = blks ++ post ∧ rest = post.flatMap (· ++ [sep])
  | [], bs, rest, _, _, h => ⟨bs, rfl, by simpa using h⟩
  | a :: blks, [], rest, _, _, h => by
      exfalso
      have hlen := congrArg List.length h
      simp at hlen
  | a :: blks, b :: bs, rest, h1, h2, h => by
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨hab, hrest⟩ := delim_prefix_unique sep
        (h1 a List.mem_cons_self) (h2 b List.mem_cons_self) h
      subst hab
      obtain ⟨post, rfl, hr⟩ := delim_flatMap_drop_prefix sep
        (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) hrest
      exact ⟨post, rfl, hr⟩

/-- Appending a singleton yields `getLast? = some a`. -/
theorem getLast?_append_singleton {α : Type*} (xs : List α) (a : α) :
    (xs ++ [a]).getLast? = some a := by
  simp

/-- Reassociating `[sep] ++ xs.flatMap (· ++ [sep])` to isolate the trailing `sep`. -/
theorem delim_cons_flatMap_eq_append {α : Type*} (sep : α) (xs : List (List α)) :
    ∃ pre : List α, [sep] ++ xs.flatMap (· ++ [sep]) = pre ++ [sep] ∧
      ∀ c ∈ pre, c = sep ∨ ∃ b ∈ xs, c ∈ b := by
  induction xs with
  | nil => exact ⟨[], rfl, fun _ hc => by simp at hc⟩
  | cons b xs ih_x =>
      obtain ⟨pre', hpre', hc'⟩ := ih_x
      refine ⟨sep :: b ++ pre', ?_, fun c hc => ?_⟩
      · simp only [List.flatMap_cons, List.cons_append, List.append_assoc]
        simpa [List.append_assoc] using congrArg ([sep] ++ b ++ ·) hpre'
      · simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
        rcases hc with rfl | hcb | hcp
        · exact Or.inl rfl
        · exact Or.inr ⟨b, List.mem_cons_self, hcb⟩
        · rcases hc' c hcp with rfl | ⟨b', hb', hcb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', hcb'⟩

/-- Exact block-list characterization of `langPow (bitsLen K 2 · [.mark 0]) t`. -/
theorem mem_blk0Pow_iff {K : ℕ} {hk : 0 < K} (t : ℕ) (w : List (SM73Alpha K)) :
    w ∈ langPow (SFRegex.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))).lang t ↔
      ∃ blks : List (List (SM73Alpha K)), blks.length = t ∧
        (∀ b ∈ blks, b.length = 2 ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1) ∧
        w = blks.flatMap (fun b => b ++ [.mark ⟨0, hk⟩]) := by
  induction t generalizing w with
  | zero =>
      simp only [langPow, Set.mem_singleton_iff, List.length_eq_zero_iff]
      constructor
      · rintro rfl; exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
      · rintro ⟨blks, rfl, _, rfl⟩; rfl
  | succ t ih =>
      simp only [langPow, mem_langConcat, SFRegex.lang, Set.mem_singleton_iff, bitsLen_lang]
      constructor
      · rintro ⟨x, xs, ⟨b, m, hb, rfl, rfl⟩, hxs, rfl⟩
        obtain ⟨blks, hlen, hblks, rfl⟩ := (ih xs).mp hxs
        refine ⟨b :: blks, by simp [hlen], fun y hy => ?_, by simp [List.append_assoc]⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hb
        · exact hblks y hy'
      · rintro ⟨blks, hlen, hblks, rfl⟩
        cases blks with
        | nil => simp at hlen
        | cons b blks' =>
            refine ⟨b ++ [.mark ⟨0, hk⟩], blks'.flatMap (fun x => x ++ [.mark ⟨0, hk⟩]),
              ⟨b, [.mark ⟨0, hk⟩], hblks b List.mem_cons_self, rfl, rfl⟩,
              (ih _).mpr ⟨blks', by simpa using hlen,
                fun y hy => hblks y (List.mem_cons_of_mem _ hy), rfl⟩,
              by simp [List.append_assoc]⟩

/-- Generalization of `mem_blk0Pow_iff` to arbitrary leaf width `wLeaf`. -/
theorem mem_blkLen0Pow_iff {K wLeaf : ℕ} (hk : 0 < K) (n : ℕ) (u : List (SM73Alpha K)) :
    u ∈ langPow (SFRegex.concat (bitsLen K wLeaf) (.char (.mark ⟨0, hk⟩))).lang n ↔
      ∃ blks : List (List (SM73Alpha K)), blks.length = n ∧
        (∀ b ∈ blks, b.length = wLeaf ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1) ∧
        u = blks.flatMap (fun b => b ++ [.mark ⟨0, hk⟩]) := by
  induction n generalizing u with
  | zero =>
      simp only [langPow, Set.mem_singleton_iff]
      constructor
      · rintro rfl; exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
      · rintro ⟨blks, hlen, _, rfl⟩
        rw [List.eq_nil_of_length_eq_zero hlen]; rfl
  | succ n ih =>
      simp only [langPow, SFRegex.lang, mem_langConcat, bitsLen_lang, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, xs, ⟨b, m, hb, rfl, rfl⟩, hxs, rfl⟩
        obtain ⟨blks, hlen, hblks, rfl⟩ := (ih xs).mp hxs
        refine ⟨b :: blks, by simp [hlen], fun y hy => ?_, by simp [List.append_assoc]⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hb
        · exact hblks y hy'
      · rintro ⟨blks, hlen, hblks, rfl⟩
        cases blks with
        | nil => simp at hlen
        | cons b blks' =>
            exact ⟨b ++ [.mark ⟨0, hk⟩], blks'.flatMap (fun y => y ++ [.mark ⟨0, hk⟩]),
              ⟨b, [.mark ⟨0, hk⟩], hblks b List.mem_cons_self, rfl, rfl⟩,
              (ih _).mpr ⟨blks', by simpa using hlen,
                fun y hy => hblks y (List.mem_cons_of_mem _ hy), rfl⟩,
              by simp [List.append_assoc]⟩

/-- Uniform delimiter block decomposition of `frame K m k hk lf` for arbitrary `k < K`
when all leaves `lf q` have length `2` over `{.b0, .b1}`. -/
theorem frame_delim_spec {K m k : ℕ} (hk : k < K)
    {lf : Fin (tower k m) → List (SM73Alpha K)}
    (hlf : ∀ q, (lf q).length = 2 ∧ ∀ c ∈ lf q, c = .b0 ∨ c = .b1) :
    ∃ bsA : List (List (SM73Alpha K)),
      bsA.length = tower k m ∧
      (∀ x ∈ bsA, x ∈ (noMarkGe K k).lang) ∧
      (∀ q : Fin (tower k m), ∃ sub : List (SM73Alpha K),
        sub ∈ (noMarkGe K k).lang ∧ bsA[q.val]? = some (sub ++ lf q)) ∧
      frame K m k hk lf = [.mark ⟨k, hk⟩] ++ bsA.flatMap (· ++ [.mark ⟨k, hk⟩]) := by
  cases k with
  | zero =>
      refine ⟨(List.finRange (tower 0 m)).map lf,
        by rw [List.length_map, List.length_finRange],
        fun x hx => ?_, fun q => ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
        rw [noMarkGe_lang]
        intro s _ hm
        rcases (hlf q).2 _ hm with h | h <;> cases h
      · refine ⟨[], (noMarkGe_lang K 0 []).mpr (fun s _ hc => False.elim (List.not_mem_nil hc)), ?_⟩
        have hfr : (List.finRange (tower 0 m))[q.val]? = some q := by
          rw [List.getElem?_eq_getElem (List.length_finRange.symm ▸ q.isLt), List.getElem_finRange]
          rfl
        rw [List.getElem?_map, hfr, Option.map_some, List.nil_append]
      · rw [List.flatMap_map]
        rfl
  | succ k' =>
      let addrSub (q : Fin (tower (k' + 1) m)) : List (SM73Alpha K) :=
        frame K m k' (Nat.lt_of_succ_lt hk) (fun p => pairBits (addrBits (tower k' m) q.val p.val))
      have hsub_no : ∀ q, addrSub q ∈ (noMarkGe K (k' + 1)).lang := fun q =>
        frame_mem_noMarkGe_succ (Nat.lt_of_succ_lt hk) (fun p c hc => by
          simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> [cases (addrBits (tower k' m) q.val p.val).1;
            cases (addrBits (tower k' m) q.val p.val).2] <;> simp [boolSym])
      refine ⟨(List.finRange (tower (k' + 1) m)).map (fun q => addrSub q ++ lf q),
        by simp, fun x hx => ?_, fun q => ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
        rw [noMarkGe_lang]
        intro s hs hm
        rcases List.mem_append.mp hm with hmA | hmL
        · exact (noMarkGe_lang K (k' + 1) (addrSub q)).mp (hsub_no q) s hs hmA
        · rcases (hlf q).2 _ hmL with h | h <;> cases h
      · refine ⟨addrSub q, hsub_no q, ?_⟩
        have hfr : (List.finRange (tower (k' + 1) m))[q.val]? = some q := by
          rw [List.getElem?_eq_getElem (List.length_finRange.symm ▸ q.isLt), List.getElem_finRange]
          rfl
        rw [List.getElem?_map, hfr, Option.map_some]
      · simp only [frame]
        rw [List.flatMap_map]

/-- Suffix extraction when two binary leaves of length 2 terminate equal concatenated blocks. -/
theorem leaf_from_block_suffix {K : ℕ} {x b₂ sub lf : List (SM73Alpha K)}
    (hb₂ : b₂.length = 2) (hlf : lf.length = 2) (heq : x ++ b₂ = sub ++ lf) :
    b₂ = lf ∧ x = sub := by
  have hrev := congrArg List.reverse heq
  rw [List.reverse_append, List.reverse_append] at hrev
  have hdrop := congrArg (List.drop 2) hrev
  rw [List.drop_left' (by simp [List.length_reverse, hb₂]),
    List.drop_left' (by simp [List.length_reverse, hlf])] at hdrop
  have hx : x = sub := List.reverse_injective hdrop
  rw [hx] at heq
  exact ⟨List.append_cancel_left heq, hx⟩

/-- Generalized right-aligned block decomposition over `bs.flatMap (· ++ [sep])`. -/
theorem delim_split_right_eq {α : Type*} (sep : α) :
    ∀ {bs : List (List α)} {u b v : List α},
      (∀ x ∈ bs, sep ∉ x) → sep ∉ b → b ≠ [] →
      u ++ b ++ [sep] ++ v = bs.flatMap (· ++ [sep]) →
      ∃ (pre post : List (List α)) (x p : List α),
        bs = pre ++ [x] ++ post ∧ x = p ++ b ∧
        pre.flatMap (· ++ [sep]) ++ p = u ∧ post.flatMap (· ++ [sep]) = v
  | [], u, b, v, _, _, _, h => by
      exfalso
      have hlen := congrArg List.length h
      simp at hlen
  | a :: bs', u, b, v, hbs, hb_no, hb_ne, h => by
      have h' : (u ++ b) ++ sep :: v = a ++ sep :: bs'.flatMap (· ++ [sep]) := by
        simpa [List.append_assoc] using h
      have ha_le : a.length ≤ (u ++ b).length := by
        by_contra hlt
        have hgt : (u ++ b).length < a.length := Nat.lt_of_not_ge hlt
        have hget := congrArg (·[(u ++ b).length]?) h'
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt, Option.some.injEq] at hget
        exact hbs a List.mem_cons_self (hget ▸ List.getElem_mem hgt)
      rcases Nat.lt_or_eq_of_le ha_le with hlt | heq_len
      · have hget := congrArg (·[a.length]?) h'
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_left hlt] at hget
        have ha_lt_u : a.length < u.length := by
          by_contra hge
          have hle : u.length ≤ a.length := Nat.le_of_not_gt hge
          have hidx : a.length - u.length < b.length := by simp at hlt; omega
          rw [List.getElem?_append_right hle, List.getElem?_eq_getElem hidx,
            Option.some.injEq] at hget
          exact hb_no (hget.symm ▸ List.getElem_mem hidx)
        have htake : u.take a.length = a := by
          have ht := congrArg (List.take a.length) h'
          rw [List.take_append_of_le_length (le_trans (le_of_lt ha_lt_u) (by simp)),
            List.take_append_of_le_length (le_of_lt ha_lt_u), List.take_left] at ht
          exact ht
        have hudrop : u.drop a.length = sep :: u.drop (a.length + 1) := by
          rw [← List.getElem_cons_drop ha_lt_u]
          congr 1
          rw [List.getElem?_append_left ha_lt_u, List.getElem?_eq_getElem ha_lt_u,
            Option.some.injEq] at hget
          exact hget
        have hu_eq : u = a ++ [sep] ++ u.drop (a.length + 1) := by
          have htd := List.take_append_drop a.length u
          rw [htake, hudrop] at htd
          simpa [List.append_assoc] using htd.symm
        have hrest : u.drop (a.length + 1) ++ b ++ [sep] ++ v = bs'.flatMap (· ++ [sep]) := by
          have h1 : (a ++ [sep]) ++ (u.drop (a.length + 1) ++ b ++ [sep] ++ v) =
              (a ++ [sep]) ++ bs'.flatMap (· ++ [sep]) := by
            calc
              (a ++ [sep]) ++ (u.drop (a.length + 1) ++ b ++ [sep] ++ v)
                  = (u ++ b) ++ sep :: v := by rw [hu_eq]; simp [List.append_assoc]
              _ = (a ++ [sep]) ++ bs'.flatMap (· ++ [sep]) := by simpa [List.append_assoc] using h'
          exact List.append_cancel_left h1
        obtain ⟨pre, post, x, p, hbs', hx, hp, hv⟩ := delim_split_right_eq sep
          (fun y hy => hbs y (List.mem_cons_of_mem _ hy)) hb_no hb_ne hrest
        refine ⟨a :: pre, post, x, p, by simp [hbs'], hx, ?_, hv⟩
        calc
          (a :: pre).flatMap (· ++ [sep]) ++ p
              = a ++ [sep] ++ (pre.flatMap (· ++ [sep]) ++ p) := by
                simp only [List.flatMap_cons, List.append_assoc]
          _ = u := by rw [hp, ← hu_eq]
      · have htake : u ++ b = a := by
          have ht := congrArg (List.take a.length) h'
          rw [heq_len, List.take_left, ← heq_len, List.take_left] at ht
          exact ht
        have hv : v = bs'.flatMap (· ++ [sep]) := by
          have h1 : (a ++ [sep]) ++ v = (a ++ [sep]) ++ bs'.flatMap (· ++ [sep]) := by
            calc
              (a ++ [sep]) ++ v = (u ++ b) ++ sep :: v := by rw [htake]; simp [List.append_assoc]
              _ = (a ++ [sep]) ++ bs'.flatMap (· ++ [sep]) := by simpa [List.append_assoc] using h'
          exact List.append_cancel_left h1
        exact ⟨[], bs', a, u, rfl, htake.symm, rfl, hv.symm⟩

/-- Right-aligned block extraction inside `[sep] ++ bs.flatMap (· ++ [sep])`. -/
theorem delim_block_suffix_at {α : Type*} (sep : α)
    {bs : List (List α)} {u b v : List α}
    (hbs : ∀ x ∈ bs, sep ∉ x) (hb_no : sep ∉ b) (hb_ne : b ≠ [])
    (h : u ++ b ++ [sep] ++ v = [sep] ++ bs.flatMap (· ++ [sep])) :
    ∃ (pre post : List (List α)) (x p : List α),
      bs = pre ++ [x] ++ post ∧ x = p ++ b ∧
      [sep] ++ pre.flatMap (· ++ [sep]) ++ p = u ∧
      post.flatMap (· ++ [sep]) = v := by
  cases u with
  | nil =>
      exfalso
      cases b with
      | nil => exact hb_ne rfl
      | cons c cs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact hb_no (h.1 ▸ List.mem_cons_self)
  | cons c u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hc_eq, hrest⟩ := h
      obtain ⟨pre, post, x, p, hbs', hx, hp, hv⟩ :=
        delim_split_right_eq sep hbs hb_no hb_ne (by simpa [List.append_assoc] using hrest)
      exact ⟨pre, post, x, p, hbs', hx, by simp [hc_eq, hp], hv⟩

/-- Subword isolation inside `bs.flatMap (· ++ [sep])`. -/
theorem delim_subword_mid {α : Type*} (sep : α) :
    ∀ {bs : List (List α)} {u c v : List α},
      (∀ x ∈ bs, sep ∉ x) → sep ∉ c → c ≠ [] →
      u ++ c ++ v = bs.flatMap (· ++ [sep]) →
      ∃ r : Fin bs.length, ∃ pL pR : List α, bs[r.val] = pL ++ c ++ pR
  | [], u, c, v, _, _, hc_ne, h => by
      exfalso
      have hlen := congrArg List.length h
      have hpos : 0 < c.length := List.length_pos_of_ne_nil hc_ne
      simp only [List.flatMap_nil, List.length_append, List.length_nil] at hlen
      omega
  | a :: bs', u, c, v, hbs, hc_no, hc_ne, h => by
      have h' : (u ++ c) ++ v = a ++ sep :: bs'.flatMap (· ++ [sep]) := by
        simpa [List.append_assoc] using h
      by_cases hle : (u ++ c).length ≤ a.length
      · have htake := congrArg (List.take (u ++ c).length) h'
        rw [List.take_left, List.take_append_of_le_length hle] at htake
        have ha_eq := List.take_append_drop (u ++ c).length a
        rw [← htake] at ha_eq
        exact ⟨⟨0, by simp⟩, u, a.drop (u ++ c).length,
          by simpa [List.append_assoc] using ha_eq.symm⟩
      · have ha_lt : a.length < (u ++ c).length := Nat.lt_of_not_ge hle
        have hget := congrArg (·[a.length]?) h'
        rw [List.getElem?_append_left ha_lt,
          List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
        have ha_lt_u : a.length < u.length := by
          by_contra hge
          have hle_u : u.length ≤ a.length := Nat.le_of_not_gt hge
          have hidx : a.length - u.length < c.length := by simp at ha_lt; omega
          rw [List.getElem?_append_right hle_u, List.getElem?_eq_getElem hidx,
            Option.some.injEq] at hget
          exact hc_no (hget.symm ▸ List.getElem_mem hidx)
        have htake : u.take a.length = a := by
          have ht := congrArg (List.take a.length) h'
          rw [List.take_append_of_le_length (le_trans (le_of_lt ha_lt_u) (by simp)),
            List.take_append_of_le_length (le_of_lt ha_lt_u), List.take_left] at ht
          exact ht
        have hudrop : u.drop a.length = sep :: u.drop (a.length + 1) := by
          rw [← List.getElem_cons_drop ha_lt_u]
          congr 1
          rw [List.getElem?_append_left ha_lt_u, List.getElem?_eq_getElem ha_lt_u,
            Option.some.injEq] at hget
          exact hget
        have hu_eq : u = a ++ [sep] ++ u.drop (a.length + 1) := by
          have htd := List.take_append_drop a.length u
          rw [htake, hudrop] at htd
          simpa [List.append_assoc] using htd.symm
        have hrest : u.drop (a.length + 1) ++ c ++ v = bs'.flatMap (· ++ [sep]) := by
          have h1 : (a ++ [sep]) ++ (u.drop (a.length + 1) ++ c ++ v) =
              (a ++ [sep]) ++ bs'.flatMap (· ++ [sep]) := by
            calc
              (a ++ [sep]) ++ (u.drop (a.length + 1) ++ c ++ v)
                  = (u ++ c) ++ v := by rw [hu_eq]; simp [List.append_assoc]
              _ = (a ++ [sep]) ++ bs'.flatMap (· ++ [sep]) := by simpa [List.append_assoc] using h'
          exact List.append_cancel_left h1
        obtain ⟨r, pL, pR, hr⟩ := delim_subword_mid sep
          (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hc_no hc_ne hrest
        exact ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, pL, pR, by simpa using hr⟩

/-- Any nonempty `sep`-free subword of `[sep] ++ bs.flatMap (· ++ [sep])` lies inside a block. -/
theorem delim_subword_in_block {α : Type*} (sep : α)
    {bs : List (List α)} {u c v : List α}
    (hbs : ∀ x ∈ bs, sep ∉ x) (hc_no : sep ∉ c) (hc_ne : c ≠ [])
    (h : u ++ c ++ v = [sep] ++ bs.flatMap (· ++ [sep])) :
    ∃ r : Fin bs.length, ∃ pL pR : List α, bs[r.val] = pL ++ c ++ pR := by
  cases u with
  | nil =>
      exfalso
      cases c with
      | nil => exact hc_ne rfl
      | cons d cs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact hc_no (h.1 ▸ List.mem_cons_self)
  | cons d u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact delim_subword_mid sep hbs hc_no hc_ne (by simpa [List.append_assoc] using h.2)

/-- Extracting the first 2-bit leaf of `frame K m k' hk' lf` from a leading block match. -/
theorem frame_delim_first {K m k' : ℕ} (hk' : k' < K) (hm : 1 ≤ m)
    {lf : Fin (tower k' m) → List (SM73Alpha K)}
    (hlf : ∀ q, (lf q).length = 2 ∧ ∀ c ∈ lf q, c = .b0 ∨ c = .b1)
    {x b₂ rest : List (SM73Alpha K)}
    (hx : x ∈ (noMarkGe K k').lang)
    (hb₂ : b₂.length = 2 ∧ ∀ c ∈ b₂, c = .b0 ∨ c = .b1)
    (heq : [.mark ⟨k', hk'⟩] ++ x ++ b₂ ++ [.mark ⟨k', hk'⟩] ++ rest = frame K m k' hk' lf) :
    b₂ = lf ⟨0, tower_pos hm⟩ := by
  obtain ⟨bsA, _, hbsA_no, hbsA_q, hfr⟩ := frame_delim_spec hk' hlf
  conv_rhs at heq => rw [hfr]
  have hdrop : (x ++ b₂) ++ [.mark ⟨k', hk'⟩] ++ rest =
      bsA.flatMap (· ++ [.mark ⟨k', hk'⟩]) := by
    have heq' : [SM73Alpha.mark ⟨k', hk'⟩] ++ ((x ++ b₂) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ rest) =
        [SM73Alpha.mark ⟨k', hk'⟩] ++ bsA.flatMap (· ++ [SM73Alpha.mark ⟨k', hk'⟩]) := by
      simpa [List.append_assoc] using heq
    exact List.append_cancel_left heq'
  have hxb_no : SM73Alpha.mark ⟨k', hk'⟩ ∉ x ++ b₂ := by
    intro hmem
    rcases List.mem_append.mp hmem with hmx | hmb
    · exact (noMarkGe_lang K k' x).mp hx ⟨k', hk'⟩ (le_refl _) hmx
    · rcases hb₂.2 _ hmb with h | h <;> cases h
  obtain ⟨sub0, _, hsub0⟩ := hbsA_q ⟨0, tower_pos hm⟩
  cases bsA with
  | nil => simp at hsub0
  | cons a bsA' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hsub0
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at hdrop
      obtain ⟨hxa, _⟩ := delim_prefix_unique (SM73Alpha.mark ⟨k', hk'⟩) hxb_no
        ((noMarkGe_lang K k' a).mp (hbsA_no a List.mem_cons_self) ⟨k', hk'⟩ (le_refl _))
        (by simpa [List.append_assoc] using hdrop)
      rw [hsub0] at hxa
      exact (leaf_from_block_suffix hb₂.1 (hlf ⟨0, tower_pos hm⟩).1 hxa).1

/-- Extracting some leaf of `frame K m k' hk' lf` from any delimited block match. -/
theorem frame_delim_any {K m k' : ℕ} (hk' : k' < K)
    {lf : Fin (tower k' m) → List (SM73Alpha K)}
    (hlf : ∀ q, (lf q).length = 2 ∧ ∀ c ∈ lf q, c = .b0 ∨ c = .b1)
    {u x b₂ v : List (SM73Alpha K)}
    (hx : x ∈ (noMarkGe K k').lang)
    (hb₂ : b₂.length = 2 ∧ ∀ c ∈ b₂, c = .b0 ∨ c = .b1)
    (heq : u ++ [.mark ⟨k', hk'⟩] ++ x ++ b₂ ++ [.mark ⟨k', hk'⟩] ++ v = frame K m k' hk' lf) :
    ∃ q : Fin (tower k' m), b₂ = lf q := by
  obtain ⟨bsA, hbsA_len, hbsA_no, hbsA_q, hfr⟩ := frame_delim_spec hk' hlf
  have hxb_no : SM73Alpha.mark ⟨k', hk'⟩ ∉ x ++ b₂ := by
    intro hmem
    rcases List.mem_append.mp hmem with hmx | hmb
    · exact (noMarkGe_lang K k' x).mp hx ⟨k', hk'⟩ (le_refl _) hmx
    · rcases hb₂.2 _ hmb with h | h <;> cases h
  have hsub_eq : u ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ (x ++ b₂) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ v =
      [SM73Alpha.mark ⟨k', hk'⟩] ++ bsA.flatMap (· ++ [SM73Alpha.mark ⟨k', hk'⟩]) := by
    simpa [hfr, List.append_assoc] using heq
  obtain ⟨pre, post, hbs_eq, _, _⟩ :=
    delim_split_subblock (SM73Alpha.mark ⟨k', hk'⟩)
      (fun a ha => (noMarkGe_lang K k' a).mp (hbsA_no a ha) ⟨k', hk'⟩ (le_refl _)) hxb_no hsub_eq
  have hlt : pre.length < tower k' m := by
    have hl := congrArg List.length hbs_eq
    simp only [hbsA_len, List.length_append, List.length_cons, List.length_nil] at hl
    omega
  refine ⟨⟨pre.length, hlt⟩, ?_⟩
  obtain ⟨sub, _, hsub⟩ := hbsA_q ⟨pre.length, hlt⟩
  have hget : bsA[pre.length]? = some (x ++ b₂) := by
    rw [hbs_eq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_append_left (by simp), List.getElem?_cons_zero]
  rw [hget, Option.some.injEq] at hsub
  exact (leaf_from_block_suffix hb₂.1 (hlf ⟨pre.length, hlt⟩).1 hsub).1

/-- Extracting adjacent leaves `q, q + 1` of `frame K m k' hk' lf` from adjacent delimited blocks. -/
theorem frame_delim_adj {K m k' : ℕ} (hk' : k' < K)
    {lf : Fin (tower k' m) → List (SM73Alpha K)}
    (hlf : ∀ q, (lf q).length = 2 ∧ ∀ c ∈ lf q, c = .b0 ∨ c = .b1)
    {u x₁ b₁ x₂ b₂ v : List (SM73Alpha K)}
    (hx₁ : x₁ ∈ (noMarkGe K k').lang) (hx₂ : x₂ ∈ (noMarkGe K k').lang)
    (hb₁ : b₁.length = 2 ∧ ∀ c ∈ b₁, c = .b0 ∨ c = .b1)
    (hb₂ : b₂.length = 2 ∧ ∀ c ∈ b₂, c = .b0 ∨ c = .b1)
    (heq : u ++ [.mark ⟨k', hk'⟩] ++ x₁ ++ b₁ ++ [.mark ⟨k', hk'⟩] ++ x₂ ++ b₂ ++
      [.mark ⟨k', hk'⟩] ++ v = frame K m k' hk' lf) :
    ∃ q : ℕ, ∃ hq1 : q + 1 < tower k' m,
      b₁ = lf ⟨q, Nat.lt_of_succ_lt hq1⟩ ∧ b₂ = lf ⟨q + 1, hq1⟩ := by
  obtain ⟨bsA, hbsA_len, hbsA_no, hbsA_q, hfr⟩ := frame_delim_spec hk' hlf
  have hxb₁ : SM73Alpha.mark ⟨k', hk'⟩ ∉ x₁ ++ b₁ := by
    intro hmem
    rcases List.mem_append.mp hmem with hmx | hmb
    · exact (noMarkGe_lang K k' x₁).mp hx₁ ⟨k', hk'⟩ (le_refl _) hmx
    · rcases hb₁.2 _ hmb with h | h <;> cases h
  have hxb₂ : SM73Alpha.mark ⟨k', hk'⟩ ∉ x₂ ++ b₂ := by
    intro hmem
    rcases List.mem_append.mp hmem with hmx | hmb
    · exact (noMarkGe_lang K k' x₂).mp hx₂ ⟨k', hk'⟩ (le_refl _) hmx
    · rcases hb₂.2 _ hmb with h | h <;> cases h
  have hsub_eq : u ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ (x₁ ++ b₁) ++
      [SM73Alpha.mark ⟨k', hk'⟩] ++ (x₂ ++ b₂) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ v =
      [SM73Alpha.mark ⟨k', hk'⟩] ++ bsA.flatMap (· ++ [SM73Alpha.mark ⟨k', hk'⟩]) := by
    simpa [hfr, List.append_assoc] using heq
  obtain ⟨pre, post, hbs_eq, _, _⟩ :=
    delim_split_adj_subblocks (SM73Alpha.mark ⟨k', hk'⟩)
      (fun a ha => (noMarkGe_lang K k' a).mp (hbsA_no a ha) ⟨k', hk'⟩ (le_refl _))
      hxb₁ hxb₂ hsub_eq
  have hlt1 : pre.length + 1 < tower k' m := by
    have hl := congrArg List.length hbs_eq
    simp only [hbsA_len, List.length_append, List.length_cons, List.length_nil] at hl
    omega
  refine ⟨pre.length, hlt1, ?_, ?_⟩
  · obtain ⟨sub, _, hsub⟩ := hbsA_q ⟨pre.length, Nat.lt_of_succ_lt hlt1⟩
    have hget : bsA[pre.length]? = some (x₁ ++ b₁) := by
      rw [hbs_eq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_append_left (by simp), List.getElem?_cons_zero]
    rw [hget, Option.some.injEq] at hsub
    exact (leaf_from_block_suffix hb₁.1 (hlf _).1 hsub).1
  · obtain ⟨sub, _, hsub⟩ := hbsA_q ⟨pre.length + 1, hlt1⟩
    have hget : bsA[pre.length + 1]? = some (x₂ ++ b₂) := by
      rw [hbs_eq, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
        show pre.length + 1 - pre.length = 1 by omega]
      rfl
    rw [hget, Option.some.injEq] at hsub
    exact (leaf_from_block_suffix hb₂.1 (hlf _).1 hsub).1

/-- Extracting the final leaf of `frame K m k' hk' lf` from a trailing delimited block match. -/
theorem frame_delim_last {K m k' : ℕ} (hk' : k' < K) (hm : 1 ≤ m)
    {lf : Fin (tower k' m) → List (SM73Alpha K)}
    (hlf : ∀ q, (lf q).length = 2 ∧ ∀ c ∈ lf q, c = .b0 ∨ c = .b1)
    {u x b₂ : List (SM73Alpha K)}
    (hx : x ∈ (noMarkGe K k').lang)
    (hb₂ : b₂.length = 2 ∧ ∀ c ∈ b₂, c = .b0 ∨ c = .b1)
    (heq : u ++ [.mark ⟨k', hk'⟩] ++ x ++ b₂ ++ [.mark ⟨k', hk'⟩] = frame K m k' hk' lf) :
    b₂ = lf ⟨tower k' m - 1, Nat.sub_lt (tower_pos hm) (by decide)⟩ := by
  obtain ⟨bsA, hbsA_len, hbsA_no, hbsA_q, hfr⟩ := frame_delim_spec hk' hlf
  have hxb_no : SM73Alpha.mark ⟨k', hk'⟩ ∉ x ++ b₂ := by
    intro hmem
    rcases List.mem_append.mp hmem with hmx | hmb
    · exact (noMarkGe_lang K k' x).mp hx ⟨k', hk'⟩ (le_refl _) hmx
    · rcases hb₂.2 _ hmb with h | h <;> cases h
  have hsub_eq : u ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ (x ++ b₂) ++
      [SM73Alpha.mark ⟨k', hk'⟩] ++ [] =
      [SM73Alpha.mark ⟨k', hk'⟩] ++ bsA.flatMap (· ++ [SM73Alpha.mark ⟨k', hk'⟩]) := by
    simpa [hfr, List.append_assoc] using heq
  obtain ⟨pre, post, hbs_eq, _, hpost⟩ :=
    delim_split_subblock (SM73Alpha.mark ⟨k', hk'⟩)
      (fun a ha => (noMarkGe_lang K k' a).mp (hbsA_no a ha) ⟨k', hk'⟩ (le_refl _)) hxb_no hsub_eq
  have hpost_nil : post = [] := by
    cases post with
    | nil => rfl
    | cons y ys =>
        have hlen := congrArg List.length hpost
        simp at hlen
  subst hpost_nil
  have hpre_len : pre.length = tower k' m - 1 := by
    have hl := congrArg List.length hbs_eq
    simp only [hbsA_len, List.length_append, List.length_cons, List.length_nil] at hl
    have hpos := tower_pos (k := k') hm
    omega
  obtain ⟨sub, _, hsub⟩ := hbsA_q ⟨tower k' m - 1, Nat.sub_lt (tower_pos hm) (by decide)⟩
  have hget : bsA[tower k' m - 1]? = some (x ++ b₂) := by
    rw [hbs_eq, ← hpre_len, List.append_assoc, List.getElem?_append_right (le_refl _),
      Nat.sub_self, List.getElem?_append_left (by simp), List.getElem?_cons_zero]
  rw [hget, Option.some.injEq] at hsub
  exact (leaf_from_block_suffix hb₂.1 (hlf _).1 hsub).1

/-- Membership in `[sep] ++ bs.flatMap (· ++ [sep])` exposes any block `b ∈ bs`
as a direct delimited subword `pre ++ [sep] ++ b ++ [sep] ++ post`. -/
theorem delim_block_mem_split {α : Type*} (sep : α) {bs : List (List α)} {b : List α}
    (hb : b ∈ bs) :
    ∃ pre post : List α,
      [sep] ++ bs.flatMap (· ++ [sep]) = pre ++ [sep] ++ b ++ [sep] ++ post := by
  obtain ⟨bsL, bsR, rfl⟩ := List.append_of_mem hb
  obtain ⟨pre, hpre, _⟩ := delim_cons_flatMap_eq_append sep bsL
  refine ⟨pre, bsR.flatMap (· ++ [sep]), ?_⟩
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc [sep], hpre]
  simp [List.append_assoc]

/-- Adjacent-block decomposition in `[sep] ++ bs.flatMap (· ++ [sep])` at index `r` (`r + 1 < bs.length`). -/
theorem delim_adj_block_mem_split {α : Type*} (sep : α) {bs : List (List α)}
    {r : ℕ} (hr1 : r + 1 < bs.length) :
    ∃ pre post : List α,
      [sep] ++ bs.flatMap (· ++ [sep]) =
        pre ++ [sep] ++ bs[r] ++ [sep] ++ bs[r + 1] ++ [sep] ++ post := by
  have hbs : bs = bs.take r ++ [bs[r], bs[r + 1]] ++ bs.drop (r + 2) := by
    have h1 := List.take_append_drop r bs
    have hd1 : bs.drop r = bs[r] :: bs.drop (r + 1) := (List.getElem_cons_drop (by omega)).symm
    have hd2 : bs.drop (r + 1) = bs[r + 1] :: bs.drop (r + 2) := (List.getElem_cons_drop hr1).symm
    rw [hd1, hd2] at h1
    simp only [List.append_assoc] at h1 ⊢
    exact h1.symm
  obtain ⟨pre, hpre, _⟩ := delim_cons_flatMap_eq_append sep (bs.take r)
  refine ⟨pre, (bs.drop (r + 2)).flatMap (· ++ [sep]), ?_⟩
  calc
    [sep] ++ bs.flatMap (· ++ [sep])
        = ([sep] ++ (bs.take r).flatMap (· ++ [sep])) ++
            (bs[r] ++ [sep] ++ bs[r + 1] ++ [sep] ++ (bs.drop (r + 2)).flatMap (· ++ [sep])) := by
          conv_lhs =>
            rw [hbs, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
              List.flatMap_cons, List.flatMap_nil, List.append_nil]
          simp only [List.append_assoc]
    _ = pre ++ [sep] ++ bs[r] ++ [sep] ++ bs[r + 1] ++ [sep] ++
          (bs.drop (r + 2)).flatMap (· ++ [sep]) := by
          rw [hpre]
          simp only [List.append_assoc]

/-- Splitting `frame K m k' hk' lf` at leaf index `q` with `noMarkGe K (k' + 1)` sides. -/
theorem frame_delim_split_at {K m k' : ℕ} (hk' : k' < K)
    {lf : Fin (tower k' m) → List (SM73Alpha K)}
    (hlf : ∀ q, (lf q).length = 2 ∧ ∀ c ∈ lf q, c = .b0 ∨ c = .b1)
    (q : Fin (tower k' m)) :
    ∃ pre post : List (SM73Alpha K),
      pre ∈ (noMarkGe K (k' + 1)).lang ∧
      post ∈ (noMarkGe K (k' + 1)).lang ∧
      (q.val + 1 = tower k' m → post = []) ∧
      frame K m k' hk' lf = pre ++ lf q ++ [.mark ⟨k', hk'⟩] ++ post := by
  obtain ⟨bsA, hbsA_len, hbsA_no, hbsA_q, hfr⟩ := frame_delim_spec hk' hlf
  obtain ⟨subq, hsubq_no, hsubq_eq⟩ := hbsA_q q
  have htake : bsA = bsA.take q.val ++ [subq ++ lf q] ++ bsA.drop (q.val + 1) := by
    have h1 := List.take_append_drop q.val bsA
    have hd : bsA.drop q.val = (subq ++ lf q) :: bsA.drop (q.val + 1) := by
      rw [← List.getElem_cons_drop (hbsA_len.symm ▸ q.isLt)]
      rw [List.getElem?_eq_getElem (hbsA_len.symm ▸ q.isLt), Option.some.injEq] at hsubq_eq
      rw [hsubq_eq]
    rw [hd] at h1
    simpa [List.append_assoc] using h1.symm
  have hflat_no : ∀ xs : List (List (SM73Alpha K)), (∀ x ∈ xs, x ∈ (noMarkGe K k').lang) →
      (xs.flatMap (· ++ [.mark ⟨k', hk'⟩])) ∈ (noMarkGe K (k' + 1)).lang := by
    intro xs hxs
    rw [noMarkGe_lang]
    intro s hs hmem
    obtain ⟨blk, hblk, hc⟩ := List.mem_flatMap.mp hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hb | hm
    · exact (noMarkGe_lang K (k' + 1) blk).mp (noMarkGe_mono (Nat.le_succ _) (hxs blk hblk)) s hs hb
    · have := congrArg Fin.val (SM73Alpha.mark.inj hm); dsimp at this; omega
  refine ⟨[.mark ⟨k', hk'⟩] ++ (bsA.take q.val).flatMap (· ++ [.mark ⟨k', hk'⟩]) ++ subq,
    (bsA.drop (q.val + 1)).flatMap (· ++ [.mark ⟨k', hk'⟩]), ?_, ?_, ?_, ?_⟩
  · rw [noMarkGe_lang]
    intro s hs hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hm | hfl) | hsb
    · have := congrArg Fin.val (SM73Alpha.mark.inj hm); dsimp at this; omega
    · exact (noMarkGe_lang K (k' + 1) _).mp
        (hflat_no _ fun x hx => hbsA_no x (List.mem_of_mem_take hx)) s hs hfl
    · exact (noMarkGe_lang K (k' + 1) subq).mp (noMarkGe_mono (Nat.le_succ _) hsubq_no) s hs hsb
  · exact hflat_no _ fun x hx => hbsA_no x (List.mem_of_mem_drop hx)
  · intro hlast
    rw [List.drop_of_length_le (by omega), List.flatMap_nil]
  · conv_lhs => rw [hfr, htake]
    simp [List.flatMap_append, List.append_assoc]

/-- First-split decomposition at an element occurring in a list. -/
theorem first_split_of_mem {α : Type*} [DecidableEq α] (a : α) :
    ∀ {xs : List α}, a ∈ xs → ∃ p s : List α, a ∉ p ∧ xs = p ++ [a] ++ s
  | [], hmem => absurd hmem (List.not_mem_nil)
  | y :: ys, hmem => by
      by_cases hy : y = a
      · subst hy; exact ⟨[], ys, List.not_mem_nil, rfl⟩
      · rcases List.mem_cons.mp hmem with rfl | hys
        · exact absurd rfl hy
        · obtain ⟨p, s, hp, hys_eq⟩ := first_split_of_mem a hys
          exact ⟨y :: p, s, by simp [Ne.symm hy, hp], by simp [hys_eq]⟩

/-- When `u ++ [sep] ++ v` equals `addr ++ pay` with `sep ∉ pay`, the cut cannot reach into `pay`. -/
theorem prefix_mark_le_addr {α : Type*} {sep : α} {u v addr pay : List α}
    (hpay : sep ∉ pay) (heq : u ++ [sep] ++ v = addr ++ pay) :
    (u ++ [sep]).length ≤ addr.length := by
  by_contra hlt
  have hgt : addr.length < (u ++ [sep]).length := Nat.lt_of_not_ge hlt
  have hmem : sep ∈ addr ++ pay := by
    rw [← heq]
    simp
  have hget := congrArg (·[u.length]?) heq
  rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.singleton_append, List.getElem?_cons_zero] at hget
  have hu_lt : u.length < addr.length + pay.length := by
    have hl := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    omega
  have hge_a : addr.length ≤ u.length := by
    have : (u ++ [sep]).length = u.length + 1 := by simp
    omega
  have hidx : u.length - addr.length < pay.length := by omega
  rw [List.getElem?_append_right hge_a, List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
  exact hpay (hget.symm ▸ List.getElem_mem hidx)

end PNP.SM73ExtendedRegexCore
