/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rackoff–Seiferas (1981): Clocked Nondeterministic Oracle Programs & Collapsing Oracle Engine

This module establishes the concrete computational model and finite-stage collapsing oracle
construction underlying our formalization of:

> Charles W. Rackoff and Joel I. Seiferas,
> *"Limitations on Separating Nondeterministic Complexity Classes"*,
> *SIAM Journal on Computing* **10**(4):742–745 (November 1981), `doi:10.1137/0210057`.

## Main Contents

1. **Binary Words, Unary Strings, Bijective Pairing, and Witness Enumeration (`Section 1`):**
   - Defines `Word := List Bool`, `Oracle := Word → Bool`, `Language := Word → Bool`,
     `unary n`, `isUnaryWord`, bijective bit-interleaving pairing `mixNat`/`unmixFst`/`unmixSnd`,
     duplicate-free word enumerators `wordsOfLen`/`wordsUpTo`, and a finite pigeonhole lemma
     (`exists_mem_not_mem_of_nodup_lt`) for selecting unfrozen oracle witnesses.
2. **Self-Delimiting Oracle Query-Tag Encoding (`Section 2`):**
   - Defines `encodeInst e x := unary e ++ [false] ++ x` of exact length `e + 1 + x.length`,
     proving injectivity (`encodeInst_append_inj`) and pairwise disjointness of fixed-level
     witness blocks `witnessBlock L e x` across distinct machine-input pairs `(e, x)` and across
     distinct strictly increasing length levels `L n`.
3. **Clocked Arithmetic Programs, `TimeConstructible`, and Sparse Diagonalization Bands (`Section 3`):**
   - Concrete countable arithmetic clock syntax `ClockProg` with exact output `clockVal`, positive
     step cost `clockCost`, `TimeConstructible`, and verified witnesses for linear, polynomial
     `(n + 2)^k`, exponential `2^n`, and double-exponential `2^(c * 2^n)` bounds.
   - Defines the geometric sparse band schedule `bandStart`/`bandEnd` and clocked linear-time
     band locator `locateBand` used by the relativized Seiferas–Fischer–Meyer diagonalizer.
4. **Clocked Nondeterministic Oracle Word Programs (`NOracleProg`) & Complexity Classes (`Section 4`):**
   - Concrete countable finite syntax `NOracleProg` with bijective Gödel numbering
     `encodeProg`/`decodeProg`, exact operational semantics `evalNO A p x w fuel` returning
     `(result : Option Bool, stepsUsed : ℕ, queriesAsked : List Word)`, and structural soundness
     invariants: `evalNO_steps_le`, `evalNO_query_count_le`, `evalNO_query_length_le`,
     `evalNO_oracle_congr_transcript`, `evalNO_oracle_congr_len`, and `evalNO_mono`.
   - Defines `InNTIMERelExact`, `InNTIMERel`, `InDTIMERel`, `InNPRel`, and `InPRel`, proving
     `InDTIMERel ⊆ InNTIMERel`, `InPRel ⊆ InNPRel`, monotonicity, and constant-factor closure.
5. **Rackoff–Seiferas Monotone-Stabilization Collapsing Oracle Engine (`Section 5`):**
   - Constructs `rs81CollapseOracle` via level-by-level finite monotone stabilization at strictly
     increasing query lengths `L n`, freezing accepting query transcripts (at most `K n * B_max n`
     queries per level) while selecting unfrozen witnesses in `witnessBlock L e x`.
   - Proves the Master Equivalence Theorem (`rs81CollapseOracle_equiv`): at every level `n ≥ n₀`
     and every active code `e < maxCode n`, the oracle machine `progOf e` accepts `x` (of length
     `n`) within `budget n e` steps relative to `A` if and only if `witnessBlock L e x` contains
     an oracle member of `A`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.RS81

/-! ## Section 1: Binary Words, Unary Strings, Pairing, and Witness Enumeration -/

/-- Binary words over `{false, true}` (`0` = `false`, `1` = `true`). -/
abbrev Word := List Bool

/-- A binary oracle represented by its characteristic predicate `Word → Bool`. -/
abbrev Oracle := Word → Bool

/-- A binary language represented by its characteristic predicate `Word → Bool`. -/
abbrev Language := Word → Bool

/-- The empty (identically `false`) oracle. -/
def emptyOracle : Oracle := fun _ => false

/-- Unary bitstring `1^n` of length `n`. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- Exact length of `unary n`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

/-- Executable predicate checking whether every symbol of `w` is `true`. -/
def isUnaryWord (w : Word) : Bool := w.all id

/-- `isUnaryWord w = true` holds iff every bit of `w` is `true`. -/
theorem isUnaryWord_eq_true_iff (w : Word) : isUnaryWord w = true ↔ ∀ b ∈ w, b = true := by
  simp [isUnaryWord]

/-- Every unary string `unary n` passes `isUnaryWord`. -/
@[simp] theorem isUnaryWord_unary (n : ℕ) : isUnaryWord (unary n) = true := by
  rw [isUnaryWord_eq_true_iff]
  intro b hb
  exact List.eq_of_mem_replicate hb

/-- Every word satisfying `isUnaryWord w = true` equals `unary w.length`. -/
theorem eq_unary_of_isUnaryWord {w : Word} (h : isUnaryWord w = true) : w = unary w.length := by
  have hall := (isUnaryWord_eq_true_iff w).mp h
  induction w with
  | nil => rfl
  | cons b bs ih =>
    have hb : b = true := hall b (List.mem_cons_self ..)
    have hbs : ∀ c ∈ bs, c = true := fun c hc => hall c (List.mem_cons_of_mem _ hc)
    subst hb
    simp only [unary, List.length_cons, List.replicate_succ]
    congr 1
    exact ih (by rw [isUnaryWord_eq_true_iff]; exact hbs) hbs

/-- Bit-interleaving bijective pairing of two natural numbers. -/
def mixNat (a b : ℕ) : ℕ :=
  if a = 0 ∧ b = 0 then 0
  else (a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)
termination_by a + b

/-- Left inverse projection of `mixNat`. -/
def unmixFst (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n % 2) + 2 * unmixFst (n / 4)
termination_by n

/-- Right inverse projection of `mixNat`. -/
def unmixSnd (n : ℕ) : ℕ :=
  if n = 0 then 0 else ((n / 2) % 2) + 2 * unmixSnd (n / 4)
termination_by n

/-- `mixNat a b = 0` iff `a = 0 ∧ b = 0`. -/
theorem mixNat_eq_zero_iff (a b : ℕ) : mixNat a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold mixNat
  split
  · rename_i h; simp [h]
  · rename_i h
    constructor
    · intro hz
      have hm0 : mixNat (a / 2) (b / 2) = 0 := by omega
      have ih := (mixNat_eq_zero_iff (a / 2) (b / 2)).mp hm0
      omega
    · intro hab; exact absurd hab h
termination_by a + b

/-- Round-trip law `unmixFst (mixNat a b) = a`. -/
@[simp] theorem unmixFst_mixNat (a b : ℕ) : unmixFst (mixNat a b) = a := by
  unfold mixNat
  split
  · rename_i h; rcases h with ⟨rfl, rfl⟩; simp [unmixFst]
  · rename_i h
    have hpos : (a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2) ≠ 0 := by
      intro hz
      have hm0 : mixNat (a / 2) (b / 2) = 0 := by omega
      have hsub := (mixNat_eq_zero_iff (a / 2) (b / 2)).mp hm0
      omega
    conv => lhs; unfold unmixFst
    simp only [hpos, ↓reduceIte]
    have hmod : ((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) % 2 = a % 2 := by omega
    have hdiv : ((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) / 4 = mixNat (a / 2) (b / 2) := by
      omega
    rw [hmod, hdiv, unmixFst_mixNat (a / 2) (b / 2)]
    omega
termination_by a + b

/-- Round-trip law `unmixSnd (mixNat a b) = b`. -/
@[simp] theorem unmixSnd_mixNat (a b : ℕ) : unmixSnd (mixNat a b) = b := by
  unfold mixNat
  split
  · rename_i h; rcases h with ⟨rfl, rfl⟩; simp [unmixSnd]
  · rename_i h
    have hpos : (a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2) ≠ 0 := by
      intro hz
      have hm0 : mixNat (a / 2) (b / 2) = 0 := by omega
      have hsub := (mixNat_eq_zero_iff (a / 2) (b / 2)).mp hm0
      omega
    conv => lhs; unfold unmixSnd
    simp only [hpos, ↓reduceIte]
    have hmod : (((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) / 2) % 2 = b % 2 := by omega
    have hdiv : ((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) / 4 = mixNat (a / 2) (b / 2) := by
      omega
    rw [hmod, hdiv, unmixSnd_mixNat (a / 2) (b / 2)]
    omega
termination_by a + b

/-- Surjectivity round-trip `mixNat (unmixFst n) (unmixSnd n) = n`. -/
@[simp] theorem mixNat_unmix (n : ℕ) : mixNat (unmixFst n) (unmixSnd n) = n := by
  by_cases hn : n = 0
  · subst hn; simp [unmixFst, unmixSnd, mixNat]
  · have hf : unmixFst n = n % 2 + 2 * unmixFst (n / 4) := by
      conv => lhs; unfold unmixFst
      simp [hn]
    have hs : unmixSnd n = (n / 2) % 2 + 2 * unmixSnd (n / 4) := by
      conv => lhs; unfold unmixSnd
      simp [hn]
    have hlt : n / 4 < n := by omega
    have ih := mixNat_unmix (n / 4)
    have hne : ¬ (unmixFst n = 0 ∧ unmixSnd n = 0) := by
      intro h0
      have h1 : unmixFst (n / 4) = 0 := by omega
      have h2 : unmixSnd (n / 4) = 0 := by omega
      have hn4 : n / 4 = 0 := by rw [← ih, h1, h2]; simp [mixNat]
      omega
    conv => lhs; unfold mixNat
    simp only [hne, ↓reduceIte]
    have hf2 : unmixFst n % 2 = n % 2 := by omega
    have hs2 : unmixSnd n % 2 = (n / 2) % 2 := by omega
    have hfd : unmixFst n / 2 = unmixFst (n / 4) := by omega
    have hsd : unmixSnd n / 2 = unmixSnd (n / 4) := by omega
    rw [hf2, hs2, hfd, hsd, ih]
    omega
termination_by n

/-- Monotonicity bound `unmixFst n ≤ n`. -/
theorem unmixFst_le (n : ℕ) : unmixFst n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp [unmixFst]
  · conv => lhs; unfold unmixFst
    simp only [hn, ↓reduceIte]
    have ih := unmixFst_le (n / 4)
    omega
termination_by n

/-- Monotonicity bound `unmixSnd n ≤ n`. -/
theorem unmixSnd_le (n : ℕ) : unmixSnd n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp [unmixSnd]
  · conv => lhs; unfold unmixSnd
    simp only [hn, ↓reduceIte]
    have ih := unmixSnd_le (n / 4)
    omega
termination_by n

/-- Lower bound `b ≤ mixNat a b`, ensuring paired indices reach arbitrarily large values. -/
theorem le_mixNat_right (a b : ℕ) : b ≤ mixNat a b := by
  simpa only [unmixSnd_mixNat] using unmixSnd_le (mixNat a b)

/-- Lower bound `a ≤ mixNat a b`. -/
theorem le_mixNat_left (a b : ℕ) : a ≤ mixNat a b := by
  simpa only [unmixFst_mixNat] using unmixFst_le (mixNat a b)

/-- Canonical duplicate-free enumeration of all binary words of exact length `n`. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- Canonical enumeration of all binary words of length at most `n`. -/
def wordsUpTo : ℕ → List Word
  | 0 => [[]]
  | n + 1 => wordsUpTo n ++ wordsOfLen (n + 1)

/-- Exact count: `(wordsOfLen n).length = 2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : ℕ) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Exact membership: `w ∈ wordsOfLen n ↔ w.length = n`. -/
theorem mem_wordsOfLen_iff (n : ℕ) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simp [(ih u).mp hu]
      · simp [(ih u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b u =>
        have hu : u.length = n := by simpa using hlen
        cases b
        · exact Or.inl ⟨u, (ih u).mpr hu, rfl⟩
        · exact Or.inr ⟨u, (ih u).mpr hu, rfl⟩

/-- `wordsOfLen n` is duplicate-free. -/
theorem wordsOfLen_nodup (n : ℕ) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    exact Bool.noConfusion (List.cons.inj hab).1

/-- Exact count: `(wordsUpTo n).length + 1 = 2 ^ (n + 1)`. -/
theorem wordsUpTo_length_add_one (n : ℕ) : (wordsUpTo n).length + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsUpTo, List.length_append, wordsOfLen_length, Nat.pow_succ]
    omega

/-- Exact upper bound `(wordsUpTo n).length ≤ 2 ^ (n + 1)`. -/
theorem wordsUpTo_length_le (n : ℕ) : (wordsUpTo n).length ≤ 2 ^ (n + 1) := by
  have h := wordsUpTo_length_add_one n; omega

/-- Exact membership: `w ∈ wordsUpTo n ↔ w.length ≤ n`. -/
theorem mem_wordsUpTo_iff (n : ℕ) (w : Word) : w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n with
  | zero => simp [wordsUpTo]
  | succ n ih =>
    simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
    omega

/-- `wordsUpTo n` is duplicate-free. -/
theorem wordsUpTo_nodup (n : ℕ) : (wordsUpTo n).Nodup := by
  induction n with
  | zero => simp [wordsUpTo]
  | succ n ih =>
    simp only [wordsUpTo, List.nodup_append]
    refine ⟨ih, wordsOfLen_nodup (n + 1), ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (mem_wordsUpTo_iff n a).mp ha
    have h2 := (mem_wordsOfLen_iff (n + 1) a).mp hb
    omega

/-- Finite pigeonhole principle on duplicate-free lists: if `xs` has no duplicates and
`ys.length < xs.length`, then some element of `xs` does not belong to `ys`. -/
theorem exists_mem_not_mem_of_nodup_lt {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hlt : ys.length < xs.length) :
    ∃ a ∈ xs, a ∉ ys := by
  by_contra hall
  push Not at hall
  have hsub : xs.toFinset ⊆ ys.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (hall a (List.mem_toFinset.mp ha))
  have hcard1 : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hnd
  have hcard2 : ys.toFinset.card ≤ ys.length := List.toFinset_card_le ys
  have hle : xs.toFinset.card ≤ ys.toFinset.card := Finset.card_le_card hsub
  omega

/-- Bijective encoding of `List ℕ` into `ℕ` via `mixNat`. -/
def encodeNatList : List ℕ → ℕ
  | [] => 0
  | a :: as => mixNat a (encodeNatList as) + 1

/-- Bijective decoding of `ℕ` back to `List ℕ`. -/
def decodeNatList (n : ℕ) : List ℕ :=
  if n = 0 then []
  else
    let m := n - 1
    unmixFst m :: decodeNatList (unmixSnd m)
termination_by n
decreasing_by
  have h := unmixSnd_le (n - 1)
  omega

/-- Round-trip law `decodeNatList (encodeNatList xs) = xs`. -/
@[simp] theorem decodeNatList_encodeNatList (xs : List ℕ) :
    decodeNatList (encodeNatList xs) = xs := by
  induction xs with
  | nil => simp [encodeNatList, decodeNatList]
  | cons a as ih =>
    unfold encodeNatList
    conv => lhs; unfold decodeNatList
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      unmixFst_mixNat, unmixSnd_mixNat, ih]

/-- Bijective encoding of `Word` into `ℕ`. -/
def encodeWord (w : Word) : ℕ :=
  encodeNatList (w.map fun b => if b then 1 else 0)

/-- Bijective decoding of `ℕ` back to `Word`. -/
def decodeWord (n : ℕ) : Word :=
  (decodeNatList n).map fun k => k != 0

/-- Round-trip law `decodeWord (encodeWord w) = w`. -/
@[simp] theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  unfold decodeWord encodeWord
  rw [decodeNatList_encodeNatList, List.map_map]
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [Function.comp_apply, ih]

/-- Bijective encoding of `List (Word × Bool)` into `ℕ`. -/
def encodeTable (t : List (Word × Bool)) : ℕ :=
  encodeNatList (t.map fun p => mixNat (encodeWord p.1) (if p.2 then 1 else 0))

/-- Bijective decoding of `ℕ` back to `List (Word × Bool)`. -/
def decodeTable (n : ℕ) : List (Word × Bool) :=
  (decodeNatList n).map fun k => (decodeWord (unmixFst k), unmixSnd k != 0)

/-- Round-trip law `decodeTable (encodeTable t) = t`. -/
@[simp] theorem decodeTable_encodeTable (t : List (Word × Bool)) :
    decodeTable (encodeTable t) = t := by
  unfold decodeTable encodeTable
  rw [decodeNatList_encodeNatList, List.map_map]
  induction t with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨w, b⟩
    cases b <;> simp [Function.comp_apply, decodeWord_encodeWord, ih]

/-! ## Section 2: Self-Delimiting Query-Tag Encoding and Witness Blocks -/

/-- Self-delimiting instance tag `1^e ++ [0] ++ x` packing machine index `e` and input `x`. -/
def encodeInst (e : ℕ) (x : Word) : Word :=
  unary e ++ [false] ++ x

/-- Exact length of `encodeInst e x`: `e + 1 + x.length`. -/
@[simp] theorem encodeInst_length (e : ℕ) (x : Word) :
    (encodeInst e x).length = e + 1 + x.length := by
  simp [encodeInst]; omega

/-- Leading run of `true`s before the delimiter `false` uniquely identifies `e`. -/
theorem unary_false_append_inj {e₁ e₂ : ℕ} {r₁ r₂ : Word}
    (h : unary e₁ ++ [false] ++ r₁ = unary e₂ ++ [false] ++ r₂) :
    e₁ = e₂ ∧ r₁ = r₂ := by
  induction e₁ generalizing e₂ with
  | zero =>
    cases e₂ with
    | zero =>
      simp only [unary, List.replicate_zero, List.nil_append, List.singleton_append,
        List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | succ e₂ =>
      simp only [unary, List.replicate_zero, List.replicate_succ, List.nil_append,
        List.cons_append, List.singleton_append, List.cons.injEq] at h
      exact Bool.noConfusion h.1
  | succ e₁ ih =>
    cases e₂ with
    | zero =>
      simp only [unary, List.replicate_zero, List.replicate_succ, List.nil_append,
        List.cons_append, List.singleton_append, List.cons.injEq] at h
      exact Bool.noConfusion h.1
    | succ e₂ =>
      simp only [unary, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨he, hr⟩ := ih h
      exact ⟨congrArg Nat.succ he, hr⟩

/-- Prefix injectivity of `encodeInst`: if `encodeInst e₁ x₁ ++ w₁ = encodeInst e₂ x₂ ++ w₂`
and `x₁.length = x₂.length`, then `e₁ = e₂`, `x₁ = x₂`, and `w₁ = w₂`. -/
theorem encodeInst_append_inj {e₁ e₂ : ℕ} {x₁ x₂ w₁ w₂ : Word}
    (hlen : x₁.length = x₂.length)
    (h : encodeInst e₁ x₁ ++ w₁ = encodeInst e₂ x₂ ++ w₂) :
    e₁ = e₂ ∧ x₁ = x₂ ∧ w₁ = w₂ := by
  simp only [encodeInst, List.append_assoc] at h
  have h' : unary e₁ ++ [false] ++ (x₁ ++ w₁) = unary e₂ ++ [false] ++ (x₂ ++ w₂) := by
    simpa only [List.append_assoc] using h
  obtain ⟨he, hxw⟩ := unary_false_append_inj h'
  obtain ⟨hx, hw⟩ := List.append_inj hxw hlen
  exact ⟨he, hx, hw⟩

/-- Exact injectivity of `encodeInst` on arbitrary pairs `(e, x)`. -/
theorem encodeInst_inj {e₁ e₂ : ℕ} {x₁ x₂ : Word}
    (h : encodeInst e₁ x₁ = encodeInst e₂ x₂) :
    e₁ = e₂ ∧ x₁ = x₂ :=
  unary_false_append_inj h

/-- Witness block of all length-`L |x|` oracle queries tagged with `(e, x)`. -/
def witnessBlock (L : ℕ → ℕ) (e : ℕ) (x : Word) : List Word :=
  (wordsOfLen (L x.length - (e + 1 + x.length))).map (fun w => encodeInst e x ++ w)

/-- Exact cardinality of `witnessBlock L e x`. -/
@[simp] theorem witnessBlock_length (L : ℕ → ℕ) (e : ℕ) (x : Word) :
    (witnessBlock L e x).length = 2 ^ (L x.length - (e + 1 + x.length)) := by
  simp [witnessBlock]

/-- `witnessBlock L e x` is duplicate-free. -/
theorem witnessBlock_nodup (L : ℕ → ℕ) (e : ℕ) (x : Word) :
    (witnessBlock L e x).Nodup := by
  refine (wordsOfLen_nodup _).map ?_
  intro w₁ w₂ h
  exact List.append_cancel_left h

/-- Exact characterization of membership in `witnessBlock L e x`. -/
theorem mem_witnessBlock_iff (L : ℕ → ℕ) (e : ℕ) (x q : Word) :
    q ∈ witnessBlock L e x ↔
      ∃ w : Word, w.length = L x.length - (e + 1 + x.length) ∧ q = encodeInst e x ++ w := by
  simp only [witnessBlock, List.mem_map, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩

/-- Every query in `witnessBlock L e x` has exact length `L x.length` whenever
`e + 1 + x.length ≤ L x.length`. -/
theorem mem_witnessBlock_length {L : ℕ → ℕ} {e : ℕ} {x q : Word}
    (hroom : e + 1 + x.length ≤ L x.length) (hq : q ∈ witnessBlock L e x) :
    q.length = L x.length := by
  obtain ⟨w, hw, rfl⟩ := (mem_witnessBlock_iff L e x q).mp hq
  simp only [List.length_append, encodeInst_length, hw]
  omega

/-- Witness blocks for distinct pairs `(e₁, x₁) ≠ (e₂, x₂)` at the same input length `n`
are pairwise disjoint. -/
theorem witnessBlock_disjoint_same_len {L : ℕ → ℕ} {e₁ e₂ : ℕ} {x₁ x₂ q : Word}
    (hlen : x₁.length = x₂.length) (hne : (e₁, x₁) ≠ (e₂, x₂))
    (hq₁ : q ∈ witnessBlock L e₁ x₁) (hq₂ : q ∈ witnessBlock L e₂ x₂) : False := by
  obtain ⟨w₁, _, rfl⟩ := (mem_witnessBlock_iff L e₁ x₁ q).mp hq₁
  obtain ⟨w₂, _, heq⟩ := (mem_witnessBlock_iff L e₂ x₂ _).mp hq₂
  obtain ⟨he, hx, _⟩ := encodeInst_append_inj hlen heq
  exact hne (Prod.ext he hx)

/-! ## Section 3: Clocked Arithmetic Programs, `TimeConstructible`, and Sparse Bands -/

/-- Concrete countable syntax of arithmetic clock programs computing time bounds `ℕ → ℕ`. -/
inductive ClockProg : Type
  | const (k : ℕ)
  | id
  | add (p q : ClockProg)
  | mul (p q : ClockProg)
  | powConst (p : ClockProg) (k : ℕ)
  | exp2 (p : ClockProg)
  deriving DecidableEq, Repr

/-- Exact mathematical value computed by a `ClockProg` on input length `n`. -/
def clockVal : ClockProg → ℕ → ℕ
  | .const k, _ => k
  | .id, n => n
  | .add p q, n => clockVal p n + clockVal q n
  | .mul p q, n => clockVal p n * clockVal q n
  | .powConst p k, n => (clockVal p n) ^ k
  | .exp2 p, n => 2 ^ (clockVal p n)

/-- Honest unary step cost of evaluating a `ClockProg` on input length `n`. -/
def clockCost : ClockProg → ℕ → ℕ
  | .const k, _ => k + 1
  | .id, n => n + 1
  | .add p q, n => clockCost p n + clockCost q n + 1
  | .mul p q, n => clockCost p n + clockCost q n + clockVal p n * clockVal q n + 1
  | .powConst p k, n => clockCost p n + (clockVal p n) ^ k + 1
  | .exp2 p, n => clockCost p n + 2 ^ (clockVal p n) + 1

/-- Every `ClockProg` incurs strictly positive step cost. -/
theorem clockCost_pos (cp : ClockProg) (n : ℕ) : 1 ≤ clockCost cp n := by
  cases cp <;> simp [clockCost]

/-- Every `ClockProg` satisfies `clockVal cp n ≤ clockCost cp n`. -/
theorem clockVal_le_clockCost (cp : ClockProg) (n : ℕ) : clockVal cp n ≤ clockCost cp n := by
  induction cp with
  | const k => simp [clockVal, clockCost]
  | id => simp [clockVal, clockCost]
  | add p q ihp ihq => simp only [clockVal, clockCost]; omega
  | mul p q _ _ => simp only [clockVal, clockCost]; omega
  | powConst p k _ => simp only [clockVal, clockCost]; omega
  | exp2 p _ => simp only [clockVal, clockCost]; omega

/-- Bijective Gödel encoding of `ClockProg` into `ℕ`. -/
def encodeClockProg : ClockProg → ℕ
  | .const k => 6 * k
  | .id => 1
  | .add p q => 6 * mixNat (encodeClockProg p) (encodeClockProg q) + 2
  | .mul p q => 6 * mixNat (encodeClockProg p) (encodeClockProg q) + 3
  | .powConst p k => 6 * mixNat (encodeClockProg p) k + 4
  | .exp2 p => 6 * encodeClockProg p + 5

/-- Bijective Gödel decoding of `ℕ` back to `ClockProg`. -/
def decodeClockProg (n : ℕ) : ClockProg :=
  if h0 : n % 6 = 0 then .const (n / 6)
  else if h1 : n % 6 = 1 then .id
  else if h2 : n % 6 = 2 then
    let q := n / 6
    .add (decodeClockProg (unmixFst q)) (decodeClockProg (unmixSnd q))
  else if h3 : n % 6 = 3 then
    let q := n / 6
    .mul (decodeClockProg (unmixFst q)) (decodeClockProg (unmixSnd q))
  else if h4 : n % 6 = 4 then
    let q := n / 6
    .powConst (decodeClockProg (unmixFst q)) (unmixSnd q)
  else .exp2 (decodeClockProg (n / 6))
termination_by n
decreasing_by
  all_goals
    first
    | (have := unmixFst_le (n / 6); omega)
    | (have := unmixSnd_le (n / 6); omega)

/-- Round-trip law `decodeClockProg (encodeClockProg cp) = cp`. -/
@[simp] theorem decodeClockProg_encodeClockProg (cp : ClockProg) :
    decodeClockProg (encodeClockProg cp) = cp := by
  induction cp with
  | const k =>
    conv => lhs; unfold decodeClockProg
    simp [encodeClockProg]
  | id =>
    conv => lhs; unfold decodeClockProg
    simp [encodeClockProg]
  | add p q ihp ihq =>
    conv => lhs; unfold decodeClockProg
    have hm : (6 * mixNat (encodeClockProg p) (encodeClockProg q) + 2) % 6 = 2 := by omega
    have hd : (6 * mixNat (encodeClockProg p) (encodeClockProg q) + 2) / 6 =
        mixNat (encodeClockProg p) (encodeClockProg q) := by omega
    simp [encodeClockProg, hm, hd, ihp, ihq]
  | mul p q ihp ihq =>
    conv => lhs; unfold decodeClockProg
    have hm : (6 * mixNat (encodeClockProg p) (encodeClockProg q) + 3) % 6 = 3 := by omega
    have hd : (6 * mixNat (encodeClockProg p) (encodeClockProg q) + 3) / 6 =
        mixNat (encodeClockProg p) (encodeClockProg q) := by omega
    simp [encodeClockProg, hm, hd, ihp, ihq]
  | powConst p k ihp =>
    conv => lhs; unfold decodeClockProg
    have hm : (6 * mixNat (encodeClockProg p) k + 4) % 6 = 4 := by omega
    have hd : (6 * mixNat (encodeClockProg p) k + 4) / 6 =
        mixNat (encodeClockProg p) k := by omega
    simp [encodeClockProg, hm, hd, ihp]
  | exp2 p ihp =>
    conv => lhs; unfold decodeClockProg
    have hm : (6 * encodeClockProg p + 5) % 6 = 5 := by omega
    have hd : (6 * encodeClockProg p + 5) / 6 = encodeClockProg p := by omega
    simp [encodeClockProg, hm, hd, ihp]

/-- A clock program `cp` validly computes `t` with linear step overhead `c_clk`. -/
def ValidClock (cp : ClockProg) (c_clk : ℕ) (t : ℕ → ℕ) : Prop :=
  1 ≤ c_clk ∧ (∀ n, clockVal cp n = t n) ∧ (∀ n, clockCost cp n ≤ c_clk * t n + c_clk)

/-- A time bound `t : ℕ → ℕ` is time-constructible if some `ClockProg` computes `t n`
in `O(t n)` steps. -/
def TimeConstructible (t : ℕ → ℕ) : Prop :=
  ∃ (cp : ClockProg) (c_clk : ℕ), ValidClock cp c_clk t

/-- Nondecreasing bound predicate: `a ≤ b → t a ≤ t b`. -/
def IsMonotoneBound (t : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b → t a ≤ t b

/-- Constant clock `fun _ => k` is time-constructible. -/
theorem timeConstructible_const (k : ℕ) : TimeConstructible (fun _ => k) :=
  ⟨.const k, 1, le_refl 1, fun _ => rfl, fun _ => by simp [clockCost]⟩

/-- Identity clock `fun n => n` is time-constructible. -/
theorem timeConstructible_id : TimeConstructible (fun n => n) :=
  ⟨.id, 1, le_refl 1, fun _ => rfl, fun _ => by simp [clockCost]⟩

/-- Addition of two time-constructible bounds is time-constructible. -/
theorem timeConstructible_add {t₁ t₂ : ℕ → ℕ}
    (h₁ : TimeConstructible t₁) (h₂ : TimeConstructible t₂) :
    TimeConstructible (fun n => t₁ n + t₂ n) := by
  obtain ⟨cp₁, c₁, hc₁, hv₁, hcost₁⟩ := h₁
  obtain ⟨cp₂, c₂, hc₂, hv₂, hcost₂⟩ := h₂
  refine ⟨.add cp₁ cp₂, c₁ + c₂ + 1, by omega,
    fun n => by simp [clockVal, hv₁, hv₂], fun n => ?_⟩
  simp only [clockCost]
  have h1 := hcost₁ n
  have h2 := hcost₂ n
  nlinarith

/-- Multiplication of two positive time-constructible bounds is time-constructible. -/
theorem timeConstructible_mul {t₁ t₂ : ℕ → ℕ}
    (h₁ : TimeConstructible t₁) (h₂ : TimeConstructible t₂)
    (hp₁ : ∀ n, 1 ≤ t₁ n) (hp₂ : ∀ n, 1 ≤ t₂ n) :
    TimeConstructible (fun n => t₁ n * t₂ n) := by
  obtain ⟨cp₁, c₁, hc₁, hv₁, hcost₁⟩ := h₁
  obtain ⟨cp₂, c₂, hc₂, hv₂, hcost₂⟩ := h₂
  refine ⟨.mul cp₁ cp₂, c₁ + c₂ + 1, by omega,
    fun n => by simp [clockVal, hv₁, hv₂], fun n => ?_⟩
  simp only [clockCost, hv₁, hv₂]
  have h1 := hcost₁ n
  have h2 := hcost₂ n
  have ha := hp₁ n
  have hb := hp₂ n
  have hm1 : t₁ n ≤ t₁ n * t₂ n := Nat.le_mul_of_pos_right _ (by omega)
  have hm2 : t₂ n ≤ t₁ n * t₂ n := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

/-- Scalar multiple `fun n => c * t n` of a time-constructible bound is time-constructible. -/
theorem timeConstructible_const_mul {t : ℕ → ℕ} (ht : TimeConstructible t) {c : ℕ} (hc : 1 ≤ c) :
    TimeConstructible (fun n => c * t n) := by
  obtain ⟨cp, c₁, hc₁, hv, hcost⟩ := ht
  refine ⟨.mul (.const c) cp, c + c₁ + 2, by omega,
    fun n => by simp [clockVal, hv], fun n => ?_⟩
  simp only [clockCost, clockVal, hv]
  have h1 := hcost n
  have hm : t n ≤ c * t n := Nat.le_mul_of_pos_left _ hc
  nlinarith

/-- Positive constant power `fun n => (t n) ^ k` (`k ≥ 1`) of a time-constructible bound. -/
theorem timeConstructible_pow {t : ℕ → ℕ} (ht : TimeConstructible t) {k : ℕ} (hk : 1 ≤ k) :
    TimeConstructible (fun n => (t n) ^ k) := by
  obtain ⟨cp, c, hc, hv, hcost⟩ := ht
  refine ⟨.powConst cp k, c + 1, by omega,
    fun n => by simp [clockVal, hv], fun n => ?_⟩
  simp only [clockCost, hv]
  have h1 := hcost n
  have hpow : t n ≤ (t n) ^ k := Nat.le_self_pow (by omega) (t n)
  nlinarith

/-- Base-2 exponential `fun n => 2 ^ (t n)` of any time-constructible bound. -/
theorem timeConstructible_exp2 {t : ℕ → ℕ} (ht : TimeConstructible t) :
    TimeConstructible (fun n => 2 ^ (t n)) := by
  obtain ⟨cp, c, hc, hv, hcost⟩ := ht
  refine ⟨.exp2 cp, c + 1, by omega,
    fun n => by simp [clockVal, hv], fun n => ?_⟩
  simp only [clockCost, hv]
  have h1 := hcost n
  have hexp : t n < 2 ^ (t n) := Nat.lt_two_pow_self
  nlinarith

/-- Concrete time-constructibility of `(n + 2) ^ k` for all `k`. -/
theorem timeConstructible_poly (k : ℕ) : TimeConstructible (fun n => (n + 2) ^ k) := by
  cases k with
  | zero => simpa using timeConstructible_const 1
  | succ k =>
    exact timeConstructible_pow (timeConstructible_add timeConstructible_id (timeConstructible_const 2))
      (Nat.succ_pos k)

/-- Concrete time-constructibility of `2 ^ (c * n + d)`. -/
theorem timeConstructible_linExp (c d : ℕ) : TimeConstructible (fun n => 2 ^ (c * n + d)) := by
  cases c with
  | zero =>
    simpa using timeConstructible_const (2 ^ d)
  | succ c =>
    apply timeConstructible_exp2
    apply timeConstructible_add _ (timeConstructible_const d)
    refine ⟨.mul (.const (c + 1)) .id, c + 4, by omega, fun n => by simp [clockVal], fun n => ?_⟩
    simp only [clockCost, clockVal]
    have hn : n ≤ (c + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos c)
    nlinarith

/-- Concrete time-constructibility of `2 ^ (c * 2 ^ n)` for any constant `c ≥ 1`. -/
theorem timeConstructible_doubleExp {c : ℕ} (hc : 1 ≤ c) :
    TimeConstructible (fun n => 2 ^ (c * 2 ^ n)) := by
  apply timeConstructible_exp2
  exact timeConstructible_mul (timeConstructible_const c)
    (timeConstructible_exp2 timeConstructible_id) (fun _ => hc) (fun _ => Nat.one_le_two_pow)

/-- Right-endpoint budget `need` for band `k` starting at `a` with clock value `S`. -/
def bandNeed (k a S : ℕ) : ℕ :=
  2 ^ (S + 1) * ((unmixFst k + 1) * (S + 1) + a + 2) + 2 * a + 2

/-- Sparse diagonalization band left endpoint `bandStart cp k`. -/
def bandStart (cp : ClockProg) : ℕ → ℕ
  | 0 => 1
  | k + 1 => bandNeed k (bandStart cp k) (clockVal cp (bandStart cp k)) + 1

/-- Sparse diagonalization band right endpoint `bandEnd cp k`. -/
def bandEnd (cp : ClockProg) (k : ℕ) : ℕ :=
  bandNeed k (bandStart cp k) (clockVal cp (bandStart cp k))

/-- Every band satisfies `2 * bandStart cp k + 2 ≤ bandEnd cp k`. -/
theorem bandStart_lt_bandEnd (cp : ClockProg) (k : ℕ) :
    2 * bandStart cp k + 2 ≤ bandEnd cp k := by
  unfold bandEnd bandNeed
  omega

/-- Every band start is at least `1`. -/
theorem bandStart_pos (cp : ClockProg) (k : ℕ) : 1 ≤ bandStart cp k := by
  cases k with
  | zero => exact le_refl 1
  | succ k => simp [bandStart]

/-- Band starts double strictly at each step: `2 * bandStart cp k + 3 ≤ bandStart cp (k + 1)`. -/
theorem bandStart_double (cp : ClockProg) (k : ℕ) :
    2 * bandStart cp k + 3 ≤ bandStart cp (k + 1) := by
  have h := bandStart_lt_bandEnd cp k
  unfold bandStart bandEnd at *
  omega

/-- Band starts strictly exceed their index: `k + 1 ≤ bandStart cp k`. -/
theorem succ_le_bandStart (cp : ClockProg) (k : ℕ) : k + 1 ≤ bandStart cp k := by
  induction k with
  | zero => simp [bandStart]
  | succ k ih =>
    have hd := bandStart_double cp k
    omega

/-- Sum of all prior band endpoints `bandEnd cp j` for `j < k`. -/
def bandEndSum (cp : ClockProg) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bandEndSum cp k + bandEnd cp k

/-- Geometric bound: `bandEndSum cp k < 2 * bandStart cp k`. -/
theorem bandEndSum_lt_two_mul_bandStart (cp : ClockProg) (k : ℕ) :
    bandEndSum cp k < 2 * bandStart cp k := by
  induction k with
  | zero =>
    have h := bandStart_pos cp 0
    simp [bandEndSum]; omega
  | succ k ih =>
    have hd := bandStart_double cp k
    have he : bandEnd cp k + 1 = bandStart cp (k + 1) := rfl
    simp only [bandEndSum]
    omega

/-- Clock value at `bandStart cp k` is strictly bounded by `bandEnd cp k`. -/
theorem clockVal_bandStart_lt_bandEnd (cp : ClockProg) (k : ℕ) :
    clockVal cp (bandStart cp k) < bandEnd cp k := by
  unfold bandEnd bandNeed
  have h1 : clockVal cp (bandStart cp k) + 1 < 2 ^ (clockVal cp (bandStart cp k) + 1) :=
    Nat.lt_two_pow_self
  have h2 : 2 ^ (clockVal cp (bandStart cp k) + 1) ≤
      2 ^ (clockVal cp (bandStart cp k) + 1) *
        ((unmixFst k + 1) * (clockVal cp (bandStart cp k) + 1) + bandStart cp k + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Result of locating which diagonalization band contains input length `n ≥ 1`. -/
structure BandLoc where
  -- Band index `k`.
  bandIdx : ℕ
  -- Left endpoint `bandStart cp k`.
  a : ℕ
  -- Right endpoint `bandEnd cp k`.
  b : ℕ
  -- Whether `n = b` (right endpoint) rather than `a ≤ n < b` (interior).
  isEnd : Bool
  -- Honest step cost spent computing the band location.
  stepsUsed : ℕ
  deriving DecidableEq, Repr

/-- Capped step-counted locator walking bands `k = 0, 1, ...` until `n ≤ bandEnd cp k`. -/
def locateBandAux (cp : ClockProg) (n k stepsAcc : ℕ) : BandLoc :=
  let a := bandStart cp k
  let S := clockVal cp a
  let b := bandNeed k a S
  let stepCost := clockCost cp a + 2 * (min b n) + 2
  if n < b then
    ⟨k, a, b, false, stepsAcc + stepCost⟩
  else if n == b then
    ⟨k, a, b, true, stepsAcc + stepCost⟩
  else
    locateBandAux cp n (k + 1) (stepsAcc + stepCost)
termination_by n + 1 - bandStart cp k
decreasing_by
  have hd := bandStart_double cp k
  have hge : b + 1 ≤ n := by
    have _h1 : ¬ n < b := by assumption
    have h2 : ¬ (n == b) = true := by assumption
    simp only [beq_iff_eq] at h2
    omega
  have hnext : bandStart cp (k + 1) = b + 1 := rfl
  omega

/-- Top-level clocked band locator for `n ≥ 1`. -/
def locateBand (cp : ClockProg) (n : ℕ) : BandLoc :=
  locateBandAux cp n 0 1

/-- Correctness of `locateBandAux`: finds the unique band `k` with `bandStart cp k ≤ n ≤ bandEnd cp k`. -/
theorem locateBandAux_spec (cp : ClockProg) (n k stepsAcc : ℕ)
    (hlo : bandStart cp k ≤ n) :
    let res := locateBandAux cp n k stepsAcc
    res.a = bandStart cp res.bandIdx ∧
    res.b = bandEnd cp res.bandIdx ∧
    bandStart cp res.bandIdx ≤ n ∧
    n ≤ bandEnd cp res.bandIdx ∧
    (res.isEnd = true ↔ n = bandEnd cp res.bandIdx) := by
  unfold locateBandAux
  dsimp only
  split
  · rename_i hlt
    refine ⟨rfl, rfl, hlo, le_of_lt hlt, ?_⟩
    change false = true ↔ n = bandEnd cp k
    have hlt' : n < bandEnd cp k := hlt
    constructor
    · intro h; exact Bool.noConfusion h
    · intro h; omega
  · rename_i hnlt
    split
    · rename_i heq
      simp only [beq_iff_eq] at heq
      refine ⟨rfl, rfl, hlo, le_of_eq heq, ?_⟩
      simp [bandEnd, heq]
    · rename_i hneq
      simp only [beq_iff_eq] at hneq
      have hnext : bandStart cp (k + 1) ≤ n := by
        change bandNeed k (bandStart cp k) (clockVal cp (bandStart cp k)) + 1 ≤ n
        omega
      exact locateBandAux_spec cp n (k + 1) _ hnext
termination_by n + 1 - bandStart cp k
decreasing_by
  have hd := bandStart_double cp k
  omega

/-- Exact specification of `locateBand cp n` for all `n ≥ 1`. -/
theorem locateBand_spec (cp : ClockProg) {n : ℕ} (hn : 1 ≤ n) :
    let res := locateBand cp n
    res.a = bandStart cp res.bandIdx ∧
    res.b = bandEnd cp res.bandIdx ∧
    bandStart cp res.bandIdx ≤ n ∧
    n ≤ bandEnd cp res.bandIdx ∧
    (res.isEnd = true ↔ n = bandEnd cp res.bandIdx) :=
  locateBandAux_spec cp n 0 1 (by simpa [bandStart] using hn)

/-- Exact uniqueness of band index: if `bandStart cp k ≤ n ≤ bandEnd cp k`, then
`(locateBand cp n).bandIdx = k`. -/
theorem locateBand_bandIdx_eq (cp : ClockProg) {k n : ℕ}
    (hlo : bandStart cp k ≤ n) (hhi : n ≤ bandEnd cp k) :
    (locateBand cp n).bandIdx = k := by
  have hn : 1 ≤ n := le_trans (bandStart_pos cp k) hlo
  have hspec := locateBand_spec cp hn
  set j := (locateBand cp n).bandIdx
  have hjlo : bandStart cp j ≤ n := hspec.2.2.1
  have hjhi : n ≤ bandEnd cp j := hspec.2.2.2.1
  by_contra hne
  have hlt_or : j < k ∨ k < j := lt_or_gt_of_ne hne
  have hmono : ∀ a b, a < b → bandEnd cp a < bandStart cp b := by
    intro a b hab
    induction hab with
    | refl =>
      change bandEnd cp a < bandEnd cp a + 1
      omega
    | @step m _ ih =>
      have hd := bandStart_double cp m
      change bandEnd cp a < bandStart cp (m + 1)
      omega
  rcases hlt_or with hjk | hkj
  · have := hmono j k hjk; omega
  · have := hmono k j hkj; omega

/-- Accumulated step cost of locating bands strictly before band `k`. -/
def bandLocCostSum (cp : ClockProg) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bandLocCostSum cp k + (clockCost cp (bandStart cp k) + 2 * bandEnd cp k + 2)

/-- Monotonicity of `bandLocCostSum cp`. -/
theorem bandLocCostSum_mono (cp : ClockProg) {a b : ℕ} (h : a ≤ b) :
    bandLocCostSum cp a ≤ bandLocCostSum cp b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
    simp only [bandLocCostSum]
    omega

/-- Exact step-accounting invariant for `locateBandAux`. -/
theorem locateBandAux_steps_eq (cp : ClockProg) (n k stepsAcc : ℕ)
    (_hlo : bandStart cp k ≤ n) :
    let res := locateBandAux cp n k stepsAcc
    res.stepsUsed = stepsAcc + (bandLocCostSum cp res.bandIdx - bandLocCostSum cp k) +
      (clockCost cp (bandStart cp res.bandIdx) + 2 * min (bandEnd cp res.bandIdx) n + 2) ∧
    k ≤ res.bandIdx := by
  unfold locateBandAux
  dsimp only
  split
  · refine ⟨?_, le_refl k⟩
    simp [bandEnd]
  · rename_i hnlt
    split
    · refine ⟨?_, le_refl k⟩
      simp [bandEnd]
    · rename_i hneq
      simp only [beq_iff_eq] at hneq
      have hgt : bandEnd cp k < n := by
        change bandNeed k (bandStart cp k) (clockVal cp (bandStart cp k)) < n
        omega
      have hnext : bandStart cp (k + 1) ≤ n := by
        change bandNeed k (bandStart cp k) (clockVal cp (bandStart cp k)) + 1 ≤ n
        omega
      have hmin : min (bandNeed k (bandStart cp k) (clockVal cp (bandStart cp k))) n =
          bandEnd cp k := Nat.min_eq_left (le_of_lt hgt)
      rw [hmin]
      have ih := locateBandAux_steps_eq cp n (k + 1)
        (stepsAcc + (clockCost cp (bandStart cp k) + 2 * bandEnd cp k + 2)) hnext
      have hmono := bandLocCostSum_mono cp ih.2
      have hstep : bandLocCostSum cp (k + 1) =
          bandLocCostSum cp k + (clockCost cp (bandStart cp k) + 2 * bandEnd cp k + 2) := rfl
      refine ⟨?_, Nat.le_trans (Nat.le_succ k) ih.2⟩
      rw [ih.1]
      omega
termination_by n + 1 - bandStart cp k
decreasing_by
  have hd := bandStart_double cp k
  omega

/-- Linear bound on `bandLocCostSum cp k` in terms of `bandEndSum cp k` and `c_clk`. -/
theorem bandLocCostSum_le {cp : ClockProg} {c_clk : ℕ} {t : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t) (k : ℕ) :
    bandLocCostSum cp k ≤ (2 * c_clk + 4) * bandEndSum cp k := by
  induction k with
  | zero => simp [bandLocCostSum, bandEndSum]
  | succ k ih =>
    simp only [bandLocCostSum, bandEndSum]
    have hcost : clockCost cp (bandStart cp k) ≤ c_clk * t (bandStart cp k) + c_clk :=
      hclk.2.2 (bandStart cp k)
    have hval : t (bandStart cp k) = clockVal cp (bandStart cp k) := (hclk.2.1 _).symm
    have hlt : clockVal cp (bandStart cp k) < bandEnd cp k := clockVal_bandStart_lt_bandEnd cp k
    have hpos : 1 ≤ bandEnd cp k := by
      have := bandStart_lt_bandEnd cp k; omega
    nlinarith

/-- Overall linear-in-`t n` step bound for `locateBand cp n` whenever `t` is monotone and
`∀ m, m ≤ t m`. -/
theorem locateBand_steps_le {cp : ClockProg} {c_clk : ℕ} {t : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t) (hmono : IsMonotoneBound t)
    (hlen : ∀ m, m ≤ t m) {n : ℕ} (hn : 1 ≤ n) :
    (locateBand cp n).stepsUsed ≤ (5 * c_clk + 11) * t n + (c_clk + 3) := by
  have hspec := locateBand_spec cp hn
  have heq := locateBandAux_steps_eq cp n 0 1 (by simpa [bandStart] using hn)
  have hsum := bandLocCostSum_le hclk (locateBand cp n).bandIdx
  have hgeo := bandEndSum_lt_two_mul_bandStart cp (locateBand cp n).bandIdx
  have ha_le : bandStart cp (locateBand cp n).bandIdx ≤ n := hspec.2.2.1
  have hcost_a : clockCost cp (bandStart cp (locateBand cp n).bandIdx) ≤
      c_clk * t (bandStart cp (locateBand cp n).bandIdx) + c_clk := hclk.2.2 _
  have ht_a : t (bandStart cp (locateBand cp n).bandIdx) ≤ t n := hmono _ _ ha_le
  have hmin : min (bandEnd cp (locateBand cp n).bandIdx) n ≤ n := Nat.min_le_right _ _
  have hnt : n ≤ t n := hlen n
  have hsteps : (locateBand cp n).stepsUsed =
      1 + bandLocCostSum cp (locateBand cp n).bandIdx +
        (clockCost cp (bandStart cp (locateBand cp n).bandIdx) +
          2 * min (bandEnd cp (locateBand cp n).bandIdx) n + 2) := by
    simpa [locateBand, bandLocCostSum] using heq.1
  nlinarith

/-! ## Section 4: Clocked Nondeterministic Oracle Word Programs (`NOracleProg`) -/

/-- Execute a concrete finite-state DFA represented by state count, transition tables, and
acceptance bit-table on binary word `x`. -/
def runDFATable (numStates : ℕ) (trans0 trans1 : List ℕ) (acc : List Bool) (x : Word) : Bool :=
  if numStates = 0 then false
  else
    let finalState := x.foldl (fun s b =>
      let tbl := if b then trans1 else trans0
      tbl.getD s 0 % numStates) 0
    acc.getD finalState false

/-- Look up word `x` in a finite `(Word × Bool)` association table. -/
def lookupTable : List (Word × Bool) → Word → Option Bool
  | [], _ => none
  | (w, b) :: rest, x => if x == w then some b else lookupTable rest x

/-- Build an exact finite lookup table recording `L` on all words of length `< cutoff`. -/
def buildFiniteTable (L : Language) (cutoff : ℕ) : List (Word × Bool) :=
  (wordsUpTo cutoff).map fun x => (x, L x)

/-- Exact correctness of `lookupTable (buildFiniteTable L cutoff) x` for `x.length ≤ cutoff`. -/
theorem lookupTable_buildFiniteTable (L : Language) (cutoff : ℕ) {x : Word}
    (hx : x.length ≤ cutoff) :
    lookupTable (buildFiniteTable L cutoff) x = some (L x) := by
  have hmem : x ∈ wordsUpTo cutoff := (mem_wordsUpTo_iff cutoff x).mpr hx
  have hgen : ∀ (ws : List Word), x ∈ ws →
      lookupTable (ws.map fun y => (y, L y)) x = some (L x) := by
    intro ws hws
    induction ws with
    | nil => cases hws
    | cons y ys ih =>
      simp only [List.map_cons, lookupTable]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih ((List.mem_cons.mp hws).resolve_left hxy)
  exact hgen (wordsUpTo cutoff) hmem

/-- Concrete countable syntax of clocked nondeterministic oracle word programs. -/
inductive NOracleProg : Type
  | constB (b : Bool)
  | notP (p : NOracleProg)
  | andP (p₁ p₂ : NOracleProg)
  | orP (p₁ p₂ : NOracleProg)
  | dfaProg (numStates : ℕ) (trans0 trans1 : List ℕ) (acc : List Bool)
  | patchFinite (cutoff : ℕ) (table : List (Word × Bool)) (fallback : NOracleProg)
  | queryInput
  | queryTaggedGuess (e : ℕ) (cp : ClockProg)
  | sfmDiag (cp : ClockProg) (c_clk : ℕ)
  deriving DecidableEq, Repr

/-- Bijective Gödel encoding of `NOracleProg` into `ℕ`. -/
def encodeProg : NOracleProg → ℕ
  | .constB b => 9 * (if b then 1 else 0)
  | .notP p => 9 * encodeProg p + 1
  | .andP p₁ p₂ => 9 * mixNat (encodeProg p₁) (encodeProg p₂) + 2
  | .orP p₁ p₂ => 9 * mixNat (encodeProg p₁) (encodeProg p₂) + 3
  | .dfaProg n t0 t1 acc =>
    let a := mixNat n (encodeNatList t0)
    let b := mixNat (encodeNatList t1) (encodeWord acc)
    9 * mixNat a b + 4
  | .patchFinite cut tbl p =>
    9 * mixNat (mixNat cut (encodeTable tbl)) (encodeProg p) + 5
  | .queryInput => 6
  | .queryTaggedGuess e cp => 9 * mixNat e (encodeClockProg cp) + 7
  | .sfmDiag cp c_clk => 9 * mixNat (encodeClockProg cp) c_clk + 8

/-- Bijective Gödel decoding of `ℕ` back to `NOracleProg`. -/
def decodeProg (n : ℕ) : NOracleProg :=
  if h0 : n % 9 = 0 then .constB (n / 9 != 0)
  else if h1 : n % 9 = 1 then .notP (decodeProg (n / 9))
  else if h2 : n % 9 = 2 then
    let q := n / 9
    .andP (decodeProg (unmixFst q)) (decodeProg (unmixSnd q))
  else if h3 : n % 9 = 3 then
    let q := n / 9
    .orP (decodeProg (unmixFst q)) (decodeProg (unmixSnd q))
  else if h4 : n % 9 = 4 then
    let q := n / 9
    let a := unmixFst q
    let b := unmixSnd q
    .dfaProg (unmixFst a) (decodeNatList (unmixSnd a))
      (decodeNatList (unmixFst b)) (decodeWord (unmixSnd b))
  else if h5 : n % 9 = 5 then
    let q := n / 9
    let a := unmixFst q
    .patchFinite (unmixFst a) (decodeTable (unmixSnd a)) (decodeProg (unmixSnd q))
  else if h6 : n % 9 = 6 then .queryInput
  else if h7 : n % 9 = 7 then
    let q := n / 9
    .queryTaggedGuess (unmixFst q) (decodeClockProg (unmixSnd q))
  else
    let q := n / 9
    .sfmDiag (decodeClockProg (unmixFst q)) (unmixSnd q)
termination_by n
decreasing_by
  all_goals
    first
    | (have := unmixFst_le (n / 9); omega)
    | (have := unmixSnd_le (n / 9); omega)

/-- Round-trip law `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : NOracleProg) :
    decodeProg (encodeProg p) = p := by
  induction p with
  | constB b =>
    conv => lhs; unfold decodeProg
    cases b <;> simp [encodeProg]
  | notP p ih =>
    conv => lhs; unfold decodeProg
    have hm : (9 * encodeProg p + 1) % 9 = 1 := by omega
    have hd : (9 * encodeProg p + 1) / 9 = encodeProg p := by omega
    simp [encodeProg, hm, hd, ih]
  | andP p₁ p₂ ih₁ ih₂ =>
    conv => lhs; unfold decodeProg
    have hm : (9 * mixNat (encodeProg p₁) (encodeProg p₂) + 2) % 9 = 2 := by omega
    have hd : (9 * mixNat (encodeProg p₁) (encodeProg p₂) + 2) / 9 =
        mixNat (encodeProg p₁) (encodeProg p₂) := by omega
    simp [encodeProg, hm, hd, ih₁, ih₂]
  | orP p₁ p₂ ih₁ ih₂ =>
    conv => lhs; unfold decodeProg
    have hm : (9 * mixNat (encodeProg p₁) (encodeProg p₂) + 3) % 9 = 3 := by omega
    have hd : (9 * mixNat (encodeProg p₁) (encodeProg p₂) + 3) / 9 =
        mixNat (encodeProg p₁) (encodeProg p₂) := by omega
    simp [encodeProg, hm, hd, ih₁, ih₂]
  | dfaProg num t0 t1 acc =>
    conv => lhs; unfold decodeProg
    let a := mixNat num (encodeNatList t0)
    let b := mixNat (encodeNatList t1) (encodeWord acc)
    have hm : (9 * mixNat a b + 4) % 9 = 4 := by omega
    have hd : (9 * mixNat a b + 4) / 9 = mixNat a b := by omega
    simp [encodeProg, hm, hd, a, b]
  | patchFinite cut tbl p ih =>
    conv => lhs; unfold decodeProg
    have hm : (9 * mixNat (mixNat cut (encodeTable tbl)) (encodeProg p) + 5) % 9 = 5 := by omega
    have hd : (9 * mixNat (mixNat cut (encodeTable tbl)) (encodeProg p) + 5) / 9 =
        mixNat (mixNat cut (encodeTable tbl)) (encodeProg p) := by omega
    simp [encodeProg, hm, hd, ih]
  | queryInput =>
    conv => lhs; unfold decodeProg
    simp [encodeProg]
  | queryTaggedGuess e cp =>
    conv => lhs; unfold decodeProg
    have hm : (9 * mixNat e (encodeClockProg cp) + 7) % 9 = 7 := by omega
    have hd : (9 * mixNat e (encodeClockProg cp) + 7) / 9 =
        mixNat e (encodeClockProg cp) := by omega
    simp [encodeProg, hm, hd]
  | sfmDiag cp c_clk =>
    conv => lhs; unfold decodeProg
    have hm : (9 * mixNat (encodeClockProg cp) c_clk + 8) % 9 = 8 := by omega
    have hd : (9 * mixNat (encodeClockProg cp) c_clk + 8) / 9 =
        mixNat (encodeClockProg cp) c_clk := by omega
    simp [encodeProg, hm, hd]

/-- Auxiliary deterministic branch-enumeration over a list of witness words, recording both
whether any branch accepted and the complete concatenated oracle-query transcript (including
queries made before any sub-branch timeout). -/
def scanWitnesses (evalFn : Word → Option Bool × ℕ × List Word) :
    List Word → Bool × List Word
  | [] => (false, [])
  | w :: ws =>
    let rest := scanWitnesses evalFn ws
    let cur := evalFn w
    ((cur.1 == some true) || rest.1, cur.2.2 ++ rest.2)

/-- Exact acceptance characterization of `scanWitnesses`. -/
theorem scanWitnesses_fst_eq_true_iff (evalFn : Word → Option Bool × ℕ × List Word)
    (ws : List Word) :
    (scanWitnesses evalFn ws).1 = true ↔
      ∃ w ∈ ws, (evalFn w).1 = some true := by
  induction ws with
  | nil => simp [scanWitnesses]
  | cons w ws ih =>
    simp only [scanWitnesses, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨w', hw', h⟩)
      · exact ⟨w, Or.inl rfl, h⟩
      · exact ⟨w', Or.inr hw', h⟩
    · rintro ⟨w', rfl | hw', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w', hw', h⟩

/-- Exact query-membership characterization of `scanWitnesses`. -/
theorem mem_scanWitnesses_snd_iff (evalFn : Word → Option Bool × ℕ × List Word)
    (ws : List Word) (q : Word) :
    q ∈ (scanWitnesses evalFn ws).2 ↔
      ∃ w ∈ ws, q ∈ (evalFn w).2.2 := by
  induction ws with
  | nil => simp [scanWitnesses]
  | cons w ws ih =>
    simp only [scanWitnesses, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (hq | ⟨w', hw', hq⟩)
      · exact ⟨w, Or.inl rfl, hq⟩
      · exact ⟨w', Or.inr hw', hq⟩
    · rintro ⟨w', rfl | hw', hq⟩
      · exact Or.inl hq
      · exact Or.inr ⟨w', hw', hq⟩

/-- Query-count bound for `scanWitnesses` when every branch asks at most `S` queries. -/
theorem scanWitnesses_snd_length_le (evalFn : Word → Option Bool × ℕ × List Word)
    (ws : List Word) (S : ℕ)
    (hlen : ∀ w ∈ ws, (evalFn w).2.2.length ≤ S) :
    (scanWitnesses evalFn ws).2.length ≤ ws.length * S := by
  induction ws with
  | nil => simp [scanWitnesses]
  | cons w ws ih =>
    have ih' := ih (fun w' hw' => hlen w' (List.mem_cons_of_mem _ hw'))
    have hw := hlen w (List.mem_cons_self ..)
    simp only [scanWitnesses, List.length_append, List.length_cons]
    rw [Nat.add_mul, one_mul]
    omega

/-- Exact congruence of `scanWitnesses` under pointwise agreement on `ws`. -/
theorem scanWitnesses_congr {f g : Word → Option Bool × ℕ × List Word} {ws : List Word}
    (h : ∀ w ∈ ws, f w = g w) :
    scanWitnesses f ws = scanWitnesses g ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [scanWitnesses, h w (List.mem_cons_self ..),
      ih (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))]

/-- Exact operational semantics `evalNO A p x w fuel` returning
`(result : Option Bool, stepsUsed : ℕ, queriesAsked : List Word)`.
Even on timeout (`none`), all oracle queries asked up to the timeout are faithfully retained. -/
def evalNO (A : Oracle) (p : NOracleProg) (x w : Word) (fuel : ℕ) :
    Option Bool × ℕ × List Word :=
  if hfuel : fuel = 0 then (none, 0, [])
  else
    match p with
    | .constB b => (some b, 1, [])
    | .notP p₁ =>
      let r₁ := evalNO A p₁ x w (fuel - 1)
      (r₁.1.map (!·), r₁.2.1 + 1, r₁.2.2)
    | .andP p₁ p₂ =>
      let r₁ := evalNO A p₁ x w (fuel - 1)
      match r₁.1 with
      | none => (none, r₁.2.1 + 1, r₁.2.2)
      | some b₁ =>
        if hs₁ : r₁.2.1 + 1 < fuel then
          let r₂ := evalNO A p₂ x w (fuel - 1 - r₁.2.1)
          (r₂.1.map (b₁ && ·), 1 + r₁.2.1 + r₂.2.1, r₁.2.2 ++ r₂.2.2)
        else (none, r₁.2.1 + 1, r₁.2.2)
    | .orP p₁ p₂ =>
      let r₁ := evalNO A p₁ x w (fuel - 1)
      match r₁.1 with
      | none => (none, r₁.2.1 + 1, r₁.2.2)
      | some b₁ =>
        if hs₁ : r₁.2.1 + 1 < fuel then
          let r₂ := evalNO A p₂ x w (fuel - 1 - r₁.2.1)
          (r₂.1.map (b₁ || ·), 1 + r₁.2.1 + r₂.2.1, r₁.2.2 ++ r₂.2.2)
        else (none, r₁.2.1 + 1, r₁.2.2)
    | .dfaProg numStates trans0 trans1 acc =>
      let cost := x.length + 1
      if cost ≤ fuel then (some (runDFATable numStates trans0 trans1 acc x), cost, [])
      else (none, 0, [])
    | .patchFinite cutoff table fallback =>
      let oh := x.length + 1
      if hoh : oh < fuel then
        if x.length < cutoff then
          (some ((lookupTable table x).getD false), oh, [])
        else
          let r := evalNO A fallback x w (fuel - oh)
          (r.1, oh + r.2.1, r.2.2)
      else (none, 0, [])
    | .queryInput =>
      let cost := x.length + 1
      if cost ≤ fuel then (some (A x), cost, [x])
      else (none, 0, [])
    | .queryTaggedGuess e cp =>
      let L := clockVal cp x.length
      let tag := encodeInst e x
      let cost := clockCost cp x.length + L + 1
      if cost ≤ fuel then
        if tag.length ≤ L && w.length == L - tag.length then
          let q := tag ++ w
          (some (A q), cost, [q])
        else
          (some false, cost, [])
      else (none, 0, [])
    | .sfmDiag cp _c_clk =>
      let n := x.length
      if !isUnaryWord x || n == 0 then
        if n + 1 ≤ fuel then (some false, n + 1, []) else (none, 0, [])
      else
        let res := locateBand cp n
        let e := unmixFst res.bandIdx
        if res.isEnd then
          let S := clockVal cp res.a
          let B := 2 ^ (S + 1) * ((e + 1) * (S + 1) + res.a + 2)
          let cost := n + 1 + res.stepsUsed + B + 1
          if hcost : cost ≤ fuel then
            have hlt : S < fuel := by
              have hp : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
              have hm : 2 ^ (S + 1) ≤ B := Nat.le_mul_of_pos_right _ (by omega)
              omega
            let scan := scanWitnesses
              (fun w' => evalNO A (decodeProg e) (unary res.a) w' S)
              (wordsUpTo S)
            (some (!scan.1), cost, scan.2)
          else (none, 0, [])
        else
          let S := clockVal cp n / (e + 1)
          let cost := n + 1 + res.stepsUsed + clockCost cp n + (e + 1) * S + n + 3
          if hcost : cost ≤ fuel then
            have hlt : S < fuel := by
              have hm : S ≤ (e + 1) * S := Nat.le_mul_of_pos_left S (by omega)
              omega
            if w.length ≤ S then
              let sub := evalNO A (decodeProg e) (unary (n + 1)) w S
              (some (sub.1 == some true), cost, sub.2.2)
            else
              (some false, cost, [])
          else (none, 0, [])
termination_by fuel

/-- Structural Invariant 1: Every evaluation reports `stepsUsed ≤ fuel`. -/
theorem evalNO_steps_le (A : Oracle) (p : NOracleProg) (x w : Word) (fuel : ℕ) :
    (evalNO A p x w fuel).2.1 ≤ fuel := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalNO; simp
  · unfold evalNO
    simp only [hfuel, ↓reduceDIte]
    cases p with
    | constB b0 => dsimp only; omega
    | notP p₁ =>
      dsimp only
      have ih := evalNO_steps_le A p₁ x w (fuel - 1)
      omega
    | andP p₁ p₂ =>
      dsimp only
      have ih1 := evalNO_steps_le A p₁ x w (fuel - 1)
      cases (evalNO A p₁ x w (fuel - 1)).1 with
      | none => dsimp only; omega
      | some b₁ =>
        dsimp only
        split
        · rename_i hs₁
          dsimp only
          have ih2 := evalNO_steps_le A p₂ x w (fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)
          omega
        · dsimp only; omega
    | orP p₁ p₂ =>
      dsimp only
      have ih1 := evalNO_steps_le A p₁ x w (fuel - 1)
      cases (evalNO A p₁ x w (fuel - 1)).1 with
      | none => dsimp only; omega
      | some b₁ =>
        dsimp only
        split
        · rename_i hs₁
          dsimp only
          have ih2 := evalNO_steps_le A p₂ x w (fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)
          omega
        · dsimp only; omega
    | dfaProg num t0 t1 acc =>
      dsimp only; split <;> dsimp only <;> omega
    | patchFinite cut tbl fb =>
      dsimp only
      split
      · rename_i hoh
        split
        · dsimp only; omega
        · dsimp only
          have ih := evalNO_steps_le A fb x w (fuel - (x.length + 1))
          omega
      · dsimp only; omega
    | queryInput =>
      dsimp only; split <;> dsimp only <;> omega
    | queryTaggedGuess e cp =>
      dsimp only
      split
      · split <;> dsimp only <;> omega
      · dsimp only; omega
    | sfmDiag cp c_clk =>
      dsimp only
      split
      · split <;> dsimp only <;> omega
      · split
        · split <;> dsimp only <;> omega
        · split
          · split <;> dsimp only <;> omega
          · dsimp only; omega
termination_by fuel

/-- Structural Invariant 2: Every evaluation asks at most `stepsUsed` oracle queries along
its computation path (`qs.length ≤ stepsUsed`). -/
theorem evalNO_query_count_le (A : Oracle) (p : NOracleProg) (x w : Word) (fuel : ℕ) :
    (evalNO A p x w fuel).2.2.length ≤ (evalNO A p x w fuel).2.1 := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalNO; simp
  · unfold evalNO
    simp only [hfuel, ↓reduceDIte]
    cases p with
    | constB b0 => simp
    | notP p₁ =>
      dsimp only
      have ih := evalNO_query_count_le A p₁ x w (fuel - 1)
      omega
    | andP p₁ p₂ =>
      dsimp only
      have ih1 := evalNO_query_count_le A p₁ x w (fuel - 1)
      cases (evalNO A p₁ x w (fuel - 1)).1 with
      | none => dsimp only; omega
      | some b₁ =>
        dsimp only
        split
        · rename_i hs₁
          dsimp only
          have ih2 := evalNO_query_count_le A p₂ x w (fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)
          simp only [List.length_append]; omega
        · dsimp only; omega
    | orP p₁ p₂ =>
      dsimp only
      have ih1 := evalNO_query_count_le A p₁ x w (fuel - 1)
      cases (evalNO A p₁ x w (fuel - 1)).1 with
      | none => dsimp only; omega
      | some b₁ =>
        dsimp only
        split
        · rename_i hs₁
          dsimp only
          have ih2 := evalNO_query_count_le A p₂ x w (fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)
          simp only [List.length_append]; omega
        · dsimp only; omega
    | dfaProg num t0 t1 acc =>
      dsimp only; split <;> simp
    | patchFinite cut tbl fb =>
      dsimp only
      split
      · rename_i hoh
        split
        · simp
        · dsimp only
          have ih := evalNO_query_count_le A fb x w (fuel - (x.length + 1))
          omega
      · simp
    | queryInput =>
      dsimp only; split <;> simp
    | queryTaggedGuess e cp =>
      dsimp only
      split
      · split <;> simp
      · simp
    | sfmDiag cp c_clk =>
      dsimp only
      split
      · split <;> simp
      · split
        · split
          · rename_i hcost
            dsimp only
            set res := locateBand cp x.length
            set e := unmixFst res.bandIdx
            set S := clockVal cp res.a
            have hSlt : S < fuel := by
              have hp : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
              have hm : 2 ^ (S + 1) ≤ 2 ^ (S + 1) * ((e + 1) * (S + 1) + res.a + 2) :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            have hsub : ∀ w' ∈ wordsUpTo S,
                (evalNO A (decodeProg e) (unary res.a) w' S).2.2.length ≤ S := by
              intro w' _
              have hc := evalNO_query_count_le A (decodeProg e) (unary res.a) w' S
              have hs := evalNO_steps_le A (decodeProg e) (unary res.a) w' S
              omega
            have hscan := scanWitnesses_snd_length_le _ (wordsUpTo S) S hsub
            have hwlen := wordsUpTo_length_le S
            have h1 : (wordsUpTo S).length * S ≤ 2 ^ (S + 1) * S :=
              Nat.mul_le_mul_right S hwlen
            have h2 : S ≤ (e + 1) * (S + 1) + res.a + 2 := by
              have : S + 1 ≤ (e + 1) * (S + 1) := Nat.le_mul_of_pos_left _ (by omega)
              omega
            have h3 : 2 ^ (S + 1) * S ≤ 2 ^ (S + 1) * ((e + 1) * (S + 1) + res.a + 2) :=
              Nat.mul_le_mul_left _ h2
            omega
          · simp
        · split
          · rename_i hcost
            split
            · dsimp only
              let res := locateBand cp x.length
              let e := unmixFst res.bandIdx
              let S := clockVal cp x.length / (e + 1)
              have hSlt : S < fuel := by
                have hm : S ≤ (e + 1) * S := Nat.le_mul_of_pos_left S (by omega)
                dsimp only [res, e, S] at hm ⊢
                omega
              have hc := evalNO_query_count_le A (decodeProg e) (unary (x.length + 1)) w S
              have hs := evalNO_steps_le A (decodeProg e) (unary (x.length + 1)) w S
              have hm : S ≤ (e + 1) * S := Nat.le_mul_of_pos_left S (by omega)
              dsimp only [res, e, S] at hc hs hm
              omega
            · simp
          · simp
termination_by fuel

/-- Structural Invariant 3: No query longer than `stepsUsed` can ever be asked
(`∀ q ∈ qs, q.length ≤ stepsUsed`). -/
theorem evalNO_query_length_le (A : Oracle) (p : NOracleProg) (x w : Word) (fuel : ℕ) :
    ∀ q ∈ (evalNO A p x w fuel).2.2, q.length ≤ (evalNO A p x w fuel).2.1 := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalNO; simp
  · unfold evalNO
    simp only [hfuel, ↓reduceDIte]
    cases p with
    | constB b0 => intro q hq; cases hq
    | notP p₁ =>
      dsimp only
      intro q hq
      have ih := evalNO_query_length_le A p₁ x w (fuel - 1) q hq
      omega
    | andP p₁ p₂ =>
      dsimp only
      cases (evalNO A p₁ x w (fuel - 1)).1 with
      | none =>
        dsimp only; intro q hq
        have ih := evalNO_query_length_le A p₁ x w (fuel - 1) q hq
        omega
      | some b₁ =>
        dsimp only
        split
        · rename_i hs₁
          dsimp only; intro q hq
          rcases List.mem_append.mp hq with hq₁ | hq₂
          · have ih := evalNO_query_length_le A p₁ x w (fuel - 1) q hq₁; omega
          · have ih := evalNO_query_length_le A p₂ x w (fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1) q hq₂
            omega
        · dsimp only; intro q hq
          have ih := evalNO_query_length_le A p₁ x w (fuel - 1) q hq
          omega
    | orP p₁ p₂ =>
      dsimp only
      cases (evalNO A p₁ x w (fuel - 1)).1 with
      | none =>
        dsimp only; intro q hq
        have ih := evalNO_query_length_le A p₁ x w (fuel - 1) q hq
        omega
      | some b₁ =>
        dsimp only
        split
        · rename_i hs₁
          dsimp only; intro q hq
          rcases List.mem_append.mp hq with hq₁ | hq₂
          · have ih := evalNO_query_length_le A p₁ x w (fuel - 1) q hq₁; omega
          · have ih := evalNO_query_length_le A p₂ x w (fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1) q hq₂
            omega
        · dsimp only; intro q hq
          have ih := evalNO_query_length_le A p₁ x w (fuel - 1) q hq
          omega
    | dfaProg num t0 t1 acc =>
      dsimp only; split <;> (intro q hq; cases hq)
    | patchFinite cut tbl fb =>
      dsimp only
      split
      · rename_i hoh
        split
        · intro q hq; cases hq
        · dsimp only; intro q hq
          have ih := evalNO_query_length_le A fb x w (fuel - (x.length + 1)) q hq
          omega
      · intro q hq; cases hq
    | queryInput =>
      dsimp only
      split
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst hq; dsimp only; omega
      · intro q hq; cases hq
    | queryTaggedGuess e cp =>
      dsimp only
      split
      · split
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          dsimp only
          simp only [List.length_append]
          omega
        · intro q hq; cases hq
      · intro q hq; cases hq
    | sfmDiag cp c_clk =>
      dsimp only
      split
      · split <;> (intro q hq; cases hq)
      · split
        · split
          · rename_i hcost
            dsimp only
            set res := locateBand cp x.length
            set e := unmixFst res.bandIdx
            set S := clockVal cp res.a
            have hSlt : S < fuel := by
              have hp : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
              have hm : 2 ^ (S + 1) ≤ 2 ^ (S + 1) * ((e + 1) * (S + 1) + res.a + 2) :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            intro q hq
            obtain ⟨w', _, hq'⟩ := (mem_scanWitnesses_snd_iff _ _ q).mp hq
            have hql := evalNO_query_length_le A (decodeProg e) (unary res.a) w' S q hq'
            have hsl := evalNO_steps_le A (decodeProg e) (unary res.a) w' S
            have hp : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
            have hm : 2 ^ (S + 1) ≤ 2 ^ (S + 1) * ((e + 1) * (S + 1) + res.a + 2) :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega
          · intro q hq; cases hq
        · split
          · rename_i hcost
            split
            · dsimp only
              let res := locateBand cp x.length
              let e := unmixFst res.bandIdx
              let S := clockVal cp x.length / (e + 1)
              have hSlt : S < fuel := by
                have hm : S ≤ (e + 1) * S := Nat.le_mul_of_pos_left S (by omega)
                dsimp only [res, e, S] at hm ⊢
                omega
              intro q hq
              have hql := evalNO_query_length_le A (decodeProg e) (unary (x.length + 1)) w S q hq
              have hsl := evalNO_steps_le A (decodeProg e) (unary (x.length + 1)) w S
              have hm : S ≤ (e + 1) * S := Nat.le_mul_of_pos_left S (by omega)
              dsimp only [res, e, S] at hql hsl hm
              omega
            · intro q hq; cases hq
          · intro q hq; cases hq
termination_by fuel

/-- Structural Invariant 4 (Exact Transcript Congruence): If oracle `B` agrees with oracle `A`
on every query in `(evalNO A p x w fuel).2.2`, then `evalNO B p x w fuel = evalNO A p x w fuel`. -/
theorem evalNO_oracle_congr_transcript {A B : Oracle} {p : NOracleProg} {x w : Word} {fuel : ℕ}
    (hAB : ∀ q ∈ (evalNO A p x w fuel).2.2, A q = B q) :
    evalNO B p x w fuel = evalNO A p x w fuel := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalNO; simp
  · unfold evalNO at hAB ⊢
    simp only [hfuel, ↓reduceDIte] at hAB ⊢
    cases p with
    | constB b0 => rfl
    | notP p₁ =>
      dsimp only at hAB ⊢
      have ih := evalNO_oracle_congr_transcript (A := A) (B := B) (p := p₁) (x := x) (w := w)
        (fuel := fuel - 1) hAB
      rw [ih]
    | andP p₁ p₂ =>
      dsimp only at hAB ⊢
      cases h1 : (evalNO A p₁ x w (fuel - 1)).1 with
      | none =>
        simp only [h1] at hAB ⊢
        have ih1 := evalNO_oracle_congr_transcript (A := A) (B := B) (p := p₁) (x := x) (w := w)
          (fuel := fuel - 1) hAB
        rw [ih1, h1]
      | some b₁ =>
        simp only [h1] at hAB ⊢
        split at hAB
        · rename_i hs₁
          have ih1 := evalNO_oracle_congr_transcript (A := A) (B := B) (p := p₁) (x := x) (w := w)
            (fuel := fuel - 1) (fun q hq => hAB q (List.mem_append_left _ hq))
          have ih2 := evalNO_oracle_congr_transcript (A := A) (B := B) (p := p₂) (x := x) (w := w)
            (fuel := fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)
            (fun q hq => hAB q (List.mem_append_right _ hq))
          rw [ih1, h1]
          simp only [hs₁, ↓reduceDIte, ih2]
        · rename_i hns₁
          have ih1 := evalNO_oracle_congr_transcript (A := A) (B := B) (p := p₁) (x := x) (w := w)
            (fuel := fuel - 1) hAB
          rw [ih1, h1]
          simp only [hns₁, ↓reduceDIte]
    | orP p₁ p₂ =>
      dsimp only at hAB ⊢
      cases h1 : (evalNO A p₁ x w (fuel - 1)).1 with
      | none =>
        simp only [h1] at hAB ⊢
        have ih1 := evalNO_oracle_congr_transcript (A := A) (B := B) (p := p₁) (x := x) (w := w)
          (fuel := fuel - 1) hAB
        rw [ih1, h1]
      | some b₁ =>
        simp only [h1] at hAB ⊢
        split at hAB
        · rename_i hs₁
          have ih1 := evalNO_oracle_congr_transcript (A := A) (B := B) (p := p₁) (x := x) (w := w)
            (fuel := fuel - 1) (fun q hq => hAB q (List.mem_append_left _ hq))
          have ih2 := evalNO_oracle_congr_transcript (A := A) (B := B) (p := p₂) (x := x) (w := w)
            (fuel := fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)
            (fun q hq => hAB q (List.mem_append_right _ hq))
          rw [ih1, h1]
          simp only [hs₁, ↓reduceDIte, ih2]
        · rename_i hns₁
          have ih1 := evalNO_oracle_congr_transcript (A := A) (B := B) (p := p₁) (x := x) (w := w)
            (fuel := fuel - 1) hAB
          rw [ih1, h1]
          simp only [hns₁, ↓reduceDIte]
    | dfaProg num t0 t1 acc => rfl
    | patchFinite cut tbl fb =>
      dsimp only at hAB ⊢
      split
      · rename_i hoh
        simp only [hoh, ↓reduceDIte] at hAB
        split
        · rfl
        · rename_i hnlt
          simp only [hnlt, ↓reduceIte] at hAB
          have ih := evalNO_oracle_congr_transcript (A := A) (B := B) (p := fb) (x := x) (w := w)
            (fuel := fuel - (x.length + 1)) hAB
          rw [ih]
      · rfl
    | queryInput =>
      dsimp only at hAB ⊢
      split
      · rename_i hle
        simp only [hle, ↓reduceIte] at hAB
        have hx := hAB x (List.mem_singleton_self x)
        rw [hx]
      · rfl
    | queryTaggedGuess e cp =>
      dsimp only at hAB ⊢
      split
      · rename_i hle
        simp only [hle, ↓reduceIte] at hAB
        split
        · rename_i hcond
          simp only [hcond, ↓reduceIte] at hAB
          have hq := hAB (encodeInst e x ++ w) (List.mem_singleton_self _)
          rw [hq]
        · rfl
      · rfl
    | sfmDiag cp c_clk =>
      dsimp only at hAB ⊢
      split
      · rfl
      · rename_i hu
        simp only [hu, ↓reduceIte] at hAB
        split
        · rename_i hend
          simp only [hend, ↓reduceIte] at hAB
          split
          · rename_i hcost
            simp only [hcost, ↓reduceDIte] at hAB
            set res := locateBand cp x.length
            set e := unmixFst res.bandIdx
            set S := clockVal cp res.a
            have hSlt : S < fuel := by
              have hp : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
              have hm : 2 ^ (S + 1) ≤ 2 ^ (S + 1) * ((e + 1) * (S + 1) + res.a + 2) :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            have hscan : scanWitnesses (fun w' => evalNO B (decodeProg e) (unary res.a) w' S) (wordsUpTo S) =
                scanWitnesses (fun w' => evalNO A (decodeProg e) (unary res.a) w' S) (wordsUpTo S) := by
              apply scanWitnesses_congr
              intro w' hw'
              apply evalNO_oracle_congr_transcript
              intro q hq
              exact hAB q ((mem_scanWitnesses_snd_iff _ _ q).mpr ⟨w', hw', hq⟩)
            rw [hscan]
          · rfl
        · rename_i hnend
          simp only [hnend, ↓reduceIte] at hAB
          split
          · rename_i hcost
            simp only [hcost, ↓reduceDIte] at hAB
            split
            · rename_i hwle
              simp only [hwle, ↓reduceIte] at hAB
              set res := locateBand cp x.length
              set e := unmixFst res.bandIdx
              set S := clockVal cp x.length / (e + 1)
              have hSlt : S < fuel := by
                have hm : S ≤ (e + 1) * S := Nat.le_mul_of_pos_left S (by omega)
                omega
              have ih := evalNO_oracle_congr_transcript (A := A) (B := B)
                (p := decodeProg e) (x := unary (x.length + 1)) (w := w) (fuel := S) hAB
              rw [ih]
            · rfl
          · rfl
termination_by fuel

/-- Corollary (Length-Cutoff Oracle Agreement): If `A` and `B` agree on all queries of length
at most `fuel`, then `evalNO B p x w fuel = evalNO A p x w fuel`. -/
theorem evalNO_oracle_congr_len {A B : Oracle} {p : NOracleProg} {x w : Word} {fuel : ℕ}
    (hAB : ∀ q : Word, q.length ≤ fuel → A q = B q) :
    evalNO B p x w fuel = evalNO A p x w fuel := by
  apply evalNO_oracle_congr_transcript
  intro q hq
  have h1 := evalNO_query_length_le A p x w fuel q hq
  have h2 := evalNO_steps_le A p x w fuel
  exact hAB q (le_trans h1 h2)

/-- Structural Invariant 5 (Fuel Monotonicity): Once `evalNO` halts with `some b`, increasing
the fuel leaves the entire triple `(some b, stepsUsed, queriesAsked)` invariant. -/
theorem evalNO_mono {A : Oracle} {p : NOracleProg} {x w : Word} {fuel fuel' : ℕ} {b : Bool}
    (h : (evalNO A p x w fuel).1 = some b) (hle : fuel ≤ fuel') :
    evalNO A p x w fuel' = evalNO A p x w fuel := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalNO at h; simp at h
  · have hfuel' : fuel' ≠ 0 := by omega
    unfold evalNO at h ⊢
    simp only [hfuel, hfuel', ↓reduceDIte] at h ⊢
    cases p with
    | constB b0 => rfl
    | notP p₁ =>
      dsimp only at h ⊢
      cases h1 : (evalNO A p₁ x w (fuel - 1)).1 with
      | none => simp [h1] at h
      | some b₁ =>
        have ih := evalNO_mono (A := A) (p := p₁) (x := x) (w := w)
          (fuel := fuel - 1) (fuel' := fuel' - 1) h1 (by omega)
        rw [ih, h1]
    | andP p₁ p₂ =>
      dsimp only at h ⊢
      cases h1 : (evalNO A p₁ x w (fuel - 1)).1 with
      | none => simp [h1] at h
      | some b₁ =>
        simp only [h1] at h ⊢
        split at h
        · rename_i hs₁
          have hs₁' : (evalNO A p₁ x w (fuel - 1)).2.1 + 1 < fuel' := by omega
          have ih1 := evalNO_mono (A := A) (p := p₁) (x := x) (w := w)
            (fuel := fuel - 1) (fuel' := fuel' - 1) h1 (by omega)
          cases h2 : (evalNO A p₂ x w (fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)).1 with
          | none => simp [h2] at h
          | some b₂ =>
            have ih2 := evalNO_mono (A := A) (p := p₂) (x := x) (w := w)
              (fuel := fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)
              (fuel' := fuel' - 1 - (evalNO A p₁ x w (fuel - 1)).2.1) h2 (by omega)
            rw [ih1, h1]
            simp only [hs₁, hs₁', ↓reduceDIte, ih2, h2]
        · simp at h
    | orP p₁ p₂ =>
      dsimp only at h ⊢
      cases h1 : (evalNO A p₁ x w (fuel - 1)).1 with
      | none => simp [h1] at h
      | some b₁ =>
        simp only [h1] at h ⊢
        split at h
        · rename_i hs₁
          have hs₁' : (evalNO A p₁ x w (fuel - 1)).2.1 + 1 < fuel' := by omega
          have ih1 := evalNO_mono (A := A) (p := p₁) (x := x) (w := w)
            (fuel := fuel - 1) (fuel' := fuel' - 1) h1 (by omega)
          cases h2 : (evalNO A p₂ x w (fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)).1 with
          | none => simp [h2] at h
          | some b₂ =>
            have ih2 := evalNO_mono (A := A) (p := p₂) (x := x) (w := w)
              (fuel := fuel - 1 - (evalNO A p₁ x w (fuel - 1)).2.1)
              (fuel' := fuel' - 1 - (evalNO A p₁ x w (fuel - 1)).2.1) h2 (by omega)
            rw [ih1, h1]
            simp only [hs₁, hs₁', ↓reduceDIte, ih2, h2]
        · simp at h
    | dfaProg num t0 t1 acc =>
      dsimp only at h ⊢
      split at h
      · rename_i hc
        have hc' : x.length + 1 ≤ fuel' := by omega
        simp [hc, hc']
      · simp at h
    | patchFinite cut tbl fb =>
      dsimp only at h ⊢
      split at h
      · rename_i hoh
        have hoh' : x.length + 1 < fuel' := by omega
        simp only [hoh, hoh', ↓reduceDIte]
        split at h
        · rename_i hlt; simp [hlt]
        · rename_i hnlt
          simp only [hnlt, ↓reduceIte]
          have ih := evalNO_mono (A := A) (p := fb) (x := x) (w := w)
            (fuel := fuel - (x.length + 1)) (fuel' := fuel' - (x.length + 1)) h (by omega)
          rw [ih]
      · simp at h
    | queryInput =>
      dsimp only at h ⊢
      split at h
      · rename_i hc
        have hc' : x.length + 1 ≤ fuel' := by omega
        simp [hc, hc']
      · simp at h
    | queryTaggedGuess e cp =>
      dsimp only at h ⊢
      split at h
      · rename_i hc
        have hc' : clockCost cp x.length + clockVal cp x.length + 1 ≤ fuel' := by omega
        simp [hc, hc']
      · simp at h
    | sfmDiag cp c_clk =>
      dsimp only at h ⊢
      split at h
      · rename_i hnu
        simp only [hnu, ↓reduceIte]
        split at h
        · rename_i hc
          have hc' : x.length + 1 ≤ fuel' := by omega
          simp [hc, hc']
        · simp at h
      · rename_i hu
        simp only [hu, ↓reduceIte]
        split at h
        · rename_i hend
          simp only [hend, ↓reduceIte]
          split at h
          · rename_i hc
            have hc' : _ ≤ fuel' := le_trans hc hle
            simp [hc, hc']
          · simp at h
        · rename_i hnend
          simp only [hnend, ↓reduceIte]
          split at h
          · rename_i hc
            have hc' : _ ≤ fuel' := le_trans hc hle
            simp [hc, hc']
          · simp at h
termination_by fuel

/-- `p` accepts `x` with bounded witness `w` (`w.length ≤ B`) within `B` steps relative to `A`. -/
def AcceptsWithIn (A : Oracle) (p : NOracleProg) (x w : Word) (B : ℕ) : Prop :=
  w.length ≤ B ∧ (evalNO A p x w B).1 = some true

/-- `p` nondeterministically accepts `x` within `B` steps relative to `A`. -/
def AcceptsIn (A : Oracle) (p : NOracleProg) (x : Word) (B : ℕ) : Prop :=
  ∃ w : Word, AcceptsWithIn A p x w B

/-- `p` nondeterministically accepts `x` within some finite step budget relative to `A`. -/
def Accepts (A : Oracle) (p : NOracleProg) (x : Word) : Prop :=
  ∃ B : ℕ, AcceptsIn A p x B

/-- Monotonicity of `AcceptsIn` in the step budget. -/
theorem acceptsIn_mono {A : Oracle} {p : NOracleProg} {x : Word} {B₁ B₂ : ℕ}
    (h : AcceptsIn A p x B₁) (hle : B₁ ≤ B₂) : AcceptsIn A p x B₂ := by
  rcases h with ⟨w, hwlen, hev⟩
  refine ⟨w, le_trans hwlen hle, ?_⟩
  rw [evalNO_mono hev hle]
  exact hev

/-- Exact length-cutoff invariance of `AcceptsIn`. -/
theorem acceptsIn_oracle_congr_len {A B : Oracle} {p : NOracleProg} {x : Word} {budget : ℕ}
    (hAB : ∀ q : Word, q.length ≤ budget → A q = B q) :
    AcceptsIn A p x budget ↔ AcceptsIn B p x budget := by
  constructor
  · rintro ⟨w, hwlen, hev⟩
    exact ⟨w, hwlen, by rw [evalNO_oracle_congr_len hAB]; exact hev⟩
  · rintro ⟨w, hwlen, hev⟩
    exact ⟨w, hwlen, by rw [← evalNO_oracle_congr_len hAB]; exact hev⟩

/-- Exact nondeterministic decision predicate: `p` never accepts outside `L` (at any fuel),
and accepts every `x` with `L x = true` within `t x.length` steps. -/
def DecidesNIn (A : Oracle) (p : NOracleProg) (L : Language) (t : ℕ → ℕ) : Prop :=
  (∀ x, Accepts A p x → L x = true) ∧
  (∀ x, L x = true → AcceptsIn A p x (t x.length))

/-- Equivalent biconditional characterization of `DecidesNIn` at budget `t x.length`. -/
theorem decidesNIn_iff {A : Oracle} {p : NOracleProg} {L : Language} {t : ℕ → ℕ}
    (h : DecidesNIn A p L t) (x : Word) :
    L x = true ↔ AcceptsIn A p x (t x.length) :=
  ⟨h.2 x, fun hacc => h.1 x ⟨t x.length, hacc⟩⟩

/-- Exact-budget relativized nondeterministic time class `NTIME_exact^A(t)`. -/
def InNTIMERelExact (A : Oracle) (t : ℕ → ℕ) (L : Language) : Prop :=
  ∃ p : NOracleProg, DecidesNIn A p L t

/-- Standard relativized nondeterministic time class `NTIME^A(t)` (with linear constant factor). -/
def InNTIMERel (A : Oracle) (t : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (p : NOracleProg) (c : ℕ), 1 ≤ c ∧ DecidesNIn A p L (fun n => c * t n + c)

/-- Structural determinism predicate: `p` never reads the nondeterministic witness tape `w`. -/
def IsDetProg : NOracleProg → Prop
  | .constB _ => True
  | .notP p => IsDetProg p
  | .andP p₁ p₂ => IsDetProg p₁ ∧ IsDetProg p₂
  | .orP p₁ p₂ => IsDetProg p₁ ∧ IsDetProg p₂
  | .dfaProg _ _ _ _ => True
  | .patchFinite _ _ p => IsDetProg p
  | .queryInput => True
  | .queryTaggedGuess _ _ => False
  | .sfmDiag _ _ => False

/-- Deterministic programs produce witness-independent evaluations. -/
theorem isDetProg_evalNO_indep {A : Oracle} {p : NOracleProg} (hdet : IsDetProg p)
    (x w₁ w₂ : Word) (fuel : ℕ) :
    evalNO A p x w₁ fuel = evalNO A p x w₂ fuel := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalNO; simp
  · unfold evalNO
    simp only [hfuel, ↓reduceDIte]
    cases p with
    | constB _ => rfl
    | notP p₁ =>
      dsimp only
      rw [isDetProg_evalNO_indep (p := p₁) hdet x w₁ w₂ (fuel - 1)]
    | andP p₁ p₂ =>
      dsimp only
      rw [isDetProg_evalNO_indep (p := p₁) hdet.1 x w₁ w₂ (fuel - 1)]
      cases (evalNO A p₁ x w₂ (fuel - 1)).1 with
      | none => rfl
      | some b₁ =>
        dsimp only
        split
        · rw [isDetProg_evalNO_indep (p := p₂) hdet.2 x w₁ w₂ _]
        · rfl
    | orP p₁ p₂ =>
      dsimp only
      rw [isDetProg_evalNO_indep (p := p₁) hdet.1 x w₁ w₂ (fuel - 1)]
      cases (evalNO A p₁ x w₂ (fuel - 1)).1 with
      | none => rfl
      | some b₁ =>
        dsimp only
        split
        · rw [isDetProg_evalNO_indep (p := p₂) hdet.2 x w₁ w₂ _]
        · rfl
    | dfaProg _ _ _ _ => rfl
    | patchFinite _ _ fb =>
      dsimp only
      split
      · split
        · rfl
        · rw [isDetProg_evalNO_indep (p := fb) hdet x w₁ w₂ _]
      · rfl
    | queryInput => rfl
    | queryTaggedGuess _ _ => exact False.elim hdet
    | sfmDiag _ _ => exact False.elim hdet
termination_by fuel

/-- Deterministic decision predicate within step budget `t x.length`. -/
def DecidesDIn (A : Oracle) (p : NOracleProg) (L : Language) (t : ℕ → ℕ) : Prop :=
  IsDetProg p ∧ ∀ x, (evalNO A p x [] (t x.length)).1 = some (L x)

/-- Relativized deterministic time class `DTIME^A(t)`. -/
def InDTIMERel (A : Oracle) (t : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (p : NOracleProg) (c : ℕ), 1 ≤ c ∧ DecidesDIn A p L (fun n => c * t n + c)

/-- Relativized polynomial nondeterministic time class `NP^A`. -/
def InNPRel (A : Oracle) (L : Language) : Prop :=
  ∃ k : ℕ, InNTIMERel A (fun n => (n + 2) ^ k) L

/-- Relativized polynomial deterministic time class `P^A`. -/
def InPRel (A : Oracle) (L : Language) : Prop :=
  ∃ k : ℕ, InDTIMERel A (fun n => (n + 2) ^ k) L

/-- Every deterministic decider is a valid nondeterministic decider with the same budget. -/
theorem decidesDIn_implies_decidesNIn {A : Oracle} {p : NOracleProg} {L : Language} {t : ℕ → ℕ}
    (h : DecidesDIn A p L t) : DecidesNIn A p L t := by
  rcases h with ⟨hdet, hev⟩
  refine ⟨?_, ?_⟩
  · intro x ⟨B, w, _, hacc⟩
    have hw0 : (evalNO A p x [] B).1 = some true := by
      rw [isDetProg_evalNO_indep hdet x [] w B]; exact hacc
    have hdetx := hev x
    rcases le_total (t x.length) B with hle | hle
    · have hmono := evalNO_mono hdetx hle
      rw [hmono] at hw0
      rw [hw0] at hdetx
      exact (Option.some.inj hdetx).symm
    · have hmono := evalNO_mono hw0 hle
      rw [hmono] at hdetx
      rw [hdetx] at hw0
      exact Option.some.inj hw0
  · intro x hLx
    refine ⟨[], Nat.zero_le _, ?_⟩
    rw [hev x, hLx]

/-- Inclusion `DTIME^A(t) ⊆ NTIME^A(t)` for every oracle `A` and time bound `t`. -/
theorem inDTIMERel_subset_inNTIMERel {A : Oracle} {t : ℕ → ℕ} {L : Language}
    (h : InDTIMERel A t L) : InNTIMERel A t L := by
  rcases h with ⟨p, c, hc, hd⟩
  exact ⟨p, c, hc, decidesDIn_implies_decidesNIn hd⟩

/-- Inclusion `P^A ⊆ NP^A` for every oracle `A`. -/
theorem inPRel_subset_inNPRel {A : Oracle} {L : Language}
    (h : InPRel A L) : InNPRel A L := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, inDTIMERel_subset_inNTIMERel hk⟩

/-- Inclusion `InNTIMERelExact A t ⊆ InNTIMERel A t`. -/
theorem inNTIMERelExact_subset_inNTIMERel {A : Oracle} {t : ℕ → ℕ} {L : Language}
    (h : InNTIMERelExact A t L) : InNTIMERel A t L := by
  rcases h with ⟨p, hsound, hcomp⟩
  refine ⟨p, 1, le_refl 1, hsound, fun x hLx => ?_⟩
  exact acceptsIn_mono (hcomp x hLx) (by dsimp only; omega)

/-- Monotonicity of `InNTIMERel` under big-O dominance `∀ n, t₁ n ≤ M * t₂ n + M`. -/
theorem inNTIMERel_mono {A : Oracle} {t₁ t₂ : ℕ → ℕ} {M : ℕ}
    (hdom : ∀ n, t₁ n ≤ M * t₂ n + M) {L : Language}
    (h : InNTIMERel A t₁ L) : InNTIMERel A t₂ L := by
  rcases h with ⟨p, c, hc, hsound, hcomp⟩
  refine ⟨p, c * M + c + 1, by omega, hsound, fun x hLx => ?_⟩
  refine acceptsIn_mono (hcomp x hLx) ?_
  have hd := hdom x.length
  nlinarith

/-- Constant-factor invariance of `InNTIMERel`: for any `c ≥ 1`,
`InNTIMERel A (fun n => c * t n) L ↔ InNTIMERel A t L`. -/
theorem inNTIMERel_const_mul_iff (A : Oracle) (t : ℕ → ℕ) {c : ℕ} (hc : 1 ≤ c) (L : Language) :
    InNTIMERel A (fun n => c * t n) L ↔ InNTIMERel A t L := by
  constructor
  · exact inNTIMERel_mono (M := c) (fun n => by omega)
  · exact inNTIMERel_mono (M := 1) (fun n => by
      have : t n ≤ c * t n := Nat.le_mul_of_pos_left _ hc
      omega)

/-! ## Section 5: Rackoff–Seiferas Monotone-Stabilization Collapsing Oracle Engine -/

/-- Structural schedule governing the Rackoff–Seiferas level-by-level oracle construction:
at level `n ≥ n₀`, witness blocks live at exact query length `L n`, active codes are
`e < maxCode n`, and every machine at level `n` runs for at most `budget n e < L (n + 1)`
steps so later levels never disturb earlier computations. -/
structure RS81Schedule (L : ℕ → ℕ) (budget : ℕ → ℕ → ℕ) (maxCode : ℕ → ℕ) (n₀ : ℕ) : Prop where
  -- Strictly increasing query-length levels.
  L_strict_mono : ∀ n, L n < L (n + 1)
  -- Upper bound on budgets across active codes at level `n`.
  budget_lt_next_L : ∀ n e, e < maxCode n → budget n e < L (n + 1)
  -- Tag room for `encodeInst e x` inside length `L n` at levels `n ≥ n₀`.
  tag_le_L : ∀ n, n₀ ≤ n → ∀ e, e < maxCode n → e + 1 + n ≤ L n
  -- Witness-block capacity strictly exceeds total frozen queries across all level-`n` pairs.
  block_gt_frozen : ∀ n, n₀ ≤ n → ∀ e, e < maxCode n →
    (maxCode n * 2 ^ n) * L (n + 1) < 2 ^ (L n - (e + 1 + n))

/-- Strictly increasing `L` satisfies `a < b → L a < L b`. -/
theorem L_strict_mono_of_succ {L : ℕ → ℕ} (h : ∀ n, L n < L (n + 1)) {a b : ℕ} (hab : a < b) :
    L a < L b := by
  induction hab with
  | refl => exact h a
  | step _ ih => exact lt_trans ih (h _)

/-- Strictly increasing `L` satisfies `n ≤ L n`. -/
theorem le_L_of_strict_mono {L : ℕ → ℕ} (h : ∀ n, L n < L (n + 1)) (n : ℕ) : n ≤ L n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hs := h n
    omega

/-- Overlay an oracle `A` with a finite list `S` of added `true` strings. -/
def overlayOracle (A : Oracle) (S : List Word) : Oracle :=
  fun q => A q || decide (q ∈ S)

/-- Finite list of all active `(e, x)` pairs at level `n`. -/
def levelPairs (maxCode : ℕ → ℕ) (n : ℕ) : List (ℕ × Word) :=
  (List.range (maxCode n)).flatMap fun e => (wordsOfLen n).map fun x => (e, x)

/-- Exact membership in `levelPairs maxCode n`. -/
theorem mem_levelPairs_iff (maxCode : ℕ → ℕ) (n : ℕ) (p : ℕ × Word) :
    p ∈ levelPairs maxCode n ↔ p.1 < maxCode n ∧ p.2.length = n := by
  simp only [levelPairs, List.mem_flatMap, List.mem_range, List.mem_map, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨e, he, x, hx, hpeq⟩
    subst hpeq; exact ⟨he, hx⟩
  · rintro ⟨he, hx⟩
    exact ⟨p.1, he, p.2, hx, Prod.eta p⟩

/-- Exact cardinality of `levelPairs maxCode n`. -/
theorem levelPairs_length (maxCode : ℕ → ℕ) (n : ℕ) :
    (levelPairs maxCode n).length = maxCode n * 2 ^ n := by
  unfold levelPairs
  have hlen : ∀ (es : List ℕ),
      (es.flatMap fun e => (wordsOfLen n).map fun x => (e, x)).length = es.length * 2 ^ n := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, wordsOfLen_length,
        List.length_cons, Nat.succ_mul, ih]
      omega
  rw [hlen, List.length_range]

/-- State of the finite monotone stabilization loop at a single level `n`. -/
structure LevelState where
  -- Strings of length `L n` added to the oracle at level `n`.
  added : List Word
  -- Frozen queries from preserved accepting transcripts at level `n`.
  frozen : List Word
  -- Active pairs `(e, x)` at level `n` already stabilized as accepting with a witness in `added`.
  done : List (ℕ × Word)

/-- Invariant maintained across every step of the level-`n` monotone stabilization loop. -/
structure LevelInv (L : ℕ → ℕ) (budget : ℕ → ℕ → ℕ) (maxCode : ℕ → ℕ)
    (progOf : ℕ → NOracleProg) (Abase : Oracle) (n : ℕ) (st : LevelState) : Prop where
  -- Every pair in `done` is an active level-`n` pair.
  done_sub : ∀ p ∈ st.done, p ∈ levelPairs maxCode n
  -- `done` has no duplicates.
  done_nodup : st.done.Nodup
  -- Every string in `added` belongs to `witnessBlock L e x` for some `(e, x) ∈ done`.
  added_from_done : ∀ q ∈ st.added, ∃ p ∈ st.done, q ∈ witnessBlock L p.1 p.2
  -- Every string in `added` has exact length `L n`.
  added_len : ∀ q ∈ st.added, q.length = L n
  -- Every `(e, x) ∈ done` has a witness in `st.added ∩ witnessBlock L e x`.
  done_has_witness : ∀ p ∈ st.done, ∃ q ∈ st.added, q ∈ witnessBlock L p.1 p.2
  -- Every `(e, x) ∈ done` has an accepting run under `overlayOracle Abase st.added` whose
  -- entire query transcript lies inside `st.frozen`.
  done_accepts_frozen : ∀ p ∈ st.done,
    ∃ w : Word, w.length ≤ budget n p.1 ∧
      (evalNO (overlayOracle Abase st.added) (progOf p.1) p.2 w (budget n p.1)).1 = some true ∧
      ∀ q ∈ (evalNO (overlayOracle Abase st.added) (progOf p.1) p.2 w (budget n p.1)).2.2,
        q ∈ st.frozen
  -- Total length of `st.frozen` is bounded by `st.done.length * L (n + 1)`.
  frozen_length_le : st.frozen.length ≤ st.done.length * L (n + 1)

/-- Empty initial state satisfies `LevelInv`. -/
theorem levelInv_init (L : ℕ → ℕ) (budget : ℕ → ℕ → ℕ) (maxCode : ℕ → ℕ)
    (progOf : ℕ → NOracleProg) (Abase : Oracle) (n : ℕ) :
    LevelInv L budget maxCode progOf Abase n ⟨[], [], []⟩ where
  done_sub := by intro _ h; cases h
  done_nodup := List.nodup_nil
  added_from_done := by intro _ h; cases h
  added_len := by intro _ h; cases h
  done_has_witness := by intro _ h; cases h
  done_accepts_frozen := by intro _ h; cases h
  frozen_length_le := by simp

/-- Classical single-step existence lemma for the level-`n` stabilization loop: if some active
pair `(e, x) ∉ st.done` currently accepts under `overlayOracle Abase st.added`, we can extend
`st` by adding an unfrozen witness `q* ∈ witnessBlock L e x`, freezing its accepting transcript,
and preserving `LevelInv`. -/
theorem levelInv_step {L : ℕ → ℕ} {budget : ℕ → ℕ → ℕ} {maxCode : ℕ → ℕ} {n₀ : ℕ}
    (hsched : RS81Schedule L budget maxCode n₀)
    (progOf : ℕ → NOracleProg) (Abase : Oracle) {n : ℕ} (hn : n₀ ≤ n)
    {st : LevelState} (hinv : LevelInv L budget maxCode progOf Abase n st)
    {p : ℕ × Word} (hp : p ∈ levelPairs maxCode n) (hpnot : p ∉ st.done)
    (hacc : AcceptsIn (overlayOracle Abase st.added) (progOf p.1) p.2 (budget n p.1)) :
    ∃ st' : LevelState,
      LevelInv L budget maxCode progOf Abase n st' ∧
      st'.done.length = st.done.length + 1 := by
  classical
  rcases hacc with ⟨w, hwlen, hev⟩
  let qs := (evalNO (overlayOracle Abase st.added) (progOf p.1) p.2 w (budget n p.1)).2.2
  have hp_spec := (mem_levelPairs_iff maxCode n p).mp hp
  have hcode : p.1 < maxCode n := hp_spec.1
  have hxlen : p.2.length = n := hp_spec.2
  have hqlen : qs.length ≤ L (n + 1) := by
    have h1 := evalNO_query_count_le (overlayOracle Abase st.added) (progOf p.1) p.2 w (budget n p.1)
    have h2 := evalNO_steps_le (overlayOracle Abase st.added) (progOf p.1) p.2 w (budget n p.1)
    have h3 := hsched.budget_lt_next_L n p.1 hcode
    dsimp only [qs]
    omega
  have hdone_lt : st.done.length < maxCode n * 2 ^ n := by
    have hsub : (p :: st.done).toFinset ⊆ (levelPairs maxCode n).toFinset := by
      intro a ha
      simp only [List.mem_toFinset, List.mem_cons] at ha ⊢
      rcases ha with rfl | ha'
      · exact hp
      · exact hinv.done_sub a ha'
    have hnd : (p :: st.done).Nodup := List.nodup_cons.mpr ⟨hpnot, hinv.done_nodup⟩
    have hc1 : (p :: st.done).toFinset.card = st.done.length + 1 := by
      rw [List.toFinset_card_of_nodup hnd]; simp
    have hc2 : (levelPairs maxCode n).toFinset.card ≤ maxCode n * 2 ^ n := by
      calc (levelPairs maxCode n).toFinset.card
          ≤ (levelPairs maxCode n).length := List.toFinset_card_le _
        _ = maxCode n * 2 ^ n := levelPairs_length maxCode n
    have hle := Finset.card_le_card hsub
    omega
  have hforb_lt : (qs ++ st.frozen).length < (witnessBlock L p.1 p.2).length := by
    rw [List.length_append, witnessBlock_length, hxlen]
    have hcap := hsched.block_gt_frozen n hn p.1 hcode
    have hf := hinv.frozen_length_le
    have hmul : (st.done.length + 1) * L (n + 1) ≤ (maxCode n * 2 ^ n) * L (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  obtain ⟨qstar, hqstar_mem, hqstar_not⟩ :=
    exists_mem_not_mem_of_nodup_lt (witnessBlock_nodup L p.1 p.2) hforb_lt
  have hqstar_not_qs : qstar ∉ qs := fun h => hqstar_not (List.mem_append_left _ h)
  have hqstar_not_fr : qstar ∉ st.frozen := fun h => hqstar_not (List.mem_append_right _ h)
  have hroom : p.1 + 1 + p.2.length ≤ L p.2.length := by
    rw [hxlen]; exact hsched.tag_le_L n hn p.1 hcode
  have hqstar_len : qstar.length = L n := by
    have := mem_witnessBlock_length hroom hqstar_mem
    rwa [hxlen] at this
  refine ⟨⟨qstar :: st.added, qs ++ st.frozen, p :: st.done⟩, ?_, by simp⟩
  have hover : ∀ q, q ≠ qstar →
      overlayOracle Abase (qstar :: st.added) q = overlayOracle Abase st.added q := by
    intro q hne
    simp [overlayOracle, hne]
  exact
    { done_sub := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hp
        · exact hinv.done_sub a ha'
      done_nodup := List.nodup_cons.mpr ⟨hpnot, hinv.done_nodup⟩
      added_from_done := fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨p, List.mem_cons_self .., hqstar_mem⟩
        · obtain ⟨p', hp', hmem⟩ := hinv.added_from_done q hq'
          exact ⟨p', List.mem_cons_of_mem _ hp', hmem⟩
      added_len := fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hqstar_len
        · exact hinv.added_len q hq'
      done_has_witness := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨qstar, List.mem_cons_self .., hqstar_mem⟩
        · obtain ⟨q, hq, hmem⟩ := hinv.done_has_witness a ha'
          exact ⟨q, List.mem_cons_of_mem _ hq, hmem⟩
      done_accepts_frozen := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · have hcongr : evalNO (overlayOracle Abase (qstar :: st.added)) (progOf a.1) a.2 w (budget n a.1) =
              evalNO (overlayOracle Abase st.added) (progOf a.1) a.2 w (budget n a.1) := by
            apply evalNO_oracle_congr_transcript
            intro q hq
            exact (hover q (fun heq => hqstar_not_qs (heq ▸ hq))).symm
          refine ⟨w, hwlen, ?_, ?_⟩
          · rw [hcongr]; exact hev
          · intro q hq
            rw [hcongr] at hq
            exact List.mem_append_left _ hq
        · obtain ⟨w', hw'len, hev', hfr'⟩ := hinv.done_accepts_frozen a ha'
          have hcongr : evalNO (overlayOracle Abase (qstar :: st.added)) (progOf a.1) a.2 w' (budget n a.1) =
              evalNO (overlayOracle Abase st.added) (progOf a.1) a.2 w' (budget n a.1) := by
            apply evalNO_oracle_congr_transcript
            intro q hq
            exact (hover q (fun heq => hqstar_not_fr (heq ▸ hfr' q hq))).symm
          refine ⟨w', hw'len, ?_, ?_⟩
          · rw [hcongr]; exact hev'
          · intro q hq
            rw [hcongr] at hq
            exact List.mem_append_right _ (hfr' q hq)
      frozen_length_le := by
        simp only [List.length_append, List.length_cons, Nat.succ_mul]
        have := hinv.frozen_length_le
        omega }

/-- Existence of a stabilized finite set `S` of length-`L n` strings at level `n ≥ n₀` such that
every active pair `(e, x)` accepts under `overlayOracle Abase S` iff `witnessBlock L e x` hits `S`. -/
theorem exists_stabilized_level {L : ℕ → ℕ} {budget : ℕ → ℕ → ℕ} {maxCode : ℕ → ℕ} {n₀ : ℕ}
    (hsched : RS81Schedule L budget maxCode n₀)
    (progOf : ℕ → NOracleProg) (Abase : Oracle) {n : ℕ} (hn : n₀ ≤ n)
    (hbase_zero : ∀ q : Word, q.length = L n → Abase q = false) :
    ∃ S : List Word,
      (∀ q ∈ S, q.length = L n) ∧
      (∀ e < maxCode n, ∀ x : Word, x.length = n →
        (AcceptsIn (overlayOracle Abase S) (progOf e) x (budget n e) ↔
          ∃ q ∈ witnessBlock L e x, overlayOracle Abase S q = true)) := by
  classical
  have hmax : ∀ rem : ℕ, ∀ st : LevelState,
      LevelInv L budget maxCode progOf Abase n st →
      st.done.length + rem = maxCode n * 2 ^ n →
      ∃ st' : LevelState,
        LevelInv L budget maxCode progOf Abase n st' ∧
        ∀ p ∈ levelPairs maxCode n, p ∉ st'.done →
          ¬ AcceptsIn (overlayOracle Abase st'.added) (progOf p.1) p.2 (budget n p.1) := by
    intro rem
    induction rem with
    | zero =>
      intro st hinv hlen
      refine ⟨st, hinv, fun p hp hpnot _ => ?_⟩
      have hsub : (p :: st.done).toFinset ⊆ (levelPairs maxCode n).toFinset := by
        intro a ha
        simp only [List.mem_toFinset, List.mem_cons] at ha ⊢
        rcases ha with rfl | ha'
        · exact hp
        · exact hinv.done_sub a ha'
      have hnd : (p :: st.done).Nodup := List.nodup_cons.mpr ⟨hpnot, hinv.done_nodup⟩
      have hc1 : (p :: st.done).toFinset.card = st.done.length + 1 := by
        rw [List.toFinset_card_of_nodup hnd]; simp
      have hc2 : (levelPairs maxCode n).toFinset.card ≤ maxCode n * 2 ^ n := by
        calc (levelPairs maxCode n).toFinset.card
            ≤ (levelPairs maxCode n).length := List.toFinset_card_le _
          _ = maxCode n * 2 ^ n := levelPairs_length maxCode n
      have hle := Finset.card_le_card hsub
      omega
    | succ rem ih =>
      intro st hinv hlen
      by_cases hex : ∃ p ∈ levelPairs maxCode n, p ∉ st.done ∧
          AcceptsIn (overlayOracle Abase st.added) (progOf p.1) p.2 (budget n p.1)
      · rcases hex with ⟨p, hp, hpnot, hacc⟩
        obtain ⟨st1, hinv1, hlen1⟩ := levelInv_step hsched progOf Abase hn hinv hp hpnot hacc
        exact ih st1 hinv1 (by omega)
      · push Not at hex
        exact ⟨st, hinv, hex⟩
  obtain ⟨st, hinv, hterm⟩ := hmax (maxCode n * 2 ^ n) ⟨[], [], []⟩
    (levelInv_init L budget maxCode progOf Abase n) (by simp)
  refine ⟨st.added, hinv.added_len, fun e he x hx => ?_⟩
  have hp : (e, x) ∈ levelPairs maxCode n := (mem_levelPairs_iff maxCode n (e, x)).mpr ⟨he, hx⟩
  constructor
  · intro hacc
    have hmem : (e, x) ∈ st.done := by
      by_contra hnot
      exact hterm (e, x) hp hnot hacc
    obtain ⟨q, hqS, hqblk⟩ := hinv.done_has_witness (e, x) hmem
    refine ⟨q, hqblk, ?_⟩
    simp [overlayOracle, hqS]
  · rintro ⟨q, hqblk, hAq⟩
    have hqlen : q.length = L n := by
      have hroom : e + 1 + x.length ≤ L x.length := by
        rw [hx]; exact hsched.tag_le_L n hn e he
      have := mem_witnessBlock_length hroom hqblk
      rwa [hx] at this
    have hqbase : Abase q = false := hbase_zero q hqlen
    have hqS : q ∈ st.added := by
      simp only [overlayOracle, hqbase, Bool.false_or, decide_eq_true_eq] at hAq
      exact hAq
    obtain ⟨p', hp'done, hqblk'⟩ := hinv.added_from_done q hqS
    have hp'_len : p'.2.length = n := ((mem_levelPairs_iff maxCode n p').mp (hinv.done_sub p' hp'done)).2
    have hpeq : (e, x) = p' := by
      by_contra hne
      exact witnessBlock_disjoint_same_len (hx.trans hp'_len.symm) hne hqblk hqblk'
    have hmem : (e, x) ∈ st.done := hpeq ▸ hp'done
    obtain ⟨w, hwlen, hev, _⟩ := hinv.done_accepts_frozen (e, x) hmem
    exact ⟨w, hwlen, hev⟩

/-- Noncomputable stage-by-stage oracle construction for a valid `RS81Schedule`.
Stage `n + 1` adds the stabilized length-`L n` witness set (for `n ≥ n₀`) on top of stage `n`. -/
noncomputable def rs81StageOracle {L : ℕ → ℕ} {budget : ℕ → ℕ → ℕ} {maxCode : ℕ → ℕ} {n₀ : ℕ}
    (hsched : RS81Schedule L budget maxCode n₀) (progOf : ℕ → NOracleProg) :
    (n : ℕ) → { A : Oracle // ∀ q : Word, L n ≤ q.length → A q = false }
  | 0 => ⟨emptyOracle, fun _ _ => rfl⟩
  | n + 1 =>
    let prev := rs81StageOracle hsched progOf n
    if hn : n₀ ≤ n then
      let hzero : ∀ q : Word, q.length = L n → prev.1 q = false :=
        fun q hq => prev.2 q (le_of_eq hq.symm)
      let hex := exists_stabilized_level hsched progOf prev.1 hn hzero
      let S := Classical.choose hex
      let hS := Classical.choose_spec hex
      ⟨overlayOracle prev.1 S, fun q hq => by
        have hlt : L n < L (n + 1) := hsched.L_strict_mono n
        have hp0 : prev.1 q = false := prev.2 q (by omega)
        have hnotS : q ∉ S := fun hmem => by
          have := hS.1 q hmem; omega
        simp [overlayOracle, hp0, hnotS]⟩
    else
      ⟨prev.1, fun q hq => prev.2 q (le_trans (le_of_lt (hsched.L_strict_mono n)) hq)⟩

/-- Stage `n + 1` agrees with stage `n` on every string whose length is not `L n`. -/
theorem rs81StageOracle_congr_ne {L : ℕ → ℕ} {budget : ℕ → ℕ → ℕ} {maxCode : ℕ → ℕ} {n₀ : ℕ}
    (hsched : RS81Schedule L budget maxCode n₀) (progOf : ℕ → NOracleProg)
    (n : ℕ) {q : Word} (hq : q.length ≠ L n) :
    (rs81StageOracle hsched progOf (n + 1)).1 q = (rs81StageOracle hsched progOf n).1 q := by
  conv => lhs; unfold rs81StageOracle
  dsimp only
  split
  · rename_i hn
    have hS := (Classical.choose_spec (exists_stabilized_level hsched progOf
      (rs81StageOracle hsched progOf n).1 hn
      (fun q hq => (rs81StageOracle hsched progOf n).2 q (le_of_eq hq.symm)))).1
    have hnot : q ∉ Classical.choose (exists_stabilized_level hsched progOf
      (rs81StageOracle hsched progOf n).1 hn
      (fun q hq => (rs81StageOracle hsched progOf n).2 q (le_of_eq hq.symm))) :=
      fun hm => hq (hS q hm)
    change overlayOracle (rs81StageOracle hsched progOf n).1 _ q = _
    rw [overlayOracle, decide_eq_false hnot, Bool.or_false]
  · rfl

/-- Once stage `m` has passed length `q.length` (`q.length < L m`), all later stages `k ≥ m`
agree with stage `m` on `q`. -/
theorem rs81StageOracle_stable {L : ℕ → ℕ} {budget : ℕ → ℕ → ℕ} {maxCode : ℕ → ℕ} {n₀ : ℕ}
    (hsched : RS81Schedule L budget maxCode n₀) (progOf : ℕ → NOracleProg)
    {m k : ℕ} (hmk : m ≤ k) {q : Word} (hq : q.length < L m) :
    (rs81StageOracle hsched progOf k).1 q = (rs81StageOracle hsched progOf m).1 q := by
  induction hmk with
  | refl => rfl
  | @step j hmj ih =>
    have hmj' : m ≤ j := hmj
    have hLm : L m ≤ L j := by
      rcases eq_or_lt_of_le hmj' with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (L_strict_mono_of_succ hsched.L_strict_mono hlt)
    have hne : q.length ≠ L j := by omega
    rw [rs81StageOracle_congr_ne hsched progOf j hne, ih]

/-- The final Rackoff–Seiferas collapsing oracle, reading each string `q` at stage `q.length + 1`
(after which `q` is permanently frozen since `q.length < L (q.length + 1)`). -/
noncomputable def rs81CollapseOracle {L : ℕ → ℕ} {budget : ℕ → ℕ → ℕ} {maxCode : ℕ → ℕ} {n₀ : ℕ}
    (hsched : RS81Schedule L budget maxCode n₀) (progOf : ℕ → NOracleProg) : Oracle :=
  fun q => (rs81StageOracle hsched progOf (q.length + 1)).1 q

/-- For every level `m` and every query `q` of length `< L m`, the final oracle
`rs81CollapseOracle` agrees with stage `m`. -/
theorem rs81CollapseOracle_eq_stage {L : ℕ → ℕ} {budget : ℕ → ℕ → ℕ} {maxCode : ℕ → ℕ} {n₀ : ℕ}
    (hsched : RS81Schedule L budget maxCode n₀) (progOf : ℕ → NOracleProg)
    (m : ℕ) {q : Word} (hq : q.length < L m) :
    rs81CollapseOracle hsched progOf q = (rs81StageOracle hsched progOf m).1 q := by
  unfold rs81CollapseOracle
  rcases le_total m (q.length + 1) with hle | hle
  · exact rs81StageOracle_stable hsched progOf hle hq
  · have hq' : q.length < L (q.length + 1) := by
      have h1 := le_L_of_strict_mono hsched.L_strict_mono q.length
      have h2 := hsched.L_strict_mono q.length
      omega
    exact (rs81StageOracle_stable hsched progOf hle hq').symm

/-- **Master Rackoff–Seiferas Equivalence Theorem (`rs81CollapseOracle_equiv`):**
For every valid schedule `hsched` and every level `n ≥ n₀`, code `e < maxCode n`, and input `x`
of length `n`, `progOf e` accepts `x` within `budget n e` steps relative to `A = rs81CollapseOracle`
if and only if `witnessBlock L e x` contains an oracle member of `A`. -/
theorem rs81CollapseOracle_equiv {L : ℕ → ℕ} {budget : ℕ → ℕ → ℕ} {maxCode : ℕ → ℕ} {n₀ : ℕ}
    (hsched : RS81Schedule L budget maxCode n₀) (progOf : ℕ → NOracleProg)
    {n e : ℕ} (hn : n₀ ≤ n) (he : e < maxCode n) {x : Word} (hx : x.length = n) :
    let A := rs81CollapseOracle hsched progOf
    AcceptsIn A (progOf e) x (budget n e) ↔
      ∃ w : Word, w.length = L n - (e + 1 + n) ∧ A (encodeInst e x ++ w) = true := by
  dsimp only
  set A := rs81CollapseOracle hsched progOf
  set Astage := (rs81StageOracle hsched progOf (n + 1)).1
  have hcongr_short : ∀ q : Word, q.length ≤ budget n e → A q = Astage q := by
    intro q hq
    have hlt : q.length < L (n + 1) := lt_of_le_of_lt hq (hsched.budget_lt_next_L n e he)
    exact rs81CollapseOracle_eq_stage hsched progOf (n + 1) hlt
  have hacc_iff : AcceptsIn A (progOf e) x (budget n e) ↔ AcceptsIn Astage (progOf e) x (budget n e) :=
    acceptsIn_oracle_congr_len hcongr_short
  have hstage_eq : Astage = overlayOracle (rs81StageOracle hsched progOf n).1
      (Classical.choose (exists_stabilized_level hsched progOf
        (rs81StageOracle hsched progOf n).1 hn
        (fun q hq => (rs81StageOracle hsched progOf n).2 q (le_of_eq hq.symm)))) := by
    change (rs81StageOracle hsched progOf (n + 1)).1 = _
    conv => lhs; unfold rs81StageOracle
    simp [hn]
  have hspec := (Classical.choose_spec (exists_stabilized_level hsched progOf
    (rs81StageOracle hsched progOf n).1 hn
    (fun q hq => (rs81StageOracle hsched progOf n).2 q (le_of_eq hq.symm)))).2 e he x hx
  rw [← hstage_eq] at hspec
  rw [hacc_iff, hspec]
  constructor
  · rintro ⟨q, hqblk, hAq⟩
    obtain ⟨w, hwlen, rfl⟩ := (mem_witnessBlock_iff L e x q).mp hqblk
    rw [hx] at hwlen
    have hqlen : (encodeInst e x ++ w).length < L (n + 1) := by
      have hroom := hsched.tag_le_L n hn e he
      have hlt := hsched.L_strict_mono n
      simp only [List.length_append, encodeInst_length, hx, hwlen]
      omega
    refine ⟨w, hwlen, ?_⟩
    have hst : A (encodeInst e x ++ w) = Astage (encodeInst e x ++ w) :=
      rs81CollapseOracle_eq_stage hsched progOf (n + 1) hqlen
    rw [hst]
    exact hAq
  · rintro ⟨w, hwlen, hAw⟩
    have hqblk : encodeInst e x ++ w ∈ witnessBlock L e x :=
      (mem_witnessBlock_iff L e x _).mpr ⟨w, by rwa [hx], rfl⟩
    have hqlen : (encodeInst e x ++ w).length < L (n + 1) := by
      have hroom := hsched.tag_le_L n hn e he
      have hlt := hsched.L_strict_mono n
      simp only [List.length_append, encodeInst_length, hx, hwlen]
      omega
    refine ⟨encodeInst e x ++ w, hqblk, ?_⟩
    have hst : A (encodeInst e x ++ w) = Astage (encodeInst e x ++ w) :=
      rs81CollapseOracle_eq_stage hsched progOf (n + 1) hqlen
    rw [← hst]
    exact hAw

/-- Exact operational soundness and completeness of the collapsing simulator
`patchFinite cutoff (buildFiniteTable L cutoff) (queryTaggedGuess e cpL)` against
`rs81CollapseOracle`. -/
theorem rs81_simulator_decides {Llen : ℕ → ℕ} {budget : ℕ → ℕ → ℕ} {maxCode : ℕ → ℕ} {n₀ : ℕ}
    (hsched : RS81Schedule Llen budget maxCode n₀) (progOf : ℕ → NOracleProg)
    {cpL : ClockProg} {cL : ℕ} (hclkL : ValidClock cpL cL Llen)
    {e cutoff : ℕ} {Lang : Language}
    (hcut_n0 : n₀ ≤ cutoff)
    (hcut_e : ∀ n, cutoff ≤ n → e < maxCode n)
    (hmatch : ∀ x : Word, cutoff ≤ x.length →
      (Lang x = true ↔ AcceptsIn (rs81CollapseOracle hsched progOf) (progOf e) x (budget x.length e))) :
    DecidesNIn (rs81CollapseOracle hsched progOf)
      (.patchFinite cutoff (buildFiniteTable Lang cutoff) (.queryTaggedGuess e cpL))
      Lang
      (fun n => (cL + 2) * Llen n + (cL + n + 4)) := by
  set A := rs81CollapseOracle hsched progOf
  set tbl := buildFiniteTable Lang cutoff
  set sim := NOracleProg.patchFinite cutoff tbl (.queryTaggedGuess e cpL)
  refine ⟨?_, ?_⟩
  · intro x ⟨B, w, _, hacc⟩
    by_cases hB : B = 0
    · subst hB; unfold evalNO at hacc; simp at hacc
    · unfold evalNO at hacc
      simp only [sim, hB, ↓reduceDIte] at hacc
      split at hacc
      · rename_i hoh
        split at hacc
        · rename_i hlt
          have hlk := lookupTable_buildFiniteTable Lang cutoff (le_of_lt hlt)
          simp only [tbl, hlk, Option.getD_some, Option.some.injEq] at hacc
          exact hacc
        · rename_i hnlt
          have hge : cutoff ≤ x.length := Nat.le_of_not_lt hnlt
          have hsubB : B - (x.length + 1) ≠ 0 := by omega
          unfold evalNO at hacc
          simp only [hsubB, ↓reduceDIte] at hacc
          split at hacc
          · split at hacc
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, encodeInst_length,
                hclkL.2.1] at hcond
              simp only [Option.some.injEq] at hacc
              have hequiv := rs81CollapseOracle_equiv hsched progOf
                (le_trans hcut_n0 hge) (hcut_e x.length hge) rfl
              exact (hmatch x hge).mpr (hequiv.mpr ⟨w, hcond.2, hacc⟩)
            · simp at hacc
          · simp at hacc
      · simp at hacc
  · intro x hLx
    let fuel := (cL + 2) * Llen x.length + (cL + x.length + 4)
    have hfuel_eq : fuel = cL * Llen x.length + 2 * Llen x.length + cL + x.length + 4 := by
      dsimp only [fuel]; ring
    have hoh : x.length + 1 < fuel := by omega
    have hfuel_ne : fuel ≠ 0 := by omega
    by_cases hlt : x.length < cutoff
    · refine ⟨[], Nat.zero_le _, ?_⟩
      change (evalNO A sim x [] fuel).1 = some true
      unfold evalNO
      simp only [sim, hfuel_ne, hoh, hlt, ↓reduceDIte, ↓reduceIte]
      have hlk := lookupTable_buildFiniteTable Lang cutoff (le_of_lt hlt)
      simp [tbl, hlk, hLx]
    · have hge : cutoff ≤ x.length := Nat.le_of_not_lt hlt
      have hequiv := rs81CollapseOracle_equiv hsched progOf
        (le_trans hcut_n0 hge) (hcut_e x.length hge) rfl
      obtain ⟨w, hwlen, hAw⟩ := hequiv.mp ((hmatch x hge).mp hLx)
      have hroom : e + 1 + x.length ≤ Llen x.length :=
        hsched.tag_le_L x.length (le_trans hcut_n0 hge) e (hcut_e x.length hge)
      have hcost : clockCost cpL x.length + Llen x.length + 1 ≤ fuel - (x.length + 1) := by
        have hc := hclkL.2.2 x.length
        omega
      have hw_le_fuel : w.length ≤ fuel := by omega
      refine ⟨w, hw_le_fuel, ?_⟩
      change (evalNO A sim x w fuel).1 = some true
      unfold evalNO
      simp only [sim, hfuel_ne, hoh, hlt, ↓reduceDIte, ↓reduceIte]
      have hsub_ne : fuel - (x.length + 1) ≠ 0 := by omega
      unfold evalNO
      have hcond : ((encodeInst e x).length ≤ Llen x.length &&
          w.length == Llen x.length - (encodeInst e x).length) = true := by
        simp [encodeInst_length, hroom, hwlen]
      simp only [hsub_ne, hclkL.2.1 x.length, hcost, hcond, ↓reduceDIte, ↓reduceIte]
      exact congrArg some hAw

end PNP.RS81
