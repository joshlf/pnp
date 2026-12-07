/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Longpré–Selman (1993): Clocked Oracle Programs, Promise Problems, and Nonuniform Advice Extraction

This module builds the concrete clocked computational model, complexity-class hierarchy,
promise-problem framework, and nonuniform advice-extraction theorems for Luc Longpré and
Alan L. Selman, *"Hard promise problems and nonuniform complexity"*, *Theoretical Computer
Science* **115**(2):277–290 (1993), `doi:10.1016/0304-3975(93)90120-i` (preliminary version:
STACS '90, pp. 216–226).

## Main Components

1. **Polynomial Bounds and Prefix-Free Binary Codings (Sections 1–2):**
   Defines binary words `Word := List Bool`, decision languages `Lang := Word → Prop`, oracles
   `Oracle := Word → Bool`, explicit polynomial bounds `polyBound c d n = c * (n + 1) ^ d + c`
   with full closure laws, self-delimiting pairing `pairWord`/`fstWord`/`sndWord`, self-delimiting
   word lists `encodeWordList`/`nthWordList`, and fixed-length left-padded delimiter coding
   `padTo`/`unpad`/`hasPad`.
2. **Concrete Clocked `OracleProg` and Oracle-Free `WordProg` (Section 3):**
   Defines an 8-constructor step-counted, fuel-bounded, query-counted program AST `OracleProg`
   parameterized by primitive unary and binary word operations (`UnOp`, `BinOp`) with explicit
   operational semantics `exec : Oracle → ℕ → OracleProg → Word → Option (Word × ℕ × ℕ)` tracking
   `(output, steps, queries)`. Proves fuel monotonicity, determinism, step and query soundness,
   the automatic output-length bound `y.length ≤ x.length + steps`, and a direct non-vacuity
   separation (`no_polyWordProg_exp_output`), plus `PolyOracleProg` and `PolyWordProg` combinators
   and the `nthWordListProg` table-lookup gadget.
3. **Complexity Classes, Polynomial Hierarchy, and Reducibilities (Section 4):**
   Defines `InP`, `InNP`, `InCoNP`, `InSigmaP k`, `InPiP k`, `InPH`, `InPAdvice`, `InPPoly`,
   `InNPAdvice`, `InNPPoly`, `InCoNPAdvice`, `InCoNPPoly`, `InPRel`, `InNPRel`, `InPAdviceRel`,
   `InPPolyRel`, `InP1QueryAdviceRel`, `ManyOneRed` (`≤_m^p`), `TuringRed` (`≤_T^p`), and
   `IsNPComplete`. Proves closure properties, quantifier merging, upward PH collapse
   (`ph_upward_collapse`), and many-one preservation of `P`, `NP`, `co-NP`, `P/poly`, and `NP/poly`.
4. **Promise Problems and Exclusive-Membership `PP_A` (Section 5):**
   Formalizes Even–Selman–Yacobi / Longpré–Selman promise problems (`PromiseProb`), solutions
   (`IsSolution`), `SolvableIn`, disjoint `NP` pairs (`IsNPPromise`), `D^P` promises
   (`IsDPPromise`), non-uniform and uniform promise Turing reducibility (`PromiseTuringRed`,
   `UniformPromiseTuringRed`), and the canonical equal-length exclusive-membership promise
   problem `ppPromise A` (`PP_A`).
5. **Flagship Lemma 1 — Nonuniform Extraction from `PP_A` Solutions (Section 6):**
   - `ls93_solution_to_ppA_places_A_in_P_L_poly`: unconditionally for EVERY language `A` and EVERY
     solution `L` to `PP_A`, proves `A ∈ P^L / poly` and `Aᶜ ∈ P^L / poly` via a tournament
     half-elimination anchor cover of size at most `n + 1` (`≤ n + 1` queries to `L`).
   - `ls93_clean_solution_to_ppA_in_P_L_linear_advice`: for every off-promise clean solution `L`
     (either `Aᶜ × Aᶜ`-rejecting or `A × A`-accepting), tightens extraction to exact `n + 2`-bit
     linear advice and at most `1` query to `L`.
   - `ls93_exclusive_np_solution_to_ppA_places_compl_in_NP_linear_advice`: for every `A × A`-rejecting
     `NP` solution `L` to `PP_A`, places `Aᶜ ∈ NP / (n + 2)` via a single positive anchor `z_n ∈ A`.

## Scope Notes

- `WordProg` and `OracleProg` operate directly on binary words `List Bool` with explicit step and
  query counters; compilation to single-tape Turing machines is outside the scope of this module.
- For an arbitrary solution `L` to `PP_A` (with unconstrained off-promise values on both `A × A`
  and `Aᶜ × Aᶜ`), a single anchor does not in general suffice (witnessed concretely in
  `PNP.LS93NonuniformSharpnessAndWitnessTheorem`), whereas tournament half-elimination yields at
  most `n + 1` tagged anchors and unconditional `A ∈ P^L / poly` membership.
-/

set_option autoImplicit false

namespace PNP.LS93

/-! ## Section 1: Words, Languages, Oracles, and Polynomial Bounds -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- Decision languages over binary words. -/
abbrev Lang : Type := Word → Prop

/-- Boolean oracle predicate on binary words. -/
abbrev Oracle : Type := Word → Bool

/-- Extracts the leading Boolean bit of a word, defaulting to `false` on `[]`. -/
def headBit : Word → Bool
  | true :: _ => true
  | _ => false

/-- `headBit` recovers the Boolean value of a singleton word. -/
@[simp] theorem headBit_singleton (b : Bool) : headBit [b] = b := by
  cases b <;> rfl

/-- `headBit` returns `false` on the empty word. -/
@[simp] theorem headBit_nil : headBit [] = false := rfl

/-- Classical characteristic oracle of an arbitrary decision language `A : Lang`. -/
noncomputable def charOracle (A : Lang) : Oracle :=
  fun w => @decide (A w) (Classical.propDecidable (A w))

/-- `charOracle A w = true` iff `A w` holds. -/
@[simp] theorem charOracle_eq_true (A : Lang) (w : Word) :
    charOracle A w = true ↔ A w := by
  let _ : Decidable (A w) := Classical.propDecidable (A w)
  exact decide_eq_true_iff

/-- `charOracle A w = false` iff `¬ A w` holds. -/
@[simp] theorem charOracle_eq_false (A : Lang) (w : Word) :
    charOracle A w = false ↔ ¬ A w := by
  let _ : Decidable (A w) := Classical.propDecidable (A w)
  exact decide_eq_false_iff_not

/-- Explicit polynomial bound `c * (n + 1) ^ d + c` used for step, advice, and witness limits. -/
def polyBound (c d n : ℕ) : ℕ := c * (n + 1) ^ d + c

/-- Monotonicity of `polyBound` in all three arguments. -/
theorem polyBound_mono {c₁ c₂ d₁ d₂ n₁ n₂ : ℕ}
    (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    polyBound c₁ d₁ n₁ ≤ polyBound c₂ d₂ n₂ := by
  unfold polyBound
  have h1 : (n₁ + 1) ^ d₁ ≤ (n₁ + 1) ^ d₂ := Nat.pow_le_pow_right (Nat.succ_pos n₁) hd
  have h2 : (n₁ + 1) ^ d₂ ≤ (n₂ + 1) ^ d₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) d₂
  exact Nat.add_le_add (Nat.mul_le_mul hc (le_trans h1 h2)) hc

/-- Monotonicity of `polyBound` in input length. -/
theorem polyBound_mono_n (c d : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    polyBound c d n₁ ≤ polyBound c d n₂ :=
  polyBound_mono le_rfl le_rfl hn

/-- Every `polyBound c d n` is bounded above by `2 * c * (n + 1) ^ d`. -/
theorem polyBound_le_two_mul (c d n : ℕ) : polyBound c d n ≤ 2 * c * (n + 1) ^ d := by
  unfold polyBound
  have hc : c ≤ c * (n + 1) ^ d :=
    Nat.le_mul_of_pos_right c (Nat.one_le_pow d (n + 1) (Nat.succ_pos n))
  have h2 : 2 * c * (n + 1) ^ d = c * (n + 1) ^ d + c * (n + 1) ^ d := by ring
  omega

/-- Sum of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_add_le (c₁ d₁ c₂ d₂ n : ℕ) :
    polyBound c₁ d₁ n + polyBound c₂ d₂ n ≤ polyBound (c₁ + c₂) (max d₁ d₂) n := by
  have h1 : polyBound c₁ d₁ n ≤ polyBound c₁ (max d₁ d₂) n :=
    polyBound_mono le_rfl (le_max_left d₁ d₂) le_rfl
  have h2 : polyBound c₂ d₂ n ≤ polyBound c₂ (max d₁ d₂) n :=
    polyBound_mono le_rfl (le_max_right d₁ d₂) le_rfl
  unfold polyBound at h1 h2 ⊢
  have hdist : (c₁ + c₂) * (n + 1) ^ max d₁ d₂ =
      c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ := Nat.add_mul c₁ c₂ _
  omega

/-- Linear functions `a * n + b` are bounded by `polyBound (a + b) 1 n`. -/
theorem linear_le_polyBound (a b n : ℕ) : a * n + b ≤ polyBound (a + b) 1 n := by
  unfold polyBound; simp only [pow_one]
  have h : (a + b) * (n + 1) + (a + b) = a * n + b * n + 2 * a + 2 * b := by ring
  omega

/-- Constant offsets are absorbed into a larger `polyBound`. -/
theorem polyBound_add_const_le (c d k n : ℕ) :
    polyBound c d n + k ≤ polyBound (c + k) d n := by
  unfold polyBound
  have hdist : (c + k) * (n + 1) ^ d = c * (n + 1) ^ d + k * (n + 1) ^ d := Nat.add_mul c k _
  omega

/-- Product of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_mul_le (c₁ d₁ c₂ d₂ n : ℕ) :
    polyBound c₁ d₁ n * polyBound c₂ d₂ n ≤ polyBound (4 * c₁ * c₂) (d₁ + d₂) n := by
  have hmul : polyBound c₁ d₁ n * polyBound c₂ d₂ n ≤
      (2 * c₁ * (n + 1) ^ d₁) * (2 * c₂ * (n + 1) ^ d₂) :=
    Nat.mul_le_mul (polyBound_le_two_mul c₁ d₁ n) (polyBound_le_two_mul c₂ d₂ n)
  have hrew : (2 * c₁ * (n + 1) ^ d₁) * (2 * c₂ * (n + 1) ^ d₂) =
      (4 * c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring
  rw [hrew] at hmul
  exact le_trans hmul (Nat.le_add_right _ _)

/-- Composition of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_comp_le (c₁ d₁ c₂ d₂ n : ℕ) :
    polyBound c₁ d₁ (polyBound c₂ d₂ n) ≤
      polyBound (c₁ * (2 * c₂ + 1) ^ d₁ + c₁) (d₁ * d₂) n := by
  have hbase : polyBound c₂ d₂ n + 1 ≤ (2 * c₂ + 1) * (n + 1) ^ d₂ := by
    have h1 := polyBound_le_two_mul c₂ d₂ n
    have hpow : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
    have hdist : (2 * c₂ + 1) * (n + 1) ^ d₂ = 2 * c₂ * (n + 1) ^ d₂ + (n + 1) ^ d₂ := by ring
    omega
  have hpow : (polyBound c₂ d₂ n + 1) ^ d₁ ≤ (2 * c₂ + 1) ^ d₁ * (n + 1) ^ (d₁ * d₂) :=
    calc (polyBound c₂ d₂ n + 1) ^ d₁
        ≤ ((2 * c₂ + 1) * (n + 1) ^ d₂) ^ d₁ := Nat.pow_le_pow_left hbase d₁
      _ = (2 * c₂ + 1) ^ d₁ * ((n + 1) ^ d₂) ^ d₁ := Nat.mul_pow _ _ d₁
      _ = (2 * c₂ + 1) ^ d₁ * (n + 1) ^ (d₁ * d₂) := by rw [← Nat.pow_mul, Nat.mul_comm d₂ d₁]
  have hmul : c₁ * (polyBound c₂ d₂ n + 1) ^ d₁ ≤
      (c₁ * (2 * c₂ + 1) ^ d₁) * (n + 1) ^ (d₁ * d₂) := by
    have := Nat.mul_le_mul_left c₁ hpow; linarith
  have hc1 : c₁ ≤ c₁ * (n + 1) ^ (d₁ * d₂) :=
    Nat.le_mul_of_pos_right c₁ (Nat.one_le_pow _ _ (Nat.succ_pos n))
  have hdist : (c₁ * (2 * c₂ + 1) ^ d₁ + c₁) * (n + 1) ^ (d₁ * d₂) =
      (c₁ * (2 * c₂ + 1) ^ d₁) * (n + 1) ^ (d₁ * d₂) + c₁ * (n + 1) ^ (d₁ * d₂) := by ring
  change c₁ * (polyBound c₂ d₂ n + 1) ^ d₁ + c₁ ≤
    (c₁ * (2 * c₂ + 1) ^ d₁ + c₁) * (n + 1) ^ (d₁ * d₂) + (c₁ * (2 * c₂ + 1) ^ d₁ + c₁)
  omega

/-- Every `n` is bounded by `polyBound 1 1 n`. -/
theorem nat_le_polyBound_one (n : ℕ) : n ≤ polyBound 1 1 n := by
  unfold polyBound; simp; omega

/-! ## Section 2: Prefix-Free Binary Pairing, Word-List Coding, and Delimiter Padding -/

/-- Unary bitstring `1^n`. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- Exact bit-length of `unary n`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := by
  simp [unary]

/-- Number of leading `true` bits of a binary word. -/
def leadOnes (z : Word) : ℕ := (z.takeWhile (fun b => b)).length

/-- Leading ones of `unary n ++ false :: rest` equals `n`. -/
@[simp] theorem leadOnes_unary_false (n : ℕ) (rest : Word) :
    leadOnes (unary n ++ false :: rest) = n := by
  induction n with
  | zero => simp [leadOnes, unary]
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append, leadOnes, List.takeWhile_cons,
      ↓reduceIte, List.length_cons] at ih ⊢
    exact congrArg Nat.succ ih

/-- Self-delimiting binary pairing `pairWord a b = 1^{|a|} 0 a b`. -/
def pairWord (a b : Word) : Word := unary a.length ++ false :: (a ++ b)

/-- First projection of `pairWord` (total on all binary words). -/
def fstWord (z : Word) : Word := (z.drop (leadOnes z + 1)).take (leadOnes z)

/-- Second projection of `pairWord` (total on all binary words). -/
def sndWord (z : Word) : Word := z.drop (2 * leadOnes z + 1)

/-- Exact length of `pairWord a b`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 1 + b.length := by
  simp only [pairWord, List.length_append, unary_length, List.length_cons]
  omega

/-- `fstWord` recovers the first component of `pairWord a b`. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  unfold fstWord pairWord
  rw [leadOnes_unary_false]
  have h1 : unary a.length ++ false :: (a ++ b) = (unary a.length ++ [false]) ++ (a ++ b) := by
    simp [List.append_assoc]
  rw [h1, List.drop_left' (by simp), List.take_left]

/-- `sndWord` recovers the second component of `pairWord a b`. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  unfold sndWord pairWord
  rw [leadOnes_unary_false]
  have h1 : unary a.length ++ false :: (a ++ b) = ((unary a.length ++ [false]) ++ a) ++ b := by
    simp [List.append_assoc]
  rw [h1, List.drop_left' (by simp; omega)]

/-- Injectivity of `pairWord`. -/
theorem pairWord_injective {a₁ b₁ a₂ b₂ : Word}
    (h : pairWord a₁ b₁ = pairWord a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨by simpa using congrArg fstWord h, by simpa using congrArg sndWord h⟩

/-- `fstWord z` never exceeds `z` in length. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  unfold fstWord; simp [List.length_take]

/-- `sndWord z` never exceeds `z` in length. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  unfold sndWord; simp

/-- Right-nested self-delimiting encoding of a list of binary words. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Extracts the `k`-th word from a right-nested `encodeWordList` encoding. -/
def nthWordList : ℕ → Word → Word
  | 0, z => fstWord z
  | k + 1, z => nthWordList k (sndWord z)

/-- `nthWordList k` recovers `ws[k]` from `encodeWordList ws`. -/
theorem nthWordList_encodeWordList :
    ∀ (ws : List Word) (k : ℕ) (hk : k < ws.length),
      nthWordList k (encodeWordList ws) = ws[k]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: _, 0, _ => by simp [nthWordList, encodeWordList]
  | _ :: ws, k + 1, hk => by
    simp only [nthWordList, encodeWordList, sndWord_pairWord, List.getElem_cons_succ]
    exact nthWordList_encodeWordList ws k (Nat.lt_of_succ_lt_succ hk)

/-- Linear length upper bound on `encodeWordList ws` when every entry has length `≤ B`. -/
theorem encodeWordList_length_le (B : ℕ) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length ≤ B) →
      (encodeWordList ws).length ≤ ws.length * (2 * B + 1)
  | [], _ => by simp [encodeWordList]
  | w :: ws, h => by
    have hw := h w (List.mem_cons_self ..)
    have hws := encodeWordList_length_le B ws (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [encodeWordList, pairWord_length, List.length_cons]
    have hmul : (ws.length + 1) * (2 * B + 1) = ws.length * (2 * B + 1) + (2 * B + 1) := by ring
    omega

/-- Left-pads a word `w` with `false` bits followed by a `true` delimiter to exact length `M + 1`
whenever `w.length ≤ M`. -/
def padTo (M : ℕ) (w : Word) : Word :=
  List.replicate (M - w.length) false ++ true :: w

/-- Checks whether a word contains a `true` delimiter bit. -/
def hasPad (u : Word) : Bool := u.any (fun b => b)

/-- Removes leading `false` padding and the first `true` delimiter bit. -/
def unpad (u : Word) : Word := (u.dropWhile (fun b => !b)).tail

/-- Exact length of `padTo M w` whenever `w.length ≤ M`. -/
theorem padTo_length {M : ℕ} {w : Word} (hw : w.length ≤ M) :
    (padTo M w).length = M + 1 := by
  simp only [padTo, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- Every padded word satisfies `hasPad (padTo M w) = true`. -/
@[simp] theorem hasPad_padTo (M : ℕ) (w : Word) : hasPad (padTo M w) = true := by
  simp [hasPad, padTo]

/-- `unpad` exactly inverts `padTo M`. -/
@[simp] theorem unpad_padTo (M : ℕ) (w : Word) : unpad (padTo M w) = w := by
  unfold unpad padTo
  induction (M - w.length) with
  | zero => simp
  | succ k _ => simp [List.replicate_succ]

private theorem dropWhile_length_le {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => Nat.zero_le _
  | a :: as => by
    simp only [List.dropWhile_cons]
    split_ifs
    · exact Nat.le_trans (dropWhile_length_le p as) (Nat.le_succ _)
    · exact le_rfl

/-- `unpad u` never exceeds `u` in length. -/
theorem unpad_length_le (u : Word) : (unpad u).length ≤ u.length := by
  unfold unpad
  have h1 : ((u.dropWhile fun b => !b).tail).length ≤ (u.dropWhile fun b => !b).length := by
    cases u.dropWhile (fun b => !b) <;> simp
  exact le_trans h1 (dropWhile_length_le _ u)

/-- Enumerates all binary words of exact length `n`. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- Membership in `wordsOfLen n` characterizes exact length `n`. -/
theorem mem_wordsOfLen_iff : ∀ (n : ℕ) (w : Word), w ∈ wordsOfLen n ↔ w.length = n
  | 0, w => by cases w <;> simp [wordsOfLen]
  | n + 1, w => by
    cases w with
    | nil => simp [wordsOfLen]
    | cons b ws =>
      cases b <;> simp [wordsOfLen, mem_wordsOfLen_iff n ws]

/-- Exact cardinality `(wordsOfLen n).length = 2 ^ n`. -/
@[simp] theorem wordsOfLen_length : ∀ n : ℕ, (wordsOfLen n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [wordsOfLen, List.length_append, List.length_map, wordsOfLen_length n, Nat.pow_succ]
    omega

/-- `wordsOfLen n` has no duplicate entries. -/
theorem wordsOfLen_nodup : ∀ n : ℕ, (wordsOfLen n).Nodup
  | 0 => by simp [wordsOfLen]
  | n + 1 => by
    have ih := wordsOfLen_nodup n
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro u hu v hv heq
    simp only [List.mem_map] at hu hv
    obtain ⟨_, _, rfl⟩ := hu
    obtain ⟨_, _, rfl⟩ := hv
    cases heq

/-! ## Section 3: Concrete Clocked `OracleProg` and Oracle-Free `WordProg` -/

/-- Primitive unary word operations with explicit linear/polynomial step costs. -/
inductive UnOp : Type where
  -- Prepend bit `b`.
  | push (b : Bool)
  -- Extract leading bit `[headBit u]`.
  | head
  -- Drop leading bit `u.tail`.
  | tail
  -- Emptiness test `[u.isEmpty]`.
  | isNil
  -- Boolean negation `[!headBit u]`.
  | notB
  -- First projection `fstWord u`.
  | fst
  -- Second projection `sndWord u`.
  | snd
  -- Delimiter check `[hasPad u]`.
  | hasPadOp
  -- Strip delimiter padding `unpad u`.
  | unpadOp
  -- Unary polynomial padding `unary (polyBound c d u.length)`.
  | polyPad (c d : ℕ)
  deriving DecidableEq

/-- Semantic evaluation of `UnOp`. -/
def UnOp.eval : UnOp → Word → Word
  | .push b, u => b :: u
  | .head, u => [headBit u]
  | .tail, u => u.tail
  | .isNil, u => [u.isEmpty]
  | .notB, u => [!headBit u]
  | .fst, u => fstWord u
  | .snd, u => sndWord u
  | .hasPadOp, u => [hasPad u]
  | .unpadOp, u => unpad u
  | .polyPad c d, u => unary (polyBound c d u.length)

/-- Explicit step cost of `UnOp` on input `u` (always `≥ 1`). -/
def UnOp.cost : UnOp → Word → ℕ
  | .push _, _ => 1
  | .head, _ => 1
  | .tail, _ => 1
  | .isNil, _ => 1
  | .notB, _ => 1
  | .fst, u => u.length + 1
  | .snd, u => u.length + 1
  | .hasPadOp, u => u.length + 1
  | .unpadOp, u => u.length + 1
  | .polyPad c d, u => polyBound c d u.length + 1

/-- Output length of any `UnOp` is bounded by `u.length + UnOp.cost op u`. -/
theorem UnOp.eval_length_le (op : UnOp) (u : Word) :
    (op.eval u).length ≤ u.length + op.cost u := by
  cases op with
  | push b => simp [UnOp.eval, UnOp.cost]
  | head => simp [UnOp.eval, UnOp.cost]
  | tail =>
    simp only [UnOp.eval, UnOp.cost]
    have : u.tail.length ≤ u.length := by cases u <;> simp
    omega
  | isNil => simp [UnOp.eval, UnOp.cost]
  | notB => simp [UnOp.eval, UnOp.cost]
  | fst =>
    have := fstWord_length_le u
    simp [UnOp.eval, UnOp.cost]; omega
  | snd =>
    have := sndWord_length_le u
    simp [UnOp.eval, UnOp.cost]; omega
  | hasPadOp => simp [UnOp.eval, UnOp.cost]; omega
  | unpadOp =>
    have := unpad_length_le u
    simp [UnOp.eval, UnOp.cost]; omega
  | polyPad c d => simp [UnOp.eval, UnOp.cost]; omega

/-- Every `UnOp` has a polynomial cost bound `polyBound c d u.length`. -/
theorem UnOp.cost_poly (op : UnOp) :
    ∃ c d : ℕ, ∀ u : Word, op.cost u ≤ polyBound c d u.length := by
  cases op with
  | polyPad c d =>
    exact ⟨c + 1, d, fun u => by simpa [UnOp.cost] using polyBound_add_const_le c d 1 u.length⟩
  | _ =>
    refine ⟨2, 1, fun u => ?_⟩
    have h : u.length + 1 ≤ polyBound 2 1 u.length := by
      simpa [one_mul] using linear_le_polyBound 1 1 u.length
    simp only [UnOp.cost]
    omega

/-- Primitive binary word operations with explicit linear step costs. -/
inductive BinOp : Type where
  -- Boolean conjunction `[headBit u && headBit v]`.
  | andB
  -- Boolean disjunction `[headBit u || headBit v]`.
  | orB
  -- Exact word equality `[u == v]`.
  | eq
  -- Exact length equality `[decide (u.length = v.length)]`.
  | eqLen
  -- Length comparison `[decide (u.length ≤ v.length)]`.
  | leLen
  -- Prefix-free pairing `pairWord u v`.
  | pair
  -- Concatenation `u ++ v`.
  | append
  deriving DecidableEq

/-- Semantic evaluation of `BinOp`. -/
def BinOp.eval : BinOp → Word → Word → Word
  | .andB, u, v => [headBit u && headBit v]
  | .orB, u, v => [headBit u || headBit v]
  | .eq, u, v => [u == v]
  | .eqLen, u, v => [decide (u.length = v.length)]
  | .leLen, u, v => [decide (u.length ≤ v.length)]
  | .pair, u, v => pairWord u v
  | .append, u, v => u ++ v

/-- Explicit step cost of `BinOp` on `(u, v)` (always `≥ 1`). -/
def BinOp.cost : BinOp → Word → Word → ℕ
  | .andB, _, _ => 1
  | .orB, _, _ => 1
  | .eq, u, v => u.length + v.length + 1
  | .eqLen, u, v => u.length + v.length + 1
  | .leLen, u, v => u.length + v.length + 1
  | .pair, u, v => 2 * u.length + v.length + 2
  | .append, u, v => u.length + v.length + 1

/-- Output length of any `BinOp` is bounded by `BinOp.cost op u v`. -/
theorem BinOp.eval_length_le (op : BinOp) (u v : Word) :
    (op.eval u v).length ≤ op.cost u v := by
  cases op <;> (simp [BinOp.eval, BinOp.cost]; try omega)

/-- Every `BinOp` cost is at most `2 * u.length + v.length + 2`. -/
theorem BinOp.cost_le (op : BinOp) (u v : Word) :
    op.cost u v ≤ 2 * u.length + v.length + 2 := by
  cases op <;> (simp [BinOp.cost]; try omega)

/-- Concrete 8-constructor clocked oracle program AST over binary words. -/
inductive OracleProg : Type where
  -- Identity: returns input `x`.
  | id : OracleProg
  -- Constant word `w`.
  | const (w : Word) : OracleProg
  -- Primitive unary operation.
  | un (op : UnOp) (p : OracleProg) : OracleProg
  -- Primitive binary operation.
  | bin (op : BinOp) (p q : OracleProg) : OracleProg
  -- Conditional branch on `headBit (c x)`.
  | cond (c t f : OracleProg) : OracleProg
  -- Sequential composition `f (g x)`.
  | comp (f g : OracleProg) : OracleProg
  -- Bounded iteration over bits of `iterP x` from `initP x` via `stepP (pairWord (pairWord x [b]) acc)`.
  | foldBits (iterP initP stepP : OracleProg) : OracleProg
  -- Oracle query `[O (arg x)]`.
  | query (arg : OracleProg) : OracleProg
  deriving DecidableEq

/-- Syntactic predicate asserting that an `OracleProg` contains no `.query` instructions. -/
def OracleProg.isOracleFree : OracleProg → Bool
  | .id | .const _ => true
  | .un _ p => p.isOracleFree
  | .bin _ p q | .comp p q => p.isOracleFree && q.isOracleFree
  | .cond c t f | .foldBits c t f => c.isOracleFree && t.isOracleFree && f.isOracleFree
  | .query _ => false

/-- Guard helper returning `some (res, s, q)` iff `s ≤ bound`. -/
def stepGuard (bound : ℕ) (res : Word) (s q : ℕ) : Option (Word × ℕ × ℕ) :=
  if s ≤ bound then some (res, s, q) else none

/-- Characterization of `stepGuard bound res s q = some (y, s', q')`. -/
theorem stepGuard_eq_some {bound : ℕ} {res y : Word} {s q s' q' : ℕ} :
    stepGuard bound res s q = some (y, s', q') ↔
      s ≤ bound ∧ res = y ∧ s = s' ∧ q = q' := by
  unfold stepGuard
  split_ifs with h
  · simp [h]
  · simp [h]

mutual
  /-- Step-counted, query-counted operational semantics for `OracleProg`.
  Returns `some (output, steps, queries)` when execution halts within `fuel`, else `none`. -/
  def OracleProg.exec (O : Oracle) : ℕ → OracleProg → Word → Option (Word × ℕ × ℕ)
    | 0, _, _ => none
    | fuel + 1, p, x =>
      match p with
      | .id => some (x, 1, 0)
      | .const w => stepGuard (fuel + 1) w (w.length + 1) 0
      | .un op p =>
        match OracleProg.exec O fuel p x with
        | some (u, s, q) => stepGuard (fuel + 1) (op.eval u) (s + op.cost u) q
        | none => none
      | .bin op p q =>
        match OracleProg.exec O fuel p x, OracleProg.exec O fuel q x with
        | some (u, s₁, q₁), some (v, s₂, q₂) =>
          stepGuard (fuel + 1) (op.eval u v) (s₁ + s₂ + op.cost u v) (q₁ + q₂)
        | _, _ => none
      | .cond c t f =>
        match OracleProg.exec O fuel c x with
        | some (u, s₁, q₁) =>
          match OracleProg.exec O fuel (if headBit u then t else f) x with
          | some (v, s₂, q₂) => stepGuard (fuel + 1) v (s₁ + s₂ + 1) (q₁ + q₂)
          | none => none
        | none => none
      | .comp f g =>
        match OracleProg.exec O fuel g x with
        | some (u, s₁, q₁) =>
          match OracleProg.exec O fuel f u with
          | some (v, s₂, q₂) => stepGuard (fuel + 1) v (s₁ + s₂ + 1) (q₁ + q₂)
          | none => none
        | none => none
      | .foldBits iterP initP stepP =>
        match OracleProg.exec O fuel iterP x, OracleProg.exec O fuel initP x with
        | some (iter, s₁, q₁), some (acc0, s₂, q₂) =>
          match OracleProg.execFold O fuel stepP x iter acc0 with
          | some (res, sL, qL) => stepGuard (fuel + 1) res (s₁ + s₂ + sL + 1) (q₁ + q₂ + qL)
          | none => none
        | _, _ => none
      | .query arg =>
        match OracleProg.exec O fuel arg x with
        | some (u, s, q) => stepGuard (fuel + 1) [O u] (s + 1) (q + 1)
        | none => none

  /-- Bounded fold-loop helper for `OracleProg.foldBits`. -/
  def OracleProg.execFold (O : Oracle) (fuel : ℕ) (stepP : OracleProg) (x : Word) :
      Word → Word → Option (Word × ℕ × ℕ)
    | [], acc => some (acc, 0, 0)
    | b :: bs, acc =>
      match OracleProg.exec O fuel stepP (pairWord (pairWord x [b]) acc) with
      | some (acc', s₃, q₃) =>
        match OracleProg.execFold O fuel stepP x bs acc' with
        | some (res, s₄, q₄) =>
          some (res, (pairWord (pairWord x [b]) acc).length + s₃ + 1 + s₄, q₃ + q₄)
        | none => none
      | none => none
end

/-- Step count returned by `OracleProg.exec` never exceeds the fuel budget. -/
theorem OracleProg.exec_steps_le {O : Oracle} {fuel : ℕ} {p : OracleProg} {x y : Word} {s q : ℕ}
    (h : OracleProg.exec O fuel p x = some (y, s, q)) : s ≤ fuel := by
  cases fuel with
  | zero => simp [OracleProg.exec] at h
  | succ f =>
    cases p with
    | id => simp only [OracleProg.exec] at h; cases h; omega
    | const w =>
      simp only [OracleProg.exec] at h
      rcases stepGuard_eq_some.mp h with ⟨hs, _, rfl, _⟩; exact hs
    | un op p =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h
        rcases stepGuard_eq_some.mp h with ⟨hs, _, rfl, _⟩; exact hs
    | bin op p q' =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p x with
      | none => simp [hp] at h
      | some r₁ =>
        cases hq : OracleProg.exec O f q' x with
        | none => simp [hp, hq] at h
        | some r₂ =>
          rcases r₁ with ⟨u, s₁, q₁⟩; rcases r₂ with ⟨v, s₂, q₂⟩
          simp only [hp, hq] at h
          rcases stepGuard_eq_some.mp h with ⟨hs, _, rfl, _⟩; exact hs
    | cond c t f' =>
      simp only [OracleProg.exec] at h
      cases hc : OracleProg.exec O f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hc] at h
        cases hb : OracleProg.exec O f (if headBit u then t else f') x with
        | none => simp [hb] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hb] at h
          rcases stepGuard_eq_some.mp h with ⟨hs, _, rfl, _⟩; exact hs
    | comp f' g =>
      simp only [OracleProg.exec] at h
      cases hg : OracleProg.exec O f g x with
      | none => simp [hg] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hg] at h
        cases hf : OracleProg.exec O f f' u with
        | none => simp [hf] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hf] at h
          rcases stepGuard_eq_some.mp h with ⟨hs, _, rfl, _⟩; exact hs
    | foldBits iterP initP stepP =>
      simp only [OracleProg.exec] at h
      cases hi : OracleProg.exec O f iterP x with
      | none => simp [hi] at h
      | some r₁ =>
        cases h0 : OracleProg.exec O f initP x with
        | none => simp [hi, h0] at h
        | some r₂ =>
          rcases r₁ with ⟨iter, s₁, q₁⟩; rcases r₂ with ⟨acc0, s₂, q₂⟩
          simp only [hi, h0] at h
          cases hl : OracleProg.execFold O f stepP x iter acc0 with
          | none => simp [hl] at h
          | some r₃ =>
            rcases r₃ with ⟨res, sL, qL⟩; simp only [hl] at h
            rcases stepGuard_eq_some.mp h with ⟨hs, _, rfl, _⟩; exact hs
    | query arg =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f arg x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h
        rcases stepGuard_eq_some.mp h with ⟨hs, _, rfl, _⟩; exact hs

/-- Fuel monotonicity of `OracleProg.exec`: increasing fuel preserves any halting result. -/
theorem OracleProg.exec_mono {O : Oracle} {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂) :
    ∀ {p : OracleProg} {x y : Word} {s q : ℕ},
      OracleProg.exec O f₁ p x = some (y, s, q) →
      OracleProg.exec O f₂ p x = some (y, s, q) := by
  induction f₁ generalizing f₂ with
  | zero => intro _ _ _ _ _ h; simp [OracleProg.exec] at h
  | succ f₁ ih =>
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      have ihFold : ∀ (stepP : OracleProg) (x iter acc res : Word) (s q : ℕ),
          OracleProg.execFold O f₁ stepP x iter acc = some (res, s, q) →
          OracleProg.execFold O f₂ stepP x iter acc = some (res, s, q) := by
        intro stepP x iter
        induction iter with
        | nil => intro acc res s q h; simp [OracleProg.execFold] at h ⊢; exact h
        | cons b bs ihb =>
          intro acc res s q h
          unfold OracleProg.execFold at h ⊢
          cases hs : OracleProg.exec O f₁ stepP (pairWord (pairWord x [b]) acc) with
          | none => simp [hs] at h
          | some r₁ =>
            rcases r₁ with ⟨acc', s₃, q₃⟩
            rw [ih hle' hs]; simp only [hs] at h ⊢
            cases hl : OracleProg.execFold O f₁ stepP x bs acc' with
            | none => simp [hl] at h
            | some r₂ =>
              rcases r₂ with ⟨res', s₄, q₄⟩
              rw [ihb acc' res' s₄ q₄ hl]; simp only [hl] at h ⊢
              exact h
      intro p x y s q h
      cases p with
      | id => simp only [OracleProg.exec] at h ⊢; exact h
      | const w =>
        simp only [OracleProg.exec] at h ⊢
        rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
        exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
      | un op p =>
        simp only [OracleProg.exec] at h ⊢
        cases hp : OracleProg.exec O f₁ p x with
        | none => simp [hp] at h
        | some r =>
          rcases r with ⟨u, s₁, q₁⟩
          rw [ih hle' hp]; simp only [hp] at h ⊢
          rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
          exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
      | bin op p q' =>
        simp only [OracleProg.exec] at h ⊢
        cases hp : OracleProg.exec O f₁ p x with
        | none => simp [hp] at h
        | some r₁ =>
          cases hq : OracleProg.exec O f₁ q' x with
          | none => simp [hp, hq] at h
          | some r₂ =>
            rcases r₁ with ⟨u, s₁, q₁⟩; rcases r₂ with ⟨v, s₂, q₂⟩
            rw [ih hle' hp, ih hle' hq]; simp only [hp, hq] at h ⊢
            rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
            exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
      | cond c t f' =>
        simp only [OracleProg.exec] at h ⊢
        cases hc : OracleProg.exec O f₁ c x with
        | none => simp [hc] at h
        | some r₁ =>
          rcases r₁ with ⟨u, s₁, q₁⟩
          rw [ih hle' hc]; simp only [hc] at h ⊢
          cases hb : OracleProg.exec O f₁ (if headBit u then t else f') x with
          | none => simp [hb] at h
          | some r₂ =>
            rcases r₂ with ⟨v, s₂, q₂⟩
            rw [ih hle' hb]; simp only [hb] at h ⊢
            rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
            exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
      | comp f' g =>
        simp only [OracleProg.exec] at h ⊢
        cases hg : OracleProg.exec O f₁ g x with
        | none => simp [hg] at h
        | some r₁ =>
          rcases r₁ with ⟨u, s₁, q₁⟩
          rw [ih hle' hg]; simp only [hg] at h ⊢
          cases hf : OracleProg.exec O f₁ f' u with
          | none => simp [hf] at h
          | some r₂ =>
            rcases r₂ with ⟨v, s₂, q₂⟩
            rw [ih hle' hf]; simp only [hf] at h ⊢
            rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
            exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
      | foldBits iterP initP stepP =>
        simp only [OracleProg.exec] at h ⊢
        cases hi : OracleProg.exec O f₁ iterP x with
        | none => simp [hi] at h
        | some r₁ =>
          cases h0 : OracleProg.exec O f₁ initP x with
          | none => simp [hi, h0] at h
          | some r₂ =>
            rcases r₁ with ⟨iter, s₁, q₁⟩; rcases r₂ with ⟨acc0, s₂, q₂⟩
            rw [ih hle' hi, ih hle' h0]; simp only [hi, h0] at h ⊢
            cases hl : OracleProg.execFold O f₁ stepP x iter acc0 with
            | none => simp [hl] at h
            | some r₃ =>
              rcases r₃ with ⟨res, sL, qL⟩
              rw [ihFold stepP x iter acc0 res sL qL hl]; simp only [hl] at h ⊢
              rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
              exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
      | query arg =>
        simp only [OracleProg.exec] at h ⊢
        cases hp : OracleProg.exec O f₁ arg x with
        | none => simp [hp] at h
        | some r =>
          rcases r with ⟨u, s₁, q₁⟩
          rw [ih hle' hp]; simp only [hp] at h ⊢
          rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
          exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩

/-- Determinism of `OracleProg.exec` across arbitrary fuel budgets. -/
theorem OracleProg.exec_det {O : Oracle} {f₁ f₂ : ℕ} {p : OracleProg} {x y₁ y₂ : Word}
    {s₁ s₂ q₁ q₂ : ℕ}
    (h₁ : OracleProg.exec O f₁ p x = some (y₁, s₁, q₁))
    (h₂ : OracleProg.exec O f₂ p x = some (y₂, s₂, q₂)) :
    y₁ = y₂ ∧ s₁ = s₂ ∧ q₁ = q₂ := by
  have hm₁ := OracleProg.exec_mono (Nat.le_max_left f₁ f₂) h₁
  have hm₂ := OracleProg.exec_mono (Nat.le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂; cases hm₂; exact ⟨rfl, rfl, rfl⟩

/-- Automatic output-length bound: `y.length ≤ x.length + steps` for every halting run. -/
theorem OracleProg.exec_output_len_le {O : Oracle} :
    ∀ {fuel : ℕ} {p : OracleProg} {x y : Word} {s q : ℕ},
      OracleProg.exec O fuel p x = some (y, s, q) → y.length ≤ x.length + s := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [OracleProg.exec] at h
  | succ f ih =>
    have ihFold : ∀ (stepP : OracleProg) (x iter acc res : Word) (s q : ℕ),
        OracleProg.execFold O f stepP x iter acc = some (res, s, q) →
        res.length ≤ acc.length + s := by
      intro stepP x iter
      induction iter with
      | nil => intro acc res s q h; simp only [OracleProg.execFold] at h; cases h; omega
      | cons b bs ihb =>
        intro acc res s q h
        unfold OracleProg.execFold at h
        cases hs : OracleProg.exec O f stepP (pairWord (pairWord x [b]) acc) with
        | none => simp [hs] at h
        | some r₁ =>
          rcases r₁ with ⟨acc', s₃, q₃⟩; simp only [hs] at h
          cases hl : OracleProg.execFold O f stepP x bs acc' with
          | none => simp [hl] at h
          | some r₂ =>
            rcases r₂ with ⟨res', s₄, q₄⟩; simp only [hl] at h
            have h1 := ih hs; have h2 := ihb acc' res' s₄ q₄ hl
            cases h; omega
    intro p x y s q h
    cases p with
    | id => simp only [OracleProg.exec] at h; cases h; omega
    | const w =>
      simp only [OracleProg.exec] at h
      rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩; omega
    | un op p =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h
        rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
        have h1 := ih hp; have h2 := op.eval_length_le u; omega
    | bin op p q' =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p x with
      | none => simp [hp] at h
      | some r₁ =>
        cases hq : OracleProg.exec O f q' x with
        | none => simp [hp, hq] at h
        | some r₂ =>
          rcases r₁ with ⟨u, s₁, q₁⟩; rcases r₂ with ⟨v, s₂, q₂⟩
          simp only [hp, hq] at h
          rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
          have h2 := op.eval_length_le u v; omega
    | cond c t f' =>
      simp only [OracleProg.exec] at h
      cases hc : OracleProg.exec O f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hc] at h
        cases hb : OracleProg.exec O f (if headBit u then t else f') x with
        | none => simp [hb] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hb] at h
          rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
          have := ih hb; omega
    | comp f' g =>
      simp only [OracleProg.exec] at h
      cases hg : OracleProg.exec O f g x with
      | none => simp [hg] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hg] at h
        cases hf : OracleProg.exec O f f' u with
        | none => simp [hf] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hf] at h
          rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
          have h1 := ih hg; have h2 := ih hf; omega
    | foldBits iterP initP stepP =>
      simp only [OracleProg.exec] at h
      cases hi : OracleProg.exec O f iterP x with
      | none => simp [hi] at h
      | some r₁ =>
        cases h0 : OracleProg.exec O f initP x with
        | none => simp [hi, h0] at h
        | some r₂ =>
          rcases r₁ with ⟨iter, s₁, q₁⟩; rcases r₂ with ⟨acc0, s₂, q₂⟩
          simp only [hi, h0] at h
          cases hl : OracleProg.execFold O f stepP x iter acc0 with
          | none => simp [hl] at h
          | some r₃ =>
            rcases r₃ with ⟨res, sL, qL⟩; simp only [hl] at h
            rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
            have h2 := ih h0; have h3 := ihFold stepP x iter acc0 res sL qL hl; omega
    | query arg =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f arg x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h
        rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩; simp; omega

/-- Query count returned by `OracleProg.exec` never exceeds the step count. -/
theorem OracleProg.exec_queries_le_steps {O : Oracle} :
    ∀ {fuel : ℕ} {p : OracleProg} {x y : Word} {s q : ℕ},
      OracleProg.exec O fuel p x = some (y, s, q) → q ≤ s := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [OracleProg.exec] at h
  | succ f ih =>
    have ihFold : ∀ (stepP : OracleProg) (x iter acc res : Word) (s q : ℕ),
        OracleProg.execFold O f stepP x iter acc = some (res, s, q) → q ≤ s := by
      intro stepP x iter
      induction iter with
      | nil => intro acc res s q h; simp only [OracleProg.execFold] at h; cases h; omega
      | cons b bs ihb =>
        intro acc res s q h
        unfold OracleProg.execFold at h
        cases hs : OracleProg.exec O f stepP (pairWord (pairWord x [b]) acc) with
        | none => simp [hs] at h
        | some r₁ =>
          rcases r₁ with ⟨acc', s₃, q₃⟩; simp only [hs] at h
          cases hl : OracleProg.execFold O f stepP x bs acc' with
          | none => simp [hl] at h
          | some r₂ =>
            rcases r₂ with ⟨res', s₄, q₄⟩; simp only [hl] at h
            have h1 := ih hs; have h2 := ihb acc' res' s₄ q₄ hl
            cases h; omega
    intro p x y s q h
    cases p with
    | id => simp only [OracleProg.exec] at h; cases h; omega
    | const w =>
      simp only [OracleProg.exec] at h
      rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩; omega
    | un op p =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h
        rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
        have := ih hp; omega
    | bin op p q' =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p x with
      | none => simp [hp] at h
      | some r₁ =>
        cases hq : OracleProg.exec O f q' x with
        | none => simp [hp, hq] at h
        | some r₂ =>
          rcases r₁ with ⟨u, s₁, q₁⟩; rcases r₂ with ⟨v, s₂, q₂⟩
          simp only [hp, hq] at h
          rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
          have h1 := ih hp; have h2 := ih hq; omega
    | cond c t f' =>
      simp only [OracleProg.exec] at h
      cases hc : OracleProg.exec O f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hc] at h
        cases hb : OracleProg.exec O f (if headBit u then t else f') x with
        | none => simp [hb] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hb] at h
          rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
          have h1 := ih hc; have h2 := ih hb; omega
    | comp f' g =>
      simp only [OracleProg.exec] at h
      cases hg : OracleProg.exec O f g x with
      | none => simp [hg] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hg] at h
        cases hf : OracleProg.exec O f f' u with
        | none => simp [hf] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hf] at h
          rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
          have h1 := ih hg; have h2 := ih hf; omega
    | foldBits iterP initP stepP =>
      simp only [OracleProg.exec] at h
      cases hi : OracleProg.exec O f iterP x with
      | none => simp [hi] at h
      | some r₁ =>
        cases h0 : OracleProg.exec O f initP x with
        | none => simp [hi, h0] at h
        | some r₂ =>
          rcases r₁ with ⟨iter, s₁, q₁⟩; rcases r₂ with ⟨acc0, s₂, q₂⟩
          simp only [hi, h0] at h
          cases hl : OracleProg.execFold O f stepP x iter acc0 with
          | none => simp [hl] at h
          | some r₃ =>
            rcases r₃ with ⟨res, sL, qL⟩; simp only [hl] at h
            rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
            have h1 := ih hi; have h2 := ih h0; have h3 := ihFold stepP x iter acc0 res sL qL hl
            omega
    | query arg =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f arg x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h
        rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
        have := ih hp; omega

/-- Oracle-free programs execute identically under every oracle and issue `0` queries. -/
theorem OracleProg.exec_oracleFree_indep (O₁ O₂ : Oracle) :
    ∀ {fuel : ℕ} {p : OracleProg} (_ : p.isOracleFree = true) {x : Word},
      OracleProg.exec O₁ fuel p x = OracleProg.exec O₂ fuel p x ∧
      (∀ y s q, OracleProg.exec O₁ fuel p x = some (y, s, q) → q = 0) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact ⟨by simp [OracleProg.exec], fun _ _ _ h => by simp [OracleProg.exec] at h⟩
  | succ f ih =>
    have ihFold : ∀ (stepP : OracleProg) (_ : stepP.isOracleFree = true) (x iter acc : Word),
        OracleProg.execFold O₁ f stepP x iter acc = OracleProg.execFold O₂ f stepP x iter acc ∧
        (∀ res s q, OracleProg.execFold O₁ f stepP x iter acc = some (res, s, q) → q = 0) := by
      intro stepP hfree x iter
      induction iter with
      | nil =>
        intro acc
        exact ⟨by simp [OracleProg.execFold], fun _ _ _ h => by
          simp only [OracleProg.execFold, Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.2.symm⟩
      | cons b bs ihb =>
        intro acc
        have hstep := ih hfree (x := pairWord (pairWord x [b]) acc)
        constructor
        · unfold OracleProg.execFold
          rw [← hstep.1]
          cases hs : OracleProg.exec O₁ f stepP (pairWord (pairWord x [b]) acc) with
          | none => rfl
          | some r₁ =>
            rcases r₁ with ⟨acc', s₃, q₃⟩
            dsimp only
            rw [(ihb acc').1]
        · intro res s q h
          unfold OracleProg.execFold at h
          cases hs : OracleProg.exec O₁ f stepP (pairWord (pairWord x [b]) acc) with
          | none => simp [hs] at h
          | some r₁ =>
            rcases r₁ with ⟨acc', s₃, q₃⟩; simp only [hs] at h
            have hq3 := hstep.2 acc' s₃ q₃ hs
            have hrec := ihb acc'
            cases hl : OracleProg.execFold O₁ f stepP x bs acc' with
            | none => simp [hl] at h
            | some r₂ =>
              rcases r₂ with ⟨res', s₄, q₄⟩; simp only [hl] at h
              have hq4 := hrec.2 res' s₄ q₄ hl
              cases h; omega
    intro p hfree x
    cases p with
    | id => exact ⟨by simp [OracleProg.exec], fun _ _ _ h => by simp only [OracleProg.exec] at h; cases h; rfl⟩
    | const w =>
      refine ⟨by simp [OracleProg.exec], fun y s q h => ?_⟩
      simp only [OracleProg.exec] at h
      rcases stepGuard_eq_some.mp h with ⟨_, _, _, rfl⟩; rfl
    | query _ => simp [OracleProg.isOracleFree] at hfree
    | un op p =>
      simp only [OracleProg.isOracleFree] at hfree
      have hp := ih hfree (x := x)
      constructor
      · simp only [OracleProg.exec, hp.1]
      · intro y s q h
        simp only [OracleProg.exec] at h
        cases hr : OracleProg.exec O₁ f p x with
        | none => simp [hr] at h
        | some r =>
          rcases r with ⟨u, s₁, q₁⟩; simp only [hr] at h
          rcases stepGuard_eq_some.mp h with ⟨_, _, _, rfl⟩
          exact hp.2 u s₁ q₁ hr
    | bin op p q' =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hfree
      have hp := ih hfree.1 (x := x); have hq := ih hfree.2 (x := x)
      constructor
      · simp only [OracleProg.exec, hp.1, hq.1]
      · intro y s q'' h
        simp only [OracleProg.exec] at h
        cases hr₁ : OracleProg.exec O₁ f p x with
        | none => simp [hr₁] at h
        | some r₁ =>
          cases hr₂ : OracleProg.exec O₁ f q' x with
          | none => simp [hr₁, hr₂] at h
          | some r₂ =>
            rcases r₁ with ⟨u, s₁, q₁⟩; rcases r₂ with ⟨v, s₂, q₂⟩
            simp only [hr₁, hr₂] at h
            rcases stepGuard_eq_some.mp h with ⟨_, _, _, rfl⟩
            rw [hp.2 _ _ _ hr₁, hq.2 _ _ _ hr₂]
    | cond c t f' =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hfree
      have hc := ih hfree.1.1 (x := x)
      constructor
      · simp only [OracleProg.exec, ← hc.1]
        cases hr₁ : OracleProg.exec O₁ f c x with
        | none => rfl
        | some r₁ =>
          rcases r₁ with ⟨u, s₁, q₁⟩
          have hbfree : (if headBit u then t else f').isOracleFree = true := by
            split_ifs <;> [exact hfree.1.2; exact hfree.2]
          dsimp only
          rw [(ih hbfree (x := x)).1]
      · intro y s q'' h
        simp only [OracleProg.exec] at h
        cases hr₁ : OracleProg.exec O₁ f c x with
        | none => simp [hr₁] at h
        | some r₁ =>
          rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hr₁] at h
          have hbfree : (if headBit u then t else f').isOracleFree = true := by
            split_ifs <;> [exact hfree.1.2; exact hfree.2]
          have hb := ih hbfree (x := x)
          cases hr₂ : OracleProg.exec O₁ f (if headBit u then t else f') x with
          | none => simp [hr₂] at h
          | some r₂ =>
            rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hr₂] at h
            rcases stepGuard_eq_some.mp h with ⟨_, _, _, rfl⟩
            rw [hc.2 _ _ _ hr₁, hb.2 _ _ _ hr₂]
    | comp f' g =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hfree
      have hg := ih hfree.2 (x := x)
      constructor
      · simp only [OracleProg.exec, ← hg.1]
        cases hr₁ : OracleProg.exec O₁ f g x with
        | none => rfl
        | some r₁ =>
          rcases r₁ with ⟨u, s₁, q₁⟩
          dsimp only
          rw [(ih hfree.1 (x := u)).1]
      · intro y s q'' h
        simp only [OracleProg.exec] at h
        cases hr₁ : OracleProg.exec O₁ f g x with
        | none => simp [hr₁] at h
        | some r₁ =>
          rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hr₁] at h
          have hf := ih hfree.1 (x := u)
          cases hr₂ : OracleProg.exec O₁ f f' u with
          | none => simp [hr₂] at h
          | some r₂ =>
            rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hr₂] at h
            rcases stepGuard_eq_some.mp h with ⟨_, _, _, rfl⟩
            rw [hg.2 _ _ _ hr₁, hf.2 _ _ _ hr₂]
    | foldBits iterP initP stepP =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hfree
      have hi := ih hfree.1.1 (x := x); have h0 := ih hfree.1.2 (x := x)
      constructor
      · simp only [OracleProg.exec, ← hi.1, ← h0.1]
        cases hr₁ : OracleProg.exec O₁ f iterP x with
        | none => rfl
        | some r₁ =>
          cases hr₂ : OracleProg.exec O₁ f initP x with
          | none => rfl
          | some r₂ =>
            rcases r₁ with ⟨iter, s₁, q₁⟩; rcases r₂ with ⟨acc0, s₂, q₂⟩
            dsimp only
            rw [(ihFold stepP hfree.2 x iter acc0).1]
      · intro y s q'' h
        simp only [OracleProg.exec] at h
        cases hr₁ : OracleProg.exec O₁ f iterP x with
        | none => simp [hr₁] at h
        | some r₁ =>
          cases hr₂ : OracleProg.exec O₁ f initP x with
          | none => simp [hr₁, hr₂] at h
          | some r₂ =>
            rcases r₁ with ⟨iter, s₁, q₁⟩; rcases r₂ with ⟨acc0, s₂, q₂⟩
            simp only [hr₁, hr₂] at h
            have hl := ihFold stepP hfree.2 x iter acc0
            cases hr₃ : OracleProg.execFold O₁ f stepP x iter acc0 with
            | none => simp [hr₃] at h
            | some r₃ =>
              rcases r₃ with ⟨res, sL, qL⟩; simp only [hr₃] at h
              rcases stepGuard_eq_some.mp h with ⟨_, _, _, rfl⟩
              rw [hi.2 _ _ _ hr₁, h0.2 _ _ _ hr₂, hl.2 _ _ _ hr₃]

/-- The identically-`false` oracle used to execute oracle-free `WordProg`s. -/
def emptyOracle : Oracle := fun _ => false

/-- Concrete oracle-free deterministic word program. -/
structure WordProg : Type where
  -- Underlying program AST.
  prog : OracleProg
  -- Syntactic certificate that no oracle queries occur.
  free : prog.isOracleFree = true

/-- Clocked polynomial-time oracle program halting within `polyBound c d x.length` uniformly
across all oracles `O`. -/
structure PolyOracleProg : Type where
  -- Underlying `OracleProg` AST.
  prog : OracleProg
  -- Polynomial time coefficient.
  c : ℕ
  -- Polynomial time degree.
  d : ℕ
  -- Semantic function computed by `prog` on oracle `O` and input `x`.
  eval : Oracle → Word → Word
  -- Uniform polynomial clock proof valid for every oracle `O` and every input `x`.
  halts : ∀ (O : Oracle) (x : Word),
    ∃ s q, OracleProg.exec O (polyBound c d x.length) prog x = some (eval O x, s, q)

/-- Acceptance predicate of a `PolyOracleProg` relative to oracle `O`. -/
def PolyOracleProg.accepts (M : PolyOracleProg) (O : Oracle) (x : Word) : Prop :=
  headBit (M.eval O x) = true

/-- Boolean decider view of a `PolyOracleProg` relative to oracle `O`. -/
def PolyOracleProg.decide (M : PolyOracleProg) (O : Oracle) (x : Word) : Bool :=
  headBit (M.eval O x)

/-- Query-count upper bound predicate for a `PolyOracleProg`. -/
def PolyOracleProg.queriesLe (M : PolyOracleProg) (K : ℕ → ℕ) : Prop :=
  ∀ (O : Oracle) (x : Word) (s q : ℕ),
    OracleProg.exec O (polyBound M.c M.d x.length) M.prog x = some (M.eval O x, s, q) →
    q ≤ K x.length

/-- Output length of any `PolyOracleProg` is bounded by `x.length + polyBound M.c M.d x.length`. -/
theorem PolyOracleProg.eval_length_le (M : PolyOracleProg) (O : Oracle) (x : Word) :
    (M.eval O x).length ≤ x.length + polyBound M.c M.d x.length := by
  obtain ⟨s, q, h⟩ := M.halts O x
  have h1 := OracleProg.exec_output_len_le h
  have h2 := OracleProg.exec_steps_le h
  omega

/-- Output length of any `PolyOracleProg` is bounded by a single `polyBound`. -/
theorem PolyOracleProg.eval_length_poly (M : PolyOracleProg) (O : Oracle) (x : Word) :
    (M.eval O x).length ≤ polyBound (M.c + 1) (max M.d 1) x.length := by
  have h1 := M.eval_length_le O x
  have h2 := polyBound_add_le 1 1 M.c M.d x.length
  have h3 := nat_le_polyBound_one x.length
  have h4 : polyBound (1 + M.c) (max 1 M.d) x.length = polyBound (M.c + 1) (max M.d 1) x.length := by
    rw [Nat.add_comm 1 M.c, Nat.max_comm 1 M.d]
  omega

/-- Clocked polynomial-time oracle-free deterministic word program. -/
structure PolyWordProg : Type where
  -- Underlying `PolyOracleProg`.
  toOracle : PolyOracleProg
  -- Syntactic oracle-freedom certificate.
  free : toOracle.prog.isOracleFree = true

/-- Underlying `WordProg` of a `PolyWordProg`. -/
def PolyWordProg.wprog (P : PolyWordProg) : WordProg := ⟨P.toOracle.prog, P.free⟩

/-- Semantic output of a `PolyWordProg` (oracle-independent). -/
def PolyWordProg.eval (P : PolyWordProg) (x : Word) : Word := P.toOracle.eval emptyOracle x

/-- Acceptance predicate of a `PolyWordProg`. -/
def PolyWordProg.accepts (P : PolyWordProg) (x : Word) : Prop := headBit (P.eval x) = true

/-- Boolean decider view of a `PolyWordProg`. -/
def PolyWordProg.decide (P : PolyWordProg) (x : Word) : Bool := headBit (P.eval x)

/-- Oracle independence of `PolyWordProg.toOracle.eval`. -/
@[simp] theorem PolyWordProg.toOracle_eval (P : PolyWordProg) (O : Oracle) (x : Word) :
    P.toOracle.eval O x = P.eval x := by
  obtain ⟨s₁, q₁, h₁⟩ := P.toOracle.halts emptyOracle x
  obtain ⟨s₂, q₂, h₂⟩ := P.toOracle.halts O x
  have hind := (OracleProg.exec_oracleFree_indep emptyOracle O P.free
    (fuel := polyBound P.toOracle.c P.toOracle.d x.length) (x := x)).1
  rw [hind] at h₁
  exact (OracleProg.exec_det h₂ h₁).1

/-- Polynomial output-length bound for `PolyWordProg`. -/
theorem PolyWordProg.eval_length_le (P : PolyWordProg) (x : Word) :
    (P.eval x).length ≤ x.length + polyBound P.toOracle.c P.toOracle.d x.length :=
  P.toOracle.eval_length_le emptyOracle x

/-- Single-`polyBound` output-length bound for `PolyWordProg`. -/
theorem PolyWordProg.eval_length_poly (P : PolyWordProg) (x : Word) :
    (P.eval x).length ≤ polyBound (P.toOracle.c + 1) (max P.toOracle.d 1) x.length :=
  P.toOracle.eval_length_poly emptyOracle x

/-- Non-vacuity separation: no `PolyWordProg` computes an exponentially long output `1^{2^{|x|}}`. -/
theorem no_polyWordProg_exp_output :
    ¬ ∃ P : PolyWordProg, ∀ x : Word, P.eval x = unary (2 ^ x.length) := by
  rintro ⟨P, hP⟩
  have h2m : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k'
      · decide
      · have hk := ih (by omega)
        rw [Nat.pow_succ]; omega
  set c := P.toOracle.c
  set d := P.toOracle.d
  set r : ℕ := 2 * (c + 2) + d + 2
  set n : ℕ := 2 ^ (2 * r)
  have hr6 : 6 ≤ r := by omega
  have h2r : 2 * r ≤ 2 ^ r := h2m r (by omega)
  have h4r : 4 * r * r ≤ n := by
    have hmul := Nat.mul_le_mul h2r h2r
    have hpow : 2 ^ r * 2 ^ r = n := by
      show 2 ^ r * 2 ^ r = 2 ^ (2 * r)
      rw [← Nat.pow_add, two_mul]
    nlinarith
  have hd_le : d + 2 ≤ r := by omega
  have h_exp_lt : r + (2 * r + 1) * d < n := by nlinarith
  have h_n1_le : n + 1 ≤ 2 ^ (2 * r + 1) := by
    have : 1 ≤ n := Nat.one_le_pow _ _ (by omega)
    rw [Nat.pow_succ]; omega
  have h_pow_le : (n + 1) ^ d ≤ 2 ^ ((2 * r + 1) * d) := by
    calc (n + 1) ^ d
        ≤ (2 ^ (2 * r + 1)) ^ d := Nat.pow_le_pow_left h_n1_le d
      _ = 2 ^ ((2 * r + 1) * d) := (Nat.pow_mul 2 (2 * r + 1) d).symm
  have h_c_lt : 2 * (c + 2) < 2 ^ r := by
    have : 2 * (c + 2) < 2 * r := by omega
    omega
  have h_rhs_lt : 2 * (c + 2) * (n + 1) ^ d < 2 ^ n := by
    have h1 : 2 * (c + 2) * (n + 1) ^ d < 2 ^ r * 2 ^ ((2 * r + 1) * d) := by
      have hpos : 0 < (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos n)
      calc 2 * (c + 2) * (n + 1) ^ d
          < 2 ^ r * (n + 1) ^ d := Nat.mul_lt_mul_of_pos_right h_c_lt hpos
        _ ≤ 2 ^ r * 2 ^ ((2 * r + 1) * d) := Nat.mul_le_mul_left _ h_pow_le
    rw [← Nat.pow_add] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (le_of_lt h_exp_lt))
  have hlen : 2 ^ n ≤ n + polyBound c d n := by
    have h0 := P.eval_length_le (unary n)
    rw [hP (unary n), unary_length, unary_length] at h0
    exact h0
  have hpb := polyBound_le_two_mul c d n
  rcases hd : d with _ | d'
  · rw [hd] at hlen hpb h_rhs_lt
    simp only [pow_zero, mul_one] at hlen hpb h_rhs_lt
    have h2n : 2 * n ≤ 2 ^ n := h2m n (by nlinarith)
    have h2c_lt : 2 * c < n := by
      have : 2 * c < r := by omega
      nlinarith
    omega
  · rw [hd] at hlen hpb h_rhs_lt
    have h1 : n + 1 ≤ (n + 1) ^ (d' + 1) := Nat.le_self_pow (Nat.succ_ne_zero d') (n + 1)
    have hsum : n + polyBound c (d' + 1) n ≤ 2 * (c + 2) * (n + 1) ^ (d' + 1) := by nlinarith
    omega

/-! ## Section 3b: `PolyOracleProg` / `PolyWordProg` Combinators and Context-Passing Oracle Inlining -/

/-- Extensional replacement of the semantic function of a `PolyOracleProg`. -/
def PolyOracleProg.ofEq (M : PolyOracleProg) (f : Oracle → Word → Word)
    (heq : ∀ O x, M.eval O x = f O x) : PolyOracleProg where
  prog := M.prog
  c := M.c
  d := M.d
  eval := f
  halts := fun O x => by rw [← heq O x]; exact M.halts O x

/-- Identity `PolyOracleProg`. -/
def PolyOracleProg.id : PolyOracleProg where
  prog := .id
  c := 1
  d := 0
  eval := fun _ x => x
  halts := fun _ x => ⟨1, 0, by simp [polyBound, OracleProg.exec]⟩

/-- Constant `PolyOracleProg`. -/
def PolyOracleProg.const (w : Word) : PolyOracleProg where
  prog := .const w
  c := w.length + 1
  d := 0
  eval := fun _ _ => w
  halts := fun _ x => ⟨w.length + 1, 0, by
    have h1 : 1 ≤ polyBound (w.length + 1) 0 x.length := by unfold polyBound; simp; omega
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le' h1
    rw [hf]; simp only [OracleProg.exec]
    exact stepGuard_eq_some.mpr ⟨by unfold polyBound at hf; simp at hf; omega, rfl, rfl, rfl⟩⟩

/-- Unary operation combinator on `PolyOracleProg`. -/
def PolyOracleProg.un (op : UnOp) (M : PolyOracleProg) : PolyOracleProg :=
  let cU := match op with | .polyPad c _ => c + 1 | _ => 2
  let dU := match op with | .polyPad _ d => d | _ => 1
  let cL := M.c + 1
  let dL := max M.d 1
  let cComp := cU * (2 * cL + 1) ^ dU + cU
  let dComp := dU * dL
  { prog := .un op M.prog
    c := M.c + cComp + 1
    d := max M.d dComp
    eval := fun O x => op.eval (M.eval O x)
    halts := fun O x => by
      obtain ⟨s, q, hM⟩ := M.halts O x
      have hs : s ≤ polyBound M.c M.d x.length := OracleProg.exec_steps_le hM
      have hlen : (M.eval O x).length ≤ polyBound cL dL x.length := M.eval_length_poly O x
      have hcostU : op.cost (M.eval O x) ≤ polyBound cU dU (M.eval O x).length := by
        cases op with
        | polyPad c d =>
          simpa [UnOp.cost, cU, dU] using polyBound_add_const_le c d 1 (M.eval O x).length
        | _ =>
          have h : (M.eval O x).length + 1 ≤ polyBound 2 1 (M.eval O x).length := by
            simpa [one_mul] using linear_le_polyBound 1 1 (M.eval O x).length
          simp only [UnOp.cost, cU, dU]
          omega
      have hcost : op.cost (M.eval O x) ≤ polyBound cComp dComp x.length :=
        le_trans hcostU (le_trans (polyBound_mono_n cU dU hlen) (polyBound_comp_le cU dU cL dL x.length))
      have hsum : polyBound M.c M.d x.length + polyBound cComp dComp x.length + 1 ≤
          polyBound (M.c + cComp + 1) (max M.d dComp) x.length := by
        have h1 := polyBound_add_le M.c M.d cComp dComp x.length
        have h2 := polyBound_add_const_le (M.c + cComp) (max M.d dComp) 1 x.length
        omega
      have hpos : 1 ≤ polyBound (M.c + cComp + 1) (max M.d dComp) x.length := by omega
      obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le' hpos
      have hm : polyBound M.c M.d x.length ≤ f := by omega
      refine ⟨s + op.cost (M.eval O x), q, ?_⟩
      rw [hf]; simp only [OracleProg.exec, OracleProg.exec_mono hm hM]
      exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩ }

/-- Binary operation combinator on `PolyOracleProg`. -/
def PolyOracleProg.bin (op : BinOp) (M₁ M₂ : PolyOracleProg) : PolyOracleProg :=
  let c₁ := M₁.c + 1; let d₁ := max M₁.d 1
  let c₂ := M₂.c + 1; let d₂ := max M₂.d 1
  let cTot := M₁.c + M₂.c + 2 * c₁ + c₂ + 3
  let dTot := max (max M₁.d M₂.d) (max d₁ d₂)
  { prog := .bin op M₁.prog M₂.prog
    c := cTot
    d := dTot
    eval := fun O x => op.eval (M₁.eval O x) (M₂.eval O x)
    halts := fun O x => by
      obtain ⟨s₁, q₁, h₁⟩ := M₁.halts O x
      obtain ⟨s₂, q₂, h₂⟩ := M₂.halts O x
      have hs₁ := OracleProg.exec_steps_le h₁
      have hs₂ := OracleProg.exec_steps_le h₂
      have hl₁ : (M₁.eval O x).length ≤ polyBound c₁ d₁ x.length := M₁.eval_length_poly O x
      have hl₂ : (M₂.eval O x).length ≤ polyBound c₂ d₂ x.length := M₂.eval_length_poly O x
      have hcost := op.cost_le (M₁.eval O x) (M₂.eval O x)
      have hbM1 : polyBound M₁.c M₁.d x.length ≤ polyBound M₁.c dTot x.length :=
        polyBound_mono le_rfl (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl
      have hbM2 : polyBound M₂.c M₂.d x.length ≤ polyBound M₂.c dTot x.length :=
        polyBound_mono le_rfl (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl
      have hbL1 : polyBound c₁ d₁ x.length ≤ polyBound c₁ dTot x.length :=
        polyBound_mono le_rfl (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl
      have hbL2 : polyBound c₂ d₂ x.length ≤ polyBound c₂ dTot x.length :=
        polyBound_mono le_rfl (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl
      have htot : polyBound M₁.c dTot x.length + polyBound M₂.c dTot x.length +
          2 * polyBound c₁ dTot x.length + polyBound c₂ dTot x.length + 3 ≤
          polyBound cTot dTot x.length := by
        unfold polyBound cTot
        have hpow : 1 ≤ (x.length + 1) ^ dTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      have hpos : 1 ≤ polyBound cTot dTot x.length := by omega
      obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le' hpos
      have hm1 : polyBound M₁.c M₁.d x.length ≤ f := by omega
      have hm2 : polyBound M₂.c M₂.d x.length ≤ f := by omega
      refine ⟨s₁ + s₂ + op.cost (M₁.eval O x) (M₂.eval O x), q₁ + q₂, ?_⟩
      rw [hf]; simp only [OracleProg.exec, OracleProg.exec_mono hm1 h₁, OracleProg.exec_mono hm2 h₂]
      exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩ }

/-- Conditional combinator on `PolyOracleProg`. -/
def PolyOracleProg.cond (C T F : PolyOracleProg) : PolyOracleProg :=
  let cTot := C.c + T.c + F.c + 2
  let dTot := max C.d (max T.d F.d)
  { prog := .cond C.prog T.prog F.prog
    c := cTot
    d := dTot
    eval := fun O x => if headBit (C.eval O x) then T.eval O x else F.eval O x
    halts := fun O x => by
      obtain ⟨sc, qc, hc⟩ := C.halts O x
      obtain ⟨st, qt, ht⟩ := T.halts O x
      obtain ⟨sf, qf, hf⟩ := F.halts O x
      have hsc := OracleProg.exec_steps_le hc
      have hst := OracleProg.exec_steps_le ht
      have hsf := OracleProg.exec_steps_le hf
      have hbC : polyBound C.c C.d x.length ≤ polyBound C.c dTot x.length :=
        polyBound_mono le_rfl (le_max_left _ _) le_rfl
      have hbT : polyBound T.c T.d x.length ≤ polyBound T.c dTot x.length :=
        polyBound_mono le_rfl (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl
      have hbF : polyBound F.c F.d x.length ≤ polyBound F.c dTot x.length :=
        polyBound_mono le_rfl (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl
      have htot : polyBound C.c dTot x.length + polyBound T.c dTot x.length +
          polyBound F.c dTot x.length + 2 ≤ polyBound cTot dTot x.length := by
        unfold polyBound cTot
        have hpow : 1 ≤ (x.length + 1) ^ dTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      obtain ⟨f, hff⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ polyBound cTot dTot x.length)
      cases hb : headBit (C.eval O x) with
      | true =>
        refine ⟨sc + st + 1, qc + qt, ?_⟩
        rw [hff]; simp only [OracleProg.exec, OracleProg.exec_mono (by omega : polyBound C.c C.d x.length ≤ f) hc,
          hb, ↓reduceIte, OracleProg.exec_mono (by omega : polyBound T.c T.d x.length ≤ f) ht]
        exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
      | false =>
        refine ⟨sc + sf + 1, qc + qf, ?_⟩
        rw [hff]; simp only [OracleProg.exec, OracleProg.exec_mono (by omega : polyBound C.c C.d x.length ≤ f) hc,
          hb, Bool.false_eq_true, ↓reduceIte, OracleProg.exec_mono (by omega : polyBound F.c F.d x.length ≤ f) hf]
        exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩ }

/-- Composition combinator `F ∘ G` on `PolyOracleProg`. -/
def PolyOracleProg.comp (F G : PolyOracleProg) : PolyOracleProg :=
  let cG := G.c + 1; let dG := max G.d 1
  let cF := F.c * (2 * cG + 1) ^ F.d + F.c
  let dF := F.d * dG
  let cTot := G.c + cF + 2
  let dTot := max G.d dF
  { prog := .comp F.prog G.prog
    c := cTot
    d := dTot
    eval := fun O x => F.eval O (G.eval O x)
    halts := fun O x => by
      obtain ⟨sg, qg, hg⟩ := G.halts O x
      obtain ⟨sf, qf, hf⟩ := F.halts O (G.eval O x)
      have hsg := OracleProg.exec_steps_le hg
      have hsf := OracleProg.exec_steps_le hf
      have hlenG := G.eval_length_poly O x
      have hFbd : polyBound F.c F.d (G.eval O x).length ≤ polyBound cF dF x.length :=
        le_trans (polyBound_mono_n F.c F.d hlenG) (polyBound_comp_le F.c F.d cG dG x.length)
      have hsum : polyBound G.c G.d x.length + polyBound cF dF x.length + 2 ≤
          polyBound cTot dTot x.length := by
        have h1 := polyBound_add_le G.c G.d cF dF x.length
        have h2 := polyBound_add_const_le (G.c + cF) dTot 2 x.length
        exact le_trans (Nat.add_le_add_right h1 2) h2
      obtain ⟨f, hff⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ polyBound cTot dTot x.length)
      refine ⟨sg + sf + 1, qg + qf, ?_⟩
      rw [hff]
      simp only [OracleProg.exec, OracleProg.exec_mono (by omega : polyBound G.c G.d x.length ≤ f) hg,
        OracleProg.exec_mono (by omega : polyBound F.c F.d (G.eval O x).length ≤ f) hf]
      exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩ }

/-- Oracle query combinator `[O (M.eval O x)]` on `PolyOracleProg`. -/
def PolyOracleProg.query (M : PolyOracleProg) : PolyOracleProg where
  prog := .query M.prog
  c := M.c + 2
  d := M.d
  eval := fun O x => [O (M.eval O x)]
  halts := fun O x => by
    obtain ⟨s, q, hM⟩ := M.halts O x
    have hs := OracleProg.exec_steps_le hM
    have hadd := polyBound_add_const_le M.c M.d 2 x.length
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ polyBound (M.c + 2) M.d x.length)
    refine ⟨s + 1, q + 1, ?_⟩
    rw [hf]; simp only [OracleProg.exec, OracleProg.exec_mono (by omega : polyBound M.c M.d x.length ≤ f) hM]
    exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩

/-- Semantic fold function matching `OracleProg.foldBits`. -/
def foldBitsSem (step : Word → Word) (x : Word) : Word → Word → Word
  | [], acc => acc
  | b :: bs, acc => foldBitsSem step x bs (step (pairWord (pairWord x [b]) acc))

/-- Bounded bit-fold combinator on `PolyOracleProg`, given an invariant keeping the accumulator
length within `polyBound cAcc dAcc x.length`. -/
def PolyOracleProg.foldBits (Iter Init Step : PolyOracleProg)
    (Inv : Oracle → Word → Word → Prop) (cAcc dAcc : ℕ)
    (hInit : ∀ O x, Inv O x (Init.eval O x))
    (hStep : ∀ O x b acc, Inv O x acc →
      acc.length ≤ polyBound cAcc dAcc x.length ∧
      Inv O x (Step.eval O (pairWord (pairWord x [b]) acc))) : PolyOracleProg :=
  let cArg := 4 + cAcc + 12
  let dArg := max 1 dAcc
  let cStep := Step.c * (2 * cArg + 1) ^ Step.d + Step.c
  let dStep := Step.d * dArg
  let cIterL := Iter.c + 1; let dIterL := max Iter.d 1
  let cOne := cArg + cStep + 1; let dOne := max dArg dStep
  let cLoop := 4 * cIterL * cOne; let dLoop := dIterL + dOne
  let cTot := Iter.c + Init.c + cLoop + cStep + 3
  let dTot := max (max Iter.d Init.d) (max dLoop dStep)
  { prog := .foldBits Iter.prog Init.prog Step.prog
    c := cTot
    d := dTot
    eval := fun O x => foldBitsSem (Step.eval O) x (Iter.eval O x) (Init.eval O x)
    halts := fun O x => by
      obtain ⟨s₁, q₁, h₁⟩ := Iter.halts O x
      obtain ⟨s₂, q₂, h₂⟩ := Init.halts O x
      have hs₁ := OracleProg.exec_steps_le h₁
      have hs₂ := OracleProg.exec_steps_le h₂
      have hIterLen : (Iter.eval O x).length ≤ polyBound cIterL dIterL x.length :=
        Iter.eval_length_poly O x
      have hArgBound : ∀ (b : Bool) (acc : Word), acc.length ≤ polyBound cAcc dAcc x.length →
          (pairWord (pairWord x [b]) acc).length ≤ polyBound cArg dArg x.length := by
        intro b acc hacc
        have hx1 : x.length ≤ polyBound 1 dArg x.length :=
          le_trans (nat_le_polyBound_one x.length) (polyBound_mono le_rfl (le_max_left _ _) le_rfl)
        have ha1 : acc.length ≤ polyBound cAcc dArg x.length :=
          le_trans hacc (polyBound_mono le_rfl (le_max_right _ _) le_rfl)
        simp only [pairWord_length, List.length_singleton]
        unfold polyBound cArg
        have hpow : 1 ≤ (x.length + 1) ^ dArg := Nat.one_le_pow _ _ (Nat.succ_pos _)
        unfold polyBound at hx1 ha1
        nlinarith
      have hStepBound : ∀ (b : Bool) (acc : Word), acc.length ≤ polyBound cAcc dAcc x.length →
          polyBound Step.c Step.d (pairWord (pairWord x [b]) acc).length ≤
            polyBound cStep dStep x.length := fun b acc hacc =>
        le_trans (polyBound_mono_n Step.c Step.d (hArgBound b acc hacc))
          (polyBound_comp_le Step.c Step.d cArg dArg x.length)
      have hLoopBound : (Iter.eval O x).length *
          (polyBound cArg dArg x.length + polyBound cStep dStep x.length + 1) ≤
          polyBound cLoop dLoop x.length := by
        have h1 : polyBound cArg dArg x.length + polyBound cStep dStep x.length + 1 ≤
            polyBound cOne dOne x.length := by
          have ha := polyBound_add_le cArg dArg cStep dStep x.length
          have hb := polyBound_add_const_le (cArg + cStep) dOne 1 x.length
          exact le_trans (Nat.add_le_add_right ha 1) hb
        exact le_trans (Nat.mul_le_mul hIterLen h1) (polyBound_mul_le cIterL dIterL cOne dOne x.length)
      have hTotBound : polyBound Iter.c Iter.d x.length + polyBound Init.c Init.d x.length +
          polyBound cLoop dLoop x.length + polyBound cStep dStep x.length + 3 ≤
          polyBound cTot dTot x.length := by
        have hA : polyBound Iter.c Iter.d x.length ≤ polyBound Iter.c dTot x.length :=
          polyBound_mono le_rfl (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl
        have hB : polyBound Init.c Init.d x.length ≤ polyBound Init.c dTot x.length :=
          polyBound_mono le_rfl (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl
        have hC : polyBound cLoop dLoop x.length ≤ polyBound cLoop dTot x.length :=
          polyBound_mono le_rfl (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl
        have hD : polyBound cStep dStep x.length ≤ polyBound cStep dTot x.length :=
          polyBound_mono le_rfl (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl
        unfold polyBound cTot at *
        have hpow : 1 ≤ (x.length + 1) ^ dTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      obtain ⟨f, hff⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ polyBound cTot dTot x.length)
      have hStepFuel : ∀ (b : Bool) (acc : Word), acc.length ≤ polyBound cAcc dAcc x.length →
          polyBound Step.c Step.d (pairWord (pairWord x [b]) acc).length ≤ f := fun b acc hacc =>
        le_trans (hStepBound b acc hacc) (by omega)
      have hFold : ∀ (iter acc : Word), Inv O x acc →
          ∃ sL qL, sL ≤ iter.length * (polyBound cArg dArg x.length + polyBound cStep dStep x.length + 1) ∧
            OracleProg.execFold O f Step.prog x iter acc =
              some (foldBitsSem (Step.eval O) x iter acc, sL, qL) := by
        intro iter
        induction iter with
        | nil =>
          intro acc _; exact ⟨0, 0, Nat.zero_le _, by simp [OracleProg.execFold, foldBitsSem]⟩
        | cons b bs ih =>
          intro acc hInv
          obtain ⟨hacc, hInv'⟩ := hStep O x b acc hInv
          obtain ⟨s₃, q₃, h₃⟩ := Step.halts O (pairWord (pairWord x [b]) acc)
          have hs₃ := OracleProg.exec_steps_le h₃
          have h₃' := OracleProg.exec_mono (hStepFuel b acc hacc) h₃
          obtain ⟨s₄, q₄, hs₄, h₄⟩ := ih (Step.eval O (pairWord (pairWord x [b]) acc)) hInv'
          refine ⟨(pairWord (pairWord x [b]) acc).length + s₃ + 1 + s₄, q₃ + q₄, ?_, ?_⟩
          · have harg := hArgBound b acc hacc
            have hsb := hStepBound b acc hacc
            simp only [List.length_cons, Nat.succ_mul]
            omega
          · simp only [OracleProg.execFold, h₃', h₄, foldBitsSem]
      obtain ⟨sL, qL, hsL, hL⟩ := hFold (Iter.eval O x) (Init.eval O x) (hInit O x)
      refine ⟨s₁ + s₂ + sL + 1, q₁ + q₂ + qL, ?_⟩
      rw [hff]
      simp only [OracleProg.exec,
        OracleProg.exec_mono (by omega : polyBound Iter.c Iter.d x.length ≤ f) h₁,
        OracleProg.exec_mono (by omega : polyBound Init.c Init.d x.length ≤ f) h₂, hL]
      exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩ }

/-- `PolyOracleProg.ofEq` evaluates to `f`. -/
@[simp] theorem PolyOracleProg.ofEq_eval (M : PolyOracleProg) (f : Oracle → Word → Word)
    (heq : ∀ O x, M.eval O x = f O x) (O : Oracle) (x : Word) :
    (M.ofEq f heq).eval O x = f O x := rfl

/-- `PolyOracleProg.id` evaluates to the identity. -/
@[simp] theorem PolyOracleProg.id_eval (O : Oracle) (x : Word) :
    PolyOracleProg.id.eval O x = x := rfl

/-- `PolyOracleProg.const` evaluates to `w`. -/
@[simp] theorem PolyOracleProg.const_eval (w : Word) (O : Oracle) (x : Word) :
    (PolyOracleProg.const w).eval O x = w := rfl

/-- `PolyOracleProg.un` evaluates to `op.eval (M.eval O x)`. -/
@[simp] theorem PolyOracleProg.un_eval (op : UnOp) (M : PolyOracleProg) (O : Oracle) (x : Word) :
    (PolyOracleProg.un op M).eval O x = op.eval (M.eval O x) := rfl

/-- `PolyOracleProg.bin` evaluates to `op.eval (M.eval O x) (N.eval O x)`. -/
@[simp] theorem PolyOracleProg.bin_eval (op : BinOp) (M N : PolyOracleProg) (O : Oracle) (x : Word) :
    (PolyOracleProg.bin op M N).eval O x = op.eval (M.eval O x) (N.eval O x) := rfl

/-- `PolyOracleProg.cond` evaluates by branching on `headBit (C.eval O x)`. -/
@[simp] theorem PolyOracleProg.cond_eval (C T F : PolyOracleProg) (O : Oracle) (x : Word) :
    (PolyOracleProg.cond C T F).eval O x =
      if headBit (C.eval O x) = true then T.eval O x else F.eval O x := rfl

/-- `PolyOracleProg.comp` evaluates to `F.eval O (G.eval O x)`. -/
@[simp] theorem PolyOracleProg.comp_eval (F G : PolyOracleProg) (O : Oracle) (x : Word) :
    (PolyOracleProg.comp F G).eval O x = F.eval O (G.eval O x) := rfl

/-- `PolyOracleProg.query` evaluates to `[O (Arg.eval O x)]`. -/
@[simp] theorem PolyOracleProg.query_eval (Arg : PolyOracleProg) (O : Oracle) (x : Word) :
    (PolyOracleProg.query Arg).eval O x = [O (Arg.eval O x)] := rfl

/-- `PolyOracleProg.foldBits` evaluates via `foldBitsSem`. -/
@[simp] theorem PolyOracleProg.foldBits_eval (Iter Init Step : PolyOracleProg)
    (Inv : Oracle → Word → Word → Prop) (cAcc dAcc : ℕ)
    (hInit : ∀ O x, Inv O x (Init.eval O x))
    (hStep : ∀ O x b acc, Inv O x acc →
      acc.length ≤ polyBound cAcc dAcc x.length ∧
      Inv O x (Step.eval O (pairWord (pairWord x [b]) acc)))
    (O : Oracle) (x : Word) :
    (PolyOracleProg.foldBits Iter Init Step Inv cAcc dAcc hInit hStep).eval O x =
      foldBitsSem (Step.eval O) x (Iter.eval O x) (Init.eval O x) := rfl

/-- Extensionality for `PolyWordProg`. -/
def PolyWordProg.ofEq (P : PolyWordProg) (f : Word → Word) (heq : ∀ x, P.eval x = f x) :
    PolyWordProg where
  toOracle := P.toOracle.ofEq (fun _ x => f x) (fun O x => (P.toOracle_eval O x).trans (heq x))
  free := P.free

/-- Identity `PolyWordProg`. -/
def PolyWordProg.id : PolyWordProg := ⟨PolyOracleProg.id, rfl⟩

/-- Constant `PolyWordProg`. -/
def PolyWordProg.const (w : Word) : PolyWordProg := ⟨PolyOracleProg.const w, rfl⟩

/-- Unary operation combinator on `PolyWordProg`. -/
def PolyWordProg.un (op : UnOp) (P : PolyWordProg) : PolyWordProg :=
  ⟨PolyOracleProg.un op P.toOracle, P.free⟩

/-- Binary operation combinator on `PolyWordProg`. -/
def PolyWordProg.bin (op : BinOp) (P Q : PolyWordProg) : PolyWordProg :=
  ⟨PolyOracleProg.bin op P.toOracle Q.toOracle, by simp [PolyOracleProg.bin, OracleProg.isOracleFree, P.free, Q.free]⟩

/-- Conditional combinator on `PolyWordProg`. -/
def PolyWordProg.cond (C T F : PolyWordProg) : PolyWordProg :=
  ⟨PolyOracleProg.cond C.toOracle T.toOracle F.toOracle, by
    simp [PolyOracleProg.cond, OracleProg.isOracleFree, C.free, T.free, F.free]⟩

/-- Composition combinator on `PolyWordProg`. -/
def PolyWordProg.comp (F G : PolyWordProg) : PolyWordProg :=
  ⟨PolyOracleProg.comp F.toOracle G.toOracle, by
    simp [PolyOracleProg.comp, OracleProg.isOracleFree, F.free, G.free]⟩

/-- Bounded bit-fold combinator on `PolyWordProg`. -/
def PolyWordProg.foldBits (Iter Init Step : PolyWordProg)
    (Inv : Word → Word → Prop) (cAcc dAcc : ℕ)
    (hInit : ∀ x, Inv x (Init.eval x))
    (hStep : ∀ x b acc, Inv x acc →
      acc.length ≤ polyBound cAcc dAcc x.length ∧
      Inv x (Step.eval (pairWord (pairWord x [b]) acc))) : PolyWordProg :=
  ⟨PolyOracleProg.foldBits Iter.toOracle Init.toOracle Step.toOracle
    (fun _ x acc => Inv x acc) cAcc dAcc
    (fun O x => by simpa [PolyWordProg.toOracle_eval] using hInit x)
    (fun O x b acc h => by simpa [PolyWordProg.toOracle_eval] using hStep x b acc h),
    by simp [PolyOracleProg.foldBits, OracleProg.isOracleFree, Iter.free, Init.free, Step.free]⟩

/-- Evaluation simp lemmas for `PolyWordProg` combinators. -/
@[simp] theorem PolyWordProg.id_eval (x : Word) : PolyWordProg.id.eval x = x := rfl
/-- Evaluation simp lemma for `PolyWordProg.const`. -/
@[simp] theorem PolyWordProg.const_eval (w x : Word) : (PolyWordProg.const w).eval x = w := rfl
/-- Evaluation simp lemma for `PolyWordProg.un`. -/
@[simp] theorem PolyWordProg.un_eval (op : UnOp) (P : PolyWordProg) (x : Word) :
    (PolyWordProg.un op P).eval x = op.eval (P.eval x) := rfl
/-- Evaluation simp lemma for `PolyWordProg.bin`. -/
@[simp] theorem PolyWordProg.bin_eval (op : BinOp) (P Q : PolyWordProg) (x : Word) :
    (PolyWordProg.bin op P Q).eval x = op.eval (P.eval x) (Q.eval x) := rfl
/-- Evaluation simp lemma for `PolyWordProg.cond`. -/
@[simp] theorem PolyWordProg.cond_eval (C T F : PolyWordProg) (x : Word) :
    (PolyWordProg.cond C T F).eval x = if headBit (C.eval x) then T.eval x else F.eval x := rfl
/-- Evaluation simp lemma for `PolyWordProg.comp`. -/
@[simp] theorem PolyWordProg.comp_eval (F G : PolyWordProg) (x : Word) :
    (PolyWordProg.comp F G).eval x = F.eval (G.eval x) := rfl
/-- Evaluation simp lemma for `PolyWordProg.foldBits`. -/
@[simp] theorem PolyWordProg.foldBits_eval (Iter Init Step : PolyWordProg)
    (Inv : Word → Word → Prop) (cAcc dAcc : ℕ) {hInit hStep} (x : Word) :
    (PolyWordProg.foldBits Iter Init Step Inv cAcc dAcc hInit hStep).eval x =
      foldBitsSem Step.eval x (Iter.eval x) (Init.eval x) := rfl

private theorem foldBitsSem_iterSnd (x iter acc : Word) :
    foldBitsSem (fun u => sndWord (sndWord u)) x iter acc =
      Nat.iterate sndWord iter.length acc := by
  induction iter generalizing acc with
  | nil => rfl
  | cons _ bs ih =>
    simp only [foldBitsSem, sndWord_pairWord, List.length_cons, Function.iterate_succ_apply]
    exact ih (sndWord acc)

private theorem nthWordList_eq_fst_iterate_snd :
    ∀ (k : ℕ) (z : Word), nthWordList k z = fstWord (Nat.iterate sndWord k z)
  | 0, _ => rfl
  | k + 1, z => by
    simp only [nthWordList, Function.iterate_succ_apply]
    exact nthWordList_eq_fst_iterate_snd k (sndWord z)

/-- Concrete `PolyWordProg` extracting `nthWordList (fstWord x).length (sndWord x)` from a
self-delimiting `encodeWordList` table. -/
def PolyWordProg.nthWordListProg : PolyWordProg :=
  let iterSnd := PolyWordProg.foldBits
    (PolyWordProg.un .fst .id)
    (PolyWordProg.un .snd .id)
    (PolyWordProg.un .snd (PolyWordProg.un .snd .id))
    (fun x acc => acc.length ≤ x.length) 1 1
    (fun x => sndWord_length_le x)
    (fun x _ acc h => ⟨le_trans h (nat_le_polyBound_one x.length),
      by simpa [UnOp.eval] using le_trans (sndWord_length_le acc) h⟩)
  (PolyWordProg.un .fst iterSnd).ofEq
    (fun x => nthWordList (fstWord x).length (sndWord x))
    (fun x => by
      change fstWord (foldBitsSem (fun u => sndWord (sndWord u)) x (fstWord x) (sndWord x)) = _
      rw [foldBitsSem_iterSnd, nthWordList_eq_fst_iterate_snd])

/-- `nthWordListProg` computes `nthWordList (fstWord x).length (sndWord x)` on every input. -/
@[simp] theorem PolyWordProg.nthWordListProg_eval (x : Word) :
    PolyWordProg.nthWordListProg.eval x = nthWordList (fstWord x).length (sndWord x) := rfl


/-! ## Section 4: Complexity Classes, Polynomial Hierarchy, Reducibilities, and Oracle Elimination -/

/-- Deterministic polynomial-time decision class `P` over clocked `PolyWordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ P : PolyWordProg, ∀ x : Word, L x ↔ P.accepts x

/-- Nondeterministic polynomial-time decision class `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : PolyWordProg) (c d : ℕ), ∀ x : Word,
    L x ↔ ∃ w : Word, w.length ≤ polyBound c d x.length ∧ V.accepts (pairWord x w)

/-- Co-nondeterministic polynomial-time decision class `co-NP`. -/
def InCoNP (L : Lang) : Prop := InNP (fun x => ¬ L x)

mutual
  /-- Level `k` existential class `Σ_k^P` of the Polynomial Hierarchy. -/
  def InSigmaP : ℕ → Lang → Prop
    | 0, L => InP L
    | k + 1, L => ∃ (R : Lang) (c d : ℕ), InPiP k R ∧
        ∀ x : Word, L x ↔ ∃ w : Word, w.length ≤ polyBound c d x.length ∧ R (pairWord x w)

  /-- Level `k` universal class `Π_k^P` of the Polynomial Hierarchy. -/
  def InPiP : ℕ → Lang → Prop
    | 0, L => InP L
    | k + 1, L => ∃ (R : Lang) (c d : ℕ), InSigmaP k R ∧
        ∀ x : Word, L x ↔ ∀ w : Word, w.length ≤ polyBound c d x.length → R (pairWord x w)
end

/-- The Polynomial Hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (L : Lang) : Prop := ∃ k : ℕ, InSigmaP k L

/-- Nonuniform deterministic advice class `P / f(n)`. -/
def InPAdvice (f : ℕ → ℕ) (L : Lang) : Prop :=
  ∃ (M : PolyWordProg) (a : ℕ → Word),
    (∀ n : ℕ, (a n).length ≤ f n) ∧
    ∀ x : Word, L x ↔ M.accepts (pairWord x (a x.length))

/-- Nonuniform deterministic polynomial-advice class `P / poly`. -/
def InPPoly (L : Lang) : Prop := ∃ c d : ℕ, InPAdvice (polyBound c d) L

/-- Nonuniform nondeterministic advice class `NP / f(n)`. -/
def InNPAdvice (f : ℕ → ℕ) (L : Lang) : Prop :=
  ∃ (V : PolyWordProg) (cw dw : ℕ) (a : ℕ → Word),
    (∀ n : ℕ, (a n).length ≤ f n) ∧
    ∀ x : Word, L x ↔ ∃ w : Word, w.length ≤ polyBound cw dw x.length ∧
      V.accepts (pairWord (pairWord x (a x.length)) w)

/-- Nonuniform nondeterministic polynomial-advice class `NP / poly`. -/
def InNPPoly (L : Lang) : Prop := ∃ c d : ℕ, InNPAdvice (polyBound c d) L

/-- Nonuniform co-nondeterministic polynomial-advice class `co-NP / poly`. -/
def InCoNPPoly (L : Lang) : Prop := InNPPoly (fun x => ¬ L x)

/-- Relativized deterministic polynomial time `P^A`. -/
def InPRel (A L : Lang) : Prop :=
  ∃ M : PolyOracleProg, ∀ x : Word, L x ↔ M.accepts (charOracle A) x

/-- Relativized nondeterministic polynomial time `NP^A`. -/
def InNPRel (A L : Lang) : Prop :=
  ∃ (V : PolyOracleProg) (c d : ℕ), ∀ x : Word,
    L x ↔ ∃ w : Word, w.length ≤ polyBound c d x.length ∧ V.accepts (charOracle A) (pairWord x w)

/-- Relativized nonuniform deterministic advice class `P^A / f(n)`. -/
def InPAdviceRel (A : Lang) (f : ℕ → ℕ) (L : Lang) : Prop :=
  ∃ (M : PolyOracleProg) (a : ℕ → Word),
    (∀ n : ℕ, (a n).length ≤ f n) ∧
    ∀ x : Word, L x ↔ M.accepts (charOracle A) (pairWord x (a x.length))

/-- Relativized nonuniform polynomial-advice class `P^A / poly`. -/
def InPPolyRel (A L : Lang) : Prop := ∃ c d : ℕ, InPAdviceRel A (polyBound c d) L

/-- Relativized `1`-query nonuniform advice class `P^{A[1]} / f(n)`. -/
def InP1QueryAdviceRel (A : Lang) (f : ℕ → ℕ) (L : Lang) : Prop :=
  ∃ (M : PolyOracleProg) (a : ℕ → Word),
    M.queriesLe (fun _ => 1) ∧
    (∀ n : ℕ, (a n).length ≤ f n) ∧
    ∀ x : Word, L x ↔ M.accepts (charOracle A) (pairWord x (a x.length))

/-- Polynomial-time many-one reducibility `A ≤_m^p B`. -/
def ManyOneRed (A B : Lang) : Prop :=
  ∃ f : PolyWordProg, ∀ x : Word, A x ↔ B (f.eval x)

/-- Polynomial-time Turing reducibility `A ≤_T^p B`. -/
abbrev TuringRed (A B : Lang) : Prop := InPRel B A

/-- `NP`-completeness under polynomial-time many-one reductions. -/
def IsNPComplete (A : Lang) : Prop := InNP A ∧ ∀ B : Lang, InNP B → ManyOneRed B A

/-- Extensionality for `InP`. -/
theorem inP_ext {L₁ L₂ : Lang} (h : InP L₁) (heq : ∀ x, L₁ x ↔ L₂ x) : InP L₂ :=
  let ⟨P, hP⟩ := h; ⟨P, fun x => (heq x).symm.trans (hP x)⟩

/-- Constant languages lie in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b = true) :=
  ⟨PolyWordProg.const [b], fun _ => by simp [PolyWordProg.accepts]⟩

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (fun x => ¬ L x) := by
  obtain ⟨P, hP⟩ := hL
  refine ⟨PolyWordProg.un .notB P, fun x => ?_⟩
  simp only [PolyWordProg.accepts, PolyWordProg.un_eval, UnOp.eval, headBit_singleton, hP x]
  cases headBit (P.eval x) <;> simp

/-- `InP` is closed under conjunction. -/
theorem inP_and {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (fun x => L₁ x ∧ L₂ x) := by
  obtain ⟨P₁, hP₁⟩ := h₁; obtain ⟨P₂, hP₂⟩ := h₂
  refine ⟨PolyWordProg.bin .andB P₁ P₂, fun x => ?_⟩
  simp only [PolyWordProg.accepts, PolyWordProg.bin_eval, BinOp.eval, headBit_singleton,
    Bool.and_eq_true, hP₁ x, hP₂ x]

/-- `InP` is closed under disjunction. -/
theorem inP_or {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (fun x => L₁ x ∨ L₂ x) := by
  obtain ⟨P₁, hP₁⟩ := h₁; obtain ⟨P₂, hP₂⟩ := h₂
  refine ⟨PolyWordProg.bin .orB P₁ P₂, fun x => ?_⟩
  simp only [PolyWordProg.accepts, PolyWordProg.bin_eval, BinOp.eval, headBit_singleton,
    Bool.or_eq_true, hP₁ x, hP₂ x]

/-- `InP` is closed under `PolyWordProg` preimages. -/
theorem inP_preimage {L : Lang} (hL : InP L) (f : PolyWordProg) : InP (fun x => L (f.eval x)) := by
  obtain ⟨P, hP⟩ := hL
  exact ⟨PolyWordProg.comp P f, fun x => hP (f.eval x)⟩

/-- Length bound predicate `|(f x)| ≤ polyBound c d |(g x)|` lies in `InP`. -/
theorem inP_len_le_poly (f g : PolyWordProg) (c d : ℕ) :
    InP (fun x => (f.eval x).length ≤ polyBound c d (g.eval x).length) := by
  refine ⟨PolyWordProg.bin .leLen f (PolyWordProg.un (.polyPad c d) g), fun x => ?_⟩
  simp [PolyWordProg.accepts, UnOp.eval, BinOp.eval]

/-- `InSigmaP 1` coincides with `InNP`. -/
theorem inSigmaP_one_iff_inNP (L : Lang) : InSigmaP 1 L ↔ InNP L := by
  constructor
  · rintro ⟨R, c, d, ⟨V, hV⟩, hspec⟩
    exact ⟨V, c, d, fun x => (hspec x).trans (exists_congr fun w => and_congr_right fun _ => hV _)⟩
  · rintro ⟨V, c, d, hspec⟩
    exact ⟨fun z => V.accepts z, c, d, ⟨V, fun _ => Iff.rfl⟩, hspec⟩

/-- `InCoNP` universal quantifier characterization. -/
theorem inCoNP_iff_forall (L : Lang) :
    InCoNP L ↔ ∃ (V : PolyWordProg) (c d : ℕ), ∀ x : Word,
      L x ↔ ∀ w : Word, w.length ≤ polyBound c d x.length → V.accepts (pairWord x w) := by
  constructor
  · rintro ⟨V, c, d, hspec⟩
    obtain ⟨V', hV'⟩ := inP_compl (L := fun z => V.accepts z) ⟨V, fun _ => Iff.rfl⟩
    refine ⟨V', c, d, fun x => ?_⟩
    have h := not_congr (hspec x)
    push Not at h
    exact h.trans (forall_congr' fun w => imp_congr_right fun _ => hV' (pairWord x w))
  · rintro ⟨V, c, d, hspec⟩
    obtain ⟨V', hV'⟩ := inP_compl (L := fun z => V.accepts z) ⟨V, fun _ => Iff.rfl⟩
    refine ⟨V', c, d, fun x => ?_⟩
    have h := not_congr (hspec x)
    push Not at h
    exact h.trans (exists_congr fun w => and_congr_right fun _ => hV' (pairWord x w))

/-- `InPiP 1` coincides with `InCoNP`. -/
theorem inPiP_one_iff_inCoNP (L : Lang) : InPiP 1 L ↔ InCoNP L := by
  rw [inCoNP_iff_forall]
  constructor
  · rintro ⟨R, c, d, ⟨V, hV⟩, hspec⟩
    exact ⟨V, c, d, fun x => (hspec x).trans (forall_congr' fun w => imp_congr_right fun _ => hV _)⟩
  · rintro ⟨V, c, d, hspec⟩
    exact ⟨fun z => V.accepts z, c, d, ⟨V, fun _ => Iff.rfl⟩, hspec⟩

/-- Complement duality `Π_k^P(L) ↔ Σ_k^P(¬L)` and `Σ_k^P(L) ↔ Π_k^P(¬L)`. -/
theorem inPiP_and_inSigmaP_compl :
    ∀ k : ℕ, (∀ L : Lang, InPiP k L ↔ InSigmaP k (fun x => ¬ L x)) ∧
      (∀ L : Lang, InSigmaP k L ↔ InPiP k (fun x => ¬ L x))
  | 0 => ⟨fun L => ⟨fun h => inP_compl h, fun h => inP_ext (inP_compl h) (fun x => not_not)⟩,
      fun L => ⟨fun h => inP_compl h, fun h => inP_ext (inP_compl h) (fun x => not_not)⟩⟩
  | k + 1 => by
    obtain ⟨ihPi, ihSig⟩ := inPiP_and_inSigmaP_compl k
    constructor
    · intro L
      constructor
      · rintro ⟨R, c, d, hR, hspec⟩
        refine ⟨fun z => ¬ R z, c, d, (ihSig R).mp hR, fun x => ?_⟩
        have h := not_congr (hspec x); push Not at h; exact h
      · rintro ⟨R, c, d, hR, hspec⟩
        refine ⟨fun z => ¬ R z, c, d, (ihPi R).mp hR, fun x => ?_⟩
        have h := not_congr (hspec x); push Not at h; exact h
    · intro L
      constructor
      · rintro ⟨R, c, d, hR, hspec⟩
        refine ⟨fun z => ¬ R z, c, d, (ihPi R).mp hR, fun x => ?_⟩
        have h := not_congr (hspec x); push Not at h; exact h
      · rintro ⟨R, c, d, hR, hspec⟩
        refine ⟨fun z => ¬ R z, c, d, (ihSig R).mp hR, fun x => ?_⟩
        have h := not_congr (hspec x); push Not at h; exact h

/-- Complement duality `InPiP k L ↔ InSigmaP k (fun x => ¬ L x)`. -/
theorem inPiP_iff_compl_inSigmaP (k : ℕ) (L : Lang) :
    InPiP k L ↔ InSigmaP k (fun x => ¬ L x) := (inPiP_and_inSigmaP_compl k).1 L

/-- Complement duality `InSigmaP k L ↔ InPiP k (fun x => ¬ L x)`. -/
theorem inSigmaP_iff_compl_inPiP (k : ℕ) (L : Lang) :
    InSigmaP k L ↔ InPiP k (fun x => ¬ L x) := (inPiP_and_inSigmaP_compl k).2 L

/-- Extensionality for `InSigmaP` and `InPiP`. -/
theorem inSigmaP_ext {k : ℕ} {L₁ L₂ : Lang} (h : InSigmaP k L₁) (heq : ∀ x, L₁ x ↔ L₂ x) :
    InSigmaP k L₂ := by
  cases k with
  | zero => exact inP_ext h heq
  | succ k =>
    rcases h with ⟨R, c, d, hR, hspec⟩
    exact ⟨R, c, d, hR, fun x => (heq x).symm.trans (hspec x)⟩

/-- Extensionality for `InPiP`. -/
theorem inPiP_ext {k : ℕ} {L₁ L₂ : Lang} (h : InPiP k L₁) (heq : ∀ x, L₁ x ↔ L₂ x) :
    InPiP k L₂ :=
  (inPiP_iff_compl_inSigmaP k L₂).mpr
    (inSigmaP_ext ((inPiP_iff_compl_inSigmaP k L₁).mp h) (fun x => not_congr (heq x)))

/-- Simultaneous closure of `InSigmaP k` under Boolean combinations with `InP` and under
`PolyWordProg` preimages. -/
private theorem inSigmaP_closures :
    ∀ k : ℕ,
      (∀ {A B : Lang}, InSigmaP k A → InP B →
        InSigmaP k (fun z => B z ∧ A z) ∧ InSigmaP k (fun z => B z ∨ A z)) ∧
      (∀ {A : Lang} (f : PolyWordProg), InSigmaP k A → InSigmaP k (fun x => A (f.eval x)))
  | 0 =>
    ⟨fun hA hB => ⟨inP_and hB hA, inP_or hB hA⟩, fun f hA => inP_preimage hA f⟩
  | k + 1 => by
    obtain ⟨ihBool, ihPre⟩ := inSigmaP_closures k
    have ihPiAnd : ∀ {A B : Lang}, InPiP k A → InP B → InPiP k (fun z => B z ∧ A z) := by
      intro A B hA hB
      have h1 := (ihBool ((inPiP_iff_compl_inSigmaP k A).mp hA) (inP_compl hB)).2
      exact (inPiP_iff_compl_inSigmaP k _).mpr
        (inSigmaP_ext h1 fun z => by tauto)
    have ihPiOr : ∀ {A B : Lang}, InPiP k A → InP B → InPiP k (fun z => B z ∨ A z) := by
      intro A B hA hB
      have h1 := (ihBool ((inPiP_iff_compl_inSigmaP k A).mp hA) (inP_compl hB)).1
      exact (inPiP_iff_compl_inSigmaP k _).mpr
        (inSigmaP_ext h1 fun z => by tauto)
    have ihPiPre : ∀ {A : Lang} (f : PolyWordProg), InPiP k A → InPiP k (fun z => A (f.eval z)) :=
      fun f hA => (inPiP_iff_compl_inSigmaP k _).mpr
        (ihPre f ((inPiP_iff_compl_inSigmaP k _).mp hA))
    constructor
    · intro A B hA hB
      rcases hA with ⟨R, c, d, hR, hspec⟩
      have hBf : InP (fun z => B (fstWord z)) := inP_preimage hB (PolyWordProg.un .fst .id)
      constructor
      · refine ⟨fun z => B (fstWord z) ∧ R z, c, d, ihPiAnd hR hBf, fun x => ?_⟩
        dsimp only; rw [hspec x]; constructor
        · rintro ⟨hBx, w, hw, hRw⟩; exact ⟨w, hw, by simpa using hBx, hRw⟩
        · rintro ⟨w, hw, hBx, hRw⟩; exact ⟨by simpa using hBx, w, hw, hRw⟩
      · refine ⟨fun z => B (fstWord z) ∨ R z, c, d, ihPiOr hR hBf, fun x => ?_⟩
        dsimp only; rw [hspec x]; constructor
        · rintro (hBx | ⟨w, hw, hRw⟩)
          · exact ⟨[], Nat.zero_le _, Or.inl (by simpa using hBx)⟩
          · exact ⟨w, hw, Or.inr hRw⟩
        · rintro ⟨w, hw, hBx | hRw⟩
          · exact Or.inl (by simpa using hBx)
          · exact Or.inr ⟨w, hw, hRw⟩
    · intro A f hA
      rcases hA with ⟨R, c, d, hR, hspec⟩
      let cf := f.toOracle.c + 1; let df := max f.toOracle.d 1
      let c' := c * (2 * cf + 1) ^ d + c; let d' := d * df
      let g : PolyWordProg :=
        PolyWordProg.bin .pair (PolyWordProg.comp f (PolyWordProg.un .fst .id)) (PolyWordProg.un .snd .id)
      have hGuard : InP (fun z => (sndWord z).length ≤ polyBound c d (f.eval (fstWord z)).length) :=
        inP_len_le_poly (PolyWordProg.un .snd .id) (PolyWordProg.comp f (PolyWordProg.un .fst .id)) c d
      refine ⟨fun z => (sndWord z).length ≤ polyBound c d (f.eval (fstWord z)).length ∧ R (g.eval z),
        c', d', ihPiAnd (ihPiPre g hR) hGuard, fun x => ?_⟩
      dsimp only; rw [hspec (f.eval x)]
      constructor
      · rintro ⟨w, hw, hRw⟩
        have hfl := f.eval_length_poly x
        have hw' : w.length ≤ polyBound c' d' x.length :=
          le_trans hw (le_trans (polyBound_mono_n c d hfl) (polyBound_comp_le c d cf df x.length))
        exact ⟨w, hw', by simpa [g, UnOp.eval, BinOp.eval] using hw, by simpa [g, UnOp.eval, BinOp.eval] using hRw⟩
      · rintro ⟨w, _, hw, hRw⟩
        exact ⟨w, by simpa [g, UnOp.eval, BinOp.eval] using hw, by simpa [g, UnOp.eval, BinOp.eval] using hRw⟩

/-- `InSigmaP k` is closed under `PolyWordProg` preimages. -/
theorem inSigmaP_preimage {k : ℕ} {L : Lang} (hL : InSigmaP k L) (f : PolyWordProg) :
    InSigmaP k (fun x => L (f.eval x)) := (inSigmaP_closures k).2 f hL

/-- `InPiP k` is closed under `PolyWordProg` preimages. -/
theorem inPiP_preimage {k : ℕ} {L : Lang} (hL : InPiP k L) (f : PolyWordProg) :
    InPiP k (fun x => L (f.eval x)) :=
  (inPiP_iff_compl_inSigmaP k _).mpr (inSigmaP_preimage ((inPiP_iff_compl_inSigmaP k L).mp hL) f)

/-- `InSigmaP k` is closed under conjunction with any `InP` predicate. -/
theorem inSigmaP_and_inP {k : ℕ} {A B : Lang} (hA : InSigmaP k A) (hB : InP B) :
    InSigmaP k (fun z => B z ∧ A z) := ((inSigmaP_closures k).1 hA hB).1

/-- `InSigmaP k` is closed under disjunction with any `InP` predicate. -/
theorem inSigmaP_or_inP {k : ℕ} {A B : Lang} (hA : InSigmaP k A) (hB : InP B) :
    InSigmaP k (fun z => B z ∨ A z) := ((inSigmaP_closures k).1 hA hB).2

/-- `InPiP k` is closed under conjunction with any `InP` predicate. -/
theorem inPiP_and_inP {k : ℕ} {A B : Lang} (hA : InPiP k A) (hB : InP B) :
    InPiP k (fun z => B z ∧ A z) :=
  (inPiP_iff_compl_inSigmaP k _).mpr
    (inSigmaP_ext (inSigmaP_or_inP ((inPiP_iff_compl_inSigmaP k A).mp hA) (inP_compl hB))
      fun z => by tauto)

/-- `InPiP k` is closed under disjunction with any `InP` predicate. -/
theorem inPiP_or_inP {k : ℕ} {A B : Lang} (hA : InPiP k A) (hB : InP B) :
    InPiP k (fun z => B z ∨ A z) :=
  (inPiP_iff_compl_inSigmaP k _).mpr
    (inSigmaP_ext (inSigmaP_and_inP ((inPiP_iff_compl_inSigmaP k A).mp hA) (inP_compl hB))
      fun z => by tauto)

/-- `InPiP k ⊆ InSigmaP (k + 1)` via a dummy existential quantifier. -/
theorem inPiP_subset_inSigmaP_succ {k : ℕ} {L : Lang} (hL : InPiP k L) : InSigmaP (k + 1) L := by
  refine ⟨fun z => L (fstWord z), 0, 0, inPiP_preimage hL (PolyWordProg.un .fst .id), fun x => ?_⟩
  simp only [fstWord_pairWord]
  exact ⟨fun h => ⟨[], Nat.zero_le _, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- `InSigmaP k ⊆ InPiP (k + 1)` via a dummy universal quantifier. -/
theorem inSigmaP_subset_inPiP_succ {k : ℕ} {L : Lang} (hL : InSigmaP k L) : InPiP (k + 1) L :=
  (inPiP_iff_compl_inSigmaP (k + 1) L).mpr
    (inPiP_subset_inSigmaP_succ ((inSigmaP_iff_compl_inPiP k L).mp hL))

private theorem inSigmaP_step_mono : ∀ (k : ℕ) (L : Lang), InSigmaP k L → InSigmaP (k + 1) L
  | 0, _, hL => inPiP_subset_inSigmaP_succ hL
  | k + 1, _, ⟨R, c, d, hR, hspec⟩ =>
    ⟨R, c, d,
      (inPiP_iff_compl_inSigmaP (k + 1) R).mpr
        (inSigmaP_step_mono k (fun z => ¬ R z) ((inPiP_iff_compl_inSigmaP k R).mp hR)),
      hspec⟩

/-- Monotonicity of `InSigmaP` and `InPiP` across levels `k ≤ m`. -/
theorem inSigmaP_and_inPiP_mono :
    ∀ {k m : ℕ}, k ≤ m →
      (∀ L : Lang, InSigmaP k L → InSigmaP m L) ∧ (∀ L : Lang, InPiP k L → InPiP m L) := by
  intro k m hkm
  induction hkm with
  | refl => exact ⟨fun _ h => h, fun _ h => h⟩
  | @step m' _ ih =>
    exact ⟨fun L hL => inSigmaP_step_mono m' L (ih.1 L hL),
      fun L hL => (inPiP_iff_compl_inSigmaP (m' + 1) L).mpr
        (inSigmaP_step_mono m' _ ((inPiP_iff_compl_inSigmaP m' L).mp (ih.2 L hL)))⟩

/-- `InP` embeds into every level `InSigmaP k` and `InPiP k`. -/
theorem inP_subset_inSigmaP (k : ℕ) {L : Lang} (hL : InP L) : InSigmaP k L :=
  (inSigmaP_and_inPiP_mono (Nat.zero_le k)).1 L hL

/-- `InP` embeds into every level `InPiP k`. -/
theorem inP_subset_inPiP (k : ℕ) {L : Lang} (hL : InP L) : InPiP k L :=
  (inSigmaP_and_inPiP_mono (Nat.zero_le k)).2 L hL

/-- Closure of `InSigmaP k` and `InPiP k` under binary conjunction and disjunction. -/
theorem inSigmaP_and_inPiP_bool_closed :
    ∀ k : ℕ,
      (∀ {A B : Lang}, InSigmaP k A → InSigmaP k B →
        InSigmaP k (fun x => A x ∧ B x) ∧ InSigmaP k (fun x => A x ∨ B x)) ∧
      (∀ {A B : Lang}, InPiP k A → InPiP k B →
        InPiP k (fun x => A x ∧ B x) ∧ InPiP k (fun x => A x ∨ B x))
  | 0 => ⟨fun hA hB => ⟨inP_and hA hB, inP_or hA hB⟩, fun hA hB => ⟨inP_and hA hB, inP_or hA hB⟩⟩
  | k + 1 => by
    obtain ⟨_, ihPi⟩ := inSigmaP_and_inPiP_bool_closed k
    have hSig : ∀ {A B : Lang}, InSigmaP (k + 1) A → InSigmaP (k + 1) B →
        InSigmaP (k + 1) (fun x => A x ∧ B x) ∧ InSigmaP (k + 1) (fun x => A x ∨ B x) := by
      intro A B ⟨R₁, c₁, d₁, hR₁, hA⟩ ⟨R₂, c₂, d₂, hR₂, hB⟩
      let c := max c₁ c₂; let d := max d₁ d₂
      constructor
      · let cP := 2 * c + c + 1
        let g₁ : PolyWordProg :=
          PolyWordProg.bin .pair (PolyWordProg.un .fst .id) (PolyWordProg.un .fst (PolyWordProg.un .snd .id))
        let g₂ : PolyWordProg :=
          PolyWordProg.bin .pair (PolyWordProg.un .fst .id) (PolyWordProg.un .snd (PolyWordProg.un .snd .id))
        have hb₁ := inP_len_le_poly (PolyWordProg.un .fst (PolyWordProg.un .snd .id))
          (PolyWordProg.un .fst .id) c₁ d₁
        have hb₂ := inP_len_le_poly (PolyWordProg.un .snd (PolyWordProg.un .snd .id))
          (PolyWordProg.un .fst .id) c₂ d₂
        have hBody : InPiP k (fun z =>
            ((fstWord (sndWord z)).length ≤ polyBound c₁ d₁ (fstWord z).length ∧
              (sndWord (sndWord z)).length ≤ polyBound c₂ d₂ (fstWord z).length) ∧
            (R₁ (g₁.eval z) ∧ R₂ (g₂.eval z))) :=
          inPiP_and_inP (ihPi (inPiP_preimage hR₁ g₁) (inPiP_preimage hR₂ g₂)).1 (inP_and hb₁ hb₂)
        refine ⟨_, cP, d, hBody, fun x => ?_⟩
        dsimp only; rw [hA x, hB x]
        constructor
        · rintro ⟨⟨w₁, hw₁, hr₁⟩, ⟨w₂, hw₂, hr₂⟩⟩
          have h1 : w₁.length ≤ polyBound c d x.length :=
            le_trans hw₁ (polyBound_mono (le_max_left _ _) (le_max_left _ _) le_rfl)
          have h2 : w₂.length ≤ polyBound c d x.length :=
            le_trans hw₂ (polyBound_mono (le_max_right _ _) (le_max_right _ _) le_rfl)
          have hpw : (pairWord w₁ w₂).length ≤ polyBound cP d x.length := by
            rw [pairWord_length]; unfold polyBound at h1 h2 ⊢; dsimp only [cP]
            have hpow : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
            nlinarith
          exact ⟨pairWord w₁ w₂, hpw, by simp [g₁, g₂, UnOp.eval, BinOp.eval, hw₁, hw₂, hr₁, hr₂]⟩
        · rintro ⟨w, _, ⟨hw₁, hw₂⟩, hr₁, hr₂⟩
          simp only [fstWord_pairWord, sndWord_pairWord, g₁, g₂, PolyWordProg.bin_eval,
            PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval] at hw₁ hw₂ hr₁ hr₂
          exact ⟨⟨fstWord w, hw₁, hr₁⟩, ⟨sndWord w, hw₂, hr₂⟩⟩
      · have hb₁ := inP_len_le_poly (PolyWordProg.un .snd .id) (PolyWordProg.un .fst .id) c₁ d₁
        have hb₂ := inP_len_le_poly (PolyWordProg.un .snd .id) (PolyWordProg.un .fst .id) c₂ d₂
        have hBody : InPiP k (fun z =>
            ((sndWord z).length ≤ polyBound c₁ d₁ (fstWord z).length ∧ R₁ z) ∨
            ((sndWord z).length ≤ polyBound c₂ d₂ (fstWord z).length ∧ R₂ z)) :=
          (ihPi (inPiP_and_inP hR₁ hb₁) (inPiP_and_inP hR₂ hb₂)).2
        refine ⟨_, c, d, hBody, fun x => ?_⟩
        dsimp only; rw [hA x, hB x]
        constructor
        · rintro (⟨w, hw, hr⟩ | ⟨w, hw, hr⟩)
          · exact ⟨w, le_trans hw (polyBound_mono (le_max_left _ _) (le_max_left _ _) le_rfl),
              Or.inl ⟨by simpa using hw, hr⟩⟩
          · exact ⟨w, le_trans hw (polyBound_mono (le_max_right _ _) (le_max_right _ _) le_rfl),
              Or.inr ⟨by simpa using hw, hr⟩⟩
        · rintro ⟨w, _, ⟨hw, hr⟩ | ⟨hw, hr⟩⟩
          · exact Or.inl ⟨w, by simpa using hw, hr⟩
          · exact Or.inr ⟨w, by simpa using hw, hr⟩
    refine ⟨hSig, fun hA hB => ⟨?_, ?_⟩⟩
    · exact (inPiP_iff_compl_inSigmaP (k + 1) _).mpr
        (inSigmaP_ext (hSig ((inPiP_iff_compl_inSigmaP (k + 1) _).mp hA)
          ((inPiP_iff_compl_inSigmaP (k + 1) _).mp hB)).2 fun x => by tauto)
    · exact (inPiP_iff_compl_inSigmaP (k + 1) _).mpr
        (inSigmaP_ext (hSig ((inPiP_iff_compl_inSigmaP (k + 1) _).mp hA)
          ((inPiP_iff_compl_inSigmaP (k + 1) _).mp hB)).1 fun x => by tauto)

/-- Adjacent existential quantifier merging at level `k ≥ 1`. -/
theorem inSigmaP_exists_merge {k c d : ℕ} {L L' : Lang} (hk : 1 ≤ k) (hL' : InSigmaP k L')
    (hspec : ∀ x : Word, L x ↔ ∃ w : Word, w.length ≤ polyBound c d x.length ∧ L' (pairWord x w)) :
    InSigmaP k L := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases hL' with ⟨R, c₂, d₂, hR, hRspec⟩
  let cPair := 2 + c + 2; let dPair := max 1 d
  let c₂L := c₂ * (2 * cPair + 1) ^ d₂ + c₂; let d₂L := d₂ * dPair
  let C := 2 * c + c₂L + 1; let D := max d d₂L
  let gUnpack : PolyWordProg :=
    PolyWordProg.bin .pair
      (PolyWordProg.bin .pair (PolyWordProg.un .fst .id)
        (PolyWordProg.un .fst (PolyWordProg.un .snd .id)))
      (PolyWordProg.un .snd (PolyWordProg.un .snd .id))
  have hb₁ := inP_len_le_poly (PolyWordProg.un .fst (PolyWordProg.un .snd .id))
    (PolyWordProg.un .fst .id) c d
  have hb₂ := inP_len_le_poly (PolyWordProg.un .snd (PolyWordProg.un .snd .id))
    (PolyWordProg.bin .pair (PolyWordProg.un .fst .id)
      (PolyWordProg.un .fst (PolyWordProg.un .snd .id))) c₂ d₂
  refine ⟨fun z =>
      ((fstWord (sndWord z)).length ≤ polyBound c d (fstWord z).length ∧
        (sndWord (sndWord z)).length ≤ polyBound c₂ d₂ (pairWord (fstWord z) (fstWord (sndWord z))).length) ∧
      R (gUnpack.eval z),
    C, D, inPiP_and_inP (inPiP_preimage hR gUnpack) (inP_and hb₁ hb₂), fun x => ?_⟩
  rw [hspec x]
  constructor
  · rintro ⟨w₁, hw₁, h1⟩
    obtain ⟨w₂, hw₂, h2⟩ := (hRspec (pairWord x w₁)).mp h1
    have hpw : (pairWord x w₁).length ≤ polyBound cPair dPair x.length := by
      have hx1 : x.length ≤ polyBound 1 dPair x.length :=
        le_trans (nat_le_polyBound_one x.length) (polyBound_mono le_rfl (le_max_left _ _) le_rfl)
      have hw1' : w₁.length ≤ polyBound c dPair x.length :=
        le_trans hw₁ (polyBound_mono le_rfl (le_max_right _ _) le_rfl)
      rw [pairWord_length]
      have hpow : 1 ≤ (x.length + 1) ^ dPair := Nat.one_le_pow _ _ (Nat.succ_pos _)
      unfold polyBound at hx1 hw1' ⊢; dsimp only [cPair]; nlinarith
    have hw₂L : w₂.length ≤ polyBound c₂L d₂L x.length :=
      le_trans hw₂ (le_trans (polyBound_mono_n c₂ d₂ hpw) (polyBound_comp_le c₂ d₂ cPair dPair x.length))
    have hwPair : (pairWord w₁ w₂).length ≤ polyBound C D x.length := by
      have h1' : w₁.length ≤ polyBound c D x.length :=
        le_trans hw₁ (polyBound_mono le_rfl (le_max_left _ _) le_rfl)
      have h2' : w₂.length ≤ polyBound c₂L D x.length :=
        le_trans hw₂L (polyBound_mono le_rfl (le_max_right _ _) le_rfl)
      rw [pairWord_length]
      have hpow : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
      unfold polyBound at h1' h2' ⊢; dsimp only [C]; nlinarith
    exact ⟨pairWord w₁ w₂, hwPair,
      ⟨⟨by simpa using hw₁, by simpa using hw₂⟩, by simpa [gUnpack, UnOp.eval, BinOp.eval] using h2⟩⟩
  · rintro ⟨w, _, ⟨hw₁, hw₂⟩, hr⟩
    simp only [fstWord_pairWord, sndWord_pairWord, gUnpack, PolyWordProg.bin_eval,
      PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval] at hw₁ hw₂ hr
    exact ⟨fstWord w, hw₁, (hRspec (pairWord x (fstWord w))).mpr ⟨sndWord w, hw₂, hr⟩⟩

/-- Adjacent universal quantifier merging at level `k ≥ 1`. -/
theorem inPiP_forall_merge {k c d : ℕ} {L L' : Lang} (hk : 1 ≤ k) (hL' : InPiP k L')
    (hspec : ∀ x : Word, L x ↔ ∀ w : Word, w.length ≤ polyBound c d x.length → L' (pairWord x w)) :
    InPiP k L := by
  rw [inPiP_iff_compl_inSigmaP]
  refine @inSigmaP_exists_merge k c d (fun x => ¬ L x) (fun x => ¬ L' x)
    hk ((inPiP_iff_compl_inSigmaP k L').mp hL') fun x => ?_
  have h := not_congr (hspec x); push Not at h; exact h

/-- **Upward Polynomial Hierarchy Collapse (`ph_upward_collapse`):**
If `Π_k^P ⊆ Σ_k^P` for some `k ≥ 1`, then `Σ_m^P = Π_m^P = Σ_k^P` for every `m ≥ k`, and
`PH = Σ_k^P`. -/
theorem ph_upward_collapse {k : ℕ} (hk : 1 ≤ k)
    (hcol : ∀ L : Lang, InPiP k L → InSigmaP k L) :
    (∀ m : ℕ, k ≤ m → ∀ L : Lang, (InSigmaP m L ↔ InSigmaP k L) ∧ (InPiP m L ↔ InSigmaP k L)) ∧
    (∀ L : Lang, InPH L ↔ InSigmaP k L) := by
  have hPiEq : ∀ L : Lang, InPiP k L ↔ InSigmaP k L := fun L =>
    ⟨hcol L, fun hS => (inPiP_iff_compl_inSigmaP k L).mpr (hcol _ ((inSigmaP_iff_compl_inPiP k L).mp hS))⟩
  have hUp : ∀ m : ℕ, k ≤ m → ∀ L : Lang, InSigmaP m L → InSigmaP k L := by
    intro m hm
    induction hm with
    | refl => exact fun _ h => h
    | @step m' hle ih =>
      intro L ⟨R, c, d, hR, hspec⟩
      have hRc : InSigmaP k (fun z => ¬ R z) := ih _ ((inPiP_iff_compl_inSigmaP m' R).mp hR)
      have hRk : InSigmaP k R := (hPiEq R).mp ((inPiP_iff_compl_inSigmaP k R).mpr hRc)
      exact inSigmaP_exists_merge hk hRk hspec
  have hMain : ∀ m : ℕ, k ≤ m → ∀ L : Lang,
      (InSigmaP m L ↔ InSigmaP k L) ∧ (InPiP m L ↔ InSigmaP k L) := by
    intro m hm L
    refine ⟨⟨hUp m hm L, (inSigmaP_and_inPiP_mono hm).1 L⟩, ?_⟩
    constructor
    · intro hPi
      have hSc := hUp m hm _ ((inPiP_iff_compl_inSigmaP m L).mp hPi)
      exact (hPiEq L).mp ((inPiP_iff_compl_inSigmaP k L).mpr hSc)
    · intro hSk
      exact (inSigmaP_and_inPiP_mono hm).2 L ((hPiEq L).mpr hSk)
  refine ⟨hMain, fun L => ⟨?_, fun h => ⟨k, h⟩⟩⟩
  rintro ⟨m, hm⟩
  by_cases hkm : k ≤ m
  · exact (hMain m hkm L).1.mp hm
  · exact (inSigmaP_and_inPiP_mono (by omega : m ≤ k)).1 L hm

/-- `ManyOneRed` preserves `InP`. -/
theorem manyOneRed_inP {A B : Lang} (hred : ManyOneRed A B) (hB : InP B) : InP A :=
  let ⟨f, hf⟩ := hred; inP_ext (inP_preimage hB f) (fun x => (hf x).symm)

/-- `ManyOneRed` preserves `InNP`. -/
theorem manyOneRed_inNP {A B : Lang} (hred : ManyOneRed A B) (hB : InNP B) : InNP A := by
  obtain ⟨f, hf⟩ := hred
  exact (inSigmaP_one_iff_inNP A).mp
    (inSigmaP_ext (inSigmaP_preimage ((inSigmaP_one_iff_inNP B).mpr hB) f) (fun x => (hf x).symm))

/-- `ManyOneRed` preserves `InCoNP`. -/
theorem manyOneRed_inCoNP {A B : Lang} (hred : ManyOneRed A B) (hB : InCoNP B) : InCoNP A := by
  obtain ⟨f, hf⟩ := hred
  exact manyOneRed_inNP ⟨f, fun x => not_congr (hf x)⟩ hB

/-- Packs advice strings `a 0, ..., a M` into a single `encodeWordList` word. -/
def packAdviceTable (a : ℕ → Word) (M : ℕ) : Word :=
  encodeWordList ((List.range (M + 1)).map a)

/-- `nthWordList k` recovers `a k` from `packAdviceTable a M` whenever `k ≤ M`. -/
theorem nthWordList_packAdviceTable (a : ℕ → Word) {M k : ℕ} (hk : k ≤ M) :
    nthWordList k (packAdviceTable a M) = a k := by
  have hlt : k < ((List.range (M + 1)).map a).length := by simp; omega
  rw [packAdviceTable, nthWordList_encodeWordList _ k hlt]
  simp [List.getElem_range]

/-- Polynomial length bound on `packAdviceTable a M` when `|(a k)| ≤ polyBound c d k`. -/
theorem packAdviceTable_length_le {a : ℕ → Word} {c d : ℕ}
    (ha : ∀ k, (a k).length ≤ polyBound c d k) (M : ℕ) :
    (packAdviceTable a M).length ≤ (M + 1) * (2 * polyBound c d M + 1) := by
  have hmem : ∀ w ∈ (List.range (M + 1)).map a, w.length ≤ polyBound c d M := by
    intro w hw
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    exact le_trans (ha k) (polyBound_mono_n c d (by omega))
  have hle := encodeWordList_length_le (polyBound c d M) ((List.range (M + 1)).map a) hmem
  simpa [packAdviceTable] using hle

/-- `ManyOneRed` preserves `InPPoly` via cumulative advice packing. -/
theorem manyOneRed_inPPoly {A B : Lang} (hred : ManyOneRed A B) (hB : InPPoly B) : InPPoly A := by
  obtain ⟨f, hf⟩ := hred
  obtain ⟨ca, da, M, a, ha, hM⟩ := hB
  let cF := f.toOracle.c + 1; let dF := max f.toOracle.d 1
  let cComp := ca * (2 * cF + 1) ^ da + ca; let dComp := da * dF
  let cAdv := 4 * (cF + 1) * (2 * cComp + 1); let dAdv := dF + dComp
  let a' : ℕ → Word := fun n => packAdviceTable a (polyBound cF dF n)
  let dec : PolyWordProg :=
    PolyWordProg.comp M
      (PolyWordProg.bin .pair
        (PolyWordProg.comp f (PolyWordProg.un .fst .id))
        (PolyWordProg.comp PolyWordProg.nthWordListProg
          (PolyWordProg.bin .pair
            (PolyWordProg.comp f (PolyWordProg.un .fst .id))
            (PolyWordProg.un .snd .id))))
  refine ⟨cAdv, dAdv, dec, a', fun n => ?_, fun x => ?_⟩
  · have h1 := packAdviceTable_length_le ha (polyBound cF dF n)
    have h2 : polyBound cF dF n + 1 ≤ polyBound (cF + 1) dF n := polyBound_add_const_le cF dF 1 n
    have h3 : 2 * polyBound ca da (polyBound cF dF n) + 1 ≤ polyBound (2 * cComp + 1) dComp n := by
      have hc := polyBound_comp_le ca da cF dF n
      unfold polyBound at hc ⊢; dsimp only [cComp]
      have hpow : 1 ≤ (n + 1) ^ dComp := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3) (polyBound_mul_le (cF + 1) dF (2 * cComp + 1) dComp n))
  · have hfl : (f.eval x).length ≤ polyBound cF dF x.length := f.eval_length_poly x
    rw [hf x, hM (f.eval x)]
    simp only [dec, PolyWordProg.accepts, PolyWordProg.comp_eval, PolyWordProg.bin_eval,
      PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord,
      sndWord_pairWord, PolyWordProg.nthWordListProg_eval, a', nthWordList_packAdviceTable a hfl]

/-- `ManyOneRed` preserves `InNPPoly` via cumulative advice packing. -/
theorem manyOneRed_inNPPoly {A B : Lang} (hred : ManyOneRed A B) (hB : InNPPoly B) : InNPPoly A := by
  obtain ⟨f, hf⟩ := hred
  obtain ⟨ca, da, V, cw, dw, a, ha, hV⟩ := hB
  let cF := f.toOracle.c + 1; let dF := max f.toOracle.d 1
  let cComp := ca * (2 * cF + 1) ^ da + ca; let dComp := da * dF
  let cAdv := 4 * (cF + 1) * (2 * cComp + 1); let dAdv := dF + dComp
  let cW := cw * (2 * cF + 1) ^ dw + cw; let dW := dw * dF
  let a' : ℕ → Word := fun n => packAdviceTable a (polyBound cF dF n)
  let fxP : PolyWordProg := PolyWordProg.comp f (PolyWordProg.un .fst (PolyWordProg.un .fst .id))
  let advP : PolyWordProg := PolyWordProg.un .snd (PolyWordProg.un .fst .id)
  let wP : PolyWordProg := PolyWordProg.un .snd .id
  let V' : PolyWordProg :=
    PolyWordProg.bin .andB
      (PolyWordProg.bin .leLen wP (PolyWordProg.un (.polyPad cw dw) fxP))
      (PolyWordProg.comp V
        (PolyWordProg.bin .pair
          (PolyWordProg.bin .pair fxP
            (PolyWordProg.comp PolyWordProg.nthWordListProg (PolyWordProg.bin .pair fxP advP)))
          wP))
  refine ⟨cAdv, dAdv, V', cW, dW, a', fun n => ?_, fun x => ?_⟩
  · have h1 := packAdviceTable_length_le ha (polyBound cF dF n)
    have h2 : polyBound cF dF n + 1 ≤ polyBound (cF + 1) dF n := polyBound_add_const_le cF dF 1 n
    have h3 : 2 * polyBound ca da (polyBound cF dF n) + 1 ≤ polyBound (2 * cComp + 1) dComp n := by
      have hc := polyBound_comp_le ca da cF dF n
      unfold polyBound at hc ⊢; dsimp only [cComp]
      have hpow : 1 ≤ (n + 1) ^ dComp := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3) (polyBound_mul_le (cF + 1) dF (2 * cComp + 1) dComp n))
  · have hfl : (f.eval x).length ≤ polyBound cF dF x.length := f.eval_length_poly x
    rw [hf x, hV (f.eval x)]
    constructor
    · rintro ⟨w, hw, hVw⟩
      have hw' : w.length ≤ polyBound cW dW x.length :=
        le_trans hw (le_trans (polyBound_mono_n cw dw hfl) (polyBound_comp_le cw dw cF dF x.length))
      refine ⟨w, hw', ?_⟩
      simp only [V', fxP, advP, wP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.comp_eval,
        PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord,
        sndWord_pairWord, PolyWordProg.nthWordListProg_eval, unary_length, headBit_singleton,
        Bool.and_eq_true, decide_eq_true_eq, a', nthWordList_packAdviceTable a hfl]
      exact ⟨hw, hVw⟩
    · rintro ⟨w, _, hVw⟩
      simp only [V', fxP, advP, wP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.comp_eval,
        PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord,
        sndWord_pairWord, PolyWordProg.nthWordListProg_eval, unary_length, headBit_singleton,
        Bool.and_eq_true, decide_eq_true_eq, a', nthWordList_packAdviceTable a hfl] at hVw
      exact ⟨w, hVw.1, hVw.2⟩

/-- Even–Selman–Yacobi / Longpré–Selman promise problem: a disjoint pair `(yes, no)` of languages. -/
structure PromiseProb : Type where
  -- Positive promise instances.
  yes : Lang
  -- Negative promise instances.
  no : Lang
  -- Disjointness of positive and negative promise sets.
  disjoint : ∀ x : Word, ¬ (yes x ∧ no x)

/-- The promise domain `yes ∪ no` of a promise problem. -/
def PromiseProb.promise (P : PromiseProb) : Lang := fun x => P.yes x ∨ P.no x

/-- A language `L` solves promise problem `P` iff `P.yes ⊆ L` and `P.no ⊆ Lᶜ`. -/
def IsSolution (P : PromiseProb) (L : Lang) : Prop :=
  (∀ x : Word, P.yes x → L x) ∧ (∀ x : Word, P.no x → ¬ L x)

/-- Promise problem `P` is solvable in complexity class `C` iff some `L ∈ C` solves `P`. -/
def SolvableIn (C : Lang → Prop) (P : PromiseProb) : Prop :=
  ∃ L : Lang, C L ∧ IsSolution P L

/-- Disjoint `NP` pair (Even–Selman–Yacobi cracking promise problem): both `yes` and `no` lie in `NP`. -/
def IsNPPromise (P : PromiseProb) : Prop := InNP P.yes ∧ InNP P.no

/-- Difference class `D^P = { A \ B | A, B ∈ NP }`. -/
def IsDP (L : Lang) : Prop := ∃ A B : Lang, InNP A ∧ InNP B ∧ ∀ x, L x ↔ A x ∧ ¬ B x

/-- Promise problem whose positive and negative components both lie in `D^P`. -/
def IsDPPromise (P : PromiseProb) : Prop := IsDP P.yes ∧ IsDP P.no

/-- Non-uniform promise Turing reducibility `A ≤_T^p P`: every solution `L` to `P` satisfies
`A ≤_T^p L` (possibly with different oracle machines for different solutions `L`). -/
def PromiseTuringRed (A : Lang) (P : PromiseProb) : Prop :=
  ∀ L : Lang, IsSolution P L → TuringRed A L

/-- Uniform promise Turing reducibility `A ≤_T^{p,u} P`: ONE fixed `PolyOracleProg` `M` decides
`A` when given ANY solution `L` to `P` as oracle. -/
def UniformPromiseTuringRed (A : Lang) (P : PromiseProb) : Prop :=
  ∃ M : PolyOracleProg, ∀ L : Lang, IsSolution P L → ∀ x : Word, A x ↔ M.accepts (charOracle L) x

/-- Uniform promise Turing reducibility implies (non-uniform) promise Turing reducibility. -/
theorem uniformPromiseTuringRed_imp_promiseTuringRed {A : Lang} {P : PromiseProb}
    (h : UniformPromiseTuringRed A P) : PromiseTuringRed A P :=
  let ⟨M, hM⟩ := h; fun L hL => ⟨M, hM L hL⟩

/-- Every disjoint `NP` pair unconditionally admits an `NP` solution (`P.yes`) and a `co-NP`
solution (`P.noᶜ`). -/
theorem isNPPromise_trivial_solutions {P : PromiseProb} (hP : IsNPPromise P) :
    SolvableIn InNP P ∧ SolvableIn InCoNP P := by
  refine ⟨⟨P.yes, hP.1, fun _ h => h, fun x hno hyes => P.disjoint x ⟨hyes, hno⟩⟩,
    ⟨fun x => ¬ P.no x, ?_, fun x hyes hno => P.disjoint x ⟨hyes, hno⟩, fun _ hno hnn => hnn hno⟩⟩
  unfold InCoNP
  exact (inSigmaP_one_iff_inNP _).mp
    (inSigmaP_ext ((inSigmaP_one_iff_inNP P.no).mpr hP.2) fun x => not_not.symm)

/-- Positive instances of Longpré–Selman's equal-length exclusive-membership promise problem `PP_A`:
`{ pairWord x y | |x| = |y| ∧ x ∈ A ∧ y ∉ A }`. -/
def ppYes (A : Lang) : Lang :=
  fun w => ∃ x y : Word, w = pairWord x y ∧ x.length = y.length ∧ A x ∧ ¬ A y

/-- Negative instances of Longpré–Selman's equal-length exclusive-membership promise problem `PP_A`:
`{ pairWord x y | |x| = |y| ∧ x ∉ A ∧ y ∈ A }`. -/
def ppNo (A : Lang) : Lang :=
  fun w => ∃ x y : Word, w = pairWord x y ∧ x.length = y.length ∧ ¬ A x ∧ A y

/-- Canonical Longpré–Selman equal-length exclusive-membership promise problem `PP_A`. -/
def ppPromise (A : Lang) : PromiseProb where
  yes := ppYes A
  no := ppNo A
  disjoint := by
    rintro w ⟨⟨x₁, y₁, hw₁, _, hAx₁, _⟩, ⟨x₂, y₂, hw₂, _, hnAx₂, _⟩⟩
    obtain ⟨rfl, _⟩ := pairWord_injective (hw₁.symm.trans hw₂)
    exact hnAx₂ hAx₁

/-- Characterization of `ppYes A` on paired inputs. -/
theorem ppYes_pairWord_iff (A : Lang) (x y : Word) :
    (ppPromise A).yes (pairWord x y) ↔ x.length = y.length ∧ A x ∧ ¬ A y := by
  constructor
  · rintro ⟨x', y', h, hlen, hx, hy⟩
    obtain ⟨rfl, rfl⟩ := pairWord_injective h
    exact ⟨hlen, hx, hy⟩
  · rintro ⟨hlen, hx, hy⟩; exact ⟨x, y, rfl, hlen, hx, hy⟩

/-- Characterization of `ppNo A` on paired inputs. -/
theorem ppNo_pairWord_iff (A : Lang) (x y : Word) :
    (ppPromise A).no (pairWord x y) ↔ x.length = y.length ∧ ¬ A x ∧ A y := by
  constructor
  · rintro ⟨x', y', h, hlen, hx, hy⟩
    obtain ⟨rfl, rfl⟩ := pairWord_injective h
    exact ⟨hlen, hx, hy⟩
  · rintro ⟨hlen, hx, hy⟩; exact ⟨x, y, rfl, hlen, hx, hy⟩

/-- Whenever `A ∈ NP`, both components of `PP_A` lie in `D^P`. -/
theorem ppPromise_isDP_of_inNP {A : Lang} (hA : InNP A) : IsDPPromise (ppPromise A) := by
  have hPairOk : InP (fun w => w = pairWord (fstWord w) (sndWord w) ∧ (fstWord w).length = (sndWord w).length) :=
    inP_and
      ⟨PolyWordProg.bin .eq .id (PolyWordProg.bin .pair (PolyWordProg.un .fst .id) (PolyWordProg.un .snd .id)),
        fun w => by simp [PolyWordProg.accepts, UnOp.eval, BinOp.eval]⟩
      ⟨PolyWordProg.bin .eqLen (PolyWordProg.un .fst .id) (PolyWordProg.un .snd .id),
        fun w => by
          simp only [PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.un_eval,
            PolyWordProg.id_eval, UnOp.eval, BinOp.eval, headBit_singleton]
          exact decide_eq_true_iff.symm⟩
  have hAfst : InNP (fun w => A (fstWord w)) :=
    manyOneRed_inNP ⟨PolyWordProg.un .fst .id, fun _ => Iff.rfl⟩ hA
  have hAsnd : InNP (fun w => A (sndWord w)) :=
    manyOneRed_inNP ⟨PolyWordProg.un .snd .id, fun _ => Iff.rfl⟩ hA
  have hYesA : InNP (fun w => (w = pairWord (fstWord w) (sndWord w) ∧
      (fstWord w).length = (sndWord w).length) ∧ A (fstWord w)) :=
    (inSigmaP_one_iff_inNP _).mp (inSigmaP_and_inP ((inSigmaP_one_iff_inNP _).mpr hAfst) hPairOk)
  have hNoA : InNP (fun w => (w = pairWord (fstWord w) (sndWord w) ∧
      (fstWord w).length = (sndWord w).length) ∧ A (sndWord w)) :=
    (inSigmaP_one_iff_inNP _).mp (inSigmaP_and_inP ((inSigmaP_one_iff_inNP _).mpr hAsnd) hPairOk)
  refine ⟨⟨_, _, hYesA, hAsnd, fun w => ?_⟩, ⟨_, _, hNoA, hAfst, fun w => ?_⟩⟩
  · constructor
    · rintro ⟨x, y, rfl, hlen, hx, hy⟩; simp [hlen, hx, hy]
    · rintro ⟨⟨⟨hw, hlen⟩, hx⟩, hy⟩; exact ⟨fstWord w, sndWord w, hw, hlen, hx, hy⟩
  · constructor
    · rintro ⟨x, y, rfl, hlen, hx, hy⟩; simp [hlen, hx, hy]
    · rintro ⟨⟨⟨hw, hlen⟩, hy⟩, hx⟩; exact ⟨fstWord w, sndWord w, hw, hlen, hx, hy⟩

/-! ## Section 6: Flagship Lemma 1 — Nonuniform Extraction from `PP_A` Solutions -/

private theorem list_filter_compl_length {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun x => !p x).length = l.length
  | [] => rfl
  | a :: as => by
    have ih := list_filter_compl_length p as
    cases h : p a <;> simp [h] <;> omega

private theorem list_double_count_split {α : Type} (R : α → α → Bool) (a : α) (as : List α) :
    ∀ U₂ : List α,
      (U₂.map fun v => ((a :: as).filter fun u => R u v).length).sum =
      (U₂.filter fun v => R a v).length + (U₂.map fun v => (as.filter fun u => R u v).length).sum
  | [] => rfl
  | v :: vs => by
    have ih := list_double_count_split R a as vs
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    rw [List.filter_cons, List.filter_cons]
    cases h : R a v with
    | true => simp only [↓reduceIte, List.length_cons]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem list_double_count {α : Type} (R : α → α → Bool) :
    ∀ (U₁ U₂ : List α),
      (U₂.map fun v => (U₁.filter fun u => R u v).length).sum +
      (U₁.map fun u => (U₂.filter fun v => !R u v).length).sum =
      U₁.length * U₂.length
  | [], U₂ => by simp
  | a :: as, U₂ => by
    have ih := list_double_count R as U₂
    have hsplit := list_double_count_split R a as U₂
    have hcomp := list_filter_compl_length (fun v => R a v) U₂
    rw [hsplit]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem exists_mem_ge_half_avg {α : Type} (f : α → ℕ) (m : ℕ) :
    ∀ (U : List α), U ≠ [] → U.length * m ≤ 2 * (U.map f).sum →
      ∃ a ∈ U, m ≤ 2 * f a
  | [], hne, _ => absurd rfl hne
  | [a], _, hsum => ⟨a, List.mem_cons_self .., by simpa using hsum⟩
  | a :: b :: bs, _, hsum => by
    by_cases ha : m ≤ 2 * f a
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · have hrest : (b :: bs).length * m ≤ 2 * ((b :: bs).map f).sum := by
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul] at hsum ⊢
        omega
      obtain ⟨c, hc, hfc⟩ := exists_mem_ge_half_avg f m (b :: bs) (List.cons_ne_nil _ _) hrest
      exact ⟨c, List.mem_cons_of_mem _ hc, hfc⟩

/-- Single tagged anchor step for `PP_A`: `(false, a)` tests `L(x, a) = true`, while `(true, a)`
tests `L(a, x) = false`. -/
def anchorHits (O : Oracle) (x : Word) (entry : Bool × Word) : Bool :=
  if entry.1 then !O (pairWord entry.2 x) else O (pairWord x entry.2)

/-- **Tournament Half-Elimination Lemma (`tournament_anchor_cover`):**
For any language `A`, any oracle language `L`, any length `n`, and any subset `U` of
`A ∩ {0,1}^n` with `U.length < 2 ^ k`, there exists a list of at most `k` tagged anchors
`(dir, a)` with `a ∈ A ∩ {0,1}^n` that detects every `u ∈ U` via `anchorHits (charOracle L)`. -/
theorem tournament_anchor_cover (A L : Lang) (n : ℕ) :
    ∀ (k : ℕ) (U : List Word),
      (∀ u ∈ U, u.length = n ∧ A u) →
      U.length < 2 ^ k →
      ∃ anchors : List (Bool × Word),
        anchors.length ≤ k ∧
        (∀ e ∈ anchors, e.2.length = n ∧ A e.2) ∧
        (∀ u ∈ U, anchors.any (anchorHits (charOracle L) u) = true) := by
  intro k
  induction k with
  | zero =>
    intro U _ hlen
    have hnil : U = [] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at hlen; omega)
    subst hnil
    exact ⟨[], Nat.zero_le _, fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩
  | succ k ih =>
    intro U hU hlen
    cases hU_nil : U with
    | nil =>
      exact ⟨[], Nat.zero_le _, fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩
    | cons u0 us =>
      subst hU_nil
      let R : Word → Word → Bool := fun u v => charOracle L (pairWord u v)
      have hdc := list_double_count R (u0 :: us) (u0 :: us)
      have hne : (u0 :: us) ≠ [] := List.cons_ne_nil _ _
      by_cases hLeft : (u0 :: us).length * (u0 :: us).length ≤
          2 * ((u0 :: us).map fun v => ((u0 :: us).filter fun u => R u v).length).sum
      · obtain ⟨vStar, hvMem, hvCount⟩ :=
          exists_mem_ge_half_avg (fun v => ((u0 :: us).filter fun u => R u v).length)
            (u0 :: us).length (u0 :: us) hne hLeft
        let U' := (u0 :: us).filter fun u => !R u vStar
        have hcomp := list_filter_compl_length (fun u => R u vStar) (u0 :: us)
        have hU'len : U'.length < 2 ^ k := by
          dsimp only [U']
          rw [Nat.pow_succ] at hlen; omega
        have hU'mem : ∀ u ∈ U', u.length = n ∧ A u := fun u hu => hU u (List.mem_of_mem_filter hu)
        obtain ⟨rest, hrestLen, hrestA, hrestHit⟩ := ih U' hU'mem hU'len
        refine ⟨(false, vStar) :: rest, by simp; omega, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · exact hU vStar hvMem
          · exact hrestA e hmem
        · intro u hu
          simp only [List.any_cons, Bool.or_eq_true]
          cases hru : R u vStar with
          | true => exact Or.inl (by simpa [anchorHits, R] using hru)
          | false =>
            exact Or.inr (hrestHit u (List.mem_filter.mpr ⟨hu, by simp [hru]⟩))
      · have hRight : (u0 :: us).length * (u0 :: us).length ≤
            2 * ((u0 :: us).map fun u => ((u0 :: us).filter fun v => !R u v).length).sum := by omega
        obtain ⟨uStar, huMem, huCount⟩ :=
          exists_mem_ge_half_avg (fun u => ((u0 :: us).filter fun v => !R u v).length)
            (u0 :: us).length (u0 :: us) hne hRight
        let U' := (u0 :: us).filter fun v => R uStar v
        have hcomp := list_filter_compl_length (fun v => R uStar v) (u0 :: us)
        have hU'len : U'.length < 2 ^ k := by
          dsimp only [U']
          rw [Nat.pow_succ] at hlen; omega
        have hU'mem : ∀ v ∈ U', v.length = n ∧ A v := fun v hv => hU v (List.mem_of_mem_filter hv)
        obtain ⟨rest, hrestLen, hrestA, hrestHit⟩ := ih U' hU'mem hU'len
        refine ⟨(true, uStar) :: rest, by simp; omega, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · exact hU uStar huMem
          · exact hrestA e hmem
        · intro u hu
          simp only [List.any_cons, Bool.or_eq_true]
          cases hru : R uStar u with
          | false => exact Or.inl (by simp [anchorHits, R, hru])
          | true =>
            exact Or.inr (hrestHit u (List.mem_filter.mpr ⟨hu, hru⟩))

/-- Any tagged anchor `e = (dir, a)` with `a ∈ A ∩ {0,1}^n` rejects every `y ∉ A` of length `n`. -/
theorem anchorHits_false_of_not_mem {A L : Lang} (hSol : IsSolution (ppPromise A) L)
    {n : ℕ} {e : Bool × Word} (he : e.2.length = n ∧ A e.2)
    {y : Word} (hyLen : y.length = n) (hnAy : ¬ A y) :
    anchorHits (charOracle L) y e = false := by
  rcases e with ⟨dir, a⟩
  cases dir with
  | false =>
    have hno : (ppPromise A).no (pairWord y a) :=
      (ppNo_pairWord_iff A y a).mpr ⟨hyLen.trans he.1.symm, hnAy, he.2⟩
    have hnL : ¬ L (pairWord y a) := hSol.2 _ hno
    simp only [anchorHits, Bool.false_eq_true, ↓reduceIte]
    exact (charOracle_eq_false L _).mpr hnL
  | true =>
    have hyes : (ppPromise A).yes (pairWord a y) :=
      (ppYes_pairWord_iff A a y).mpr ⟨he.1.trans hyLen.symm, he.2, hnAy⟩
    have hL : L (pairWord a y) := hSol.1 _ hyes
    simp only [anchorHits, ↓reduceIte, Bool.not_eq_false']
    exact (charOracle_eq_true L _).mpr hL

/-- Encodes a tagged anchor list `anchors : List (Bool × Word)` as a self-delimiting word list. -/
def encodeAnchors (anchors : List (Bool × Word)) : Word :=
  encodeWordList (anchors.map fun e => pairWord [e.1] e.2)

/-- One step of the tournament anchor-list scanner: given `pairWord (pairWord w [b]) acc` where
`w = pairWord x adv` and `acc = pairWord [found] rest`, pops one tagged anchor `(dir, a)` from
`rest`, queries `O` on `(a, x)` or `(x, a)`, and updates `found`. -/
def ppAnchorStep : PolyOracleProg :=
  let xP : PolyOracleProg := PolyOracleProg.un .fst (PolyOracleProg.un .fst (PolyOracleProg.un .fst .id))
  let accP : PolyOracleProg := PolyOracleProg.un .snd .id
  let foundP : PolyOracleProg := PolyOracleProg.un .fst accP
  let restP : PolyOracleProg := PolyOracleProg.un .snd accP
  let entryP : PolyOracleProg := PolyOracleProg.un .fst restP
  let dirP : PolyOracleProg := PolyOracleProg.un .fst entryP
  let aP : PolyOracleProg := PolyOracleProg.un .snd entryP
  let qArgP : PolyOracleProg := PolyOracleProg.cond dirP
    (PolyOracleProg.bin .pair aP xP) (PolyOracleProg.bin .pair xP aP)
  let qResP : PolyOracleProg := PolyOracleProg.query qArgP
  let hitP : PolyOracleProg := PolyOracleProg.cond dirP (PolyOracleProg.un .notB qResP) qResP
  PolyOracleProg.cond (PolyOracleProg.un .isNil restP) accP
    (PolyOracleProg.bin .pair (PolyOracleProg.bin .orB foundP hitP) (PolyOracleProg.un .snd restP))

/-- Exact evaluation of `ppAnchorStep` on `pairWord (pairWord w [b]) (pairWord [found] rest)`. -/
theorem ppAnchorStep_eval (O : Oracle) (w : Word) (b found : Bool) (rest : Word) :
    ppAnchorStep.eval O (pairWord (pairWord w [b]) (pairWord [found] rest)) =
      if rest.isEmpty then pairWord [found] rest
      else pairWord
        [found || anchorHits O (fstWord w) (headBit (fstWord (fstWord rest)), sndWord (fstWord rest))]
        (sndWord rest) := by
  unfold ppAnchorStep
  simp only [PolyOracleProg.cond_eval, PolyOracleProg.un_eval, PolyOracleProg.bin_eval,
    PolyOracleProg.query_eval, PolyOracleProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord,
    sndWord_pairWord, headBit_singleton, anchorHits]
  cases rest.isEmpty with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases headBit (fstWord (fstWord rest)) <;> simp

attribute [irreducible] ppAnchorStep

/-- Concrete `PolyOracleProg` scanning up to `|x| + 1` encoded tagged anchors in `adv = sndWord w`
and returning `[true]` iff any anchor hits `x = fstWord w`. -/
def ppAnchorDecider : PolyOracleProg :=
  let loopProg := PolyOracleProg.foldBits
    (PolyOracleProg.un (.push true) (PolyOracleProg.un .fst .id))
    (PolyOracleProg.bin .pair (.const [false]) (PolyOracleProg.un .snd .id))
    ppAnchorStep
    (fun _ w acc => ∃ found : Bool, ∃ rest : Word, acc = pairWord [found] rest ∧ rest.length ≤ w.length)
    3 1
    (fun _ w => ⟨false, sndWord w, rfl, sndWord_length_le w⟩)
    (fun O w b acc ⟨found, rest, hacc, hrest⟩ => by
      subst hacc
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, List.length_singleton]
        unfold polyBound; simp; omega
      · rw [ppAnchorStep_eval]
        cases rest.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, sndWord rest, rfl, le_trans (sndWord_length_le rest) hrest⟩
        · simp only [↓reduceIte]
          exact ⟨found, rest, rfl, hrest⟩)
  PolyOracleProg.un .fst loopProg

private theorem foldBitsSem_ppAnchorStep (O : Oracle) (x adv : Word) :
    ∀ (iter : Word) (found : Bool) (anchors : List (Bool × Word)),
      anchors.length ≤ iter.length →
      fstWord (foldBitsSem (ppAnchorStep.eval O) (pairWord x adv) iter
        (pairWord [found] (encodeAnchors anchors))) =
        [found || anchors.any (anchorHits O x)]
  | [], found, anchors, hlen => by
    have hnil : anchors = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hlen; omega)
    subst hnil
    simp [foldBitsSem, encodeAnchors]
  | b :: bs, found, [], _ => by
    simp only [foldBitsSem, encodeAnchors, List.map_nil, encodeWordList]
    rw [ppAnchorStep_eval]
    simp only [List.isEmpty_nil, ↓reduceIte]
    have ih := foldBitsSem_ppAnchorStep O x adv bs found [] (Nat.zero_le _)
    simpa [encodeAnchors, encodeWordList] using ih
  | b :: bs, found, (dir, a) :: rest, hlen => by
    simp only [foldBitsSem, encodeAnchors, List.map_cons, encodeWordList]
    rw [ppAnchorStep_eval]
    have hne : (pairWord (pairWord [dir] a)
        (encodeWordList (rest.map fun e => pairWord [e.1] e.2))).isEmpty = false := by
      cases h : pairWord (pairWord [dir] a) (encodeWordList (rest.map fun e => pairWord [e.1] e.2)) with
      | nil =>
        have hlen0 := congrArg List.length h
        simp [pairWord_length] at hlen0
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, headBit_singleton]
    have hlen' : rest.length ≤ bs.length := by simp at hlen; omega
    have ih := foldBitsSem_ppAnchorStep O x adv bs (found || anchorHits O x (dir, a)) rest hlen'
    simpa [encodeAnchors, List.any_cons, Bool.or_assoc] using ih

/-- **Flagship Lemma 1 (Unconditional Nonuniform Extraction — `ls93_solution_to_ppA_places_A_in_P_L_poly`):**
For EVERY decision language `A` and EVERY solution `L` to Longpré–Selman's equal-length
exclusive-membership promise problem `PP_A`, both `A` and `Aᶜ` belong to `P^L / poly`
(via a tournament half-elimination anchor list of at most `n + 1` anchors of length `n`). -/
theorem ls93_solution_to_ppA_places_A_in_P_L_poly (A L : Lang) (hSol : IsSolution (ppPromise A) L) :
    InPPolyRel L A ∧ InPPolyRel L (fun x => ¬ A x) := by
  have hEx : ∀ n : ℕ, ∃ anchors : List (Bool × Word),
      anchors.length ≤ n + 1 ∧
      (∀ e ∈ anchors, e.2.length = n ∧ A e.2) ∧
      (∀ x : Word, x.length = n → (A x ↔ anchors.any (anchorHits (charOracle L) x) = true)) := by
    intro n
    let U := (wordsOfLen n).filter (charOracle A)
    have hUmem : ∀ u ∈ U, u.length = n ∧ A u := by
      intro u hu
      simp only [U, List.mem_filter, mem_wordsOfLen_iff, charOracle_eq_true] at hu
      exact hu
    have hUlen : U.length < 2 ^ (n + 1) := by
      have hle : U.length ≤ (wordsOfLen n).length := List.length_filter_le _ _
      rw [wordsOfLen_length] at hle
      have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]; omega
    obtain ⟨anchors, hLen, hAnchA, hHit⟩ := tournament_anchor_cover A L n (n + 1) U hUmem hUlen
    refine ⟨anchors, hLen, hAnchA, fun x hxLen => ?_⟩
    constructor
    · intro hAx
      exact hHit x (List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n x).mpr hxLen, (charOracle_eq_true A x).mpr hAx⟩)
    · intro hany
      by_contra hnAx
      simp only [List.any_eq_true] at hany
      obtain ⟨e, he, hhit⟩ := hany
      have hfalse := anchorHits_false_of_not_mem hSol (hAnchA e he) hxLen hnAx
      simp [hfalse] at hhit
  let advAnchors : ℕ → List (Bool × Word) := fun n => Classical.choose (hEx n)
  let adv : ℕ → Word := fun n => encodeAnchors (advAnchors n)
  have hAdvLen : ∀ n : ℕ, (adv n).length ≤ polyBound 7 2 n := by
    intro n
    have hspec := Classical.choose_spec (hEx n)
    have hitem : ∀ w ∈ (advAnchors n).map (fun e => pairWord [e.1] e.2), w.length ≤ n + 3 := by
      intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨e, he, rfl⟩ := hw
      have heLen := (hspec.2.1 e he).1
      simp only [pairWord_length, List.length_singleton, heLen]; omega
    have hle := encodeWordList_length_le (n + 3) ((advAnchors n).map fun e => pairWord [e.1] e.2) hitem
    have hlenA : ((advAnchors n).map fun e => pairWord [e.1] e.2).length ≤ n + 1 := by
      rw [List.length_map]; exact hspec.1
    have hmul : (adv n).length ≤ (n + 1) * (2 * (n + 3) + 1) :=
      le_trans hle (Nat.mul_le_mul_right _ hlenA)
    have hpoly : (n + 1) * (2 * (n + 3) + 1) ≤ polyBound 7 2 n := by
      unfold polyBound
      have hlin : 2 * (n + 3) + 1 ≤ 7 * (n + 1) := by omega
      have hsq : (n + 1) * (7 * (n + 1)) = 7 * (n + 1) ^ 2 := by ring
      have hstep : (n + 1) * (2 * (n + 3) + 1) ≤ (n + 1) * (7 * (n + 1)) :=
        Nat.mul_le_mul_left (n + 1) hlin
      omega
    exact le_trans hmul hpoly
  have hPos : ∀ x : Word, A x ↔ ppAnchorDecider.accepts (charOracle L) (pairWord x (adv x.length)) := by
    intro x
    have hspec := Classical.choose_spec (hEx x.length)
    rw [hspec.2.2 x rfl]
    have hev : ppAnchorDecider.eval (charOracle L) (pairWord x (adv x.length)) =
        fstWord (foldBitsSem (ppAnchorStep.eval (charOracle L))
          (pairWord x (adv x.length)) (true :: x) (pairWord [false] (adv x.length))) := by
      simp [ppAnchorDecider, UnOp.eval, BinOp.eval]
    rw [PolyOracleProg.accepts, hev]
    have hlen : (advAnchors x.length).length ≤ (true :: x).length := by
      simp only [List.length_cons]; exact hspec.1
    rw [foldBitsSem_ppAnchorStep (charOracle L) x (adv x.length) (true :: x) false (advAnchors x.length) hlen]
    simp [advAnchors]
  refine ⟨⟨7, 2, ppAnchorDecider, adv, hAdvLen, hPos⟩,
    ⟨7, 2, PolyOracleProg.un .notB ppAnchorDecider, adv, hAdvLen, fun x => ?_⟩⟩
  dsimp only
  rw [hPos x]
  simp only [PolyOracleProg.accepts, PolyOracleProg.un_eval, UnOp.eval, headBit_singleton]
  cases headBit (ppAnchorDecider.eval (charOracle L) (pairWord x (adv x.length))) <;> simp

/-- Clean `1`-query linear-advice oracle decider for `PP_A`:
advice `[false, false]` accepts, `[false, true]` rejects, `true :: false :: y` queries
`L (pairWord x y)`, and `true :: true :: z` queries `L (pairWord x z)`. -/
def ppCleanLinearDecider : PolyOracleProg :=
  let xP : PolyOracleProg := PolyOracleProg.un .fst .id
  let aP : PolyOracleProg := PolyOracleProg.un .snd .id
  let tag0 : PolyOracleProg := PolyOracleProg.un .head aP
  let tag1 : PolyOracleProg := PolyOracleProg.un .head (PolyOracleProg.un .tail aP)
  let anchorP : PolyOracleProg := PolyOracleProg.un .tail (PolyOracleProg.un .tail aP)
  PolyOracleProg.cond tag0
    (PolyOracleProg.query (PolyOracleProg.bin .pair xP anchorP))
    (PolyOracleProg.cond tag1 (.const [false]) (.const [true]))

/-- Exact evaluation of `ppCleanLinearDecider` on `pairWord x a`. -/
theorem ppCleanLinearDecider_eval (O : Oracle) (x a : Word) :
    ppCleanLinearDecider.eval O (pairWord x a) =
      if headBit a = true then [O (pairWord x a.tail.tail)]
      else if headBit a.tail = true then [false] else [true] := by
  simp only [ppCleanLinearDecider, PolyOracleProg.cond_eval, PolyOracleProg.query_eval,
    PolyOracleProg.bin_eval, PolyOracleProg.un_eval, PolyOracleProg.const_eval,
    PolyOracleProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord,
    headBit_singleton]

/-- `ppCleanLinearDecider` makes at most `1` oracle query on every input. -/
theorem ppCleanLinearDecider_one_query : ppCleanLinearDecider.queriesLe (fun _ => 1) := by
  intro O x s q h
  dsimp only
  have h1 : 1 ≤ polyBound ppCleanLinearDecider.c ppCleanLinearDecider.d x.length := by
    cases hf : polyBound ppCleanLinearDecider.c ppCleanLinearDecider.d x.length with
    | zero => rw [hf] at h; simp [OracleProg.exec] at h
    | succ _ => omega
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le' h1
  have hprog : ppCleanLinearDecider.prog =
      OracleProg.cond (.un .head (.un .snd .id))
        (.query (.bin .pair (.un .fst .id) (.un .tail (.un .tail (.un .snd .id)))))
        (.cond (.un .head (.un .tail (.un .snd .id))) (.const [false]) (.const [true])) := rfl
  rw [hf, hprog] at h
  simp only [OracleProg.exec] at h
  cases hc : OracleProg.exec O f (OracleProg.un .head (.un .snd .id)) x with
  | none => simp [hc] at h
  | some r₁ =>
    rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hc] at h
    have hq₁ : q₁ = 0 :=
      (OracleProg.exec_oracleFree_indep O O
        (by rfl : (OracleProg.un .head (.un .snd .id)).isOracleFree = true)).2 u s₁ q₁ hc
    subst hq₁
    cases hb : headBit u with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      let falseBr : OracleProg :=
        .cond (.un .head (.un .tail (.un .snd .id))) (.const [false]) (.const [true])
      cases hbr : OracleProg.exec O f falseBr x with
      | none => simp [falseBr, hbr] at h
      | some r₂ =>
        rcases r₂ with ⟨v, s₂, q₂⟩; simp only [falseBr, hbr] at h
        have hq₂ : q₂ = 0 :=
          (OracleProg.exec_oracleFree_indep O O (by rfl : falseBr.isOracleFree = true)).2
            v s₂ q₂ hbr
        rcases stepGuard_eq_some.mp h with ⟨_, _, _, hq⟩
        omega
    | true =>
      simp only [hb, ↓reduceIte] at h
      let argP : OracleProg := .bin .pair (.un .fst .id) (.un .tail (.un .tail (.un .snd .id)))
      cases hbr : OracleProg.exec O f (.query argP) x with
      | none => simp [argP, hbr] at h
      | some r₂ =>
        rcases r₂ with ⟨v, s₂, q₂⟩; simp only [argP, hbr] at h
        rcases stepGuard_eq_some.mp h with ⟨_, _, _, hq⟩
        cases f with
        | zero => simp [OracleProg.exec] at hbr
        | succ f' =>
          simp only [OracleProg.exec] at hbr
          cases harg : OracleProg.exec O f' argP x with
          | none => simp [harg] at hbr
          | some r₃ =>
            rcases r₃ with ⟨w, s₃, q₃⟩; simp only [harg] at hbr
            have hq₃ : q₃ = 0 :=
              (OracleProg.exec_oracleFree_indep O O (by rfl : argP.isOracleFree = true)).2
                w s₃ q₃ harg
            rcases stepGuard_eq_some.mp hbr with ⟨_, _, _, hq2⟩
            omega

attribute [irreducible] ppCleanLinearDecider

/-- **Exact Linear-Advice (`n + 2` bits, `1` query) Refinement (`ls93_clean_solution_to_ppA_in_P_L_linear_advice`):**
Whenever a solution `L` to `PP_A` is off-promise clean (either `Aᶜ × Aᶜ`-rejecting or
`A × A`-accepting), both `A` and `Aᶜ` belong to `P^{L[1]} / (n + 2)` via a single anchor string
per length. -/
theorem ls93_clean_solution_to_ppA_in_P_L_linear_advice (A L : Lang)
    (hSol : IsSolution (ppPromise A) L)
    (hClean : (∀ x y : Word, x.length = y.length → ¬ A x → ¬ A y → ¬ L (pairWord x y)) ∨
              (∀ x y : Word, x.length = y.length → A x → A y → L (pairWord x y))) :
    InP1QueryAdviceRel L (fun n => n + 2) A ∧
    InP1QueryAdviceRel L (fun n => n + 2) (fun x => ¬ A x) := by
  have hEx : ∀ n : ℕ, ∃ a : Word, a.length ≤ n + 2 ∧
      ∀ x : Word, x.length = n → (A x ↔ ppCleanLinearDecider.accepts (charOracle L) (pairWord x a)) := by
    intro n
    by_cases hall : ∀ x : Word, x.length = n → A x
    · refine ⟨[false, false], by simp, fun x hx => ?_⟩
      simp [hall x hx, PolyOracleProg.accepts, ppCleanLinearDecider_eval, headBit]
    · by_cases hnone : ∀ x : Word, x.length = n → ¬ A x
      · refine ⟨[false, true], by simp, fun x hx => ?_⟩
        simp [hnone x hx, PolyOracleProg.accepts, ppCleanLinearDecider_eval, headBit]
      · rcases hClean with hRej | hAcc
        · have hyEx : ∃ y : Word, y.length = n ∧ ¬ A y := by
            push Not at hall; exact hall
          obtain ⟨y, hyLen, hnAy⟩ := hyEx
          refine ⟨true :: false :: y, by simp [hyLen], fun x hx => ?_⟩
          have hhd : headBit (true :: false :: y) = true := rfl
          simp only [PolyOracleProg.accepts, ppCleanLinearDecider_eval, hhd, ↓reduceIte,
            List.tail_cons, headBit_singleton, charOracle_eq_true]
          constructor
          · intro hAx
            exact hSol.1 _ ((ppYes_pairWord_iff A x y).mpr ⟨hx.trans hyLen.symm, hAx, hnAy⟩)
          · intro hL
            by_contra hnAx
            exact hRej x y (hx.trans hyLen.symm) hnAx hnAy hL
        · have hzEx : ∃ z : Word, z.length = n ∧ A z := by
            push Not at hnone; exact hnone
          obtain ⟨z, hzLen, hAz⟩ := hzEx
          refine ⟨true :: true :: z, by simp [hzLen], fun x hx => ?_⟩
          have hhd : headBit (true :: true :: z) = true := rfl
          simp only [PolyOracleProg.accepts, ppCleanLinearDecider_eval, hhd, ↓reduceIte,
            List.tail_cons, headBit_singleton, charOracle_eq_true]
          constructor
          · intro hAx
            exact hAcc x z (hx.trans hzLen.symm) hAx hAz
          · intro hL
            by_contra hnAx
            exact hSol.2 _ ((ppNo_pairWord_iff A x z).mpr ⟨hx.trans hzLen.symm, hnAx, hAz⟩) hL
  let adv : ℕ → Word := fun n => Classical.choose (hEx n)
  have hAdvLen : ∀ n, (adv n).length ≤ n + 2 := fun n => (Classical.choose_spec (hEx n)).1
  have hPos : ∀ x, A x ↔ ppCleanLinearDecider.accepts (charOracle L) (pairWord x (adv x.length)) :=
    fun x => (Classical.choose_spec (hEx x.length)).2 x rfl
  let negDec : PolyOracleProg := PolyOracleProg.un .notB ppCleanLinearDecider
  have hNegQ : negDec.queriesLe (fun _ => 1) := by
    intro O x s q h
    have h1 : 1 ≤ polyBound negDec.c negDec.d x.length := by
      cases hf : polyBound negDec.c negDec.d x.length with
      | zero => rw [hf] at h; simp [OracleProg.exec] at h
      | succ _ => omega
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le' h1
    change OracleProg.exec O (polyBound negDec.c negDec.d x.length)
      (.un .notB ppCleanLinearDecider.prog) x = some (_, s, q) at h
    rw [hf] at h; simp only [OracleProg.exec] at h
    cases hp : OracleProg.exec O f ppCleanLinearDecider.prog x with
    | none => simp [hp] at h
    | some r =>
      rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h
      rcases stepGuard_eq_some.mp h with ⟨_, _, _, hq⟩
      obtain ⟨s₀, q₀, h₀⟩ := ppCleanLinearDecider.halts O x
      have hdet := OracleProg.exec_det hp h₀
      have hq0 := ppCleanLinearDecider_one_query O x s₀ q₀ h₀
      omega
  refine ⟨⟨ppCleanLinearDecider, adv, ppCleanLinearDecider_one_query, hAdvLen, hPos⟩,
    ⟨negDec, adv, hNegQ, hAdvLen, fun x => ?_⟩⟩
  dsimp only
  rw [hPos x]
  simp only [negDec, PolyOracleProg.accepts, PolyOracleProg.un_eval, UnOp.eval, headBit_singleton]
  cases headBit (ppCleanLinearDecider.eval (charOracle L) (pairWord x (adv x.length))) <;> simp

/-- **Positive `1`-Anchor `NP` Extraction for Exclusive `NP` Solutions
(`ls93_exclusive_np_solution_to_ppA_places_compl_in_NP_linear_advice`):**
If `L ∈ NP` solves `PP_A` and is `A × A`-rejecting (`∀ x y, |x| = |y| → A x → A y → ¬ L(x, y)`),
then `Aᶜ ∈ NP / (n + 2)` via a single positive anchor `z_n ∈ A` (`x ∉ A ↔ L(z_n, x)`). -/
theorem ls93_exclusive_np_solution_to_ppA_places_compl_in_NP_linear_advice (A L : Lang)
    (hL : InNP L) (hSol : IsSolution (ppPromise A) L)
    (hExcl : ∀ x y : Word, x.length = y.length → A x → A y → ¬ L (pairWord x y)) :
    InNPAdvice (fun n => n + 2) (fun x => ¬ A x) := by
  obtain ⟨V, cw, dw, hV⟩ := hL
  let cW := cw * (2 * 5 + 1) ^ dw + cw
  let dW := dw * 1
  let xP : PolyWordProg := PolyWordProg.un .fst (PolyWordProg.un .fst .id)
  let advP : PolyWordProg := PolyWordProg.un .snd (PolyWordProg.un .fst .id)
  let wP : PolyWordProg := PolyWordProg.un .snd .id
  let zP : PolyWordProg := PolyWordProg.un .tail advP
  let pairZX : PolyWordProg := PolyWordProg.bin .pair zP xP
  let V' : PolyWordProg :=
    PolyWordProg.cond (PolyWordProg.un .head advP)
      (PolyWordProg.bin .andB
        (PolyWordProg.bin .leLen wP (PolyWordProg.un (.polyPad cw dw) pairZX))
        (PolyWordProg.comp V (PolyWordProg.bin .pair pairZX wP)))
      (.const [true])
  have hEx : ∀ n : ℕ, ∃ a : Word, a.length ≤ n + 2 ∧
      ∀ x : Word, x.length = n →
        (¬ A x ↔ ∃ w : Word, w.length ≤ polyBound cW dW x.length ∧
          V'.accepts (pairWord (pairWord x a) w)) := by
    intro n
    by_cases hEmpty : ∀ z : Word, z.length = n → ¬ A z
    · refine ⟨[false], by simp, fun x hx => ?_⟩
      constructor
      · intro _; exact ⟨[], Nat.zero_le _, by
          simp [V', advP, PolyWordProg.accepts, UnOp.eval]⟩
      · intro _; exact hEmpty x hx
    · push Not at hEmpty
      obtain ⟨z, hzLen, hAz⟩ := hEmpty
      refine ⟨true :: z, by simp [hzLen], fun x hx => ?_⟩
      have hpzLen : (pairWord z x).length ≤ polyBound 5 1 x.length := by
        simp only [pairWord_length, hzLen, hx]
        unfold polyBound; simp; omega
      have hEquiv : ¬ A x ↔ L (pairWord z x) := by
        constructor
        · intro hnAx
          exact hSol.1 _ ((ppYes_pairWord_iff A z x).mpr ⟨hzLen.trans hx.symm, hAz, hnAx⟩)
        · intro hLzx hAx
          exact hExcl z x (hzLen.trans hx.symm) hAz hAx hLzx
      rw [hEquiv, hV (pairWord z x)]
      constructor
      · rintro ⟨w, hw, hVw⟩
        have hw' : w.length ≤ polyBound cW dW x.length :=
          le_trans hw (le_trans (polyBound_mono_n cw dw hpzLen) (polyBound_comp_le cw dw 5 1 x.length))
        refine ⟨w, hw', ?_⟩
        have hhd : headBit (true :: z) = true := rfl
        simp only [V', xP, advP, wP, zP, pairZX, PolyWordProg.accepts, PolyWordProg.cond_eval,
          PolyWordProg.bin_eval, PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.id_eval,
          UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, headBit_singleton, hhd,
          List.tail_cons, ↓reduceIte, unary_length, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw, hVw⟩
      · rintro ⟨w, _, hVw⟩
        have hhd : headBit (true :: z) = true := rfl
        simp only [V', xP, advP, wP, zP, pairZX, PolyWordProg.accepts, PolyWordProg.cond_eval,
          PolyWordProg.bin_eval, PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.id_eval,
          UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, headBit_singleton, hhd,
          List.tail_cons, ↓reduceIte, unary_length, Bool.and_eq_true, decide_eq_true_eq] at hVw
        exact ⟨w, hVw.1, hVw.2⟩
  exact ⟨V', cW, dW, fun n => Classical.choose (hEx n),
    fun n => (Classical.choose_spec (hEx n)).1,
    fun x => (Classical.choose_spec (hEx x.length)).2 x rfl⟩

end PNP.LS93



